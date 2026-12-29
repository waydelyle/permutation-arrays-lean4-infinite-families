#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <vector>

struct VerifyResult {
    bool ok = false;
    std::string error;
    uint64_t rows = 0;
    uint64_t pairs_checked = 0;
    uint64_t min_dist = 0;
    uint64_t violations = 0;
    uint64_t first_viol_i = 0;
    uint64_t first_viol_j = 0;
    uint64_t first_viol_dist = 0;
};

VerifyResult verify_file(const std::string& path, uint32_t n, uint32_t expected_rows, uint32_t min_d) {
    VerifyResult res;
    std::ifstream in(path, std::ios::binary | std::ios::ate);
    if (!in) {
        res.error = "Cannot open file: " + path;
        return res;
    }
    const std::streamsize fsize = in.tellg();
    const uint64_t expected_bytes = 2ULL * static_cast<uint64_t>(n) * static_cast<uint64_t>(expected_rows);
    if (fsize < 0 || static_cast<uint64_t>(fsize) != expected_bytes) {
        res.error = "Byte length mismatch: got " + std::to_string(fsize) +
                    ", expected " + std::to_string(expected_bytes) +
                    " (= 2 * " + std::to_string(n) + " * " + std::to_string(expected_rows) + ")";
        return res;
    }
    in.seekg(0, std::ios::beg);
    std::vector<uint16_t> data(static_cast<size_t>(n) * static_cast<size_t>(expected_rows));
    if (!in.read(reinterpret_cast<char*>(data.data()), fsize)) {
        res.error = "Read error on file: " + path;
        return res;
    }

    // 1. Strict bijectivity check for every row: values must form a permutation of {0, ..., n-1}.
    std::vector<uint32_t> seen(n, 0);
    for (uint32_t r = 0; r < expected_rows; ++r) {
        const uint32_t stamp = r + 1;
        const uint16_t* row = data.data() + static_cast<size_t>(r) * n;
        for (uint32_t c = 0; c < n; ++c) {
            const uint16_t val = row[c];
            if (val >= n) {
                res.error = "Row " + std::to_string(r) + " col " + std::to_string(c) +
                            " out of range: " + std::to_string(val) + " >= " + std::to_string(n);
                return res;
            }
            if (seen[val] == stamp) {
                res.error = "Row " + std::to_string(r) + " duplicate value " + std::to_string(val);
                return res;
            }
            seen[val] = stamp;
        }
    }

    // 2. Exhaustive pairwise Hamming distance check across all C(expected_rows, 2) pairs.
    const uint32_t max_agree = n - min_d;
    const unsigned hw = std::max(1u, std::thread::hardware_concurrency());
    const unsigned nthreads = std::min<unsigned>(hw, expected_rows > 1 ? expected_rows : 1);

    struct ThreadStats {
        uint64_t pairs = 0;
        uint64_t violations = 0;
        uint32_t min_dist = UINT32_MAX;
        uint32_t first_i = 0;
        uint32_t first_j = 0;
        uint32_t first_d = 0;
    };
    std::vector<ThreadStats> tstats(nthreads);
    std::vector<std::thread> threads;
    threads.reserve(nthreads);

    for (unsigned tid = 0; tid < nthreads; ++tid) {
        threads.emplace_back([&, tid]() {
            ThreadStats st;
            for (uint32_t i = tid; i < expected_rows; i += nthreads) {
                const uint16_t* ri = data.data() + static_cast<size_t>(i) * n;
                for (uint32_t j = i + 1; j < expected_rows; ++j) {
                    const uint16_t* rj = data.data() + static_cast<size_t>(j) * n;
                    uint32_t agree = 0;
                    for (uint32_t k = 0; k < n; ++k) {
                        agree += (ri[k] == rj[k]);
                    }
                    const uint32_t dist = n - agree;
                    ++st.pairs;
                    if (dist < st.min_dist) st.min_dist = dist;
                    if (agree > max_agree) {
                        if (st.violations == 0) {
                            st.first_i = i;
                            st.first_j = j;
                            st.first_d = dist;
                        }
                        ++st.violations;
                    }
                }
            }
            tstats[tid] = st;
        });
    }
    for (auto& t : threads) t.join();

    uint64_t total_pairs = 0;
    uint64_t total_viol = 0;
    uint32_t global_min_dist = UINT32_MAX;
    bool set_first = false;
    for (const auto& st : tstats) {
        total_pairs += st.pairs;
        total_viol += st.violations;
        if (st.min_dist < global_min_dist) global_min_dist = st.min_dist;
        if (st.violations > 0 && !set_first) {
            set_first = true;
            res.first_viol_i = st.first_i;
            res.first_viol_j = st.first_j;
            res.first_viol_dist = st.first_d;
        }
    }

    res.rows = expected_rows;
    res.pairs_checked = total_pairs;
    res.min_dist = (expected_rows >= 2) ? global_min_dist : n;
    res.violations = total_viol;

    const uint64_t expected_pairs = static_cast<uint64_t>(expected_rows) * (expected_rows - 1ULL) / 2ULL;
    if (total_pairs != expected_pairs) {
        res.error = "Internal pair count mismatch";
        return res;
    }
    if (total_viol > 0) {
        res.error = "Distance violation: " + std::to_string(total_viol) +
                    " violating pairs (first: (" + std::to_string(res.first_viol_i) + ", " +
                    std::to_string(res.first_viol_j) + ") dist=" + std::to_string(res.first_viol_dist) +
                    " < " + std::to_string(min_d) + ")";
        return res;
    }
    res.ok = true;
    return res;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Usage: " << argv[0] << " <file.u16> <n> <rows> <min_d>\n";
        return 2;
    }
    std::string path = argv[1];
    uint32_t n = static_cast<uint32_t>(std::stoul(argv[2]));
    uint32_t rows = static_cast<uint32_t>(std::stoul(argv[3]));
    uint32_t min_d = static_cast<uint32_t>(std::stoul(argv[4]));
    auto res = verify_file(path, n, rows, min_d);
    if (res.ok) {
        std::cout << "PASS " << path << " n=" << n << " d=" << min_d
                  << " rows=" << res.rows << " pairs=" << res.pairs_checked
                  << " min_dist=" << res.min_dist << " violations=0\n";
        return 0;
    } else {
        std::cout << "FAIL " << path << " :: " << res.error << "\n";
        return 1;
    }
}
