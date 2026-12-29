# Permutation Arrays at Distance `n - 1`: Four Infinite Prime-Power Families, Eight Finite World Records, and a 1-Swap Obstruction Theorem in Lean 4

Machine-checked **Lean 4.36.0 + Mathlib** formalization and exhaustively verified binary witnesses for permutation arrays `M(n, n - 1)` in the Hamming metric.

## Headline Results

1. **Four general infinite prime-power permutation array families (8 Lean 4.36.0 declarations: `Field` + `IsPrimePow`, ALL characteristics `char = 2, 3, >= 5`, zero unproved finite exceptions):**
   - `M_q_sq_plus_2_field` / `M_q_sq_plus_2_prime_pow`: `M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12` for every prime power `q >= 13`.
   - `M_q_sq_plus_3_plus_9_field` / `M_q_sq_plus_3_plus_9_prime_pow`: `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9` for every prime power `q >= 11`.
   - `M_q_sq_plus_3_plus_13_field` / `M_q_sq_plus_3_plus_13_prime_pow`: `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 13` for every prime power `q >= 16`.
   - `M_q_sq_plus_4_plus_13_field` / `M_q_sq_plus_4_plus_13_prime_pow`: `M(q^2 + 4, q^2 + 3) >= q(q^2 - 1) + 13` for every prime power `q >= 17`.
2. **Eight new finite world-record theorems + archived `.u16` witnesses** (`n in {124, 172, 259, 292, 364, 365, 532, 533}`):
   - Every finite record is both formally proved in Lean 4 (`PermArrays/Records.lean`) and archived as an explicit little-endian `uint16` permutation array in `witnesses/`.
   - Across all 8 archived `.u16` witnesses (`50,549` rows total), the standalone C++20 verifier (`verification/verify_u16.cpp`) exhaustively verifies **`218,453,437` unordered pairs** with `0` violations (and rejects `4/4` negative control corruptions).
3. **Formalized 1-swap `Frame`-extension obstruction theorem (`PA.Obstruction.frameCap`):**
   - Proves `|I| * (r - 1) <= 3 * r^2` for any family of 1-swap `Frame.exchange` recovered rows using distinct zero-translation blocks, yielding `pairCap <= 12` for `r = 2` and `tripleCap <= 13` for `r = 3` (matching the `+12` and `+13` infinite families above).
   - **Strict Scope of the Obstruction Theorem:** `PA.Obstruction.frameCap` bounds **1-swap `Frame.exchange` recovered rows** (at most one recovered row per distinct zero-translation block `a : I -> F`, injective), **NOT** arbitrary permutation arrays or multi-swap rows. Furthermore, `PA.Obstruction.mixedPair` and `PA.Obstruction.mixedTriple` in `PermArrays/Obstruction.lean` are 1-line arithmetic `omega` corollaries over natural-number inequalities and are **not** formally bridged to `PA.Frame` in Lean.

All 22 `.lean` modules compile cleanly under `lake --wfail build` (`0` errors, `0` warnings), pass `leanchecker` on all public/core modules, use zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `@[extern`, or `partial`, and depend strictly on standard Lean axioms `{propext, Classical.choice, Quot.sound}` (`PA.Obstruction.noTriangle` uses zero axioms).

---

## Prior Baselines and Cross-Links

- **Prior baseline (this author):** [waydelyle/permutation-array-records](https://github.com/waydelyle/permutation-array-records) (`v1.0.0`, Zenodo DOI `10.5281/zenodo.25762149`). This repository supersedes `v1.0.0` on all six `r = 3` lengths `n in {124, 172, 259, 292, 364, 532}` (pushing `+9` to `+11`, `+12`, and `+13`) and formally proves the previously unformalized `r = 2` (`+12`) and `r = 3` (`+9`) infinite bounds in Lean 4.36.0.
- **Published benchmark table:** S. Bereg, M. Miah, and M. S. Islam, *New Lower Bounds on Permutation Arrays* (`arXiv:2612.06826v1`, Dec 4, 2026, Table 1).
- **Formal benchmark compatibility:** [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines) (HEAD `ee7d55d04a`). The core definition `HasArray n m` in `PermArrays/Defs.lean` is definitionally equal (`rfl`) to `TruthMines.Results.PermutationArrays.HasArray`:
  ```lean
  def HasArray (n m : Nat) : Prop :=
    ∃ C : Finset (Equiv.Perm (Fin n)), C.card = m ∧
      ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → n - 1 ≤ (Finset.univ.filter (fun i => σ i ≠ τ i)).card
  ```
  The `+13` infinite family for `r = 4` (`q >= 17`) strictly beats the `truth-mines` `+12` quadratic extension (`M(4, 3) = 12`) for every prime power `q >= 17`, yielding new finite records at `n = 365` and `n = 533`.

---

## Finite World Records (`witnesses/`)

Note: `n = 293` (`q = 17, r = 4`) is intentionally excluded because `293` is prime, so `AGL(1, 293)` already achieves the exact optimum `M(293, 292) = 293 * 292 = 85,556`.

| `n` | `d` | `q` | `r` | Table 1 (Dec 2026) | Best Prior (Source) | **New Record** | Gain vs Best Prior | Lean 4 Theorem | Archived `.u16` Pairs Checked |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 124 | 123 | 11 | 3 | 744 | 1,329 (`v1.0.0`) | **1,331** (`+11`) | +2 | `M_124_ge_1331` | 885,115 |
| 172 | 171 | 13 | 3 | 1,368 | 2,193 (`v1.0.0`) | **2,196** (`+12`) | +3 | `M_172_ge_2196` | 2,410,110 |
| 259 | 258 | 16 | 3 | 3,108 | 4,089 (`v1.0.0`) | **4,093** (`+13`) | +4 | `M_259_ge_4093` | 8,374,278 |
| 292 | 291 | 17 | 3 | 1,752 | 4,905 (`v1.0.0`) | **4,909** (`+13`) | +4 | `M_292_ge_4909` | 12,046,686 |
| 364 | 363 | 19 | 3 | 2,548 | 6,849 (`v1.0.0`) | **6,853** (`+13`) | +4 | `M_364_ge_6853` | 23,478,378 |
| 365 | 364 | 19 | 4 | 3,650 | 6,852 (`truth-mines`) | **6,853** (`+13`) | +1 | `M_365_ge_6853` | 23,478,378 |
| 532 | 531 | 23 | 3 | 7,965 | 12,153 (`v1.0.0`) | **12,157** (`+13`) | +4 | `M_532_ge_12157` | 73,890,246 |
| 533 | 532 | 23 | 4 | 6,396 | 12,156 (`truth-mines`) | **12,157** (`+13`) | +1 | `M_533_ge_12157` | 73,890,246 |
| **Total** | | | | | | **50,549 rows** | | **8 theorems** | **218,453,437 pairs** |

Separate unarchived characteristic-3 stress-test instantiations over `GF(27)` (`n = 732` and `n = 733`, `19,669` rows each, `193,424,946` pairs each) are discussed separately in [paper/FINAL_SUMMARY.md](paper/FINAL_SUMMARY.md) and are never combined with the `218,453,437`-pair archived witness total above.

---

## Diagnostic Figures

![Infinite Prime-Power Families and 1-Swap Frame Ceilings](figures/fig1_infinite_families_and_ceilings.png)

![Eight Verified Finite World Records](figures/fig2_finite_world_records.png)

![Algebraic Threshold Reduction and Lean 4.36.0 Prime-Power Coverage](figures/fig3_threshold_collapse_and_lean_coverage.png)

---

## Repository Layout

```text
.
├── lakefile.toml                     # Lean 4.36.0 + Mathlib v4.36.0 project manifest
├── lean-toolchain                    # leanprover/lean4:v4.36.0
├── lake-manifest.json                # Locked Mathlib dependency graph
├── PermArrays.lean                   # Root library entry point
├── PermArrays/                       # 21 Lean 4.36.0 modules (22 .lean files total)
│   ├── Defs.lean                     # HasArray (rfl-compatible with truth-mines), AtMostOne
│   ├── Ordinary.lean                 # Base frame geometry and nonzero-translation rows
│   ├── Recovered.lean                # 1-swap Frame.exchange recovered rows & assembly
│   ├── Directed.lean                 # Directed secant plan interface
│   ├── Plans.lean                    # Explicit conflict-graph plans for r = 2, 3, 4
│   ├── SecantFamilies.lean           # Cyclic-generator constructions (r=2 +12, r=3 +9)
│   ├── RationalMaster.lean           # Characteristic-free homogeneous rational projection
│   ├── Coefficients.lean             # Polynomial helpers for rational families
│   ├── R3Plus13.lean                 # Degree-3 rational family R3_OPT (q >= 61)
│   ├── R4Plus13.lean                 # Degree-3 rational family R4_OPT (q >= 55)
│   ├── FiniteFields.lean             # Shared finite-field certificate machinery
│   ├── PrimeTables.lean              # ZMod p certificates for primes below threshold
│   ├── Field16.lean ... Field49.lean # AdjoinRoot f certificates for q in {16,25,27,32,49}
│   ├── Families.lean                 # 8 infinite-family declarations (Field + IsPrimePow)
│   ├── Records.lean                  # 8 finite world-record theorems
│   ├── Obstruction.lean              # PA.Obstruction.frameCap, pairCap, tripleCap, etc.
│   └── Main.lean                     # Public umbrella export
├── witnesses/                        # 8 verified binary .u16 permutation arrays
├── verification/
│   └── verify_u16.cpp                # Standalone zero-dependency C++20 exhaustive verifier
├── paper/
│   ├── FINAL_SUMMARY.md              # Technical summary of theorems, proof architecture, and audits
│   └── DEAD_ENDS.md                  # Obstructions and negative results ledger
├── figures/
│   ├── make_figures.py               # Reproducible figure generator
│   ├── fig1_infinite_families_and_ceilings.png
│   ├── fig2_finite_world_records.png
│   └── fig3_threshold_collapse_and_lean_coverage.png
├── .zenodo.json                      # Zenodo dataset metadata
├── SHA256SUMS                        # SHA-256 manifest of all tracked repository files
└── LICENSE                           # MIT License
```

---

## Reproducible Verification

### 1. Lean 4.36.0 Kernel Build and External Checker

```bash
# Build all 22 Lean modules with warnings treated as errors
lake --wfail build

# Independently verify compiled .olean kernels with leanchecker
for mod in PermArrays.Defs PermArrays.Obstruction PermArrays.Families PermArrays.Records PermArrays.Main; do
  lake env leanchecker "$mod"
done
```

### 2. Exhaustive C++20 Verification of All 8 Archived `.u16` Witnesses

Each `witnesses/*.u16` file stores `M` rows of length `n` as contiguous little-endian `uint16_t` integers in `{0, ..., n - 1}` (exact file size `2 * n * M` bytes).

```bash
clang++ -std=c++20 -O3 -Wall -Wextra -pthread verification/verify_u16.cpp -o verify_u16

./verify_u16 witnesses/M124_q11_r3_1331.u16  124  1331 123
./verify_u16 witnesses/M172_q13_r3_2196.u16  172  2196 171
./verify_u16 witnesses/M259_q16_r3_4093.u16  259  4093 258
./verify_u16 witnesses/M292_q17_r3_4909.u16  292  4909 291
./verify_u16 witnesses/M364_q19_r3_6853.u16  364  6853 363
./verify_u16 witnesses/M365_q19_r4_6853.u16  365  6853 364
./verify_u16 witnesses/M532_q23_r3_12157.u16 532 12157 531
./verify_u16 witnesses/M533_q23_r4_12157.u16 533 12157 532

rm -f verify_u16
```

### 3. Checksum Integrity

```bash
shasum -a 256 -c SHA256SUMS
```

---

## Citation

If you use this formalization or witness dataset, please cite this repository and our prior baseline (`10.5281/zenodo.25762149`):

```bibtex
@misc{lyle2026permarrays_lean4,
  author       = {Lyle, Wayde},
  title        = {Four Infinite Prime-Power Permutation Array Families, Eight New Finite World Records, and a 1-Swap Obstruction Theorem Formalized in Lean 4},
  year         = {2026},
  publisher    = {GitHub},
  howpublished = {\url{https://github.com/waydelyle/permutation-arrays-lean4-infinite-families}}
}
```
