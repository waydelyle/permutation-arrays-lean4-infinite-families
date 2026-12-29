# Technical Summary: Four Infinite Prime-Power Permutation Array Families, Eight Finite World Records, and a 1-Swap Obstruction Theorem in Lean 4

## Overview

This repository provides a machine-checked **Lean 4.36.0 + Mathlib** formalization of:
1. **Four general infinite prime-power permutation array families** (8 public declarations: `Field` and `IsPrimePow` forms, valid across **all characteristics** `char = 2, 3, >= 5` with zero unproved finite exceptions).
2. **Eight new finite world-record theorems** (`n in {124, 172, 259, 292, 364, 365, 532, 533}`) backed by archived binary `.u16` witnesses (`50,549` rows total, **`218,453,437` unordered pairs** exhaustively verified with `0` violations).
3. **The formalized 1-swap `Frame`-extension obstruction theorem (`PA.Obstruction.frameCap`)**, establishing sharp 1-swap `Frame` ceilings `pairCap <= 12` for `r = 2` and `tripleCap <= 13` for `r = 3`.

All 22 `.lean` modules compile cleanly via `lake --wfail build` (`0` errors, `0` warnings), pass external kernel checking via `leanchecker`, contain zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `@[extern`, or `partial`, and rely strictly on Lean's standard axioms `{propext, Classical.choice, Quot.sound}`.

---

## 1. Core Definition and Benchmark Compatibility

In `PermArrays/Defs.lean`, a permutation array of length `n`, size `m`, and minimum Hamming distance at least `n - 1` is defined as:

```lean
def HasArray (n m : Nat) : Prop :=
  ∃ C : Finset (Equiv.Perm (Fin n)), C.card = m ∧
    ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → n - 1 ≤ (Finset.univ.filter (fun i => σ i ≠ τ i)).card
```

This definition is definitionally equal (`rfl`) to `TruthMines.Results.PermutationArrays.HasArray` in [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines) (HEAD `ee7d55d04a`).

This work supersedes our prior baseline [waydelyle/permutation-array-records](https://github.com/waydelyle/permutation-array-records) (`v1.0.0`, Zenodo DOI `10.5281/zenodo.25762149`) on all six `r = 3` lengths `n in {124, 172, 259, 292, 364, 532}`, formally proves in Lean 4.36.0 the `r = 2` (`+12`) and `r = 3` (`+9`) infinite bounds introduced there, and improves upon both Bereg, Miah, and Islam (`arXiv:2612.06826v1`, Dec 4, 2026, Table 1) and `tomato414941/truth-mines` (`+6` on `r = 2, 3`; `+12` on `r = 4`).

---

## 2. Four General Infinite Prime-Power Families (`PermArrays/Families.lean`)

Every family is exported in both finite-field form (`(F : Type*) [Field F] [Fintype F]`) and prime-power form (`{q : Nat} (hq : IsPrimePow q)`), covering all characteristics (`p = 2, 3, >= 5`) with zero unproved gaps:

1. **`M_q_sq_plus_2_field` & `M_q_sq_plus_2_prime_pow` (`r = 2, +12`):**
   - `M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12` for **every prime power `q >= 13`**.
   - Supersedes `truth-mines` (`+6`) by `+6` and achieves the 1-swap `Frame` ceiling `+12` (`PA.Obstruction.pairCap`).
   - Proved via the cyclic-generator construction (`PermArrays/SecantFamilies.lean`) for `q >= 22` and `q = 16`, plus `ZMod p` kernel certificates (`PermArrays/PrimeTables.lean`) for `q in {13, 17, 19}`.

2. **`M_q_sq_plus_3_plus_9_field` & `M_q_sq_plus_3_plus_9_prime_pow` (`r = 3, +9`):**
   - `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9` for **every prime power `q >= 11`**.
   - Formalizes the `v1.0.0` `+9` infinite family across all prime powers via cyclic generators (`q >= 16`) and `ZMod p` certificates (`q in {11, 13}`).

3. **`M_q_sq_plus_3_plus_13_field` & `M_q_sq_plus_3_plus_13_prime_pow` (`r = 3, +13`):**
   - `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 13` for **every prime power `q >= 16`**.
   - Improves over `v1.0.0` (`+9`) by **`+4`** and over `truth-mines` (`+6`) by **`+7`**, achieving the 1-swap `Frame` ceiling `+13` (`PA.Obstruction.tripleCap`).
   - Proved end-to-end via the degree-3 characteristic-free rational family `R3_OPT` (`PermArrays/R3Plus13.lean`, threshold `q >= 61`, 23 primitive factors, all monic or constant `+1`), 11 `ZMod p` tables (`PermArrays/PrimeTables.lean`), and 5 zero-`native_decide` `AdjoinRoot f` proper prime-power certificates (`Field16.lean`, `Field25.lean`, `Field27.lean`, `Field32.lean`, `Field49.lean`).

4. **`M_q_sq_plus_4_plus_13_field` & `M_q_sq_plus_4_plus_13_prime_pow` (`r = 4, +13`):**
   - `M(q^2 + 4, q^2 + 3) >= q(q^2 - 1) + 13` for **every prime power `q >= 17`**.
   - Strictly beats `truth-mines` (`M(4, 3) = +12`) for **every prime power `q >= 17`**.
   - Proved end-to-end via the degree-3 characteristic-free rational family `R4_OPT` (`PermArrays/R4Plus13.lean`, threshold `q >= 55`, 23 primitive factors, all monic or constant `+-1`), 10 `ZMod p` tables, and 4 `AdjoinRoot f` proper prime-power certificates (`Field25.lean`, `Field27.lean`, `Field32.lean`, `Field49.lean`).

### Algebraic Threshold Reduction

Initial rationalizations of the `r = 3` and `r = 4` `+13` point-line configurations using nodal cubic / quartic parameterizations yielded characteristic-free polynomial degree bounds `q >= 993` (`86` polynomials) and `q >= 441` (`82` polynomials). Deduplicating common LCM factors reduced these thresholds to `q >= 467` (`55` factors) and `q >= 86` (`32` factors). Re-parameterizing with degree-3 rational families (`R3_OPT` and `R4_OPT`) collapsed the thresholds by `16.3x` and `8.0x` to `q >= 61` and `q >= 55` (`23` primitive factors each), enabling complete finite-case closure across all prime powers below threshold without `native_decide`.

---

## 3. Eight Verified Finite World Records (`PermArrays/Records.lean` & `witnesses/`)

*(Note: `n = 293` (`q = 17, r = 4`) is excluded because `293` is prime and `AGL(1, 293)` already attains the exact optimum `M(293, 292) = 85,556`.)*

| `n` | `d` | `q` | `r` | Table 1 (Dec 2026) | Best Prior (Source) | **New Record** | Gain vs Best Prior | Lean 4 Theorem | Archived `.u16` Pairs Checked (0 Violations) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 124 | 123 | 11 | 3 | 744 | 1,329 (`v1.0.0`) | **1,331** (`+11`) | +2 | `M_124_ge_1331` | 885,115 |
| 172 | 171 | 13 | 3 | 1,368 | 2,193 (`v1.0.0`) | **2,196** (`+12`) | +3 | `M_172_ge_2196` | 2,410,110 |
| 259 | 258 | 16 | 3 | 3,108 | 4,089 (`v1.0.0`) | **4,093** (`+13`) | +4 | `M_259_ge_4093` | 8,374,278 |
| 292 | 291 | 17 | 3 | 1,752 | 4,905 (`v1.0.0`) | **4,909** (`+13`) | +4 | `M_292_ge_4909` | 12,046,686 |
| 364 | 363 | 19 | 3 | 2,548 | 6,849 (`v1.0.0`) | **6,853** (`+13`) | +4 | `M_364_ge_6853` | 23,478,378 |
| 365 | 364 | 19 | 4 | 3,650 | 6,852 (`truth-mines`) | **6,853** (`+13`) | +1 | `M_365_ge_6853` | 23,478,378 |
| 532 | 531 | 23 | 3 | 7,965 | 12,153 (`v1.0.0`) | **12,157** (`+13`) | +4 | `M_532_ge_12157` | 73,890,246 |
| 533 | 532 | 23 | 4 | 6,396 | 12,156 (`truth-mines`) | **12,157** (`+13`) | +1 | `M_533_ge_12157` | 73,890,246 |

- **Archived witness verification total:** `8` `.u16` files, **`50,549` rows**, **`218,453,437` unordered pairs**, **`0` violations** under `verification/verify_u16.cpp`.
- **Separate unarchived characteristic-3 stress tests (not included in the archived witness total):** Concrete instantiations of the `Field27.lean` certificates over `GF(27)` (`M(732, 731) >= 19,669` for `q = 27, r = 3`, and `M(733, 732) >= 19,669` for `q = 27, r = 4`, each with `193,424,946` pairs and `0` violations) were independently constructed and verified during stress testing but are not archived in `witnesses/` to keep the repository compact.

---

## 4. Formalized 1-Swap `Frame`-Extension Obstruction Theorem (`PermArrays/Obstruction.lean`)

The main obstruction result is `PA.Obstruction.frameCap`:

```lean
theorem frameCap [Fintype I] (f : Frame F r) (a : I → F) (ha : Injective a)
    (p : I → Pattern r)
    (dist : ∀ i j, i ≠ j → AtMostOne (f.exchange (a i) (p i)) (f.exchange (a j) (p j))) :
    Fintype.card I * (r - 1) ≤ r * r * 3
```

### Key Supporting Results
- `noTriangle` (0 axioms): No transitive triangle can exist in the `Hits` digraph of pairwise at-most-one-agreement maps with injective centers.
- `coverOfCoincidence` & `baseMeet`: Any two distinct zero-translation blocks meet at an old point; if their 1-swap recovered rows agree on a new cell, that old coincidence must be covered by a directed hit at one of the two centers.
- `cellCap` & `incidence`: Every new-letter cell `(k, pi k)` can be shared by at most `3` recovered rows, yielding `|I| * (r - 1) <= 3 * r^2`.
- `pairCap` (`r = 2`): `Fintype.card I <= 12`.
- `tripleCap` (`r = 3`): `Fintype.card I <= 13`.
- `touchedCell`: If a single auxiliary map `B` meets all centers in a clique `S`, then `|S| <= 1`.

### Strict Scope Clarifications
1. **`frameCap` is specific to 1-swap `Frame.exchange` extensions:** It bounds the number of 1-swap `Frame.exchange` recovered rows using distinct zero-translation blocks (`ha : Injective a`). It does **not** bound arbitrary permutation arrays `M(q^2 + r, q^2 + r - 1)` or multi-swap recovered rows outside the `Frame.exchange` mechanism.
2. **`mixedPair` and `mixedTriple` are unbridged arithmetic corollaries:** In `PermArrays/Obstruction.lean`, `mixedPair` (`2*b <= t`, `a + 2*t <= 12`, `0 < b` => `a + b <= 9`) and `mixedTriple` (`3*b <= 2*t`, `2*a + 2*t <= 27`, `0 < b` => `a + b <= 12`) are 1-line `omega` lemmas over natural numbers. They are **not** formally connected to `PA.Frame` in Lean.
