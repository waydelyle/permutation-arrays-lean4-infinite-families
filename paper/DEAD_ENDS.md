# Dead Ends and Obstructions Ledger

This document records mathematically obstructed directions, strict scope boundaries of our Lean-formalized obstruction theorems, and negative search results encountered during the development of the `+12` and `+13` prime-power families.

## 1. Strict Scope of the Formalized Obstruction Theorems (`PermArrays/Obstruction.lean`)

1. **1-Swap `Frame`-Extension Ceiling (`PA.Obstruction.frameCap`):**
   - For any `f : Frame F r`, injective block assignment `a : I -> F`, and 1-swap recovered rows `f.exchange (a i) (p i)` satisfying pairwise distance `>= n - 1` (`AtMostOne`), the Lean-proved theorem `PA.Obstruction.frameCap` establishes:
     `|I| * (r - 1) <= 3 * r^2`.
   - At `r = 2`, this yields `pairCap`: `|I| <= 12` (achieved by `M_q_sq_plus_2_prime_pow` for `q >= 13`).
   - At `r = 3`, this yields `tripleCap`: `|I| <= 13` (achieved by `M_q_sq_plus_3_plus_13_prime_pow` for `q >= 16`).
   - **Scope boundary:** `frameCap` bounds **only 1-swap `Frame.exchange` recovered rows** with at most one recovered row per distinct zero-translation block (`a : I -> F` injective). It does **not** bound arbitrary permutation arrays `M(q^2 + r, q^2 + r - 1)` or multi-swap rows.
2. **No-Transitive-Triangle Mechanism (`PA.Obstruction.noTriangle`):**
   - For arbitrary bijections `g_i : X -> Y` with pairwise at-most-one agreement and injective centers `C_i`, a transitive triangle `u -> v -> w` with `u -> w` forces `g_u` and `g_v` to agree at both `C_v` and `C_w`, contradicting `AtMostOne`.
   - Consequently, every clique in the new-cell conflict graph has size at most `3` (`K_4` and `K_5` cliques are impossible in this 1-swap framework).
3. **Standalone Arithmetic Corollaries (`mixedPair` and `mixedTriple`):**
   - `PA.Obstruction.mixedPair` and `PA.Obstruction.mixedTriple` in `PermArrays/Obstruction.lean` are 1-line `omega` corollaries on natural-number inequalities (`a + b <= 9` and `a + b <= 12`). They are **not** formally bridged to `PA.Frame` in Lean.

## 2. Analytical and Computational Dead Ends

1. **Collinear centers + scalar matrices with out-degree `>= 2` inside one clique:**
   - If `C_i = (i, 0)` and `E_i = (e_i, 0)` are collinear and scalar `A_u` covers both `(u, v_1)` and `(u, v_2)`, then `(e_{v_2} - e_{v_1}) / (v_2 - v_1) = a_u`. Any other matrix `A_{v_1}` covering `{v_1, v_2}` would satisfy `(A_{v_1} - A_u)(C_{v_2} - C_{v_1}) = 0`, contradicting invertibility of `A_{v_1} - A_u`.
   - Escaping this bottleneck required realizing multi-edge secants across *different* cliques via algebraic point-line configurations (`PermArrays/RationalMaster.lean`).
2. **2-swap recovered rows inside a `Frame`:**
   - Cosets `{C_j + P_k}_j` partition `V`, forcing any non-center crossing cell to collide with `q` ordinary rows of another block `j`, at least `q - 1` of which also share an old agreement.
3. **Pure 1-swap pseudoforest (max out-degree `<= 1`) for `r = 3` capped at `+9`:**
   - By convexity of `C(d_c, 2)` across the `9` new-letter cells of `Fin 3 x Fin 3`, any `10` vertices force at least `13` conflict edges, exceeding the `10` directed edges available in a pseudoforest.
4. **Mixed 0-swap `B`-rows + 1-swap rows:**
   - With a shared unused matrix `B`, a 1-swap row `u` can receive at most one incoming edge from a `B`-row (`B * C_u + c_1 = E_u = B * C_u + c_2 => c_1 = c_2`), matching the heuristic inequality formalized arithmetically in `mixedPair` and `mixedTriple` (not formally bridged to `Frame`).
5. **`r = 4` size `>= 14` and `r = 6` size `>= 19` under scalar collinearity:**
   - For `r = 4` at size `14`, the constraint system has `0` net affine degrees of freedom (`400` random packings yielded `0` rationally peelable orientations). For `r = 6` at size `19`, at least `65` collinearity equations constrain `32` affine degrees of freedom.
6. **Characteristic-2 Fano degeneration in candidate `r = 4, +13` configurations:**
   - One candidate rational configuration collapsed two distinct lines in characteristic `2` (Fano-plane degeneration); replacing it with the characteristic-free configuration in `PermArrays/R4Plus13.lean` eliminated all characteristic exceptions.
7. **Small prime powers `q = 13, 16` for `r = 4, +13`:**
   - Exhaustive projective search over the candidate plans at `q = 16` and out-degree-0 configurations at `q = 13, 16` found no scalar-matrix realization (at `q = 16`, `13` line directions leave only `4` of `17` projective directions for vertical/horizontal projections).
8. **Excluded prime length `n = 293` (`q = 17, r = 4`):**
   - `293` is prime, so `AGL(1, 293)` already achieves the exact optimum `M(293, 292) = 293 * 292 = 85,556`, vastly exceeding `q(q^2 - 1) + 13 = 4,909`. Hence `n = 293` is not a record and is explicitly excluded.
