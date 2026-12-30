module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Field.Defs

@[expose] public section

/-!
# Permutation Arrays at Distance `n - 1`

A permutation array of length `n`, size `m`, and minimum Hamming distance at
least `n - 1` is a finite set `C` of `m` permutations on `Fin n` such that any
two distinct permutations in `C` disagree in at least `n - 1` coordinates
(equivalently, agree in at most one coordinate). The predicate `HasArray n m`
matches `TruthMines.Results.PermutationArrays.HasArray` definitionally.

This Challenge states:
1. Four infinite prime-power permutation array lower-bound families (in both
   finite-field and `IsPrimePow` forms, valid in all characteristics with zero
   unproved finite exceptions):
   - `M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12` for every prime power `q >= 13`.
   - `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9` for every prime power `q >= 11`.
   - `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 13` for every prime power `q >= 16`.
   - `M(q^2 + 4, q^2 + 3) >= q(q^2 - 1) + 13` for every prime power `q >= 17`.
2. Eight finite world-record lower bounds (`n` in `{124, 172, 259, 292, 364,
   365, 532, 533}`).
3. The combinatorial incidence obstruction theorems (`PA.Obstruction.incidence`,
   `pairCap <= 12` for `r = 2`, and `tripleCap <= 13` for `r = 3`) underlying
   the sharp 1-swap `Frame`-extension ceilings.
-/

open Function Finset
open scoped Classical

/-- There exists a permutation array on `Fin n` of cardinality `m` with
pairwise Hamming distance at least `n - 1`. -/
def HasArray (n m : ℕ) : Prop :=
  ∃ C : Finset (Equiv.Perm (Fin n)), C.card = m ∧
    ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → n - 1 ≤ (Finset.univ.filter (fun i => σ i ≠ τ i)).card

/-- Two functions agree on at most one input. -/
def AtMostOne {X Y : Type*} (f g : X → Y) : Prop :=
  ∀ ⦃x y⦄, f x = g x → f y = g y → x = y

/-! ## Four Infinite Prime-Power Families -/

/-- `M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12` for every finite field `F` of
cardinality `q >= 13`. -/
theorem M_q_sq_plus_2_field (F : Type*) [Field F] [Fintype F] (hq : 13 ≤ Fintype.card F) :
    HasArray ((Fintype.card F) ^ 2 + 2) (Fintype.card F * ((Fintype.card F) ^ 2 - 1) + 12) := by
  sorry

/-- `M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12` for every prime power `q >= 13`. -/
theorem M_q_sq_plus_2_prime_pow {q : ℕ} (hq : IsPrimePow q) (h13 : 13 ≤ q) :
    HasArray (q ^ 2 + 2) (q * (q ^ 2 - 1) + 12) := by
  sorry

/-- `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9` for every finite field `F` of
cardinality `q >= 11`. -/
theorem M_q_sq_plus_3_plus_9_field (F : Type*) [Field F] [Fintype F] (hq : 11 ≤ Fintype.card F) :
    HasArray ((Fintype.card F) ^ 2 + 3) (Fintype.card F * ((Fintype.card F) ^ 2 - 1) + 9) := by
  sorry

/-- `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9` for every prime power `q >= 11`. -/
theorem M_q_sq_plus_3_plus_9_prime_pow {q : ℕ} (hq : IsPrimePow q) (h11 : 11 ≤ q) :
    HasArray (q ^ 2 + 3) (q * (q ^ 2 - 1) + 9) := by
  sorry

/-- `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 13` for every finite field `F` of
cardinality `q >= 16`. -/
theorem M_q_sq_plus_3_plus_13_field (F : Type*) [Field F] [Fintype F] (hq : 16 ≤ Fintype.card F) :
    HasArray ((Fintype.card F) ^ 2 + 3) (Fintype.card F * ((Fintype.card F) ^ 2 - 1) + 13) := by
  sorry

/-- `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 13` for every prime power `q >= 16`. -/
theorem M_q_sq_plus_3_plus_13_prime_pow {q : ℕ} (hq : IsPrimePow q) (h16 : 16 ≤ q) :
    HasArray (q ^ 2 + 3) (q * (q ^ 2 - 1) + 13) := by
  sorry

/-- `M(q^2 + 4, q^2 + 3) >= q(q^2 - 1) + 13` for every finite field `F` of
cardinality `q >= 17`. -/
theorem M_q_sq_plus_4_plus_13_field (F : Type*) [Field F] [Fintype F] (hq : 17 ≤ Fintype.card F) :
    HasArray ((Fintype.card F) ^ 2 + 4) (Fintype.card F * ((Fintype.card F) ^ 2 - 1) + 13) := by
  sorry

/-- `M(q^2 + 4, q^2 + 3) >= q(q^2 - 1) + 13` for every prime power `q >= 17`. -/
theorem M_q_sq_plus_4_plus_13_prime_pow {q : ℕ} (hq : IsPrimePow q) (h17 : 17 ≤ q) :
    HasArray (q ^ 2 + 4) (q * (q ^ 2 - 1) + 13) := by
  sorry

/-! ## Eight Finite World Records -/

/-- `M(124, 123) >= 1331` (`q = 11, r = 3, +11`). -/
theorem M_124_ge_1331 : HasArray 124 1331 := by
  sorry

/-- `M(172, 171) >= 2196` (`q = 13, r = 3, +12`). -/
theorem M_172_ge_2196 : HasArray 172 2196 := by
  sorry

/-- `M(259, 258) >= 4093` (`q = 16, r = 3, +13`). -/
theorem M_259_ge_4093 : HasArray 259 4093 := by
  sorry

/-- `M(292, 291) >= 4909` (`q = 17, r = 3, +13`). -/
theorem M_292_ge_4909 : HasArray 292 4909 := by
  sorry

/-- `M(364, 363) >= 6853` (`q = 19, r = 3, +13`). -/
theorem M_364_ge_6853 : HasArray 364 6853 := by
  sorry

/-- `M(365, 364) >= 6853` (`q = 19, r = 4, +13`). -/
theorem M_365_ge_6853 : HasArray 365 6853 := by
  sorry

/-- `M(532, 531) >= 12157` (`q = 23, r = 3, +13`). -/
theorem M_532_ge_12157 : HasArray 532 12157 := by
  sorry

/-- `M(533, 532) >= 12157` (`q = 23, r = 4, +13`). -/
theorem M_533_ge_12157 : HasArray 533 12157 := by
  sorry

/-! ## Combinatorial Incidence Obstruction Theorems -/

namespace PA.Obstruction

variable {I X Y : Type*} (g : I → X → Y) (C : I → X)

/-- Directed coincidence relation: function `g i` agrees with `g j` at center `C j`. -/
def Hits (i j : I) := g i (C j) = g j (C j)

/-- General 1-swap incidence bound: if pairwise `AtMostOne` maps `g i` with
injective centers `C i` assign `(r - 1)`-element cell sets `W i` in
`Fin r x Fin r` whose shared cells are covered by directed `Hits`, then
`|I| * (r - 1) <= 3 * r^2`. -/
theorem incidence {r : ℕ} [Fintype I] (hc : Injective C)
    (sep : ∀ i j, i ≠ j → AtMostOne (g i) (g j))
    (W : I → Finset (Fin r × Fin r))
    (size : ∀ i, (W i).card = r - 1)
    (cover : ∀ i j, i ≠ j → ∀ z ∈ W i, z ∈ W j → Hits g C i j ∨ Hits g C j i) :
    Fintype.card I * (r - 1) ≤ r * r * 3 := by
  sorry

/-- Sharp `r = 2` ceiling from `incidence`: `|I| <= 12`. -/
theorem pairCap [Fintype I] (hc : Injective C)
    (sep : ∀ i j, i ≠ j → AtMostOne (g i) (g j))
    (W : I → Finset (Fin 2 × Fin 2)) (size : ∀ i, (W i).card = 1)
    (cover : ∀ i j, i ≠ j → ∀ z ∈ W i, z ∈ W j → Hits g C i j ∨ Hits g C j i) :
    Fintype.card I ≤ 12 := by
  sorry

/-- Sharp `r = 3` ceiling from `incidence`: `|I| <= 13`. -/
theorem tripleCap [Fintype I] (hc : Injective C)
    (sep : ∀ i j, i ≠ j → AtMostOne (g i) (g j))
    (W : I → Finset (Fin 3 × Fin 3)) (size : ∀ i, (W i).card = 2)
    (cover : ∀ i j, i ≠ j → ∀ z ∈ W i, z ∈ W j → Hits g C i j ∨ Hits g C j i) :
    Fintype.card I ≤ 13 := by
  sorry

end PA.Obstruction
