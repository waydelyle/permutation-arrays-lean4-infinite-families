module

public import PermArrays.Coefficients
public import PermArrays.Plans

@[expose] public section
namespace PA

open Extension Polynomial
namespace Q25
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev f : List (ZMod 5) := [2, 0, 1]

private theorem formula : poly f = X^2 + 2 := by
  simp only [poly, map_zero, map_one, map_ofNat]
  ring

private theorem deg : (poly f).natDegree = 2 := by
  rw [formula]
  compute_degree!

private theorem irr : Irreducible (poly f) := by
  apply small_degree _ (by have := deg; omega) (by have := deg; omega)
  · rw [formula]
    simp only [eval_add, eval_pow, eval_X, eval_ofNat]
    decide

private abbrev a3 : Fin 13 → List (ZMod 5) := fun i => match i with
    | 0 => [3, 1] | 1 => [2, 2] | 2 => [3, 2] | 3 => [3, 0]
    | 4 => [3, 3] | 5 => [2, 4] | 6 => [4, 3] | 7 => [1, 1]
    | 8 => [4, 1] | 9 => [1, 3] | 10 => [0, 2] | 11 => [1, 2]
    | 12 => [2, 0]

private abbrev c3 : Fin 13 → List (ZMod 5) := fun i => match i with
    | 0 => [0, 0] | 1 => [1, 0] | 2 => [0, 2] | 3 => [3, 2]
    | 4 => [4, 3] | 5 => [4, 1] | 6 => [1, 2] | 7 => [2, 3]
    | 8 => [4, 2] | 9 => [4, 0] | 10 => [2, 1] | 11 => [2, 0]
    | 12 => [2, 4]

private abbrev e3 : Fin 13 → List (ZMod 5) := fun i => match i with
    | 0 => [0, 0] | 1 => [2, 2] | 2 => [1, 1] | 3 => [4, 3]
    | 4 => [1, 4] | 5 => [2, 0] | 6 => [3, 3] | 7 => [1, 0]
    | 8 => [0, 1] | 9 => [2, 4] | 10 => [4, 0] | 11 => [3, 4]
    | 12 => [3, 2]

private abbrev quotient3 : Fin 13 → Fin 13 → List (ZMod 5) := fun i j => match i, j with
  | 0, 2 => [2]
  | 0, 10 => [1]
  | 1, 12 => [3]
  | 2, 1 => [1]
  | 4, 3 => [2]
  | 4, 11 => [1]
  | 5, 4 => [3]
  | 5, 2 => [4]
  | 6, 9 => [4]
  | 6, 7 => [3]
  | 7, 0 => [2]
  | 7, 8 => [4]
  | 8, 12 => [2]
  | 9, 3 => [1]
  | 9, 8 => [1]
  | 10, 7 => [4]
  | 10, 4 => [4]
  | 11, 10 => [2]
  | _, _ => [0]

theorem bound3 : HasArray (25 ^ 2 + 3) (25 * (25 ^ 2 - 1) + 13) := by
  exact Extension.table opt3 f irr deg (by decide) (by decide)
    a3 c3 e3 quotient3 (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4 : Fin 13 → List (ZMod 5) := fun i => match i with
    | 0 => [4, 1] | 1 => [0, 1] | 2 => [3, 3] | 3 => [1, 4]
    | 4 => [2, 3] | 5 => [0, 2] | 6 => [1, 3] | 7 => [1, 2]
    | 8 => [3, 0] | 9 => [3, 2] | 10 => [1, 0] | 11 => [4, 4]
    | 12 => [3, 1]

private abbrev c4 : Fin 13 → List (ZMod 5) := fun i => match i with
    | 0 => [2, 3] | 1 => [0, 3] | 2 => [2, 4] | 3 => [1, 3]
    | 4 => [4, 3] | 5 => [3, 2] | 6 => [3, 4] | 7 => [3, 0]
    | 8 => [2, 2] | 9 => [3, 3] | 10 => [0, 0] | 11 => [0, 1]
    | 12 => [1, 0]

private abbrev e4 : Fin 13 → List (ZMod 5) := fun i => match i with
    | 0 => [0, 2] | 1 => [0, 3] | 2 => [3, 0] | 3 => [1, 1]
    | 4 => [4, 3] | 5 => [2, 1] | 6 => [1, 2] | 7 => [0, 1]
    | 8 => [0, 4] | 9 => [2, 0] | 10 => [0, 0] | 11 => [1, 0]
    | 12 => [3, 2]

private abbrev quotient4 : Fin 13 → Fin 13 → List (ZMod 5) := fun i j => match i, j with
  | 0, 7 => [2]
  | 1, 2 => [1]
  | 1, 5 => [4]
  | 2, 7 => [3]
  | 2, 9 => [2]
  | 2, 8 => [4]
  | 3, 11 => [2]
  | 3, 8 => [1]
  | 4, 6 => [3]
  | 5, 11 => [3]
  | 5, 7 => [1]
  | 5, 10 => [1]
  | 6, 11 => [1]
  | 6, 12 => [3]
  | 7, 1 => [1]
  | 9, 12 => [4]
  | 9, 10 => [4]
  | 11, 1 => [3]
  | 11, 9 => [3]
  | 12, 0 => [3]
  | 12, 2 => [4]
  | _, _ => [0]

theorem bound4 : HasArray (25 ^ 2 + 4) (25 * (25 ^ 2 - 1) + 13) := by
  exact Extension.table opt4 f irr deg (by decide) (by decide)
    a4 c4 e4 quotient4 (by decide) (by decide) (by decide) (by decide) (by decide)

end Q25

end PA
