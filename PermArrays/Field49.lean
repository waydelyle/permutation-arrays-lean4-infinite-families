module

public import PermArrays.Coefficients
public import PermArrays.Plans

@[expose] public section
namespace PA

open Extension Polynomial
namespace Q49
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev f : List (ZMod 7) := [1, 0, 1]

private theorem formula : poly f = X^2 + 1 := by
  simp only [poly, map_zero, map_one]
  ring

private theorem deg : (poly f).natDegree = 2 := by
  rw [formula]
  compute_degree!

private theorem irr : Irreducible (poly f) := by
  apply small_degree _ (by have := deg; omega) (by have := deg; omega)
  · rw [formula]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    decide

private abbrev a3 : Fin 13 → List (ZMod 7) := fun i => match i with
    | 0 => [6, 3] | 1 => [1, 1] | 2 => [4, 1] | 3 => [2, 3]
    | 4 => [0, 1] | 5 => [1, 3] | 6 => [1, 4] | 7 => [2, 0]
    | 8 => [5, 4] | 9 => [1, 6] | 10 => [0, 6] | 11 => [3, 5]
    | 12 => [6, 5]

private abbrev c3 : Fin 13 → List (ZMod 7) := fun i => match i with
    | 0 => [0, 0] | 1 => [1, 0] | 2 => [1, 6] | 3 => [2, 4]
    | 4 => [6, 6] | 5 => [2, 1] | 6 => [2, 6] | 7 => [4, 0]
    | 8 => [1, 5] | 9 => [3, 3] | 10 => [5, 2] | 11 => [2, 3]
    | 12 => [6, 2]

private abbrev e3 : Fin 13 → List (ZMod 7) := fun i => match i with
    | 0 => [0, 0] | 1 => [1, 1] | 2 => [2, 4] | 3 => [2, 1]
    | 4 => [0, 5] | 5 => [4, 2] | 6 => [3, 5] | 7 => [1, 0]
    | 8 => [2, 3] | 9 => [2, 6] | 10 => [3, 6] | 11 => [3, 1]
    | 12 => [4, 1]

private abbrev quotient3 : Fin 13 → Fin 13 → List (ZMod 7) := fun i j => match i, j with
  | 0, 2 => [4]
  | 0, 10 => [6]
  | 1, 12 => [2]
  | 2, 1 => [1]
  | 3, 5 => [5]
  | 3, 6 => [6]
  | 4, 3 => [5]
  | 4, 11 => [4]
  | 5, 4 => [1]
  | 5, 2 => [1]
  | 6, 9 => [2]
  | 6, 7 => [4]
  | 8, 6 => [4]
  | 8, 12 => [2]
  | 9, 3 => [6]
  | 9, 8 => [5]
  | 10, 7 => [2]
  | 10, 4 => [3]
  | 11, 1 => [6]
  | 11, 10 => [2]
  | 12, 11 => [5]
  | 12, 9 => [5]
  | _, _ => [0]

theorem bound3 : HasArray (49 ^ 2 + 3) (49 * (49 ^ 2 - 1) + 13) := by
  exact Extension.table opt3 f irr deg (by decide) (by decide)
    a3 c3 e3 quotient3 (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4 : Fin 13 → List (ZMod 7) := fun i => match i with
    | 0 => [2, 4] | 1 => [3, 3] | 2 => [4, 5] | 3 => [2, 6]
    | 4 => [3, 6] | 5 => [0, 6] | 6 => [0, 1] | 7 => [6, 3]
    | 8 => [0, 4] | 9 => [2, 1] | 10 => [3, 2] | 11 => [1, 0]
    | 12 => [6, 2]

private abbrev c4 : Fin 13 → List (ZMod 7) := fun i => match i with
    | 0 => [6, 4] | 1 => [0, 3] | 2 => [2, 1] | 3 => [6, 0]
    | 4 => [5, 4] | 5 => [3, 3] | 6 => [5, 3] | 7 => [6, 1]
    | 8 => [1, 2] | 9 => [0, 6] | 10 => [0, 0] | 11 => [0, 1]
    | 12 => [1, 0]

private abbrev e4 : Fin 13 → List (ZMod 7) := fun i => match i with
    | 0 => [3, 0] | 1 => [1, 2] | 2 => [6, 2] | 3 => [5, 6]
    | 4 => [0, 1] | 5 => [3, 4] | 6 => [6, 5] | 7 => [1, 1]
    | 8 => [4, 1] | 9 => [1, 5] | 10 => [0, 0] | 11 => [1, 0]
    | 12 => [2, 1]

private abbrev quotient4 : Fin 13 → Fin 13 → List (ZMod 7) := fun i j => match i, j with
  | 0, 7 => [2]
  | 0, 3 => [5]
  | 1, 2 => [1]
  | 2, 9 => [4]
  | 2, 8 => [5]
  | 3, 4 => [3]
  | 3, 11 => [6]
  | 3, 8 => [5]
  | 4, 9 => [5]
  | 4, 6 => [1]
  | 5, 11 => [2]
  | 5, 7 => [2]
  | 5, 10 => [3]
  | 6, 11 => [5]
  | 6, 12 => [4]
  | 7, 12 => [4]
  | 7, 1 => [6]
  | 8, 0 => [1]
  | 9, 12 => [1]
  | 9, 3 => [1]
  | 9, 10 => [1]
  | 10, 4 => [1]
  | 10, 1 => [6]
  | 12, 0 => [1]
  | 12, 2 => [2]
  | _, _ => [0]

theorem bound4 : HasArray (49 ^ 2 + 4) (49 * (49 ^ 2 - 1) + 13) := by
  exact Extension.table opt4 f irr deg (by decide) (by decide)
    a4 c4 e4 quotient4 (by decide) (by decide) (by decide) (by decide) (by decide)

end Q49

end PA
