module

public import PermArrays.Coefficients
public import PermArrays.Plans

@[expose] public section
namespace PA

open Extension Polynomial
namespace Q16
private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev f : List (ZMod 2) := [1, 1, 0, 0, 1]

private theorem formula : poly f = X^4 + X + 1 := by
  simp only [poly, map_zero, map_one]
  ring

private theorem deg : (poly f).natDegree = 4 := by
  rw [formula]
  compute_degree!

private theorem irr : Irreducible (poly f) := by
  apply binary _ (by have := deg; omega) (by have := deg; omega) _ (X^2+X)
  · rw [formula]
    linear_combination (-X^3 - X^2) * char_two
  · rw [formula]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    decide

private abbrev a3 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [0, 1, 0, 0] | 1 => [0, 0, 1, 0] | 2 => [1, 1, 1, 1] | 3 => [1, 1, 0, 0]
    | 4 => [1, 1, 0, 1] | 5 => [1, 0, 1, 0] | 6 => [0, 1, 1, 0] | 7 => [0, 0, 1, 1]
    | 8 => [1, 0, 0, 1] | 9 => [0, 0, 0, 1] | 10 => [0, 1, 1, 1] | 11 => [1, 0, 1, 1]
    | 12 => [1, 0, 0, 0]

private abbrev c3 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [1, 1, 0, 0] | 1 => [1, 1, 1, 1] | 2 => [0, 1, 0, 1] | 3 => [1, 0, 1, 1]
    | 4 => [1, 1, 0, 1] | 5 => [1, 1, 1, 0] | 6 => [0, 1, 1, 0] | 7 => [1, 0, 1, 0]
    | 8 => [0, 1, 0, 0] | 9 => [0, 0, 1, 1] | 10 => [1, 0, 0, 1] | 11 => [0, 0, 0, 1]
    | 12 => [0, 0, 1, 0]

private abbrev e3 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [1, 1, 1, 1] | 1 => [1, 1, 0, 1] | 2 => [1, 0, 1, 1] | 3 => [1, 1, 0, 0]
    | 4 => [0, 0, 1, 1] | 5 => [1, 1, 1, 0] | 6 => [0, 1, 0, 0] | 7 => [1, 0, 1, 0]
    | 8 => [1, 0, 0, 0] | 9 => [0, 0, 0, 0] | 10 => [1, 0, 0, 1] | 11 => [0, 0, 1, 0]
    | 12 => [0, 0, 0, 1]

private abbrev quotient3 : Fin 13 → Fin 13 → List (ZMod 2) := fun i j => match i, j with
  | 0, 4 => [1, 0, 0]
  | 1, 7 => [0, 1, 0]
  | 2, 1 => [1, 1, 0]
  | 2, 12 => [1, 0, 1]
  | 3, 8 => [1, 0, 0]
  | 4, 3 => [1, 1, 0]
  | 4, 10 => [1, 0, 0]
  | 6, 0 => [1, 0, 0]
  | 7, 2 => [0, 0, 1]
  | 7, 6 => [1, 0, 0]
  | 8, 4 => [0, 0, 1]
  | 8, 11 => [1, 0, 1]
  | 9, 1 => [1, 0, 0]
  | 9, 5 => [1, 0, 1]
  | 10, 0 => [0, 1, 1]
  | 10, 8 => [0, 1, 1]
  | 11, 2 => [1, 0, 0]
  | _, _ => [0, 0, 0]

theorem bound3 : HasArray (16 ^ 2 + 3) (16 * (16 ^ 2 - 1) + 13) := by
  exact Extension.table plan3_16 f irr deg (by decide) (by decide)
    a3 c3 e3 quotient3 (by decide) (by decide) (by decide) (by decide) (by decide)

end Q16

end PA
