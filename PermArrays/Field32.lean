module

public import PermArrays.Coefficients
public import PermArrays.Plans

@[expose] public section
namespace PA

open Extension Polynomial
namespace Q32
private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev f : List (ZMod 2) := [1, 0, 1, 0, 0, 1]

private theorem formula : poly f = X^5 + X^2 + 1 := by
  simp only [poly, map_zero, map_one]
  ring

private theorem deg : (poly f).natDegree = 5 := by
  rw [formula]
  compute_degree!

private theorem irr : Irreducible (poly f) := by
  apply binary _ (by have := deg; omega) (by have := deg; omega) _ (X^3+X^2)
  · rw [formula]
    linear_combination (-X^4 - X^3) * char_two
  · rw [formula]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    decide

private abbrev a3 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [1, 0, 0, 1, 1] | 1 => [0, 0, 1, 0, 0] | 2 => [0, 0, 0, 1, 0] | 3 => [1, 1, 0, 0, 1]
    | 4 => [0, 1, 1, 0, 1] | 5 => [0, 0, 0, 0, 1] | 6 => [1, 0, 0, 0, 0] | 7 => [0, 1, 1, 1, 0]
    | 8 => [1, 0, 0, 1, 0] | 9 => [0, 1, 1, 0, 0] | 10 => [1, 1, 0, 1, 0] | 11 => [1, 1, 1, 0, 0]
    | 12 => [0, 0, 1, 1, 1]

private abbrev c3 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [0, 0, 0, 0, 0] | 1 => [1, 0, 0, 0, 0] | 2 => [1, 0, 0, 0, 1] | 3 => [1, 0, 0, 1, 0]
    | 4 => [0, 1, 0, 0, 0] | 5 => [1, 1, 1, 1, 1] | 6 => [0, 0, 1, 1, 1] | 7 => [0, 1, 1, 0, 0]
    | 8 => [0, 0, 1, 0, 0] | 9 => [0, 0, 0, 1, 1] | 10 => [1, 0, 0, 1, 1] | 11 => [1, 0, 1, 0, 1]
    | 12 => [1, 0, 1, 0, 0]

private abbrev e3 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [0, 0, 0, 0, 0] | 1 => [0, 0, 1, 0, 0] | 2 => [0, 0, 0, 0, 1] | 3 => [0, 1, 1, 0, 1]
    | 4 => [0, 0, 0, 1, 0] | 5 => [1, 1, 0, 1, 0] | 6 => [1, 1, 0, 1, 1] | 7 => [1, 0, 0, 0, 0]
    | 8 => [1, 0, 1, 1, 1] | 9 => [1, 1, 1, 1, 1] | 10 => [0, 1, 1, 0, 0] | 11 => [1, 1, 1, 0, 0]
    | 12 => [0, 0, 1, 0, 1]

private abbrev quotient3 : Fin 13 → Fin 13 → List (ZMod 2) := fun i j => match i, j with
  | 0, 2 => [1, 0, 1, 1]
  | 0, 10 => [1, 1, 0, 1]
  | 2, 1 => [0, 0, 1, 0]
  | 3, 5 => [1, 1, 0, 1]
  | 3, 6 => [0, 1, 0, 1]
  | 4, 3 => [0, 0, 1, 0]
  | 4, 11 => [1, 0, 0, 1]
  | 5, 4 => [1, 1, 1, 1]
  | 5, 2 => [1, 1, 1, 0]
  | 7, 0 => [1, 0, 0, 0]
  | 8, 6 => [0, 1, 1, 0]
  | 9, 3 => [1, 1, 0, 0]
  | 9, 8 => [0, 1, 0, 0]
  | 10, 7 => [0, 1, 1, 0]
  | 10, 4 => [1, 1, 1, 0]
  | 11, 1 => [1, 1, 0, 0]
  | 11, 10 => [1, 0, 0, 0]
  | 12, 11 => [1, 1, 1, 1]
  | 12, 9 => [1, 1, 0, 1]
  | _, _ => [0, 0, 0, 0]

theorem bound3 : HasArray (32 ^ 2 + 3) (32 * (32 ^ 2 - 1) + 13) := by
  exact Extension.table opt3 f irr deg (by decide) (by decide)
    a3 c3 e3 quotient3 (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [0, 0, 1, 0, 0] | 1 => [0, 0, 0, 1, 0] | 2 => [1, 1, 1, 1, 0] | 3 => [0, 0, 1, 1, 0]
    | 4 => [0, 0, 0, 1, 1] | 5 => [0, 1, 0, 0, 1] | 6 => [0, 1, 0, 0, 0] | 7 => [1, 0, 1, 0, 1]
    | 8 => [0, 0, 1, 0, 1] | 9 => [1, 1, 1, 0, 0] | 10 => [0, 1, 1, 1, 1] | 11 => [1, 0, 0, 0, 0]
    | 12 => [1, 0, 1, 1, 1]

private abbrev c4 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [0, 1, 0, 1, 0] | 1 => [0, 0, 0, 1, 0] | 2 => [1, 0, 0, 1, 1] | 3 => [1, 0, 0, 1, 0]
    | 4 => [1, 1, 1, 0, 1] | 5 => [1, 0, 1, 0, 1] | 6 => [0, 1, 1, 1, 0] | 7 => [0, 1, 1, 0, 0]
    | 8 => [1, 1, 0, 1, 0] | 9 => [0, 1, 0, 0, 1] | 10 => [0, 0, 0, 0, 0] | 11 => [0, 1, 0, 0, 0]
    | 12 => [1, 0, 0, 0, 0]

private abbrev e4 : Fin 13 → List (ZMod 2) := fun i => match i with
    | 0 => [0, 1, 1, 0, 1] | 1 => [1, 1, 0, 1, 0] | 2 => [1, 1, 1, 0, 1] | 3 => [0, 1, 0, 1, 1]
    | 4 => [0, 1, 1, 0, 0] | 5 => [0, 0, 0, 1, 1] | 6 => [1, 0, 0, 1, 1] | 7 => [1, 1, 0, 0, 0]
    | 8 => [0, 1, 0, 0, 0] | 9 => [1, 0, 0, 0, 1] | 10 => [0, 0, 0, 0, 0] | 11 => [1, 0, 0, 0, 0]
    | 12 => [1, 1, 1, 0, 0]

private abbrev quotient4 : Fin 13 → Fin 13 → List (ZMod 2) := fun i j => match i, j with
  | 0, 7 => [1, 0, 0, 0]
  | 1, 2 => [0, 0, 1, 0]
  | 1, 5 => [1, 1, 1, 0]
  | 2, 7 => [1, 0, 1, 0]
  | 2, 9 => [1, 1, 0, 0]
  | 2, 8 => [1, 1, 1, 0]
  | 3, 4 => [0, 0, 1, 0]
  | 3, 11 => [1, 1, 0, 0]
  | 4, 0 => [0, 0, 0, 1]
  | 4, 9 => [1, 1, 0, 0]
  | 4, 6 => [1, 1, 0, 1]
  | 5, 11 => [1, 1, 0, 1]
  | 5, 7 => [1, 0, 0, 1]
  | 5, 10 => [0, 1, 0, 1]
  | 7, 12 => [1, 1, 0, 0]
  | 7, 1 => [0, 1, 1, 0]
  | 9, 12 => [1, 1, 0, 0]
  | 9, 3 => [0, 1, 0, 0]
  | 9, 10 => [1, 1, 0, 0]
  | 10, 4 => [0, 0, 1, 1]
  | 10, 1 => [1, 1, 1, 0]
  | 12, 0 => [0, 1, 1, 0]
  | 12, 2 => [0, 0, 0, 1]
  | _, _ => [0, 0, 0, 0]

theorem bound4 : HasArray (32 ^ 2 + 4) (32 * (32 ^ 2 - 1) + 13) := by
  exact Extension.table opt4 f irr deg (by decide) (by decide)
    a4 c4 e4 quotient4 (by decide) (by decide) (by decide) (by decide) (by decide)

end Q32

end PA
