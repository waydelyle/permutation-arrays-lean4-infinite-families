module

public import PermArrays.Coefficients
public import PermArrays.Plans

@[expose] public section
namespace PA

open Extension Polynomial
namespace Q27
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev f : List (ZMod 3) := [1, 2, 0, 1]

private theorem formula : poly f = X^3 + 2*X + 1 := by
  simp only [poly, map_zero, map_one, map_ofNat]
  ring

private theorem deg : (poly f).natDegree = 3 := by
  rw [formula]
  compute_degree!

private theorem irr : Irreducible (poly f) := by
  apply small_degree _ (by have := deg; omega) (by have := deg; omega)
  · rw [formula]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
    decide

private abbrev a3 : Fin 13 → List (ZMod 3) := fun i => match i with
    | 0 => [0, 0, 2] | 1 => [0, 1, 1] | 2 => [0, 1, 2] | 3 => [2, 0, 2]
    | 4 => [2, 2, 2] | 5 => [1, 0, 1] | 6 => [2, 1, 0] | 7 => [0, 2, 0]
    | 8 => [2, 1, 2] | 9 => [2, 0, 0] | 10 => [1, 1, 2] | 11 => [0, 2, 2]
    | 12 => [2, 0, 1]

private abbrev c3 : Fin 13 → List (ZMod 3) := fun i => match i with
    | 0 => [1, 0, 0] | 1 => [1, 0, 2] | 2 => [0, 2, 2] | 3 => [2, 1, 2]
    | 4 => [2, 2, 0] | 5 => [0, 1, 0] | 6 => [1, 2, 0] | 7 => [2, 2, 2]
    | 8 => [0, 0, 2] | 9 => [1, 1, 0] | 10 => [1, 1, 2] | 11 => [1, 1, 1]
    | 12 => [1, 2, 2]

private abbrev e3 : Fin 13 → List (ZMod 3) := fun i => match i with
    | 0 => [2, 0, 0] | 1 => [2, 2, 1] | 2 => [2, 1, 0] | 3 => [1, 1, 0]
    | 4 => [1, 2, 0] | 5 => [0, 2, 2] | 6 => [0, 0, 2] | 7 => [0, 0, 0]
    | 8 => [0, 2, 0] | 9 => [1, 2, 2] | 10 => [0, 1, 1] | 11 => [1, 2, 1]
    | 12 => [0, 2, 1]

private abbrev quotient3 : Fin 13 → Fin 13 → List (ZMod 3) := fun i j => match i, j with
  | 0, 1 => [0, 1]
  | 0, 10 => [2, 1]
  | 1, 3 => [1, 0]
  | 1, 5 => [2, 1]
  | 2, 3 => [1, 0]
  | 2, 4 => [1, 2]
  | 3, 6 => [2, 2]
  | 3, 12 => [2, 0]
  | 4, 8 => [0, 1]
  | 4, 9 => [1, 0]
  | 5, 0 => [2, 0]
  | 5, 12 => [1, 2]
  | 6, 2 => [2, 0]
  | 6, 7 => [2, 0]
  | 7, 4 => [2, 0]
  | 8, 5 => [0, 2]
  | 8, 7 => [1, 0]
  | 10, 6 => [0, 2]
  | 10, 11 => [2, 1]
  | 11, 0 => [2, 1]
  | 12, 1 => [1, 0]
  | 12, 8 => [1, 0]
  | _, _ => [0, 0]

theorem bound3 : HasArray (27 ^ 2 + 3) (27 * (27 ^ 2 - 1) + 13) := by
  exact Extension.table plan3_27 f irr deg (by decide) (by decide)
    a3 c3 e3 quotient3 (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4 : Fin 13 → List (ZMod 3) := fun i => match i with
    | 0 => [2, 0, 1] | 1 => [2, 1, 1] | 2 => [2, 1, 2] | 3 => [2, 2, 0]
    | 4 => [0, 2, 2] | 5 => [2, 0, 0] | 6 => [1, 2, 0] | 7 => [1, 0, 0]
    | 8 => [2, 2, 1] | 9 => [0, 1, 0] | 10 => [0, 2, 0] | 11 => [1, 2, 2]
    | 12 => [0, 1, 2]

private abbrev c4 : Fin 13 → List (ZMod 3) := fun i => match i with
    | 0 => [0, 1, 1] | 1 => [2, 2, 1] | 2 => [2, 2, 0] | 3 => [1, 2, 2]
    | 4 => [0, 2, 0] | 5 => [0, 2, 1] | 6 => [1, 2, 1] | 7 => [2, 1, 0]
    | 8 => [0, 0, 1] | 9 => [2, 0, 1] | 10 => [0, 0, 0] | 11 => [2, 0, 0]
    | 12 => [1, 0, 0]

private abbrev e4 : Fin 13 → List (ZMod 3) := fun i => match i with
    | 0 => [0, 1, 1] | 1 => [1, 0, 1] | 2 => [2, 0, 1] | 3 => [1, 0, 2]
    | 4 => [0, 0, 1] | 5 => [0, 1, 2] | 6 => [1, 2, 2] | 7 => [1, 2, 0]
    | 8 => [1, 1, 2] | 9 => [2, 0, 0] | 10 => [0, 0, 0] | 11 => [1, 0, 0]
    | 12 => [0, 1, 0]

private abbrev quotient4 : Fin 13 → Fin 13 → List (ZMod 3) := fun i j => match i, j with
  | 0, 7 => [0, 2]
  | 0, 3 => [1, 1]
  | 1, 2 => [2, 2]
  | 2, 7 => [1, 0]
  | 2, 9 => [0, 2]
  | 2, 8 => [0, 2]
  | 3, 4 => [2, 0]
  | 3, 11 => [2, 0]
  | 3, 8 => [1, 0]
  | 4, 0 => [0, 2]
  | 4, 9 => [1, 2]
  | 4, 6 => [2, 2]
  | 6, 11 => [1, 0]
  | 6, 12 => [1, 0]
  | 8, 0 => [1, 0]
  | 9, 12 => [2, 0]
  | 9, 3 => [1, 0]
  | 9, 10 => [2, 0]
  | 10, 1 => [2, 0]
  | 11, 1 => [0, 2]
  | 11, 9 => [2, 2]
  | 12, 0 => [0, 2]
  | 12, 2 => [1, 0]
  | _, _ => [0, 0]

theorem bound4 : HasArray (27 ^ 2 + 4) (27 * (27 ^ 2 - 1) + 13) := by
  exact Extension.table opt4 f irr deg (by decide) (by decide)
    a4 c4 e4 quotient4 (by decide) (by decide) (by decide) (by decide) (by decide)

end Q27

end PA
