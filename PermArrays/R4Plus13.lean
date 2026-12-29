module

public import PermArrays.RationalMaster
public import PermArrays.Plans

@[expose] public section
namespace PA

open Polynomial Rational
noncomputable section
namespace R4
variable {K : Type*} [Field K]

/- The 23 primitive factors are checked directly in K[X]. Each has
   positive monic degree or a unit constant term, even in characteristic two. -/
private theorem factor0 (K : Type*) [Field K] :
    Avoid K 1 (fun t => t - 2 ≠ 0) := by
  refine ⟨X - 2, ?_, by compute_degree!, ?_⟩
  · have hd : (X - 2 : K[X]).natDegree = 1 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor1 (K : Type*) [Field K] :
    Avoid K 1 (fun t => t - 1 ≠ 0) := by
  refine ⟨X - 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X - 1 : K[X]).natDegree = 1 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor2 (K : Type*) [Field K] :
    Avoid K 1 (fun t => t ≠ 0) := by
  refine ⟨X, ?_, by compute_degree!, ?_⟩
  · have hd : (X : K[X]).natDegree = 1 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor3 (K : Type*) [Field K] :
    Avoid K 1 (fun t => t + 1 ≠ 0) := by
  refine ⟨X + 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X + 1 : K[X]).natDegree = 1 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor4 (K : Type*) [Field K] :
    Avoid K 1 (fun t => 2*t + 1 ≠ 0) := by
  refine ⟨2*X + 1, ?_, by compute_degree!, ?_⟩
  · intro h
    have hh := congrArg (eval 0) h
    simp at hh
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor5 (K : Type*) [Field K] :
    Avoid K 1 (fun t => t + 2 ≠ 0) := by
  refine ⟨X + 2, ?_, by compute_degree!, ?_⟩
  · have hd : (X + 2 : K[X]).natDegree = 1 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor6 (K : Type*) [Field K] :
    Avoid K 2 (fun t => t^2 - 3 ≠ 0) := by
  refine ⟨X^2 - 3, ?_, by compute_degree!, ?_⟩
  · have hd : (X^2 - 3 : K[X]).natDegree = 2 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor7 (K : Type*) [Field K] :
    Avoid K 2 (fun t => t^2 - 2 ≠ 0) := by
  refine ⟨X^2 - 2, ?_, by compute_degree!, ?_⟩
  · have hd : (X^2 - 2 : K[X]).natDegree = 2 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor8 (K : Type*) [Field K] :
    Avoid K 2 (fun t => t^2 + 2*t - 2 ≠ 0) := by
  refine ⟨X^2 + 2*X - 2, ?_, by compute_degree!, ?_⟩
  · have hd : (X^2 + 2*X - 2 : K[X]).natDegree = 2 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor9 (K : Type*) [Field K] :
    Avoid K 2 (fun t => t^2 - t - 1 ≠ 0) := by
  refine ⟨X^2 - X - 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^2 - X - 1 : K[X]).natDegree = 2 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor10 (K : Type*) [Field K] :
    Avoid K 2 (fun t => 2*t^2 - 1 ≠ 0) := by
  refine ⟨2*X^2 - 1, ?_, by compute_degree!, ?_⟩
  · intro h
    have hh := congrArg (eval 0) h
    simp at hh
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor11 (K : Type*) [Field K] :
    Avoid K 2 (fun t => t^2 + t - 1 ≠ 0) := by
  refine ⟨X^2 + X - 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^2 + X - 1 : K[X]).natDegree = 2 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor12 (K : Type*) [Field K] :
    Avoid K 2 (fun t => t^2 - t + 1 ≠ 0) := by
  refine ⟨X^2 - X + 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^2 - X + 1 : K[X]).natDegree = 2 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor13 (K : Type*) [Field K] :
    Avoid K 3 (fun t => t^3 + t^2 - 2*t - 1 ≠ 0) := by
  refine ⟨X^3 + X^2 - 2*X - 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^3 + X^2 - 2*X - 1 : K[X]).natDegree = 3 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor14 (K : Type*) [Field K] :
    Avoid K 3 (fun t => t^3 + t^2 - 1 ≠ 0) := by
  refine ⟨X^3 + X^2 - 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^3 + X^2 - 1 : K[X]).natDegree = 3 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor15 (K : Type*) [Field K] :
    Avoid K 3 (fun t => t^3 - t^2 - 2*t + 1 ≠ 0) := by
  refine ⟨X^3 - X^2 - 2*X + 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^3 - X^2 - 2*X + 1 : K[X]).natDegree = 3 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor16 (K : Type*) [Field K] :
    Avoid K 3 (fun t => t^3 - t + 1 ≠ 0) := by
  refine ⟨X^3 - X + 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^3 - X + 1 : K[X]).natDegree = 3 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor17 (K : Type*) [Field K] :
    Avoid K 3 (fun t => t^3 - t^2 + 1 ≠ 0) := by
  refine ⟨X^3 - X^2 + 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^3 - X^2 + 1 : K[X]).natDegree = 3 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor18 (K : Type*) [Field K] :
    Avoid K 3 (fun t => t^3 - t^2 - t + 2 ≠ 0) := by
  refine ⟨X^3 - X^2 - X + 2, ?_, by compute_degree!, ?_⟩
  · have hd : (X^3 - X^2 - X + 2 : K[X]).natDegree = 3 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor19 (K : Type*) [Field K] :
    Avoid K 4 (fun t => t^4 - 2*t^3 + 2*t - 2 ≠ 0) := by
  refine ⟨X^4 - 2*X^3 + 2*X - 2, ?_, by compute_degree!, ?_⟩
  · have hd : (X^4 - 2*X^3 + 2*X - 2 : K[X]).natDegree = 4 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor20 (K : Type*) [Field K] :
    Avoid K 4 (fun t => t^4 - 2*t^2 + t + 1 ≠ 0) := by
  refine ⟨X^4 - 2*X^2 + X + 1, ?_, by compute_degree!, ?_⟩
  · have hd : (X^4 - 2*X^2 + X + 1 : K[X]).natDegree = 4 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor21 (K : Type*) [Field K] :
    Avoid K 4 (fun t => t^4 - 3*t^2 - t + 2 ≠ 0) := by
  refine ⟨X^4 - 3*X^2 - X + 2, ?_, by compute_degree!, ?_⟩
  · have hd : (X^4 - 3*X^2 - X + 2 : K[X]).natDegree = 4 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

private theorem factor22 (K : Type*) [Field K] :
    Avoid K 4 (fun t => t^4 - 3*t^2 + t + 2 ≠ 0) := by
  refine ⟨X^4 - 3*X^2 + X + 2, ?_, by compute_degree!, ?_⟩
  · have hd : (X^4 - 3*X^2 + X + 2 : K[X]).natDegree = 4 := by compute_degree!
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  · intro t h
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using h

structure Good (t : K) : Prop where
  h0 : t - 2 ≠ 0
  h1 : t - 1 ≠ 0
  h2 : t ≠ 0
  h3 : t + 1 ≠ 0
  h4 : 2*t + 1 ≠ 0
  h5 : t + 2 ≠ 0
  h6 : t^2 - 3 ≠ 0
  h7 : t^2 - 2 ≠ 0
  h8 : t^2 + 2*t - 2 ≠ 0
  h9 : t^2 - t - 1 ≠ 0
  h10 : 2*t^2 - 1 ≠ 0
  h11 : t^2 + t - 1 ≠ 0
  h12 : t^2 - t + 1 ≠ 0
  h13 : t^3 + t^2 - 2*t - 1 ≠ 0
  h14 : t^3 + t^2 - 1 ≠ 0
  h15 : t^3 - t^2 - 2*t + 1 ≠ 0
  h16 : t^3 - t + 1 ≠ 0
  h17 : t^3 - t^2 + 1 ≠ 0
  h18 : t^3 - t^2 - t + 2 ≠ 0
  h19 : t^4 - 2*t^3 + 2*t - 2 ≠ 0
  h20 : t^4 - 2*t^2 + t + 1 ≠ 0
  h21 : t^4 - 3*t^2 - t + 2 ≠ 0
  h22 : t^4 - 3*t^2 + t + 2 ≠ 0

theorem choose [Fintype K] (h : 55 ≤ Fintype.card K) : ∃ t : K, Good t := by
  have a := (factor0 K)
  have a := a.and (factor1 K)
  have a := a.and (factor2 K)
  have a := a.and (factor3 K)
  have a := a.and (factor4 K)
  have a := a.and (factor5 K)
  have a := a.and (factor6 K)
  have a := a.and (factor7 K)
  have a := a.and (factor8 K)
  have a := a.and (factor9 K)
  have a := a.and (factor10 K)
  have a := a.and (factor11 K)
  have a := a.and (factor12 K)
  have a := a.and (factor13 K)
  have a := a.and (factor14 K)
  have a := a.and (factor15 K)
  have a := a.and (factor16 K)
  have a := a.and (factor17 K)
  have a := a.and (factor18 K)
  have a := a.and (factor19 K)
  have a := a.and (factor20 K)
  have a := a.and (factor21 K)
  have a := a.and (factor22 K)
  obtain ⟨t,h⟩ := a.exists_point h
  obtain ⟨h,h22⟩ := h
  obtain ⟨h,h21⟩ := h
  obtain ⟨h,h20⟩ := h
  obtain ⟨h,h19⟩ := h
  obtain ⟨h,h18⟩ := h
  obtain ⟨h,h17⟩ := h
  obtain ⟨h,h16⟩ := h
  obtain ⟨h,h15⟩ := h
  obtain ⟨h,h14⟩ := h
  obtain ⟨h,h13⟩ := h
  obtain ⟨h,h12⟩ := h
  obtain ⟨h,h11⟩ := h
  obtain ⟨h,h10⟩ := h
  obtain ⟨h,h9⟩ := h
  obtain ⟨h,h8⟩ := h
  obtain ⟨h,h7⟩ := h
  obtain ⟨h,h6⟩ := h
  obtain ⟨h,h5⟩ := h
  obtain ⟨h,h4⟩ := h
  obtain ⟨h,h3⟩ := h
  obtain ⟨h,h2⟩ := h
  obtain ⟨h,h1⟩ := h
  exact ⟨t,h,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22⟩

def pt (t : K) : Fin 13 → Point K := fun i => match i with
    | 0 => ⟨1, -t - 1, t^2 - 1⟩ | 1 => ⟨t, 1 - t^2, 1⟩ | 2 => ⟨t + 1, -t - 1, t^2 + t - 1⟩ | 3 => ⟨1, 0, t^2⟩
    | 4 => ⟨t, 1 - t^2, t^3 - t^2 + 1⟩ | 5 => ⟨0, t^3 - 2*t - 1, t^3 + t^2 - 2*t - 1⟩ | 6 => ⟨t^2, t^2 - 1, 2*t^2 - 1⟩ | 7 => ⟨0, t + 1, 1⟩
    | 8 => ⟨1, 1 - t^2, 1⟩ | 9 => ⟨1, 0, t⟩ | 10 => ⟨0, 0, 1⟩ | 11 => ⟨0, 1, 1⟩
    | 12 => ⟨1, 0, 1⟩

def ray (t : K) : Fin 34 → Dir K := fun i => match i with
    | 0 => ⟨t^3 - t - 1, -t^4 + 2*t^2 + t⟩ | 1 => ⟨t^2 - 2, t + 1⟩ | 2 => ⟨1, -t^3 - t^2⟩ | 3 => ⟨t^2 - t - 1, t^2 + t⟩
    | 4 => ⟨t^3 + t^2 - 2*t - 1, -t^5 - t^4 + t^3 + 2*t^2 + t⟩ | 5 => ⟨t^2 - 2, -t^4 + 2*t^2 + t⟩ | 6 => ⟨1, -t - 1⟩ | 7 => ⟨1, -t^2 - t⟩
    | 8 => ⟨t^3 + t^2 - 2*t - 1, -t^4 - t^3 + 2*t^2 + 2*t⟩ | 9 => ⟨t^2 + t + 1, -t^3 - t^2⟩ | 10 => ⟨t, 1 - t^2⟩ | 11 => ⟨2*t + 1, -2*t^2 - 2*t⟩
    | 12 => ⟨1, 0⟩ | 13 => ⟨1, -t⟩ | 14 => ⟨t^3 - t + 1, -t^3 - t^2⟩ | 15 => ⟨t^4 - t^3 - 2*t^2 + 2*t + 1, t^3 - t^2 - 2*t⟩
    | 16 => ⟨t^4 - t^3 - 3*t^2 + t + 1, t^4 + 3*t^3 - 2*t⟩ | 17 => ⟨1, -1⟩ | 18 => ⟨t + 1, -t^2 - 2*t⟩ | 19 => ⟨1, -t^2⟩
    | 20 => ⟨t^3 + t^2 - 2*t - 1, -t^5 + 2*t^3 + t^2⟩ | 21 => ⟨t^2 - 1, t^2⟩ | 22 => ⟨t^3 + t^2 - 2*t - 1, -t^5 + t^3 + t^2 + t⟩ | 23 => ⟨1, -t^3 - 1⟩
    | 24 => ⟨t - 1, 1⟩ | 25 => ⟨t^3 + t^2 - 2*t - 1, -t^3 + t^2 + 2*t⟩ | 26 => ⟨0, 1⟩ | 27 => ⟨t^3 + t^2 - 2*t - 1, -t^5 - t^4 + 2*t^3 + 2*t^2⟩
    | 28 => ⟨t^3 + t^2 - 2*t - 1, -t^4 + 2*t^2 + t⟩ | 29 => ⟨t^3 + t^2 - 2*t - 1, -t^3 + 2*t + 1⟩ | 30 => ⟨t, -2*t^2 - t + 1⟩ | 31 => ⟨1, -2*t^2⟩
    | 32 => ⟨t^2, t^2 - 1⟩ | _ => ⟨1, 1 - t^2⟩

def line : Fin 13 → Fin 13 → Fin 34 := fun i => match i with
  | 0 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
    | 4 => 3 | 5 => 4 | 6 => 3 | 7 => 2
    | 8 => 5 | 9 => 3 | 10 => 6 | 11 => 7
    | 12 => 1)
  | 1 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 8 | 3 => 9
    | 4 => 10 | 5 => 8 | 6 => 11 | 7 => 6
    | 8 => 12 | 9 => 13 | 10 => 10 | 11 => 13
    | 12 => 6)
  | 2 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 14
    | 4 => 15 | 5 => 8 | 6 => 16 | 7 => 7
    | 8 => 7 | 9 => 7 | 10 => 17 | 11 => 18
    | 12 => 1)
  | 3 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 19 | 5 => 20 | 6 => 21 | 7 => 2
    | 8 => 19 | 9 => 12 | 10 => 12 | 11 => 19
    | 12 => 12)
  | 4 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 22 | 6 => 3 | 7 => 23
    | 8 => 19 | 9 => 3 | 10 => 10 | 11 => 19
    | 12 => 24)
  | 5 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 25 | 7 => 26
    | 8 => 27 | 9 => 28 | 10 => 26 | 11 => 26
    | 12 => 29)
  | 6 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 30
    | 8 => 31 | 9 => 3 | 10 => 32 | 11 => 17
    | 12 => 17)
  | 7 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
    | 8 => 7 | 9 => 7 | 10 => 26 | 11 => 26
    | 12 => 6)
  | 8 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
    | 8 => 0 | 9 => 7 | 10 => 33 | 11 => 19
    | 12 => 26)
  | 9 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
    | 8 => 0 | 9 => 0 | 10 => 12 | 11 => 13
    | 12 => 12)
  | 10 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
    | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 26
    | 12 => 12)
  | 11 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
    | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0
    | 12 => 17)
  | 12 => (fun i => match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
    | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0
    | 12 => 0)

def tag : Fin 13 → Fin 34 := fun i => match i with
    | 0 => 2 | 1 => 8 | 2 => 7 | 3 => 19
    | 4 => 3 | 5 => 26 | 6 => 17 | 7 => 6
    | 8 => 5 | 9 => 12 | 10 => 10 | 11 => 13
    | 12 => 1

variable {t : K}

private lemma nz {a b : K} (h : b ≠ 0) (e : a = b) : a ≠ 0 := e.symm ▸ h

private theorem den (h : Good t) : ∀ i, (pt t i).z ≠ 0 := by
  intro i
  fin_cases i
  · change (t^2 - 1 : K) ≠ 0
    exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
  · change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · change (t^2 + t - 1 : K) ≠ 0
    exact nz (K := K) h.h11 (by ring)
  · change (t^2 : K) ≠ 0
    exact nz (K := K) (pow_ne_zero 2 h.h2) (by ring)
  · change (t^3 - t^2 + 1 : K) ≠ 0
    exact nz (K := K) h.h17 (by ring)
  · change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · change (2*t^2 - 1 : K) ≠ 0
    exact nz (K := K) h.h10 (by ring)
  · change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · change (t : K) ≠ 0
    exact nz (K := K) h.h2 (by ring)
  · change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)

private theorem live (h : Good t) : ∀ i, (ray t i).live := by
  intro i
  fin_cases i
  · right
    change (-t^4 + 2*t^2 + t : K) ≠ 0
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h.h2 h.h3) h.h9)) (by ring)
  · left
    change (t^2 - 2 : K) ≠ 0
    exact nz (K := K) h.h7 (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (t^2 - t - 1 : K) ≠ 0
    exact nz (K := K) h.h9 (by ring)
  · left
    change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · left
    change (t^2 - 2 : K) ≠ 0
    exact nz (K := K) h.h7 (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · right
    change (-t^3 - t^2 : K) ≠ 0
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h3 (pow_ne_zero 2 h.h2))) (by ring)
  · left
    change (t : K) ≠ 0
    exact nz (K := K) h.h2 (by ring)
  · left
    change (2*t + 1 : K) ≠ 0
    exact nz (K := K) h.h4 (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (t^3 - t + 1 : K) ≠ 0
    exact nz (K := K) h.h16 (by ring)
  · right
    change (t^3 - t^2 - 2*t : K) ≠ 0
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h0 h.h2) h.h3) (by ring)
  · right
    change (t^4 + 3*t^3 - 2*t : K) ≠ 0
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h2 h.h3) h.h8) (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (t + 1 : K) ≠ 0
    exact nz (K := K) h.h3 (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · left
    change (t^2 - 1 : K) ≠ 0
    exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
  · left
    change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (t - 1 : K) ≠ 0
    exact nz (K := K) h.h1 (by ring)
  · left
    change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · right
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · left
    change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · left
    change (t^3 + t^2 - 2*t - 1 : K) ≠ 0
    exact nz (K := K) h.h13 (by ring)
  · left
    change (t : K) ≠ 0
    exact nz (K := K) h.h2 (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)
  · left
    change (t^2 : K) ≠ 0
    exact nz (K := K) (pow_ne_zero 2 h.h2) (by ring)
  · left
    change (1 : K) ≠ 0
    exact nz (K := K) one_ne_zero (by ring)

private theorem pair0 (h : Good t) : ∀ j : Fin 13, 0 < j → Along (pt t 0) (pt t j) (ray t (line 0 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (t) * (t^2 - 1) - (1) * (1) = (1) * (t^3 - t - 1)
      ring
    · change (1 - t^2) * (t^2 - 1) - (-t - 1) * (1) = (1) * (-t^4 + 2*t^2 + t)
      ring
  · refine ⟨t, ?_, ?_, ?_⟩
    · exact nz (K := K) h.h2 (by ring)
    · change (t + 1) * (t^2 - 1) - (1) * (t^2 + t - 1) = (t) * (t^2 - 2)
      ring
    · change (-t - 1) * (t^2 - 1) - (-t - 1) * (t^2 + t - 1) = (t) * (t + 1)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (1) * (t^2 - 1) - (1) * (t^2) = (-1) * (1)
      ring
    · change (0) * (t^2 - 1) - (-t - 1) * (t^2) = (-1) * (-t^3 - t^2)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (t) * (t^2 - 1) - (1) * (t^3 - t^2 + 1) = (1) * (t^2 - t - 1)
      ring
    · change (1 - t^2) * (t^2 - 1) - (-t - 1) * (t^3 - t^2 + 1) = (1) * (t^2 + t)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2 - 1) - (1) * (t^3 + t^2 - 2*t - 1) = (-1) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (t^3 - 2*t - 1) * (t^2 - 1) - (-t - 1) * (t^3 + t^2 - 2*t - 1) = (-1) * (-t^5 - t^4 + t^3 + 2*t^2 + t)
      ring
  · refine ⟨t^2 + t - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) h.h11 (by ring)
    · change (t^2) * (t^2 - 1) - (1) * (2*t^2 - 1) = (t^2 + t - 1) * (t^2 - t - 1)
      ring
    · change (t^2 - 1) * (t^2 - 1) - (-t - 1) * (2*t^2 - 1) = (t^2 + t - 1) * (t^2 + t)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2 - 1) - (1) * (1) = (-1) * (1)
      ring
    · change (t + 1) * (t^2 - 1) - (-t - 1) * (1) = (-1) * (-t^3 - t^2)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (t^2 - 1) - (1) * (1) = (1) * (t^2 - 2)
      ring
    · change (1 - t^2) * (t^2 - 1) - (-t - 1) * (1) = (1) * (-t^4 + 2*t^2 + t)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (t^2 - 1) - (1) * (t) = (1) * (t^2 - t - 1)
      ring
    · change (0) * (t^2 - 1) - (-t - 1) * (t) = (1) * (t^2 + t)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2 - 1) - (1) * (1) = (-1) * (1)
      ring
    · change (0) * (t^2 - 1) - (-t - 1) * (1) = (-1) * (-t - 1)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2 - 1) - (1) * (1) = (-1) * (1)
      ring
    · change (1) * (t^2 - 1) - (-t - 1) * (1) = (-1) * (-t^2 - t)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (t^2 - 1) - (1) * (1) = (1) * (t^2 - 2)
      ring
    · change (0) * (t^2 - 1) - (-t - 1) * (1) = (1) * (t + 1)
      ring

private theorem pair1 (h : Good t) : ∀ j : Fin 13, 1 < j → Along (pt t 1) (pt t j) (ray t (line 1 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (t + 1) * (1) - (t) * (t^2 + t - 1) = (-1) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (-t - 1) * (1) - (1 - t^2) * (t^2 + t - 1) = (-1) * (-t^4 - t^3 + 2*t^2 + 2*t)
      ring
  · refine ⟨1 - t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h1) (by ring)
    · change (1) * (1) - (t) * (t^2) = (1 - t) * (t^2 + t + 1)
      ring
    · change (0) * (1) - (1 - t^2) * (t^2) = (1 - t) * (-t^3 - t^2)
      ring
  · refine ⟨-t^3 + t^2, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h1 (pow_ne_zero 2 h.h2))) (by ring)
    · change (t) * (1) - (t) * (t^3 - t^2 + 1) = (-t^3 + t^2) * (t)
      ring
    · change (1 - t^2) * (1) - (1 - t^2) * (t^3 - t^2 + 1) = (-t^3 + t^2) * (1 - t^2)
      ring
  · refine ⟨-t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
    · change (0) * (1) - (t) * (t^3 + t^2 - 2*t - 1) = (-t) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (t^3 - 2*t - 1) * (1) - (1 - t^2) * (t^3 + t^2 - 2*t - 1) = (-t) * (-t^4 - t^3 + 2*t^2 + 2*t)
      ring
  · refine ⟨-t^2 + t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h1 h.h2)) (by ring)
    · change (t^2) * (1) - (t) * (2*t^2 - 1) = (-t^2 + t) * (2*t + 1)
      ring
    · change (t^2 - 1) * (1) - (1 - t^2) * (2*t^2 - 1) = (-t^2 + t) * (-2*t^2 - 2*t)
      ring
  · refine ⟨-t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
    · change (0) * (1) - (t) * (1) = (-t) * (1)
      ring
    · change (t + 1) * (1) - (1 - t^2) * (1) = (-t) * (-t - 1)
      ring
  · refine ⟨1 - t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h1) (by ring)
    · change (1) * (1) - (t) * (1) = (1 - t) * (1)
      ring
    · change (1 - t^2) * (1) - (1 - t^2) * (1) = (1 - t) * (0)
      ring
  · refine ⟨1 - t^2, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h1 h.h3)) (by ring)
    · change (1) * (1) - (t) * (t) = (1 - t^2) * (1)
      ring
    · change (0) * (1) - (1 - t^2) * (t) = (1 - t^2) * (-t)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (1) - (t) * (1) = (-1) * (t)
      ring
    · change (0) * (1) - (1 - t^2) * (1) = (-1) * (1 - t^2)
      ring
  · refine ⟨-t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
    · change (0) * (1) - (t) * (1) = (-t) * (1)
      ring
    · change (1) * (1) - (1 - t^2) * (1) = (-t) * (-t)
      ring
  · refine ⟨1 - t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h1) (by ring)
    · change (1) * (1) - (t) * (1) = (1 - t) * (1)
      ring
    · change (0) * (1) - (1 - t^2) * (1) = (1 - t) * (-t - 1)
      ring

private theorem pair2 (h : Good t) : ∀ j : Fin 13, 2 < j → Along (pt t 2) (pt t j) (ray t (line 2 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (1) * (t^2 + t - 1) - (t + 1) * (t^2) = (-1) * (t^3 - t + 1)
      ring
    · change (0) * (t^2 + t - 1) - (-t - 1) * (t^2) = (-1) * (-t^3 - t^2)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (t) * (t^2 + t - 1) - (t + 1) * (t^3 - t^2 + 1) = (-1) * (t^4 - t^3 - 2*t^2 + 2*t + 1)
      ring
    · change (1 - t^2) * (t^2 + t - 1) - (-t - 1) * (t^3 - t^2 + 1) = (-1) * (t^3 - t^2 - 2*t)
      ring
  · refine ⟨-t - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h3) (by ring)
    · change (0) * (t^2 + t - 1) - (t + 1) * (t^3 + t^2 - 2*t - 1) = (-t - 1) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (t^3 - 2*t - 1) * (t^2 + t - 1) - (-t - 1) * (t^3 + t^2 - 2*t - 1) = (-t - 1) * (-t^4 - t^3 + 2*t^2 + 2*t)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (t^2) * (t^2 + t - 1) - (t + 1) * (2*t^2 - 1) = (1) * (t^4 - t^3 - 3*t^2 + t + 1)
      ring
    · change (t^2 - 1) * (t^2 + t - 1) - (-t - 1) * (2*t^2 - 1) = (1) * (t^4 + 3*t^3 - 2*t)
      ring
  · refine ⟨-t - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h3) (by ring)
    · change (0) * (t^2 + t - 1) - (t + 1) * (1) = (-t - 1) * (1)
      ring
    · change (t + 1) * (t^2 + t - 1) - (-t - 1) * (1) = (-t - 1) * (-t^2 - t)
      ring
  · refine ⟨t^2 - 2, ?_, ?_, ?_⟩
    · exact nz (K := K) h.h7 (by ring)
    · change (1) * (t^2 + t - 1) - (t + 1) * (1) = (t^2 - 2) * (1)
      ring
    · change (1 - t^2) * (t^2 + t - 1) - (-t - 1) * (1) = (t^2 - 2) * (-t^2 - t)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (1) * (t^2 + t - 1) - (t + 1) * (t) = (-1) * (1)
      ring
    · change (0) * (t^2 + t - 1) - (-t - 1) * (t) = (-1) * (-t^2 - t)
      ring
  · refine ⟨-t - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h3) (by ring)
    · change (0) * (t^2 + t - 1) - (t + 1) * (1) = (-t - 1) * (1)
      ring
    · change (0) * (t^2 + t - 1) - (-t - 1) * (1) = (-t - 1) * (-1)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2 + t - 1) - (t + 1) * (1) = (-1) * (t + 1)
      ring
    · change (1) * (t^2 + t - 1) - (-t - 1) * (1) = (-1) * (-t^2 - 2*t)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (t^2 + t - 1) - (t + 1) * (1) = (1) * (t^2 - 2)
      ring
    · change (0) * (t^2 + t - 1) - (-t - 1) * (1) = (1) * (t + 1)
      ring

private theorem pair3 (h : Good t) : ∀ j : Fin 13, 3 < j → Along (pt t 3) (pt t j) (ray t (line 3 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨t^2 - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
    · change (t) * (t^2) - (1) * (t^3 - t^2 + 1) = (t^2 - 1) * (1)
      ring
    · change (1 - t^2) * (t^2) - (0) * (t^3 - t^2 + 1) = (t^2 - 1) * (-t^2)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2) - (1) * (t^3 + t^2 - 2*t - 1) = (-1) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (t^3 - 2*t - 1) * (t^2) - (0) * (t^3 + t^2 - 2*t - 1) = (-1) * (-t^5 + 2*t^3 + t^2)
      ring
  · refine ⟨t^2 - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
    · change (t^2) * (t^2) - (1) * (2*t^2 - 1) = (t^2 - 1) * (t^2 - 1)
      ring
    · change (t^2 - 1) * (t^2) - (0) * (2*t^2 - 1) = (t^2 - 1) * (t^2)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2) - (1) * (1) = (-1) * (1)
      ring
    · change (t + 1) * (t^2) - (0) * (1) = (-1) * (-t^3 - t^2)
      ring
  · refine ⟨t^2 - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
    · change (1) * (t^2) - (1) * (1) = (t^2 - 1) * (1)
      ring
    · change (1 - t^2) * (t^2) - (0) * (1) = (t^2 - 1) * (-t^2)
      ring
  · refine ⟨t^2 - t, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h2) (by ring)
    · change (1) * (t^2) - (1) * (t) = (t^2 - t) * (1)
      ring
    · change (0) * (t^2) - (0) * (t) = (t^2 - t) * (0)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2) - (1) * (1) = (-1) * (1)
      ring
    · change (0) * (t^2) - (0) * (1) = (-1) * (0)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^2) - (1) * (1) = (-1) * (1)
      ring
    · change (1) * (t^2) - (0) * (1) = (-1) * (-t^2)
      ring
  · refine ⟨t^2 - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
    · change (1) * (t^2) - (1) * (1) = (t^2 - 1) * (1)
      ring
    · change (0) * (t^2) - (0) * (1) = (t^2 - 1) * (0)
      ring

private theorem pair4 (h : Good t) : ∀ j : Fin 13, 4 < j → Along (pt t 4) (pt t j) (ray t (line 4 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨-t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
    · change (0) * (t^3 - t^2 + 1) - (t) * (t^3 + t^2 - 2*t - 1) = (-t) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (t^3 - 2*t - 1) * (t^3 - t^2 + 1) - (1 - t^2) * (t^3 + t^2 - 2*t - 1) = (-t) * (-t^5 + t^3 + t^2 + t)
      ring
  · refine ⟨t^3 - t, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h1 h.h2) h.h3) (by ring)
    · change (t^2) * (t^3 - t^2 + 1) - (t) * (2*t^2 - 1) = (t^3 - t) * (t^2 - t - 1)
      ring
    · change (t^2 - 1) * (t^3 - t^2 + 1) - (1 - t^2) * (2*t^2 - 1) = (t^3 - t) * (t^2 + t)
      ring
  · refine ⟨-t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
    · change (0) * (t^3 - t^2 + 1) - (t) * (1) = (-t) * (1)
      ring
    · change (t + 1) * (t^3 - t^2 + 1) - (1 - t^2) * (1) = (-t) * (-t^3 - 1)
      ring
  · refine ⟨t^3 - t^2 - t + 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h3 (pow_ne_zero 2 h.h1)) (by ring)
    · change (1) * (t^3 - t^2 + 1) - (t) * (1) = (t^3 - t^2 - t + 1) * (1)
      ring
    · change (1 - t^2) * (t^3 - t^2 + 1) - (1 - t^2) * (1) = (t^3 - t^2 - t + 1) * (-t^2)
      ring
  · refine ⟨t - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) h.h1 (by ring)
    · change (1) * (t^3 - t^2 + 1) - (t) * (t) = (t - 1) * (t^2 - t - 1)
      ring
    · change (0) * (t^3 - t^2 + 1) - (1 - t^2) * (t) = (t - 1) * (t^2 + t)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t^3 - t^2 + 1) - (t) * (1) = (-1) * (t)
      ring
    · change (0) * (t^3 - t^2 + 1) - (1 - t^2) * (1) = (-1) * (1 - t^2)
      ring
  · refine ⟨-t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
    · change (0) * (t^3 - t^2 + 1) - (t) * (1) = (-t) * (1)
      ring
    · change (1) * (t^3 - t^2 + 1) - (1 - t^2) * (1) = (-t) * (-t^2)
      ring
  · refine ⟨t^2 - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
    · change (1) * (t^3 - t^2 + 1) - (t) * (1) = (t^2 - 1) * (t - 1)
      ring
    · change (0) * (t^3 - t^2 + 1) - (1 - t^2) * (1) = (t^2 - 1) * (1)
      ring

private theorem pair5 (h : Good t) : ∀ j : Fin 13, 5 < j → Along (pt t 5) (pt t j) (ray t (line 5 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨t^2, ?_, ?_, ?_⟩
    · exact nz (K := K) (pow_ne_zero 2 h.h2) (by ring)
    · change (t^2) * (t^3 + t^2 - 2*t - 1) - (0) * (2*t^2 - 1) = (t^2) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (t^2 - 1) * (t^3 + t^2 - 2*t - 1) - (t^3 - 2*t - 1) * (2*t^2 - 1) = (t^2) * (-t^3 + t^2 + 2*t)
      ring
  · refine ⟨t^4 + t^3 - t^2 - t, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h1 h.h2) (pow_ne_zero 2 h.h3)) (by ring)
    · change (0) * (t^3 + t^2 - 2*t - 1) - (0) * (1) = (t^4 + t^3 - t^2 - t) * (0)
      ring
    · change (t + 1) * (t^3 + t^2 - 2*t - 1) - (t^3 - 2*t - 1) * (1) = (t^4 + t^3 - t^2 - t) * (1)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (t^3 + t^2 - 2*t - 1) - (0) * (1) = (1) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (1 - t^2) * (t^3 + t^2 - 2*t - 1) - (t^3 - 2*t - 1) * (1) = (1) * (-t^5 - t^4 + 2*t^3 + 2*t^2)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (t^3 + t^2 - 2*t - 1) - (0) * (t) = (1) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (0) * (t^3 + t^2 - 2*t - 1) - (t^3 - 2*t - 1) * (t) = (1) * (-t^4 + 2*t^2 + t)
      ring
  · refine ⟨-t^3 + 2*t + 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h3 h.h9)) (by ring)
    · change (0) * (t^3 + t^2 - 2*t - 1) - (0) * (1) = (-t^3 + 2*t + 1) * (0)
      ring
    · change (0) * (t^3 + t^2 - 2*t - 1) - (t^3 - 2*t - 1) * (1) = (-t^3 + 2*t + 1) * (1)
      ring
  · refine ⟨t^2, ?_, ?_, ?_⟩
    · exact nz (K := K) (pow_ne_zero 2 h.h2) (by ring)
    · change (0) * (t^3 + t^2 - 2*t - 1) - (0) * (1) = (t^2) * (0)
      ring
    · change (1) * (t^3 + t^2 - 2*t - 1) - (t^3 - 2*t - 1) * (1) = (t^2) * (1)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (t^3 + t^2 - 2*t - 1) - (0) * (1) = (1) * (t^3 + t^2 - 2*t - 1)
      ring
    · change (0) * (t^3 + t^2 - 2*t - 1) - (t^3 - 2*t - 1) * (1) = (1) * (-t^3 + 2*t + 1)
      ring

private theorem pair6 (h : Good t) : ∀ j : Fin 13, 6 < j → Along (pt t 6) (pt t j) (ray t (line 6 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨-t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
    · change (0) * (2*t^2 - 1) - (t^2) * (1) = (-t) * (t)
      ring
    · change (t + 1) * (2*t^2 - 1) - (t^2 - 1) * (1) = (-t) * (-2*t^2 - t + 1)
      ring
  · refine ⟨t^2 - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
    · change (1) * (2*t^2 - 1) - (t^2) * (1) = (t^2 - 1) * (1)
      ring
    · change (1 - t^2) * (2*t^2 - 1) - (t^2 - 1) * (1) = (t^2 - 1) * (-2*t^2)
      ring
  · refine ⟨1 - t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h1) (by ring)
    · change (1) * (2*t^2 - 1) - (t^2) * (t) = (1 - t) * (t^2 - t - 1)
      ring
    · change (0) * (2*t^2 - 1) - (t^2 - 1) * (t) = (1 - t) * (t^2 + t)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (2*t^2 - 1) - (t^2) * (1) = (-1) * (t^2)
      ring
    · change (0) * (2*t^2 - 1) - (t^2 - 1) * (1) = (-1) * (t^2 - 1)
      ring
  · refine ⟨-t^2, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr (pow_ne_zero 2 h.h2)) (by ring)
    · change (0) * (2*t^2 - 1) - (t^2) * (1) = (-t^2) * (1)
      ring
    · change (1) * (2*t^2 - 1) - (t^2 - 1) * (1) = (-t^2) * (-1)
      ring
  · refine ⟨t^2 - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
    · change (1) * (2*t^2 - 1) - (t^2) * (1) = (t^2 - 1) * (1)
      ring
    · change (0) * (2*t^2 - 1) - (t^2 - 1) * (1) = (t^2 - 1) * (-1)
      ring

private theorem pair7 (h : Good t) : ∀ j : Fin 13, 7 < j → Along (pt t 7) (pt t j) (ray t (line 7 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (1) - (0) * (1) = (1) * (1)
      ring
    · change (1 - t^2) * (1) - (t + 1) * (1) = (1) * (-t^2 - t)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (1) - (0) * (t) = (1) * (1)
      ring
    · change (0) * (1) - (t + 1) * (t) = (1) * (-t^2 - t)
      ring
  · refine ⟨-t - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h3) (by ring)
    · change (0) * (1) - (0) * (1) = (-t - 1) * (0)
      ring
    · change (0) * (1) - (t + 1) * (1) = (-t - 1) * (1)
      ring
  · refine ⟨-t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
    · change (0) * (1) - (0) * (1) = (-t) * (0)
      ring
    · change (1) * (1) - (t + 1) * (1) = (-t) * (1)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (1) - (0) * (1) = (1) * (1)
      ring
    · change (0) * (1) - (t + 1) * (1) = (1) * (-t - 1)
      ring

private theorem pair8 (h : Good t) : ∀ j : Fin 13, 8 < j → Along (pt t 8) (pt t j) (ray t (line 8 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨1 - t, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr h.h1) (by ring)
    · change (1) * (1) - (1) * (t) = (1 - t) * (1)
      ring
    · change (0) * (1) - (1 - t^2) * (t) = (1 - t) * (-t^2 - t)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (1) - (1) * (1) = (-1) * (1)
      ring
    · change (0) * (1) - (1 - t^2) * (1) = (-1) * (1 - t^2)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (1) - (1) * (1) = (-1) * (1)
      ring
    · change (1) * (1) - (1 - t^2) * (1) = (-1) * (-t^2)
      ring
  · refine ⟨t^2 - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
    · change (1) * (1) - (1) * (1) = (t^2 - 1) * (0)
      ring
    · change (0) * (1) - (1 - t^2) * (1) = (t^2 - 1) * (1)
      ring

private theorem pair9 (h : Good t) : ∀ j : Fin 13, 9 < j → Along (pt t 9) (pt t j) (ray t (line 9 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t) - (1) * (1) = (-1) * (1)
      ring
    · change (0) * (t) - (0) * (1) = (-1) * (0)
      ring
  · refine ⟨-1, ?_, ?_, ?_⟩
    · exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
    · change (0) * (t) - (1) * (1) = (-1) * (1)
      ring
    · change (1) * (t) - (0) * (1) = (-1) * (-t)
      ring
  · refine ⟨t - 1, ?_, ?_, ?_⟩
    · exact nz (K := K) h.h1 (by ring)
    · change (1) * (t) - (1) * (1) = (t - 1) * (1)
      ring
    · change (0) * (t) - (0) * (1) = (t - 1) * (0)
      ring

private theorem pair10 (_h : Good t) : ∀ j : Fin 13, 10 < j → Along (pt t 10) (pt t j) (ray t (line 10 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (0) * (1) - (0) * (1) = (1) * (0)
      ring
    · change (1) * (1) - (0) * (1) = (1) * (1)
      ring
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (1) - (0) * (1) = (1) * (1)
      ring
    · change (0) * (1) - (0) * (1) = (1) * (0)
      ring

private theorem pair11 (_h : Good t) : ∀ j : Fin 13, 11 < j → Along (pt t 11) (pt t j) (ray t (line 11 j)) := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact nz (K := K) one_ne_zero (by ring)
    · change (1) * (1) - (0) * (1) = (1) * (1)
      ring
    · change (0) * (1) - (1) * (1) = (1) * (-1)
      ring

private theorem pair (h : Good t) : ∀ i j : Fin 13, i < j → Along (pt t i) (pt t j) (ray t (line i j)) := by
  intro i
  fin_cases i
  · exact pair0 h
  · exact pair1 h
  · exact pair2 h
  · exact pair3 h
  · exact pair4 h
  · exact pair5 h
  · exact pair6 h
  · exact pair7 h
  · exact pair8 h
  · exact pair9 h
  · exact pair10 h
  · exact pair11 h
  · intro j lt
    exact False.elim ((by decide : ∀ j : Fin 13, ¬ 12 < j) j lt)

private theorem det0 (h : Good t) : ∀ j : Fin 13, 0 < j → (ray t (tag 0)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (1) * (-t^4 - t^3 + 2*t^2 + 2*t) - (-t^3 - t^2) * (t^3 + t^2 - 2*t - 1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero (mul_ne_zero h.h2 h.h5) (pow_ne_zero 2 h.h1)) (pow_ne_zero 2 h.h3)) (by ring)
  · change (1) * (-t^2 - t) - (-t^3 - t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h1 h.h2) h.h3) (by ring)
  · change (1) * (-t^2) - (-t^3 - t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (pow_ne_zero 3 h.h2) (by ring)
  · change (1) * (t^2 + t) - (-t^3 - t^2) * (t^2 - t - 1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h2 (pow_ne_zero 2 h.h1)) (pow_ne_zero 2 h.h3)) (by ring)
  · change (1) * (1) - (-t^3 - t^2) * (0) ≠ (0 : K)
    exact nz (K := K) one_ne_zero (by ring)
  · change (1) * (-1) - (-t^3 - t^2) * (1) ≠ (0 : K)
    exact nz (K := K) h.h14 (by ring)
  · change (1) * (-t - 1) - (-t^3 - t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h1 (pow_ne_zero 2 h.h3)) (by ring)
  · change (1) * (-t^4 + 2*t^2 + t) - (-t^3 - t^2) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h2 (pow_ne_zero 2 h.h1)) (pow_ne_zero 2 h.h3)) (by ring)
  · change (1) * (0) - (-t^3 - t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h3 (pow_ne_zero 2 h.h2)) (by ring)
  · change (1) * (1 - t^2) - (-t^3 - t^2) * (t) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h3 h.h16) (by ring)
  · change (1) * (-t) - (-t^3 - t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h2 h.h11) (by ring)
  · change (1) * (t + 1) - (-t^3 - t^2) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (pow_ne_zero 2 h.h1) (pow_ne_zero 3 h.h3)) (by ring)

private theorem det1 (h : Good t) : ∀ j : Fin 13, 1 < j → (ray t (tag 1)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (t^3 + t^2 - 2*t - 1) * (-t^2 - t) - (-t^4 - t^3 + 2*t^2 + 2*t) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h.h1 h.h2) h.h3) h.h11)) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (-t^2) - (-t^4 - t^3 + 2*t^2 + 2*t) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h2 h.h22)) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (t^2 + t) - (-t^4 - t^3 + 2*t^2 + 2*t) * (t^2 - t - 1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h2 (pow_ne_zero 2 h.h1)) (pow_ne_zero 3 h.h3)) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (1) - (-t^4 - t^3 + 2*t^2 + 2*t) * (0) ≠ (0 : K)
    exact nz (K := K) h.h13 (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (-1) - (-t^4 - t^3 + 2*t^2 + 2*t) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h9 h.h11) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (-t - 1) - (-t^4 - t^3 + 2*t^2 + 2*t) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h1 (pow_ne_zero 2 h.h3))) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (-t^4 + 2*t^2 + t) - (-t^4 - t^3 + 2*t^2 + 2*t) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h.h2 (pow_ne_zero 2 h.h1)) (pow_ne_zero 2 h.h3)) h.h6)) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (0) - (-t^4 - t^3 + 2*t^2 + 2*t) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h2 h.h3) h.h7) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (1 - t^2) - (-t^4 - t^3 + 2*t^2 + 2*t) * (t) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h3 h.h9) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (-t) - (-t^4 - t^3 + 2*t^2 + 2*t) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
  · change (t^3 + t^2 - 2*t - 1) * (t + 1) - (-t^4 - t^3 + 2*t^2 + 2*t) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.h1) (pow_ne_zero 2 h.h3)) h.h11) (by ring)

private theorem det2 (h : Good t) : ∀ j : Fin 13, 2 < j → (ray t (tag 2)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (1) * (-t^2) - (-t^2 - t) * (1) ≠ (0 : K)
    exact nz (K := K) h.h2 (by ring)
  · change (1) * (t^2 + t) - (-t^2 - t) * (t^2 - t - 1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h1 h.h3) (pow_ne_zero 2 h.h2)) (by ring)
  · change (1) * (1) - (-t^2 - t) * (0) ≠ (0 : K)
    exact nz (K := K) one_ne_zero (by ring)
  · change (1) * (-1) - (-t^2 - t) * (1) ≠ (0 : K)
    exact nz (K := K) h.h11 (by ring)
  · change (1) * (-t - 1) - (-t^2 - t) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
  · change (1) * (-t^4 + 2*t^2 + t) - (-t^2 - t) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h1 h.h2) h.h3) (by ring)
  · change (1) * (0) - (-t^2 - t) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h2 h.h3) (by ring)
  · change (1) * (1 - t^2) - (-t^2 - t) * (t) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h3 h.h12) (by ring)
  · change (1) * (-t) - (-t^2 - t) * (1) ≠ (0 : K)
    exact nz (K := K) (pow_ne_zero 2 h.h2) (by ring)
  · change (1) * (t + 1) - (-t^2 - t) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h1 h.h3) h.h11) (by ring)

private theorem det3 (h : Good t) : ∀ j : Fin 13, 3 < j → (ray t (tag 3)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (1) * (t^2 + t) - (-t^2) * (t^2 - t - 1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h2 h.h17) (by ring)
  · change (1) * (1) - (-t^2) * (0) ≠ (0 : K)
    exact nz (K := K) one_ne_zero (by ring)
  · change (1) * (-1) - (-t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h1 h.h3) (by ring)
  · change (1) * (-t - 1) - (-t^2) * (1) ≠ (0 : K)
    exact nz (K := K) h.h9 (by ring)
  · change (1) * (-t^4 + 2*t^2 + t) - (-t^2) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) h.h2 (by ring)
  · change (1) * (0) - (-t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (pow_ne_zero 2 h.h2) (by ring)
  · change (1) * (1 - t^2) - (-t^2) * (t) ≠ (0 : K)
    exact nz (K := K) h.h17 (by ring)
  · change (1) * (-t) - (-t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h1 h.h2) (by ring)
  · change (1) * (t + 1) - (-t^2) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) h.h20 (by ring)

private theorem det4 (h : Good t) : ∀ j : Fin 13, 4 < j → (ray t (tag 4)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (t^2 - t - 1) * (1) - (t^2 + t) * (0) ≠ (0 : K)
    exact nz (K := K) h.h9 (by ring)
  · change (t^2 - t - 1) * (-1) - (t^2 + t) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h10) (by ring)
  · change (t^2 - t - 1) * (-t - 1) - (t^2 + t) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h1 (pow_ne_zero 2 h.h3))) (by ring)
  · change (t^2 - t - 1) * (-t^4 + 2*t^2 + t) - (t^2 + t) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h.h2 (pow_ne_zero 2 h.h3)) (pow_ne_zero 3 h.h1))) (by ring)
  · change (t^2 - t - 1) * (0) - (t^2 + t) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h2 h.h3)) (by ring)
  · change (t^2 - t - 1) * (1 - t^2) - (t^2 + t) * (t) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h3 h.h17)) (by ring)
  · change (t^2 - t - 1) * (-t) - (t^2 + t) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (pow_ne_zero 3 h.h2)) (by ring)
  · change (t^2 - t - 1) * (t + 1) - (t^2 + t) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h.h1) (pow_ne_zero 2 h.h3))) (by ring)

private theorem det5 (h : Good t) : ∀ j : Fin 13, 5 < j → (ray t (tag 5)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (0) * (-1) - (1) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
  · change (0) * (-t - 1) - (1) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
  · change (0) * (-t^4 + 2*t^2 + t) - (1) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h7) (by ring)
  · change (0) * (0) - (1) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
  · change (0) * (1 - t^2) - (1) * (t) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
  · change (0) * (-t) - (1) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
  · change (0) * (t + 1) - (1) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h7) (by ring)

private theorem det6 (h : Good t) : ∀ j : Fin 13, 6 < j → (ray t (tag 6)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (1) * (-t - 1) - (-1) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
  · change (1) * (-t^4 + 2*t^2 + t) - (-1) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h21) (by ring)
  · change (1) * (0) - (-1) * (1) ≠ (0 : K)
    exact nz (K := K) one_ne_zero (by ring)
  · change (1) * (1 - t^2) - (-1) * (t) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h9) (by ring)
  · change (1) * (-t) - (-1) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h1) (by ring)
  · change (1) * (t + 1) - (-1) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) h.h11 (by ring)

private theorem det7 (h : Good t) : ∀ j : Fin 13, 7 < j → (ray t (tag 7)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (1) * (-t^4 + 2*t^2 + t) - (-t - 1) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h.h0 h.h1) (pow_ne_zero 2 h.h3))) (by ring)
  · change (1) * (0) - (-t - 1) * (1) ≠ (0 : K)
    exact nz (K := K) h.h3 (by ring)
  · change (1) * (1 - t^2) - (-t - 1) * (t) ≠ (0 : K)
    exact nz (K := K) h.h3 (by ring)
  · change (1) * (-t) - (-t - 1) * (1) ≠ (0 : K)
    exact nz (K := K) one_ne_zero (by ring)
  · change (1) * (t + 1) - (-t - 1) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h1 (pow_ne_zero 2 h.h3)) (by ring)

private theorem det8 (h : Good t) : ∀ j : Fin 13, 8 < j → (ray t (tag 8)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (t^2 - 2) * (0) - (-t^4 + 2*t^2 + t) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero h.h2 h.h3) h.h9) (by ring)
  · change (t^2 - 2) * (1 - t^2) - (-t^4 + 2*t^2 + t) * (t) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h3 h.h19) (by ring)
  · change (t^2 - 2) * (-t) - (-t^4 + 2*t^2 + t) * (1) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h2 h.h15) (by ring)
  · change (t^2 - 2) * (t + 1) - (-t^4 + 2*t^2 + t) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.h1) (pow_ne_zero 2 h.h3)) h.h7) (by ring)

private theorem det9 (h : Good t) : ∀ j : Fin 13, 9 < j → (ray t (tag 9)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (1) * (1 - t^2) - (0) * (t) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr (mul_ne_zero h.h1 h.h3)) (by ring)
  · change (1) * (-t) - (0) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr h.h2) (by ring)
  · change (1) * (t + 1) - (0) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) h.h3 (by ring)

private theorem det10 (h : Good t) : ∀ j : Fin 13, 10 < j → (ray t (tag 10)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (t) * (-t) - (1 - t^2) * (1) ≠ (0 : K)
    exact nz (K := K) (neg_ne_zero.mpr one_ne_zero) (by ring)
  · change (t) * (t + 1) - (1 - t^2) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) (mul_ne_zero h.h3 h.h18) (by ring)

private theorem det11 (h : Good t) : ∀ j : Fin 13, 11 < j → (ray t (tag 11)).det (ray t (tag j)) ≠ 0 := by
  intro j lt
  fin_cases j <;> try exact False.elim ((by decide : ¬ _) lt)
  · change (1) * (t + 1) - (-t) * (t^2 - 2) ≠ (0 : K)
    exact nz (K := K) h.h16 (by ring)

private theorem det (h : Good t) : ∀ i j : Fin 13, i < j → (ray t (tag i)).det (ray t (tag j)) ≠ 0 := by
  intro i
  fin_cases i
  · exact det0 h
  · exact det1 h
  · exact det2 h
  · exact det3 h
  · exact det4 h
  · exact det5 h
  · exact det6 h
  · exact det7 h
  · exact det8 h
  · exact det9 h
  · exact det10 h
  · exact det11 h
  · intro j lt
    exact False.elim ((by decide : ∀ j : Fin 13, ¬ 12 < j) j lt)

theorem large (K : Type*) [Field K] [Fintype K] (hq : 55 ≤ Fintype.card K) :
    HasArray (Fintype.card K ^ 2 + 4) (Fintype.card K * (Fintype.card K ^ 2 - 1) + 13) := by
  obtain ⟨t,h⟩ := choose hq
  exact rational_family_bound opt4 (pt t) (ray t) line tag (by omega) (by omega)
    (den h) (live h) (pair h) (det h) (by decide)

end R4
end

end PA
