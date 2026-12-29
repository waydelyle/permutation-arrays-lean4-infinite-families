module

public import PermArrays.FiniteFields

@[expose] public section
open Polynomial Function
namespace PA.Extension
variable {K : Type*} [Field K]

/-- Coefficients in ascending order. Lists give a transparent kernel computation. -/
noncomputable def poly : List K → K[X]
  | [] => 0
  | a::s => C a + X * poly s

def plus : List K → List K → List K
  | [], t => t
  | a::s, [] => a::s
  | a::s, b::t => (a+b)::plus s t

def times : List K → List K → List K
  | [], _ => []
  | a::s, t => plus (t.map (a * ·)) (0::times s t)

lemma poly_plus (s t : List K) : poly (plus s t) = poly s + poly t := by
  induction s generalizing t with
  | nil => simp [plus,poly]
  | cons a s ih =>
    cases t with
    | nil => simp [plus,poly]
    | cons b t => rw [plus,poly,poly,poly,ih,map_add]; ring

lemma poly_scale (a : K) (t : List K) : poly (t.map (a * ·)) = C a * poly t := by
  induction t with
  | nil => simp [poly]
  | cons b t ih => rw [List.map_cons,poly,poly,map_mul,ih]; ring

lemma poly_times (s t : List K) : poly (times s t) = poly s * poly t := by
  induction s with
  | nil => simp [times,poly]
  | cons a s ih => rw [times,poly_plus,poly_scale,poly,poly,ih,map_zero]; ring

lemma poly_inj {s t : List K} (len : s.length = t.length) (eq : poly s = poly t) : s = t := by
  induction s generalizing t with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a s ih =>
    cases t with
    | nil => simp at len
    | cons b t =>
      rw [poly,poly] at eq
      have ab := congrArg (Polynomial.eval 0) eq
      simp at ab
      subst b
      have st := mul_left_cancel₀ X_ne_zero (add_left_cancel eq)
      exact congrArg (List.cons a) (ih (by simpa using len) st)

lemma poly_deg (s : List K) : (poly s).natDegree ≤ s.length - 1 := by
  induction s with
  | nil => simp [poly]
  | cons a s ih =>
    cases s with
    | nil => simp [poly]
    | cons b t =>
      rw [poly]
      apply (natDegree_add_le _ _).trans
      refine max_le (by simp) (natDegree_mul_le.trans ?_)
      rw [natDegree_X]
      simp only [List.length_cons] at ih ⊢
      omega

lemma poly_zero (k : ℕ) : poly (List.replicate k (0 : K)) = 0 := by
  induction k with
  | zero => simp [poly]
  | succ k ih => simp [List.replicate_succ,poly,ih]

lemma read_eq {f : K[X]} {s t : List K} (lo : 0 < f.natDegree)
    (hs : s.length = f.natDegree) (ht : t.length = f.natDegree)
    (eq : AdjoinRoot.mk f (poly s) = AdjoinRoot.mk f (poly t)) : s = t := by
  apply poly_inj (hs.trans ht.symm)
  by_contra ne
  have lb := natDegree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp eq) (sub_ne_zero.mpr ne)
  have ub := (natDegree_sub_le (poly s) (poly t)).trans (max_le_max (poly_deg s) (poly_deg t))
  omega

/-- The quotient vector witnesses an exact polynomial identity before reduction. -/
abbrev Check (f a c d e b q : List K) :=
  plus (times a d) e = plus (plus (times a c) b) (times f q)

lemma checked {f a c d e b q : List K} (ok : Check f a c d e b q) :
    AdjoinRoot.mk (poly f) (poly a) *
      (AdjoinRoot.mk (poly f) (poly d) - AdjoinRoot.mk (poly f) (poly c)) =
      AdjoinRoot.mk (poly f) (poly b) - AdjoinRoot.mk (poly f) (poly e) := by
  have he := congrArg (fun v => AdjoinRoot.mk (poly f) (poly v)) ok
  simp only [poly_plus, poly_times, map_mul, map_add, AdjoinRoot.mk_self, zero_mul, add_zero] at he
  linear_combination he

variable {p k r : ℕ} [Fact p.Prime]
abbrev Table (k : ℕ) (s : Fin 13 → List (ZMod p)) :=
  (∀ i, (s i).length = k) ∧ UniqueTable s

theorem table (s : Plan r 13) (f : List (ZMod p))
    (irr : Irreducible (poly f)) (deg : (poly f).natDegree = k)
    (lo : 0 < k) (size : 3*r ≤ p^k)
    (a c e : Fin 13 → List (ZMod p)) (q : Fin 13 → Fin 13 → List (ZMod p))
    (ha : Table k a) (hc : Table k c) (he : Table k e)
    (nz : ∀ i, a i ≠ List.replicate k 0)
    (edge : ∀ i, ∀ j ∈ s.out i, Check f (a i) (c i) (c j) (e i) (e j) (q i j)) :
    HasArray ((p^k) ^ 2 + r) (p^k * ((p^k) ^ 2 - 1) + 13) := by
  classical
  let : Fact (Irreducible (poly f)) := ⟨irr⟩
  let : Module.Finite (ZMod p) (AdjoinRoot (poly f)) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis irr.ne_zero).basis
  let : Finite (AdjoinRoot (poly f)) := Module.finite_of_finite (ZMod p)
  let : Fintype (AdjoinRoot (poly f)) := Fintype.ofFinite _
  have card := adjoinRoot_card (poly f)
  rw [deg] at card
  let read (v : List (ZMod p)) := AdjoinRoot.mk (poly f) (poly v)
  have inj {v : Fin 13 → List (ZMod p)} (hv : Table k v) : Injective (fun i => read (v i)) :=
    fun i j eq => hv.2 i j (read_eq (by omega) ((hv.1 i).trans deg.symm) ((hv.1 j).trans deg.symm) eq)
  rw [← card]
  apply s.bound (by omega) _ _ _ (inj ha) (inj hc) (inj he)
  intro i j h
  refine ⟨?_, checked (edge i j h)⟩
  intro eq
  apply nz i
  apply read_eq (f := poly f) (by omega) ((ha.1 i).trans deg.symm) (by simp [deg])
  rw [poly_zero,map_zero]
  exact eq

end PA.Extension
