module

public import PermArrays.Directed
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FinCases

@[expose] public section
open Polynomial Function Finset
noncomputable section
namespace PA.Rational
variable {K : Type*} [Field K] {n m r l : ℕ}

/-- A predicate holds away from the zeros of one nonzero polynomial. -/
def Avoid (K : Type*) [Field K] (n : ℕ) (P : K → Prop) :=
  ∃ f : K[X], f ≠ 0 ∧ f.natDegree ≤ n ∧ ∀ t, f.eval t ≠ 0 → P t

lemma Avoid.and {P Q : K → Prop} (hp : Avoid K n P) (hq : Avoid K m Q) :
    Avoid K (n+m) (fun t => P t ∧ Q t) := by
  obtain ⟨p,p0,dp,hp⟩ := hp
  obtain ⟨q,q0,dq,hq⟩ := hq
  refine ⟨p*q,mul_ne_zero p0 q0,natDegree_mul_le.trans (Nat.add_le_add dp dq),?_⟩
  intro t h
  rw [eval_mul, mul_ne_zero_iff] at h
  exact ⟨hp t h.1, hq t h.2⟩

lemma Avoid.exists_point [Fintype K] {P : K → Prop} (hp : Avoid K n P)
    (size : n < Fintype.card K) : ∃ t, P t := by
  classical
  obtain ⟨p,p0,dp,hp⟩ := hp
  have lt : p.roots.toFinset.card < (univ : Finset K).card := by
    rw [card_univ]
    exact lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans dp)) size
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨t,hp t (fun h => ht (Multiset.mem_toFinset.mpr ((mem_roots p0).mpr h)))⟩

structure Point (K : Type*) where
  x : K
  y : K
  z : K

structure Dir (K : Type*) where
  x : K
  y : K

def Dir.live (d : Dir K) := d.x ≠ 0 ∨ d.y ≠ 0
def Dir.det (u v : Dir K) := u.x*v.y - u.y*v.x
def Dir.proj (u : Dir K) (a : K) := u.x + a*u.y
def Point.proj (p : Point K) (a : K) := (p.x + a*p.y) / p.z

/-- The cleared difference is a nonzero multiple of the given direction. -/
def Along (p q : Point K) (d : Dir K) : Prop :=
  ∃ g : K, g ≠ 0 ∧ q.x*p.z - p.x*q.z = g*d.x ∧ q.y*p.z - p.y*q.z = g*d.y

lemma Along.symm {p q : Point K} {d : Dir K} (h : Along p q d) : Along q p d := by
  obtain ⟨g,hg,hx,hy⟩ := h
  exact ⟨-g,neg_ne_zero.mpr hg,by rw [neg_mul, ← hx, neg_sub],
    by rw [neg_mul, ← hy, neg_sub]⟩

lemma Along.diff {p q : Point K} {d : Dir K} (h : Along p q d)
    (hp : p.z ≠ 0) (hq : q.z ≠ 0) :
    ∃ k : K, k ≠ 0 ∧ ∀ a, q.proj a - p.proj a = k*d.proj a := by
  obtain ⟨g,hg,hx,hy⟩ := h
  refine ⟨g/(q.z*p.z), div_ne_zero hg (mul_ne_zero hq hp), ?_⟩
  intro a
  unfold Point.proj Dir.proj
  rw [div_sub_div _ _ hq hp, div_mul_eq_mul_div]
  congr 1
  linear_combination hx + a * hy

lemma projections [Fintype K] (D : Fin l → Dir K) (live : ∀ i, (D i).live)
    (size : l + 1 < Fintype.card K) :
    ∃ a b : K, a ≠ b ∧ (∀ i, (D i).proj a ≠ 0) ∧ (∀ i, (D i).proj b ≠ 0) := by
  classical
  let bad := univ.image (fun i => -(D i).x / (D i).y)
  have bound : bad.card ≤ l := card_image_le.trans (by simp)
  have ok {a : K} (ha : a ∉ bad) (i) : (D i).proj a ≠ 0 := by
    intro h
    unfold Dir.proj at h
    by_cases hy : (D i).y = 0
    · rw [hy,mul_zero,add_zero] at h
      exact (live i).elim (fun ne => ne h) (fun ne => ne hy)
    exact ha (mem_image.mpr ⟨i,mem_univ _,(div_eq_iff hy).mpr (by linear_combination -h)⟩)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (univ : Finset K).card by rw [card_univ]; omega)
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a bad).card < (univ : Finset K).card by
      rw [card_univ, card_insert_of_notMem ha]; omega)
  rw [mem_insert, not_or] at hb
  exact ⟨a,b,Ne.symm hb.1,ok ha,ok hb.2⟩

lemma distinct_slopes {u v : Dir K} {a b : K} (ab : a ≠ b)
    (hu : u.proj a ≠ 0) (hv : v.proj a ≠ 0) (hd : u.det v ≠ 0) :
    u.proj b / u.proj a ≠ v.proj b / v.proj a := by
  intro h
  have he := (div_eq_div_iff hu hv).mp h
  apply mul_ne_zero (sub_ne_zero.mpr ab) hd
  unfold Dir.det
  unfold Dir.proj at he
  linear_combination he

/-- Project homogeneous points twice. The quotient of the two projected
directions is constant on each outgoing pencil of secants. -/
theorem rational_family_bound [Fintype K] (s : Plan r m) (P : Fin m → Point K)
    (D : Fin l → Dir K) (line : Fin m → Fin m → Fin l) (tag : Fin m → Fin l)
    (size : 3*r ≤ Fintype.card K) (room : l+1 < Fintype.card K)
    (den : ∀ i, (P i).z ≠ 0) (live : ∀ i, (D i).live)
    (pairs : ∀ i j, i < j → Along (P i) (P j) (D (line i j)))
    (distinct : ∀ i j, i < j → (D (tag i)).det (D (tag j)) ≠ 0)
    (inc : ∀ i, ∀ j ∈ s.out i, i ≠ j ∧ line (min i j) (max i j) = tag i) :
    HasArray (Fintype.card K ^ 2 + r) (Fintype.card K * (Fintype.card K ^ 2 - 1) + m) := by
  obtain ⟨a,b,ab,ha,hb⟩ := projections D live room
  have along (i j) (ne : i ≠ j) : Along (P i) (P j) (D (line (min i j) (max i j))) := by
    rcases lt_or_gt_of_ne ne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact pairs i j h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact (pairs j i h).symm
  have inj (t : K) (ht : ∀ i, (D i).proj t ≠ 0) : Injective (fun i => (P i).proj t) := by
    intro i j eq
    by_contra ne
    obtain ⟨k,hk,h⟩ := (along i j ne).diff (den i) (den j)
    exact mul_ne_zero hk (ht _) ((h t).symm.trans (sub_eq_zero.mpr eq.symm))
  let slope (i) := (D (tag i)).proj b / (D (tag i)).proj a
  apply s.bound size slope _ _ _ (inj a ha) (inj b hb)
  · intro i j h
    obtain ⟨ne,he⟩ := inc i j h
    have H := along i j ne
    rw [he] at H
    obtain ⟨k,_,hk⟩ := H.diff (den i) (den j)
    refine ⟨div_ne_zero (hb _) (ha _), ?_⟩
    rw [hk, hk, mul_left_comm, div_mul_cancel₀ _ (ha _)]
  · intro i j h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (distinct_slopes ab (ha _) (ha _) (distinct i j lt) h)
    · exact eq
    · exact False.elim (distinct_slopes ab (ha _) (ha _) (distinct j i gt) h.symm)

end PA.Rational
