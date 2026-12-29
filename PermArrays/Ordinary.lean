module

public import PermArrays.Defs

@[expose] public section

open Function Finset Sum
open scoped Classical
noncomputable section
namespace PA

abbrev V (F : Type*) := F × F

variable {F : Type*} [Field F] {r : ℕ}

def ray (u t : F) : V F := (u * t, t)
def hor (t : F) : V F := (t, 0)

@[simp] lemma ray_zero (u : F) : ray u 0 = 0 := by simp [ray]
lemma ray_sub (u t s : F) : ray u t - ray u s = ray u (t-s) := by
  simp [ray, mul_sub, Prod.mk_sub_mk]
lemma hor_sub (t s : F) : hor t - hor s = hor (t-s) := by simp [hor, Prod.mk_sub_mk]

lemma ray_unique {u v t s : F} (h : ray u t = ray v s) (hn : ray u t ≠ 0) : u = v := by
  obtain ⟨he, rfl⟩ := Prod.mk.inj h
  exact mul_right_cancel₀ (fun hz : t = 0 => hn (by rw [hz, ray_zero])) he

lemma pencil_unique {a b u t s : F} (h : hor a + ray u t = hor b + ray u s) :
    a = b := by
  simp [hor, ray, Prod.mk_add_mk] at h
  exact add_right_cancel (h.2 ▸ h.1 : a + u*s = b + u*s)

/-- The directions and additive maps needed for all ordinary and recovered rows. -/
structure Geometry (F : Type*) [Field F] (r : ℕ) where
  A : F → V F →+ V F
  nonsing : ∀ i, Injective (A i)
  separate : ∀ ⦃i j⦄, i ≠ j → ∀ x, A i x = A j x → x = 0
  P : Fin r ↪ F
  Q : Fin r ↪ F
  transverse : ∀ i h k t s, A i (ray (P h) t) = ray (Q k) s → t = 0 ∧ s = 0

section Companion

/-- The collision at 0 and 1 forces a missing value in every characteristic. -/
lemma missing [Fintype F] : ∃ B : F, ∀ t : F, t*t - t ≠ B := by
  by_contra! h
  have hs : Surjective (fun t : F => t*t - t) := h
  exact zero_ne_one (Finite.injective_iff_surjective.mpr hs (a₁ := 0) (a₂ := 1) (by simp))

def mat (B i : F) : V F →+ V F where
  toFun x := if i = 0 then (B*x.2, x.1+x.2) else (i*x.1, i*x.2)
  map_zero' := by simp 
  map_add' x y := by
    split <;> simp [*, Prod.mk_add_mk, mul_add]; ring

lemma noEigen {B : F} (hb : ∀ t, t*t - t ≠ B) {i : F} {x : V F}
    (h : (B*x.2, x.1+x.2) = (i*x.1, i*x.2)) : x = 0 := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have hy : x.2 = 0 := by
    by_contra ne
    apply hb i
    apply mul_right_cancel₀ ne
    linear_combination -h1 - i*h2
  rw [hy, add_zero, mul_zero] at h2
  exact Prod.ext h2 hy

lemma mat_inj {B : F} (hb : ∀ t, t*t - t ≠ B) (i : F) : Injective (mat B i) := by
  intro x y h
  have hz : mat B i (x-y) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  by_cases hi : i = 0
  · apply noEigen hb (i := 0)
    simpa [mat, hi] using hz
  · simp [mat, hi] at hz
    exact Prod.ext hz.1 hz.2

lemma mat_sep {B : F} (hb : ∀ t, t*t - t ≠ B) {i j : F} (ne : i ≠ j)
    (x : V F) (h : mat B i x = mat B j x) : x = 0 := by
  by_cases hi : i = 0
  · have hj : j ≠ 0 := hi ▸ Ne.symm ne
    apply noEigen hb (i := j)
    simpa [mat, hi, hj] using h
  by_cases hj : j = 0
  · apply noEigen hb (i := i)
    simpa [mat, hi, hj] using h.symm
  simp [mat, hi, hj] at h
  exact Prod.ext (h.1.resolve_left ne) (h.2.resolve_left ne)

lemma transverse_mat {B i p q t s : F} (hp : q ≠ p) (ht : q ≠ B / (p+1))
    (hi : Injective (mat B i)) (h : mat B i (ray p t) = ray q s) : t = 0 ∧ s = 0 := by
  by_cases hs : s = 0
  · rw [hs, ray_zero, ← map_zero (mat B i)] at h
    exact ⟨congrArg Prod.snd (hi h), hs⟩
  exfalso
  by_cases hz : i = 0
  · simp [mat, hz, ray] at h
    have he : (p+1)*t = s := by rw [add_mul, one_mul, h.2]
    have hn := mt (fun e : (p+1)*t = 0 => he.symm.trans e) hs
    apply ht
    apply (eq_div_iff (left_ne_zero_of_mul hn)).mpr
    apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
    rw [mul_assoc, he, h.1]
  · simp [mat, hz, ray] at h
    apply hp
    apply mul_right_cancel₀ hs
    rw [← h.1, ← h.2]
    ring

lemma geometry_exists [Fintype F] (size : 3*r ≤ Fintype.card F) :
    ∃ g : Geometry F r, ∀ i, i ≠ 0 → ∀ t, g.A i (hor t) = hor (i*t) := by
  obtain ⟨B,hb⟩ := missing (F := F)
  obtain ⟨p⟩ : Nonempty (Fin r ↪ F) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let bad := univ.image p ∪ univ.image (fun h => B / (p h + 1))
  have bound : bad.card ≤ r+r :=
    (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
  have room : Fintype.card (Fin r) ≤ Fintype.card ↥(badᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_compl]
    omega
  obtain ⟨q⟩ := Embedding.nonempty_of_card_le room
  let Q := q.trans (Embedding.subtype (· ∈ badᶜ))
  refine ⟨⟨mat B, mat_inj hb, fun _ _ => mat_sep hb, p, Q, ?_⟩, ?_⟩
  · intro i h k t s
    have hn : Q k ∉ bad := mem_compl.mp (q k).property
    apply transverse_mat _ _ (mat_inj hb i)
    · exact fun he => hn (mem_union_left _ (mem_image.mpr ⟨h, mem_univ _, he.symm⟩))
    · exact fun he => hn (mem_union_right _ (mem_image.mpr ⟨h, mem_univ _, he.symm⟩))
  · intro i hi t
    simp [mat, hor, hi]

end Companion

structure Frame (F : Type*) [Field F] (r : ℕ) extends Geometry F r where
  c : Equiv.Perm F
  e : Equiv.Perm F

namespace Frame
variable (g : Frame F r)

def base (i : F) (b x : V F) : V F := hor (g.e i) + (g.A i (x - hor (g.c i)) + b)

lemma base_inj (i : F) (b : V F) : Injective (g.base i b) := by
  intro x y h
  exact sub_left_inj.mp (g.nonsing i (add_right_cancel (add_left_cancel h)))

lemma base_unique {i j : F} (ne : i ≠ j) (b d : V F) :
    AtMostOne (g.base i b) (g.base j d) := by
  intro x y hx hy
  have sub (k : F) (a : V F) :
      g.base k a x - g.base k a y = g.A k (x-y) := by
    simp [base, ← map_sub]
  exact sub_eq_zero.mp (g.separate ne (x-y) (by rw [← sub i b, ← sub j d, hx, hy]))

/-- The old edge cut at letter h lies on both specified pencils. -/
def Hit (i : F) (b : V F) (h : Fin r) (x : V F) : Prop :=
  (∃ t, x = hor (g.c i) + ray (g.P h) t) ∧
  (∃ s, g.base i b x = hor (g.e i) + ray (g.Q h) s)

lemma hit_center (i : F) (h : Fin r) : g.Hit i 0 h (hor (g.c i)) :=
  ⟨⟨0, by simp⟩, ⟨0, by simp [base]⟩⟩

lemma hit_exists [Fintype F] (i : F) (b : V F) (h : Fin r) : ∃ x, g.Hit i b h x := by
  let f : V F → V F := fun z => ray (g.Q h) z.2 - g.A i (ray (g.P h) z.1)
  have inj : Injective f := by
    intro x y he
    have hh : g.A i (ray (g.P h) x.1) - g.A i (ray (g.P h) y.1) =
        ray (g.Q h) x.2 - ray (g.Q h) y.2 := by
      unfold f at he
      rw [sub_eq_sub_iff_add_eq_add] at he ⊢
      exact (add_comm _ _).trans he.symm
    rw [← map_sub, ray_sub, ray_sub] at hh
    obtain ⟨a,b'⟩ := g.transverse i h h _ _ hh
    exact Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b')
  obtain ⟨⟨t,s⟩,he⟩ := Finite.surjective_of_injective inj b
  refine ⟨_, ⟨t,rfl⟩, s, ?_⟩
  change ray (g.Q h) s - g.A i (ray (g.P h) t) = b at he
  simp [base, ← he]

lemma hit_distinct {i : F} {b : V F} (ne : b ≠ 0) {h k : Fin r} {x : V F}
    (a : g.Hit i b h x) (d : g.Hit i b k x) : h = k := by
  obtain ⟨⟨t,ht⟩, s,hs⟩ := a
  obtain ⟨⟨t',ht'⟩, s',hs'⟩ := d
  by_cases hz : ray (g.P h) t = 0
  · apply g.Q.injective
    apply ray_unique (add_left_cancel (hs.symm.trans hs'))
    intro hy
    rw [hz, add_zero] at ht
    simp [base, ht, hy, ne] at hs
  · exact g.P.injective (ray_unique (add_left_cancel (ht.symm.trans ht')) hz)

abbrev Letter (F : Type*) (r : ℕ) := V F ⊕ Fin r

/-- Interface shared by full insertion and single exchanges. -/
structure Cut (i : F) (b : V F) where
  row : Equiv.Perm (Letter F r)
  old : ∀ {x y}, row (inl x) = inl y → g.base i b x = y
  enter : ∀ {x h}, row (inl x) = inr h → g.Hit i b h x
  leave : ∀ {h y}, row (inr h) = inl y → ∃ x, g.Hit i b h x ∧ g.base i b x = y

section Insertion

variable {X J : Type*} (f : X → X) (p : J → X)

def insertAll : X ⊕ J → X ⊕ J
  | inl x => if h : ∃ j, p j = x then inr h.choose else inl (f x)
  | inr j => inl (f (p j))

lemma insert_old {x y} (h : insertAll f p (inl x) = inl y) :
    f x = y ∧ ∀ j, p j ≠ x := by
  simp only [insertAll] at h
  split at h <;> simp_all

lemma insert_enter {x j} (h : insertAll f p (inl x) = inr j) : p j = x := by
  simp only [insertAll] at h
  split at h
  · rename_i he
    rw [← Sum.inr.inj h]
    exact he.choose_spec
  · contradiction

lemma insert_injective (hf : Injective f) (hp : Injective p) : Injective (insertAll f p) := by
  rintro (x|j) (y|k) he
  · cases hv : insertAll f p (inl y) with
    | inl z => exact congrArg inl (hf ((insert_old f p (he.trans hv)).1.trans
        (insert_old f p hv).1.symm))
    | inr z => exact congrArg inl ((insert_enter f p (he.trans hv)).symm.trans
        (insert_enter f p hv))
  · exact False.elim ((insert_old f p (y := f (p k)) he).2 k
      (hf (insert_old f p (y := f (p k)) he).1).symm)
  · exact False.elim ((insert_old f p (y := f (p j)) he.symm).2 j
      (hf (insert_old f p (y := f (p j)) he.symm).1).symm)
  · exact congrArg inr (hp (hf (Sum.inl.inj he)))

end Insertion

lemma ordinary [Fintype F] (i : F) (b : V F) (ne : b ≠ 0) :
    ∃ a : g.Cut i b, ∀ h k, a.row (inr h) ≠ inr k := by
  choose p hp using g.hit_exists i b
  have inj : Injective p := fun h k he => g.hit_distinct ne (hp h) (he.symm ▸ hp k)
  have hi := insert_injective _ p (g.base_inj i b) inj
  let f := Equiv.ofBijective _ ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨⟨f, fun he => (insert_old (g.base i b) p he).1, ?_, ?_⟩, ?_⟩
  · intro x h he
    rw [← insert_enter (g.base i b) p he]
    exact hp h
  · intro h y he
    exact ⟨_, hp h, Sum.inl.inj he⟩
  · intro h k
    exact Sum.inl_ne_inr

variable {g} {i j : F} {b d : V F}

lemma enter_delta {x : V F} {h : Fin r} (a : g.Hit i b h x) (a' : g.Hit i d h x) :
    ∃ t, b-d = ray (g.Q h) t := by
  obtain ⟨s,hs⟩ := a.2
  obtain ⟨t,ht⟩ := a'.2
  refine ⟨s-t, ?_⟩
  rw [← ray_sub, ← add_left_cancel hs, ← add_left_cancel ht, add_sub_add_left_eq_sub]

lemma leave_delta {x y : V F} {h : Fin r} (a : g.Hit i b h x) (a' : g.Hit i d h y)
    (he : g.base i b x = g.base i d y) : ∃ t, b-d = g.A i (ray (g.P h) t) := by
  obtain ⟨s,rfl⟩ := a.1
  obtain ⟨t,rfl⟩ := a'.1
  refine ⟨t-s, ?_⟩
  simp only [base, add_sub_cancel_left, add_right_inj] at he
  rw [← ray_sub, map_sub, sub_eq_sub_iff_add_eq_add, add_comm b]
  exact he

lemma same_agree (a : g.Cut i b) (a' : g.Cut i d) (ne : b ≠ d)
    (full : ∀ h k, a.row (inr h) ≠ inr k) {z : Letter F r} (he : a.row z = a'.row z) :
    (∃ h t, a.row z = inr h ∧ b-d = ray (g.Q h) t) ∨
    (∃ h t, z = inr h ∧ b-d = g.A i (ray (g.P h) t)) := by
  cases z with
  | inl x =>
    cases hv : a'.row (inl x) with
    | inl y =>
      have := (a.old (he.trans hv)).trans (a'.old hv).symm
      exact False.elim (ne (add_left_cancel (add_left_cancel this)))
    | inr h =>
      obtain ⟨t,ht⟩ := enter_delta (a.enter (he.trans hv)) (a'.enter hv)
      exact Or.inl ⟨h,t,he.trans hv,ht⟩
  | inr h =>
    cases hv : a'.row (inr h) with
    | inr k => exact False.elim (full h k (he.trans hv))
    | inl y =>
      obtain ⟨x,hx,ex⟩ := a.leave (he.trans hv)
      obtain ⟨w,hw,ew⟩ := a'.leave hv
      obtain ⟨t,ht⟩ := leave_delta hx hw (ex.trans ew.symm)
      exact Or.inr ⟨h,t,rfl,ht⟩

lemma same_block (a : g.Cut i b) (a' : g.Cut i d) (ne : b ≠ d)
    (full : ∀ h k, a.row (inr h) ≠ inr k) : AtMostOne a.row a'.row := by
  have hn := sub_ne_zero.mpr ne
  have bad (h k : Fin r) (s t : F) (hs : b-d = g.A i (ray (g.P h) s))
      (ht : b-d = ray (g.Q k) t) : False := by
    have hz := (g.transverse i h k s t (hs.symm.trans ht)).2
    exact hn (by rw [ht, hz, ray_zero])
  intro x y hx hy
  rcases same_agree a a' ne full hx with ⟨h,s,ex,hs⟩ | ⟨h,s,ex,hs⟩ <;>
    rcases same_agree a a' ne full hy with ⟨k,t,ey,ht⟩ | ⟨k,t,ey,ht⟩
  · have hk := g.Q.injective (ray_unique (hs.symm.trans ht) (hs ▸ hn))
    exact a.row.injective (by rw [ex, ey, hk])
  · exact False.elim (bad k h t s ht hs)
  · exact False.elim (bad h k s t hs ht)
  · have hk := g.P.injective (ray_unique (g.nonsing i (hs.symm.trans ht))
      (fun hz => hn (by rw [hs, hz, map_zero])))
    rw [ex, ey, hk]

lemma other_agree (a : g.Cut i b) (a' : g.Cut j d) (ne : i ≠ j)
    {z : Letter F r} (he : a.row z = a'.row z) :
    (∃ x y, z = inl x ∧ a.row z = inl y ∧ g.base i b x = g.base j d x) ∨
    (∃ h k, z = inr h ∧ a.row z = inr k) := by
  cases z with
  | inl x =>
    cases hv : a'.row (inl x) with
    | inl y => exact Or.inl ⟨_,_,rfl,he.trans hv,(a.old (he.trans hv)).trans (a'.old hv).symm⟩
    | inr h =>
      obtain ⟨_,hx⟩ := (a.enter (he.trans hv)).1
      obtain ⟨_,hy⟩ := (a'.enter hv).1
      exact False.elim (ne (g.c.injective (pencil_unique (hx.symm.trans hy))))
  | inr h =>
    cases hv : a'.row (inr h) with
    | inr k => exact Or.inr ⟨_,_,rfl,he.trans hv⟩
    | inl y =>
      obtain ⟨_,⟨_,_,hx⟩,ex⟩ := a.leave (he.trans hv)
      obtain ⟨_,⟨_,_,hy⟩,ey⟩ := a'.leave hv
      exact False.elim (ne (g.e.injective (pencil_unique
        (hx.symm.trans (ex.trans (ey.symm.trans hy))))))

lemma ordinary_distance (a : g.Cut i b) (a' : g.Cut j d)
    (ne : i ≠ j ∨ b ≠ d) (full : ∀ h k, a.row (inr h) ≠ inr k) :
    AtMostOne a.row a'.row := by
  by_cases hij : i = j
  · subst j
    exact same_block a a' (ne.resolve_left (not_not.mpr rfl)) full
  have classify {z} (he : a.row z = a'.row z) :
      ∃ x, z = inl x ∧ g.base i b x = g.base j d x := by
    rcases other_agree a a' hij he with ⟨x,_,h,_,hh⟩ | ⟨h,k,rfl,hk⟩
    · exact ⟨x,h,hh⟩
    · exact False.elim (full h k hk)
  intro x y hx hy
  obtain ⟨u,rfl,hu⟩ := classify hx
  obtain ⟨v,rfl,hv⟩ := classify hy
  exact congrArg inl (g.base_unique hij b d hu hv)

end Frame
end PA
