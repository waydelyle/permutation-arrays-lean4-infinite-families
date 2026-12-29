module

public import PermArrays.Recovered

@[expose] public section

open Function Finset
open scoped Classical
namespace PA.Obstruction

variable {I X Y : Type*} (g : I → X → Y) (C : I → X)
def Hits (i j : I) := g i (C j) = g j (C j)

theorem noTriangle (hc : Injective C)
    (sep : ∀ i j, i ≠ j → AtMostOne (g i) (g j))
    {u v w : I} (uv : u ≠ v) (vw : v ≠ w)
    (a : Hits g C u v) (b : Hits g C u w) (c : Hits g C v w) : False :=
  vw (hc (sep u v uv a (Eq.trans b (Eq.symm c))))

theorem coverOfCoincidence {u v : I}
    (existsOld : ∃ x, g u x = g v x)
    (noRetained : ∀ x, x ≠ C u → x ≠ C v → g u x ≠ g v x) :
    Hits g C u v ∨ Hits g C v u := by
  obtain ⟨x,h⟩ := existsOld
  by_cases hu : x = C u
  · subst x
    exact Or.inr h.symm
  by_cases hv : x = C v
  · subst x
    exact Or.inl h
  exact False.elim (noRetained x hu hv h)

theorem cellCap (hc : Injective C)
    (sep : ∀ i j, i ≠ j → AtMostOne (g i) (g j))
    (S : Finset I)
    (cover : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Hits g C i j ∨ Hits g C j i) :
    S.card ≤ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · simp [h]
  let T := S.erase a
  have mem {u : I} (hu : u ∈ T) : u ≠ a ∧ u ∈ S := mem_erase.mp hu
  have ho : (T.filter (Hits g C a)).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨ti,ai⟩ := mem_filter.mp hi
    obtain ⟨tj,aj⟩ := mem_filter.mp hj
    by_contra ne
    rcases cover i (mem ti).2 j (mem tj).2 ne with ij | ji
    · exact noTriangle g C hc sep (mem ti).1.symm ne ai aj ij
    · exact noTriangle g C hc sep (mem tj).1.symm (Ne.symm ne) aj ai ji
  have hi : (T.filter fun i => ¬ Hits g C a i).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨ti,ni⟩ := mem_filter.mp hi
    obtain ⟨tj,nj⟩ := mem_filter.mp hj
    have ia := (cover a ha i (mem ti).2 (mem ti).1.symm).resolve_left ni
    have ja := (cover a ha j (mem tj).2 (mem tj).1.symm).resolve_left nj
    by_contra ne
    rcases cover i (mem ti).2 j (mem tj).2 ne with ij | ji
    · exact noTriangle g C hc sep ne (mem tj).1 ij ia ja
    · exact noTriangle g C hc sep (Ne.symm ne) (mem ti).1 ji ja ia
  have he : T.card + 1 = S.card := card_erase_add_one ha
  have := card_filter_add_card_filter_not (s := T) (Hits g C a)
  omega

theorem incidence {r : ℕ} [Fintype I] (hc : Injective C)
    (sep : ∀ i j, i ≠ j → AtMostOne (g i) (g j))
    (W : I → Finset (Fin r × Fin r))
    (size : ∀ i, (W i).card = r - 1)
    (cover : ∀ i j, i ≠ j → ∀ z ∈ W i, z ∈ W j → Hits g C i j ∨ Hits g C j i) :
    Fintype.card I * (r - 1) ≤ r * r * 3 := by
  classical
  have aux (z : Fin r × Fin r) :
      (∑ i : I, if z ∈ W i then 1 else 0 : ℕ) ≤ 3 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    apply cellCap g C hc sep
    intro i hi j hj ne
    exact cover i j ne z (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have total := sum_le_sum (s := univ) (fun z _ => aux z)
  rw [sum_comm] at total
  simpa [← sum_filter, size, Fintype.card_prod] using total

theorem pairCap [Fintype I] (hc : Injective C)
    (sep : ∀ i j, i ≠ j → AtMostOne (g i) (g j))
    (W : I → Finset (Fin 2 × Fin 2)) (size : ∀ i, (W i).card = 1)
    (cover : ∀ i j, i ≠ j → ∀ z ∈ W i, z ∈ W j → Hits g C i j ∨ Hits g C j i) :
    Fintype.card I ≤ 12 := by
  have := incidence g C hc sep W size cover
  omega

theorem tripleCap [Fintype I] (hc : Injective C)
    (sep : ∀ i j, i ≠ j → AtMostOne (g i) (g j))
    (W : I → Finset (Fin 3 × Fin 3)) (size : ∀ i, (W i).card = 2)
    (cover : ∀ i j, i ≠ j → ∀ z ∈ W i, z ∈ W j → Hits g C i j ∨ Hits g C j i) :
    Fintype.card I ≤ 13 := by
  have := incidence g C hc sep W size cover
  omega

theorem touchedCell (hc : Injective C) (B : X → Y)
    (sep : ∀ i, AtMostOne B (g i)) (S : Finset I)
    (cover : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Hits g C i j ∨ Hits g C j i)
    (hit : ∀ i ∈ S, B (C i) = g i (C i)) : S.card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  by_contra ne
  rcases cover i hi j hj ne with ij | ji
  · exact ne (hc (sep i (hit i hi) ((hit j hj).trans (Eq.symm ij))))
  · exact ne (hc (sep j ((hit i hi).trans (Eq.symm ji)) (hit j hj)))

theorem mixedPair {a b t : ℕ} (hb : 0 < b) (hB : 2*b ≤ t)
    (hU : a + 2*t ≤ 12) : a+b ≤ 9 := by omega

theorem mixedTriple {a b t : ℕ} (hb : 0 < b) (hB : 3*b ≤ 2*t)
    (hU : 2*a + 2*t ≤ 27) : a+b ≤ 12 := by omega

section FrameApplication
variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

theorem baseMeet (f : Frame F r) {i j : F} (hne : i ≠ j) :
    ∃ x, f.base i 0 x = f.base j 0 x := by
  let d (x : V F) := f.base i 0 x - f.base j 0 x
  have shift (x : V F) : f.base i 0 x = f.base j (d x) x := by
    unfold d Frame.base
    abel
  have inj : Injective d := by
    intro x y h
    exact f.base_unique hne 0 (d x) (shift x) (by rw [h]; exact shift y)
  obtain ⟨x,h⟩ := Finite.surjective_of_injective inj 0
  exact ⟨x,sub_eq_zero.mp h⟩

def cells (p : Pattern r) : Finset (Fin r × Fin r) :=
  (univ.erase p.hole).image (fun k => (k,p.π k))

theorem frameCap [Fintype I] (f : Frame F r) (a : I → F) (ha : Injective a)
    (p : I → Pattern r)
    (dist : ∀ i j, i ≠ j → AtMostOne (f.exchange (a i) (p i)) (f.exchange (a j) (p j))) :
    Fintype.card I * (r - 1) ≤ r * r * 3 := by
  let G (i : I) := f.base (a i) 0
  let D (i : I) := hor (f.c (a i))
  have hc : Injective D := by
    intro i j h
    exact ha (f.c.injective (congrArg Prod.fst h))
  apply incidence G D hc (fun _ _ h => f.base_unique (ha.ne h) 0 0) (fun i => cells (p i))
  · intro i
    unfold cells
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  intro i j h z hi hj
  apply coverOfCoincidence G D (baseMeet f (ha.ne h))
  intro x xi xj he
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨l,hl,hlk⟩ := mem_image.mp hj
  have lk : l = k := congrArg Prod.fst hlk
  subst l
  have hpi : (p j).π k = (p i).π k := congrArg Prod.snd hlk
  have eq1 : f.exchange (a i) (p i) (.inl x) = f.exchange (a j) (p j) (.inl x) := by
    rw [Frame.exchange_left, Frame.exchange_left, ite_eq_right xi, ite_eq_right xj]
    exact congrArg Sum.inl he
  have eq2 : f.exchange (a i) (p i) (.inr k) = f.exchange (a j) (p j) (.inr k) := by
    rw [Frame.exchange_right, Frame.exchange_right, ite_eq_right (mem_erase.mp hk).1,
        ite_eq_right (mem_erase.mp hl).1, hpi]
  exact Sum.inl_ne_inr (dist i j h eq1 eq2)

end FrameApplication
end PA.Obstruction
