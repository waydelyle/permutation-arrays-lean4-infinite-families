module

public import PermArrays.Ordinary

@[expose] public section

open Function Sum
open scoped Classical
noncomputable section
namespace PA

variable {F : Type*} [Field F] {r : ℕ} {I : Type*}

/-- A permutation of the new letters with one deleted cell. -/
structure Pattern (r : ℕ) where
  π : Equiv.Perm (Fin r)
  hole : Fin r

abbrev Shared (p q : Pattern r) (h : Fin r) : Prop :=
  h ≠ p.hole ∧ h ≠ q.hole ∧ p.π h = q.π h

abbrev OneShared (p q : Pattern r) : Prop :=
  ∀ h k, Shared p q h → Shared p q k → h = k

namespace Frame

variable (g : Frame F r)

def exchange [Fintype F] (i : F) (p : Pattern r) : Equiv.Perm (Letter F r) :=
  let hi := g.base_inj i 0
  (Equiv.swap (inl (hor (g.c i))) (inr p.hole)).trans
    (Equiv.sumCongr (Equiv.ofBijective _ ⟨hi, Finite.surjective_of_injective hi⟩) p.π)

variable [Fintype F]

lemma exchange_left (i : F) (p : Pattern r) (x : V F) :
    g.exchange i p (inl x) =
      if x = hor (g.c i) then inr (p.π p.hole) else inl (g.base i 0 x) := by
  by_cases hx : x = hor (g.c i) <;> simp [exchange, Equiv.swap_apply_def, hx]; rfl

lemma exchange_right (i : F) (p : Pattern r) (h : Fin r) :
    g.exchange i p (inr h) =
      if h = p.hole then inl (g.base i 0 (hor (g.c i))) else inr (p.π h) := by
  by_cases hh : h = p.hole <;> simp [exchange, Equiv.swap_apply_def, hh]; rfl

def recovered (i : F) (p : Pattern r) : g.Cut i 0 where
  row := g.exchange i p
  old := by
    intro x y h
    rw [exchange_left] at h
    split at h
    · contradiction
    exact Sum.inl.inj h
  enter := by
    intro x h he
    rw [exchange_left] at he
    split at he
    · rename_i hx
      rw [hx]
      exact g.hit_center i h
    contradiction
  leave := by
    intro h y he
    rw [exchange_right] at he
    split at he
    · exact ⟨_,g.hit_center i h,Sum.inl.inj he⟩
    contradiction

/-- A directed secant places the old coincidence at the second center. -/
def Edge (i j : F) : Prop :=
  g.A i (hor (g.c j - g.c i)) = hor (g.e j - g.e i)
omit [Fintype F] in

lemma edge_eq {i j : F} (h : g.Edge i j) :
    g.base i 0 (hor (g.c j)) = g.base j 0 (hor (g.c j)) := by
  unfold Edge at h
  unfold base
  rw [hor_sub, h, ← hor_sub]
  simp

variable {g} {i j : F} {p q : Pattern r}

lemma exchange_new {h k} (he : g.exchange i p (inr h) = inr k) :
    h ≠ p.hole ∧ p.π h = k := by
  rw [exchange_right] at he
  split at he
  · contradiction
  exact ⟨by assumption, Sum.inr.inj he⟩

lemma recovered_distance (ne : i ≠ j) (one : OneShared p q)
    (edge : ∀ h, Shared p q h → g.Edge i j ∨ g.Edge j i) :
    AtMostOne (g.recovered i p).row (g.recovered j q).row := by
  by_cases hs : ∃ h, Shared p q h
  · obtain ⟨h,hh⟩ := hs
    have classify {z} (he : (g.recovered i p).row z = (g.recovered j q).row z) :
        z = inr h := by
      rcases other_agree _ _ ne he with ⟨x,y,rfl,hv,hx⟩ | ⟨l,k,rfl,hk⟩
      · have hv' := he.symm.trans hv
        change g.exchange i p (inl x) = inl y at hv
        change g.exchange j q (inl x) = inl y at hv'
        rcases edge h hh with hij | hji
        · have := g.base_unique ne 0 0 hx (g.edge_eq hij)
          simp [exchange_left, this] at hv'
        · have := g.base_unique ne 0 0 hx (g.edge_eq hji).symm
          simp [exchange_left, this] at hv
      · have hl := exchange_new (g := g) (i := i) (p := p) hk
        have hl' := exchange_new (g := g) (i := j) (p := q) (he.symm.trans hk)
        exact congrArg inr (one l h ⟨hl.1,hl'.1,hl.2.trans hl'.2.symm⟩ hh)
    exact fun _ _ a b => (classify a).trans (classify b).symm
  · have classify {z} (he : (g.recovered i p).row z = (g.recovered j q).row z) :
        ∃ x, z = inl x ∧ g.base i 0 x = g.base j 0 x := by
      rcases other_agree _ _ ne he with ⟨x,_,rfl,_,hx⟩ | ⟨l,k,rfl,hk⟩
      · exact ⟨x,rfl,hx⟩
      · have hl := exchange_new (g := g) (i := i) (p := p) hk
        have hl' := exchange_new (g := g) (i := j) (p := q) (he.symm.trans hk)
        exact False.elim (hs ⟨l,hl.1,hl'.1,hl.2.trans hl'.2.symm⟩)
    intro x y hx hy
    obtain ⟨u,rfl,hu⟩ := classify hx
    obtain ⟨v,rfl,hv⟩ := classify hy
    exact congrArg inl (g.base_unique ne 0 0 hu hv)

end Frame

/-- Combine all nonzero translations with any directed secant specification. -/
theorem assemble [Fintype F] [Fintype I] (g : Frame F r) (a : I → F)
    (ha : Injective a) (p : I → Pattern r)
    (one : ∀ u v, u ≠ v → OneShared (p u) (p v))
    (edge : ∀ u v, u ≠ v → ∀ h, Shared (p u) (p v) h →
      g.Edge (a u) (a v) ∨ g.Edge (a v) (a u)) :
    HasArray (Fintype.card F ^ 2 + r)
      (Fintype.card F * (Fintype.card F ^ 2 - 1) + Fintype.card I) := by
  let B := {b : V F // b ≠ 0}
  let O := F × B
  have cardB : Fintype.card B = Fintype.card F ^ 2 - 1 := by
    rw [show Fintype.card B = _ from Fintype.card_subtype_compl (fun b : V F => b = 0)]
    simp [V, sq]
  have cardW : Fintype.card (O ⊕ I) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) + Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_prod, cardB]
  have cardX : Fintype.card (Frame.Letter F r) = Fintype.card F ^ 2 + r := by
    simp [Frame.Letter, V, sq]
  let ord (w : O) := (g.ordinary w.1 w.2.val w.2.property).choose
  have full (w : O) := (g.ordinary w.1 w.2.val w.2.property).choose_spec
  let rows : O ⊕ I → Equiv.Perm (Frame.Letter F r) :=
    Sum.elim (fun w => (ord w).row) (fun u => (g.recovered (a u) (p u)).row)
  rw [← cardW]
  apply HasArray.of_equiv (Fintype.equivFinOfCardEq cardX) rows
  rintro (w|u) (z|v) ne
  · refine Frame.ordinary_distance (ord w) (ord z) ?_ (full w)
    by_cases he : w.1 = z.1
    · exact Or.inr fun hb => ne (congrArg inl (Prod.ext he (Subtype.ext hb)))
    · exact Or.inl he
  · exact Frame.ordinary_distance (ord w) (g.recovered _ _) (Or.inr w.2.property) (full w)
  · exact (Frame.ordinary_distance (ord z) (g.recovered (a u) (p u))
      (Or.inr z.2.property) (full z)).symm
  · have huv : u ≠ v := fun e => ne (congrArg inr e)
    exact Frame.recovered_distance (ha.ne huv) (one u v huv) (edge u v huv)

/-- With no recovered rows, the construction yields the full ordinary bound. -/
theorem ordinary_bound [Fintype F] (size : 3*r ≤ Fintype.card F) :
    HasArray (Fintype.card F ^ 2 + r) (Fintype.card F * (Fintype.card F ^ 2 - 1)) := by
  obtain ⟨geo,_⟩ := geometry_exists size
  let g : Frame F r := ⟨geo, Equiv.refl _, Equiv.refl _⟩
  simpa using assemble g (Empty.elim : Empty → F) (fun u => nomatch u)
    Empty.elim (fun u => nomatch u) (fun u => nomatch u)

/-- Scalar specialisation. Two independent partial assignments extend to permutations. -/
theorem scalar_bound_with_zero [Fintype F] [Fintype I] (size : 3*r ≤ Fintype.card F)
    (a c e : I → F) (ha : Injective a) (hc : Injective c) (he : Injective e)
    (p : I → Pattern r)
    (one : ∀ u v, u ≠ v → OneShared (p u) (p v))
    (edge : ∀ u v, u ≠ v → ∀ h, Shared (p u) (p v) h →
      (a u ≠ 0 ∧ a u * (c v - c u) = e v - e u) ∨
      (a v ≠ 0 ∧ a v * (c u - c v) = e u - e v)) :
    HasArray (Fintype.card F ^ 2 + r)
      (Fintype.card F * (Fintype.card F ^ 2 - 1) + Fintype.card I) := by
  obtain ⟨geo,act⟩ := geometry_exists size
  obtain ⟨C,hC⟩ := Equiv.Perm.exists_extending_pair _ _ ha hc
  obtain ⟨E,hE⟩ := Equiv.Perm.exists_extending_pair _ _ ha he
  let g : Frame F r := ⟨geo,C,E⟩
  have dir (u v : I) (h : a u ≠ 0 ∧ a u * (c v - c u) = e v - e u) : g.Edge (a u) (a v) := by
    change geo.A (a u) (hor (C (a v) - C (a u))) = hor (E (a v) - E (a u))
    rw [act _ h.1, hC, hC, hE, hE, h.2]
  apply assemble g a ha p one
  exact fun u v huv h hh => (edge u v huv h hh).imp (dir u v) (dir v u)

theorem scalar_bound [Fintype F] [Fintype I] (size : 3*r ≤ Fintype.card F)
    (a c e : I → F) (ha : Injective a) (hc : Injective c) (he : Injective e)
    (nz : ∀ u, a u ≠ 0) (p : I → Pattern r)
    (one : ∀ u v, u ≠ v → OneShared (p u) (p v))
    (edge : ∀ u v, u ≠ v → ∀ h, Shared (p u) (p v) h →
      a u * (c v - c u) = e v - e u ∨ a v * (c u - c v) = e u - e v) :
    HasArray (Fintype.card F ^ 2 + r)
      (Fintype.card F * (Fintype.card F ^ 2 - 1) + Fintype.card I) := by
  apply scalar_bound_with_zero size a c e ha hc he p one
  exact fun u v huv h hh => (edge u v huv h hh).imp (And.intro (nz u)) (And.intro (nz v))

end PA
