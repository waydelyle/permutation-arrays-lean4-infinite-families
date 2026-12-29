module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases

@[expose] public section

open Function Finset Sum
open scoped Classical

def HasArray (n m : ℕ) : Prop :=
  ∃ C : Finset (Equiv.Perm (Fin n)), C.card = m ∧
    ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → n - 1 ≤ (Finset.univ.filter (fun i => σ i ≠ τ i)).card

def AtMostOne {X Y : Type*} (f g : X → Y) : Prop :=
  ∀ ⦃x y⦄, f x = g x → f y = g y → x = y

theorem AtMostOne.symm {X Y : Type*} {f g : X → Y} (h : AtMostOne f g) :
    AtMostOne g f := fun _ _ a b => h a.symm b.symm

theorem distance_iff {X Y : Type*} [Fintype X] [DecidableEq Y] (f g : X → Y) :
    Fintype.card X - 1 ≤ (univ.filter (fun i => f i ≠ g i)).card ↔ AtMostOne f g := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => f i = g i)
  rw [card_univ] at h
  change _ - 1 ≤ (univ.filter (fun i => ¬ f i = g i)).card ↔ _
  rw [show (_ - 1 ≤ (univ.filter (fun i => ¬ f i = g i)).card) ↔
      (univ.filter (fun i => f i = g i)).card ≤ 1 from by omega, card_le_one]
  simp [AtMostOne]
  exact ⟨fun h _ _ a b => h _ a _ b, fun h _ a _ b => h a b⟩

/-- Conjugate all rows by a common alphabet bijection. -/
theorem HasArray.of_equiv {X W : Type*} [Fintype W] [Nontrivial X] {n : ℕ}
    (e : X ≃ Fin n) (rows : W → Equiv.Perm X)
    (good : ∀ i j, i ≠ j → AtMostOne (rows i) (rows j)) :
    HasArray n (Fintype.card W) := by
  let f := fun i => (e.symm.trans (rows i)).trans e
  have inj : Injective f := by
    intro i j he
    by_contra ne
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hall (z : X) : rows i z = rows j z := by
      have := DFunLike.congr_fun he (e z)
      simpa [f] using this
    exact hxy (good i j ne (hall x) (hall y))
  refine ⟨univ.image f, by rw [card_image_of_injective _ inj, card_univ], ?_⟩
  intro σ hs τ ht h
  obtain ⟨i, _, rfl⟩ := mem_image.mp hs
  obtain ⟨j, _, rfl⟩ := mem_image.mp ht
  have hd := distance_iff (f i) (f j)
  rw [Fintype.card_fin] at hd
  apply hd.mpr
  intro x y hx hy
  exact e.symm.injective (good i j (ne_of_apply_ne f h) (e.injective hx) (e.injective hy))
