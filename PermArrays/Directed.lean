module

public import PermArrays.Recovered

@[expose] public section
open Function
namespace PA
variable {r m : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The finite checks on deleted permutations are independent of the field. -/
structure Plan (r m : ℕ) where
  row : Fin m → Pattern r
  out : Fin m → List (Fin m)
  one : ∀ u v, u ≠ v → OneShared (row u) (row v)
  cover : ∀ u v, u ≠ v → ∀ h, Shared (row u) (row v) h →
    v ∈ out u ∨ u ∈ out v

theorem Plan.bound (s : Plan r m) (size : 3*r ≤ Fintype.card F)
    (a c e : Fin m → F) (ha : Injective a) (hc : Injective c) (he : Injective e)
    (edge : ∀ i j, j ∈ s.out i → a i ≠ 0 ∧ a i * (c j - c i) = e j - e i) :
    HasArray (Fintype.card F ^ 2 + r) (Fintype.card F * (Fintype.card F ^ 2 - 1) + m) := by
  rw [← Fintype.card_fin m]
  apply scalar_bound_with_zero size a c e ha hc he s.row s.one
  exact fun i j ne h hh => (s.cover i j ne h hh).imp (edge i j) (edge j i)

abbrev UniqueTable {α : Type*} (a : Fin m → α) := ∀ i j, a i = a j → i = j

theorem Plan.primeWithZero {q : ℕ} [Fact q.Prime] (s : Plan r m) (size : 3*r ≤ q)
    (a c e : Fin m → ZMod q) (ha : UniqueTable a) (hc : UniqueTable c)
    (he : UniqueTable e)
    (edge : ∀ i, ∀ j ∈ s.out i, a i ≠ 0 ∧ a i * (c j - c i) = e j - e i) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + m) := by
  simpa only [ZMod.card] using s.bound (F := ZMod q) (by rwa [ZMod.card])
    a c e (fun _ _ => ha _ _) (fun _ _ => hc _ _) (fun _ _ => he _ _) edge

theorem Plan.prime {q : ℕ} [Fact q.Prime] (s : Plan r m) (size : 3*r ≤ q)
    (a c e : Fin m → ZMod q) (ha : UniqueTable a) (hc : UniqueTable c)
    (he : UniqueTable e) (nz : ∀ i, a i ≠ 0)
    (edge : ∀ i, ∀ j ∈ s.out i, a i * (c j - c i) = e j - e i) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + m) := by
  have hd := fun i j ne h hh => (s.cover i j ne h hh).imp (edge i j) (edge j i)
  simpa only [ZMod.card, Fintype.card_fin] using
    scalar_bound (F := ZMod q) (by rwa [ZMod.card]) a c e
      (fun _ _ => ha _ _) (fun _ _ => hc _ _) (fun _ _ => he _ _) nz s.row s.one hd

end PA
