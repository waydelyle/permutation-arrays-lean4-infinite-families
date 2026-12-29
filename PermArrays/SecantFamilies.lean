module

public import PermArrays.Recovered

@[expose] public section

open Function
noncomputable section
namespace PA

variable {F : Type*} [Field F] [Fintype F] {r m : ℕ}

/-- An outgoing secant per index, covering every pair with a shared new cell. -/
structure Schedule (r m : ℕ) where
  pattern : Fin m → Pattern r
  next : Fin m → Fin m
  one : ∀ u v, u ≠ v → OneShared (pattern u) (pattern v)
  cover : ∀ u v, u ≠ v → ∀ h, Shared (pattern u) (pattern v) h →
    next u = v ∨ next v = u

def pairPattern (i : Fin 12) : Pattern 2 :=
  ⟨Equiv.addRight (Fin.ofNat 2 (i.val / 6)), Fin.ofNat 2 (i.val / 3)⟩

def triplePattern (i : Fin 9) : Pattern 3 :=
  ⟨Equiv.addRight (Fin.ofNat 3 (i.val / 3)), Fin.ofNat 3 i.val⟩

def cycle12 : Fin 12 → Fin 12 := (fun i => match i with
      | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4
      | 4 => 5 | 5 => 3 | 6 => 7 | 7 => 8
      | 8 => 6 | 9 => 10 | 10 => 11 | 11 => 9)
def cycle9 : Fin 9 → Fin 9 := (fun i => match i with
      | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4
      | 4 => 5 | 5 => 3 | 6 => 7 | 7 => 8
      | 8 => 6)

def pairs : Schedule 2 12 where
  pattern := pairPattern
  next := cycle12
  one := by decide
  cover := by decide

def triples : Schedule 3 9 where
  pattern := triplePattern
  next := cycle9
  one := by decide
  cover := by decide

abbrev Valid (s : Schedule r m) (a c e : Fin m → F) : Prop :=
  (∀ i j, a i = a j → i = j) ∧
  (∀ i j, c i = c j → i = j) ∧
  (∀ i j, e i = e j → i = j) ∧
  (∀ i, a i ≠ 0) ∧
  (∀ i, a i * (c (s.next i) - c i) = e (s.next i) - e i)

lemma of_valid (size : 3*r ≤ Fintype.card F)
    (s : Schedule r m) (a c e : Fin m → F) (h : Valid s a c e) :
    HasArray (Fintype.card F ^ 2 + r)
      (Fintype.card F * (Fintype.card F ^ 2 - 1) + m) := by
  obtain ⟨ha,hc,he,hn,hd⟩ := h
  rw [← Fintype.card_fin m]
  apply scalar_bound size a c e (fun _ _ => ha _ _) (fun _ _ => hc _ _) (fun _ _ => he _ _)
    hn s.pattern s.one
  intro u v huv h hh
  rcases s.cover u v huv h hh with h | h
  · exact Or.inl (h ▸ hd u)
  · exact Or.inr (h ▸ hd v)

def weight (s : Schedule r m) (i : Fin m) : ℕ := i.val + (s.next i).val

lemma cyclic (size : 3*r ≤ Fintype.card F) (s : Schedule r m)
    (length : m ≤ Fintype.card F - 1)
    (distinct : ∀ i j, weight s i ≡ weight s j [MOD Fintype.card F - 1] → i = j) :
    HasArray (Fintype.card F ^ 2 + r)
      (Fintype.card F * (Fintype.card F ^ 2 - 1) + m) := by
  classical
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hz
  let c (i : Fin m) : F := ↑(z ^ i.val)
  have cn (i) : c i ≠ 0 := Units.ne_zero _
  have ci : Injective c := by
    intro i j he
    have hh := pow_eq_pow_iff_modEq.mp (Units.val_injective he : z ^ i.val = z ^ j.val)
    rw [hz] at hh
    exact Fin.ext (hh.eq_of_lt_of_lt (i.isLt.trans_le length) (j.isLt.trans_le length))
  let a (i : Fin m) : F := -(c i * c (s.next i))⁻¹
  apply of_valid size s a c (fun i => (c i)⁻¹)
  refine ⟨?_, fun _ _ => @ci _ _, fun _ _ h => ci (inv_injective h),
    fun i => neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (cn _) (cn _))), ?_⟩
  · intro i j he
    have hp : z ^ weight s i = z ^ weight s j := by
      apply Units.val_injective
      simp only [weight, pow_add, Units.val_mul]
      exact inv_injective (neg_injective he)
    apply distinct i j
    rw [← hz]
    exact pow_eq_pow_iff_modEq.mp hp
  · intro i
    dsimp [a]
    have hi := cn i
    have hj := cn (s.next i)
    field_simp
    ring

lemma weight_distinct (s : Schedule r m) (w n : ℕ) (size : w ≤ n)
    (range : ∀ i, 1 ≤ weight s i ∧ weight s i ≤ w)
    (inj : ∀ i j, weight s i = weight s j → i = j) :
    ∀ i j, weight s i ≡ weight s j [MOD n] → i = j := by
  intro i j he
  obtain ⟨a,b⟩ := range i
  obtain ⟨c,d⟩ := range j
  have hh := (Nat.ModEq.sub_right a c he).eq_of_lt_of_lt (by omega) (by omega)
  exact inj i j (by omega)

lemma pairs_large (h : 22 ≤ Fintype.card F ∨ Fintype.card F = 16) :
    HasArray (Fintype.card F ^ 2 + 2)
      (Fintype.card F * (Fintype.card F ^ 2 - 1) + 12) := by
  apply cyclic (F := F) (by omega) pairs (by omega)
  rcases h with h|h
  · exact weight_distinct pairs 21 _ (by omega) (by decide) (by decide)
  · rw [h]
    decide

lemma triples_large (h : 16 ≤ Fintype.card F) :
    HasArray (Fintype.card F ^ 2 + 3)
      (Fintype.card F * (Fintype.card F ^ 2 - 1) + 9) := by
  apply cyclic (F := F) (by omega) triples (by omega)
  exact weight_distinct triples 15 _ (by omega) (by decide) (by decide)

section Tables

/-- Prime fields give arrays on exactly the requested natural-number alphabet. -/
lemma table {q : ℕ} [Fact q.Prime] (s : Schedule r m) (size : 3*r ≤ q)
    (a c e : Fin m → ZMod q) (h : Valid s a c e) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + m) := by
  simpa only [ZMod.card] using of_valid (F := ZMod q) (by rwa [ZMod.card]) s a c e h


lemma pairs13 : HasArray (13 ^ 2 + 2) (13 * (13 ^ 2 - 1) + 12) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact table (q := 13) pairs (by decide)
    (fun i => match i with
      | 0 => 4 | 1 => 3 | 2 => 10 | 3 => 7
      | 4 => 5 | 5 => 6 | 6 => 8 | 7 => 1
      | 8 => 11 | 9 => 9 | 10 => 2 | 11 => 12) (fun i => i.val)
    (fun i => match i with
      | 0 => 6 | 1 => 10 | 2 => 0 | 3 => 8
      | 4 => 2 | 5 => 7 | 6 => 9 | 7 => 4
      | 8 => 5 | 9 => 3 | 10 => 12 | 11 => 1) (by decide)

lemma pairs17 : HasArray (17 ^ 2 + 2) (17 * (17 ^ 2 - 1) + 12) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact table (q := 17) pairs (by decide)
    (fun i => match i with
      | 0 => 14 | 1 => 6 | 2 => 10 | 3 => 5
      | 4 => 11 | 5 => 8 | 6 => 13 | 7 => 12
      | 8 => 4 | 9 => 16 | 10 => 7 | 11 => 3) (fun i => i.val)
    (fun i => match i with
      | 0 => 7 | 1 => 4 | 2 => 10 | 3 => 13
      | 4 => 1 | 5 => 12 | 6 => 6 | 7 => 2
      | 8 => 14 | 9 => 16 | 10 => 15 | 11 => 5) (by decide)

lemma pairs19 : HasArray (19 ^ 2 + 2) (19 * (19 ^ 2 - 1) + 12) := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact table (q := 19) pairs (by decide)
    (fun i => match i with
      | 0 => 9 | 1 => 6 | 2 => 17 | 3 => 5
      | 4 => 4 | 5 => 14 | 6 => 3 | 7 => 18
      | 8 => 1 | 9 => 16 | 10 => 7 | 11 => 2) (fun i => i.val)
    (fun i => match i with
      | 0 => 10 | 1 => 0 | 2 => 6 | 3 => 12
      | 4 => 17 | 5 => 2 | 6 => 1 | 7 => 4
      | 8 => 3 | 9 => 11 | 10 => 8 | 11 => 15) (by decide)

lemma triples11 : HasArray (11 ^ 2 + 3) (11 * (11 ^ 2 - 1) + 9) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact table (q := 11) triples (by decide)
    (fun i => match i with
      | 0 => 7 | 1 => 8 | 2 => 2 | 3 => 3
      | 4 => 9 | 5 => 6 | 6 => 4 | 7 => 5
      | 8 => 10) (fun i => i.val)
    (fun i => match i with
      | 0 => 1 | 1 => 8 | 2 => 5 | 3 => 3
      | 4 => 6 | 5 => 4 | 6 => 9 | 7 => 2
      | 8 => 7) (by decide)

lemma triples13 : HasArray (13 ^ 2 + 3) (13 * (13 ^ 2 - 1) + 9) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact table (q := 13) triples (by decide)
    (fun i => match i with
      | 0 => 7 | 1 => 9 | 2 => 8 | 3 => 3
      | 4 => 1 | 5 => 2 | 6 => 4 | 7 => 5
      | 8 => 11) (fun i => i.val)
    (fun i => match i with
      | 0 => 3 | 1 => 10 | 2 => 6 | 3 => 11
      | 4 => 1 | 5 => 2 | 6 => 4 | 7 => 8
      | 8 => 0) (by decide)

end Tables
end PA
