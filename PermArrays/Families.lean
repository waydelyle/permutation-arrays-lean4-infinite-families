module

public import PermArrays.SecantFamilies
public import PermArrays.PrimeTables
public import PermArrays.R3Plus13
public import PermArrays.R4Plus13
public import PermArrays.Field16
public import PermArrays.Field25
public import PermArrays.Field27
public import PermArrays.Field32
public import PermArrays.Field49

@[expose] public section

open PA

private lemma small_pair_sizes {q : ℕ} (hp : IsPrimePow q) (h : 13 ≤ q) (lt : q < 22) :
    q = 13 ∨ q = 16 ∨ q = 17 ∨ q = 19 := by
  interval_cases q <;> first | omega | exact False.elim ((by decide +kernel : ¬ _) hp)

private lemma small_triple {q : ℕ} (hp : IsPrimePow q) (h : 11 ≤ q) (lt : q < 16) :
    q = 11 ∨ q = 13 := by
  interval_cases q <;> first | omega | exact False.elim ((by decide +kernel : ¬ _) hp)

private lemma via_field {q : ℕ} (hq : IsPrimePow q) (P : ℕ → Prop)
    (hf : ∀ (F : Type) [Field F] [Fintype F], P (Fintype.card F)) : P q := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  rw [← hcard]
  exact hf _

theorem M_q_sq_plus_2_field (F : Type*) [Field F] [Fintype F] (hq : 13 ≤ Fintype.card F) :
    HasArray ((Fintype.card F) ^ 2 + 2) (Fintype.card F * ((Fintype.card F) ^ 2 - 1) + 12) := by
  by_cases h : 22 ≤ Fintype.card F
  · exact pairs_large (Or.inl h)
  rcases small_pair_sizes (FiniteField.isPrimePow_card F) hq (lt_of_not_ge h) with e|e|e|e
  · rw [e]
    exact pairs13
  · exact pairs_large (Or.inr e)
  · rw [e]
    exact pairs17
  · rw [e]
    exact pairs19

theorem M_q_sq_plus_2_prime_pow {q : ℕ} (hq : IsPrimePow q) (h13 : 13 ≤ q) :
    HasArray (q ^ 2 + 2) (q * (q ^ 2 - 1) + 12) :=
  via_field hq (fun n => 13 ≤ n → HasArray (n ^ 2 + 2) (n * (n ^ 2 - 1) + 12))
    M_q_sq_plus_2_field h13

theorem M_q_sq_plus_3_plus_9_field (F : Type*) [Field F] [Fintype F] (hq : 11 ≤ Fintype.card F) :
    HasArray ((Fintype.card F) ^ 2 + 3) (Fintype.card F * ((Fintype.card F) ^ 2 - 1) + 9) := by
  by_cases h : 16 ≤ Fintype.card F
  · exact triples_large h
  rcases small_triple (FiniteField.isPrimePow_card F) hq (lt_of_not_ge h) with e|e
  · rw [e]
    exact triples11
  · rw [e]
    exact triples13

theorem M_q_sq_plus_3_plus_9_prime_pow {q : ℕ} (hq : IsPrimePow q) (h11 : 11 ≤ q) :
    HasArray (q ^ 2 + 3) (q * (q ^ 2 - 1) + 9) :=
  via_field hq (fun n => 11 ≤ n → HasArray (n ^ 2 + 3) (n * (n ^ 2 - 1) + 9))
    M_q_sq_plus_3_plus_9_field h11

/- All orders below the two degree bounds are covered by the following
   interval checks and the explicitly certified finite models. -/

private lemma small3 {q : ℕ} (hp : IsPrimePow q) (h : 16 ≤ q) (lt : q < 61) :
    HasArray (q ^ 2 + 3) (q * (q ^ 2 - 1) + 13) := by
  interval_cases q
  · exact Q16.bound3
  · exact small3_17
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 18) hp)
  · exact small3_19
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 20) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 21) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 22) hp)
  · exact small3_23
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 24) hp)
  · exact Q25.bound3
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 26) hp)
  · exact Q27.bound3
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 28) hp)
  · exact small3_29
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 30) hp)
  · exact small3_31
  · exact Q32.bound3
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 33) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 34) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 35) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 36) hp)
  · exact small3_37
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 38) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 39) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 40) hp)
  · exact small3_41
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 42) hp)
  · exact small3_43
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 44) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 45) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 46) hp)
  · exact small3_47
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 48) hp)
  · exact Q49.bound3
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 50) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 51) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 52) hp)
  · exact small3_53
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 54) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 55) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 56) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 57) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 58) hp)
  · exact small3_59
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 60) hp)

theorem M_q_sq_plus_3_plus_13_field (F : Type*) [Field F] [Fintype F] (hq : 16 ≤ Fintype.card F) :
    HasArray ((Fintype.card F) ^ 2 + 3) (Fintype.card F * ((Fintype.card F) ^ 2 - 1) + 13) := by
  by_cases h : 61 ≤ Fintype.card F
  · exact R3.large F h
  exact small3 (FiniteField.isPrimePow_card F) hq (lt_of_not_ge h)

theorem M_q_sq_plus_3_plus_13_prime_pow {q : ℕ} (hq : IsPrimePow q) (h16 : 16 ≤ q) :
    HasArray (q ^ 2 + 3) (q * (q ^ 2 - 1) + 13) :=
  via_field hq (fun n => 16 ≤ n → HasArray (n ^ 2 + 3) (n * (n ^ 2 - 1) + 13))
    M_q_sq_plus_3_plus_13_field h16

private lemma small4 {q : ℕ} (hp : IsPrimePow q) (h : 17 ≤ q) (lt : q < 55) :
    HasArray (q ^ 2 + 4) (q * (q ^ 2 - 1) + 13) := by
  interval_cases q
  · exact small4_17
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 18) hp)
  · exact small4_19
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 20) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 21) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 22) hp)
  · exact small4_23
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 24) hp)
  · exact Q25.bound4
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 26) hp)
  · exact Q27.bound4
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 28) hp)
  · exact small4_29
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 30) hp)
  · exact small4_31
  · exact Q32.bound4
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 33) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 34) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 35) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 36) hp)
  · exact small4_37
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 38) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 39) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 40) hp)
  · exact small4_41
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 42) hp)
  · exact small4_43
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 44) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 45) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 46) hp)
  · exact small4_47
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 48) hp)
  · exact Q49.bound4
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 50) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 51) hp)
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 52) hp)
  · exact small4_53
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 54) hp)

theorem M_q_sq_plus_4_plus_13_field (F : Type*) [Field F] [Fintype F] (hq : 17 ≤ Fintype.card F) :
    HasArray ((Fintype.card F) ^ 2 + 4) (Fintype.card F * ((Fintype.card F) ^ 2 - 1) + 13) := by
  by_cases h : 55 ≤ Fintype.card F
  · exact R4.large F h
  exact small4 (FiniteField.isPrimePow_card F) hq (lt_of_not_ge h)

theorem M_q_sq_plus_4_plus_13_prime_pow {q : ℕ} (hq : IsPrimePow q) (h17 : 17 ≤ q) :
    HasArray (q ^ 2 + 4) (q * (q ^ 2 - 1) + 13) :=
  via_field hq (fun n => 17 ≤ n → HasArray (n ^ 2 + 4) (n * (n ^ 2 - 1) + 13))
    M_q_sq_plus_4_plus_13_field h17
