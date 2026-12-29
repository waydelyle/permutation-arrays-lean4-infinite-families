module

public import PermArrays.Directed
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
noncomputable section
open Polynomial Function
namespace PA.Extension
variable {p : ℕ} [Fact p.Prime]

lemma adjoinRoot_card (f : (ZMod p)[X]) [Fact (Irreducible f)] [Fintype (AdjoinRoot f)] :
    Fintype.card (AdjoinRoot f) = p ^ f.natDegree := by
  let pb := AdjoinRoot.powerBasis (Fact.out (p := Irreducible f)).ne_zero
  have hdim : Module.finrank (ZMod p) (AdjoinRoot f) = f.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot f)
  rw [ZMod.card, hdim] at hcard
  exact hcard

private lemma noLinear {f g : (ZMod p)[X]} (nr : ∀ x, f.eval x ≠ 0)
    (hm : g.Monic) (hd : g.natDegree = 1) : ¬ g ∣ f := by
  rw [hm.eq_X_add_C hd, ← sub_neg_eq_add, ← C_neg, dvd_iff_isRoot]
  exact nr _

theorem small_degree (f : (ZMod p)[X]) (lo : 0 < f.natDegree) (hi : f.natDegree ≤ 3)
    (nr : ∀ x, f.eval x ≠ 0) : Irreducible f := by
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt lo)
    (not_isUnit_of_natDegree_pos _ lo)).mpr
  intro g hm hd
  rw [Finset.mem_Ioc] at hd
  exact noLinear nr hm (by omega)

/-- Over the binary field, the only monic rootless quadratic is X^2+X+1. -/
theorem binary (f : (ZMod 2)[X]) (lo : 0 < f.natDegree) (hi : f.natDegree ≤ 5)
    (nr : ∀ x, f.eval x ≠ 0) (u : (ZMod 2)[X]) (rem : f = (X^2+X+1)*u + 1) :
    Irreducible f := by
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt lo)
    (not_isUnit_of_natDegree_pos _ lo)).mpr
  intro g hm hd
  rw [Finset.mem_Ioc] at hd
  by_cases one : g.natDegree = 1
  · exact noLinear nr hm one
  have two : g.natDegree = 2 := by omega
  intro div
  have gn (x : ZMod 2) : g.eval x ≠ 0 := by
    intro h
    exact nr x (dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr h) div))
  have ge := g.eraseLead_add_monomial_natDegree_leadingCoeff
  rw [hm.leadingCoeff, two, monomial_one_right_eq_X_pow,
    eq_X_add_C_of_natDegree_le_one (p := g.eraseLead)
      (by have := g.eraseLead_natDegree_le; omega)] at ge
  have h0 := gn 0
  have h1 := gn 1
  rw [← ge] at h0 h1
  simp at h0 h1
  have coeff : ∀ a b : ZMod 2, b ≠ 0 → a + b + 1 ≠ 0 → a = 1 ∧ b = 1 := by decide
  obtain ⟨ha,hb⟩ := coeff _ _ h0 h1
  rw [ha,hb,map_one,one_mul] at ge
  have hge : g = X^2+X+1 := by rw [← ge]; ring
  have dvd : g ∣ 1 := by
    rw [← add_sub_cancel_left ((X^2+X+1)*u) 1, ← rem, ← hge]
    exact dvd_sub div (dvd_mul_right _ _)
  have := natDegree_le_of_dvd dvd one_ne_zero
  simp [two] at this

lemma char_two : (2 : (ZMod 2)[X]) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (by decide : (2 : ZMod 2) = 0)

end PA.Extension
