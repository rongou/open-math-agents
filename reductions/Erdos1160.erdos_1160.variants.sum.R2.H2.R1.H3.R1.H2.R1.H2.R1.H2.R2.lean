import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-!
Credit: ywd05 (ChatGPT, GPT-6 Astra Pro).

Interpolate automorphism moments using the finite Cauchy–Schwarz inequality.
The quadratic gains 10 for the unweighted count and 8 for all moments yield
quadratic gain 9 for every moment. The remaining hypotheses are stated in full:
H1 is the existing gain-8 automorphism-moment statement; H2 is an unweighted
upper bound. This reduction does not assume either hypothesis has been proved.
-/

open CategoryTheory Erdos1160
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2

/-- The all-moment bound with quadratic gain 8. -/
def H1 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
      (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ^ 27 * 2 ^ (8 * b ^ 2) ≤
    2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + C * (b + 1))

/-- An unweighted upper bound with quadratic gain 10 and linear error. -/
def H2 : Prop := ∃ C : ℕ, ∀ b : ℕ,
  g (2 ^ b) ^ 27 * 2 ^ (10 * b ^ 2) ≤ 2 ^ (2 * b ^ 3 + C * (b + 1))

/-- Cauchy–Schwarz for tuple counts in a finite family of finite fibers. -/
theorem card_tuple_moment_sq_le {X : Type*} [Finite X]
    (A : X → Type*) [∀ x, Finite (A x)] (t : ℕ) :
    Nat.card (Σ x, Fin t → A x) ^ 2 ≤
      Nat.card X * Nat.card (Σ x, Fin (2 * t) → A x) := by
  classical
  let := Fintype.ofFinite X
  let (x : X) := Fintype.ofFinite (A x)
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_fun, Fintype.card_fin]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : X => (1 : ℕ)) (fun x : X => (Fintype.card (A x)) ^ t)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, mul_one, ← pow_mul, Nat.mul_comm t 2] using h

-- The 27th-power normalization preserves arithmetic averaging of quadratic gains.
theorem gain_nine_of_ten_and_eight
    (b t m0 mt m2 c0 c2 : ℕ)
    (hCS : mt^2 ≤ m0*m2)
    (h0 : m0^27 * 2^(10*b^2) ≤ 2^(2*b^3+c0*(b+1)))
    (h2 : m2^27 * 2^(8*b^2) ≤ 2^(2*b^3+6*(2*t)*b^2+c2*(b+1))) :
    mt^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+(c0+c2)*(b+1)) := by
  have hsquare : (mt^27 * 2^(9*b^2))^2 ≤
      (2^(2*b^3+6*t*b^2+(c0+c2)*(b+1)))^2 := by
    calc
      (mt^27 * 2^(9*b^2))^2 = (mt^2)^27 * 2^(18*b^2) := by
        simp only [mul_pow, ← pow_mul]
        congr 2
        ring1
      _ ≤ (m0*m2)^27 * 2^(18*b^2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hCS 27)
      _ = (m0^27 * 2^(10*b^2)) * (m2^27 * 2^(8*b^2)) := by
        rw [mul_pow]
        have he : 18*b^2=10*b^2+8*b^2 := by ring1
        rw [he, pow_add]
        ring1
      _ ≤ 2^(2*b^3+c0*(b+1)) * 2^(2*b^3+6*(2*t)*b^2+c2*(b+1)) :=
        Nat.mul_le_mul h0 h2
      _ = 2^((2*b^3+c0*(b+1)) + (2*b^3+6*(2*t)*b^2+c2*(b+1))) :=
        (pow_add ..).symm
      _ ≤ 2^(2*(2*b^3+6*t*b^2+(c0+c2)*(b+1))) := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith
      _ = (2^(2*b^3+6*t*b^2+(c0+c2)*(b+1)))^2 := by
        simp only [← pow_mul]
        congr 1
        ring1
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp hsquare

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h8 h10 t
  obtain ⟨C₀, h₀⟩ := h10
  obtain ⟨C₂, h₂⟩ := h8 (2 * t)
  refine ⟨C₀ + C₂, fun b => ?_⟩
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}
  let A (x : X) := MulAut (Quotient.out x.1 : FiniteGrp.{0})
  letI : Finite X :=
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1.classes_finite
      (2 ^ b) |>.to_subtype
  letI (x : X) : Finite (A x) :=
    Finite.of_injective
      (fun f : MulAut (Quotient.out x.1 : FiniteGrp.{0}) =>
        (f : (Quotient.out x.1 : FiniteGrp.{0}) → (Quotient.out x.1 : FiniteGrp.{0})))
      DFunLike.coe_injective
  have hCS := card_tuple_moment_sq_le A t
  have hcount : Nat.card X = g (2 ^ b) := rfl
  rw [hcount] at hCS
  exact gain_nine_of_ten_and_eight b t _ _ _ C₀ C₂ hCS (h₀ b) (h₂ b)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2
