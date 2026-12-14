import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1.H3: in the field ZMod q the class of p has x^(2a) = 1 and x^a not 1, so x^a = -1 and q divides 1 + p^a
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1.H3 := by
  show ∀ q r p a : ℕ, q.Prime → p % q = r → orderOf (r : ZMod q) ∣ 2 * a →
    ¬ orderOf (r : ZMod q) ∣ a → q ∣ 1 + p ^ a
  intro q r p a hq hr h2 h1
  haveI : Fact q.Prime := ⟨hq⟩
  have hrp : (r : ZMod q) = (p : ZMod q) := by
    rw [← hr]
    exact ZMod.natCast_mod p q
  rw [hrp] at h2 h1
  have e2 : (p : ZMod q) ^ (2 * a) = 1 := orderOf_dvd_iff_pow_eq_one.mp h2
  have e1 : (p : ZMod q) ^ a ≠ 1 := fun h => h1 (orderOf_dvd_iff_pow_eq_one.mpr h)
  have hsq : ((p : ZMod q) ^ a) * ((p : ZMod q) ^ a) = 1 := by
    rw [← pow_add, ← two_mul]
    exact e2
  have hm : (p : ZMod q) ^ a = -1 := (mul_self_eq_one_iff.mp hsq).resolve_left e1
  have h0 : ((1 + p ^ a : ℕ) : ZMod q) = 0 := by
    push_cast
    rw [hm]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp h0
