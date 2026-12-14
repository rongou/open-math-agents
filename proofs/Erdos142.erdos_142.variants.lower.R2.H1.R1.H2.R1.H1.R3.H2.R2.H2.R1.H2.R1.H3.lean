import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.U2
open Finset

theorem orth {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    ∑ r : ZMod p, (ZMod.stdAddChar (N := p)) (r * t) = if t = 0 then (p : ℂ) else 0 := by
  classical
  have := AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p)
  simpa [ZMod.card] using this

theorem orth' {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    ∑ r : ZMod p, (ZMod.stdAddChar (N := p)) (t * r) = if t = 0 then (p : ℂ) else 0 := by
  rw [← orth t]
  exact sum_congr rfl fun r _ => by rw [mul_comm]

theorem parseval {p : ℕ} [Fact p.Prime] (c : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ a : ZMod p, (c a : ℂ) * (ZMod.stdAddChar (N := p)) (a * r)‖ ^ 2 =
      p * ∑ a, c a ^ 2 := by
  classical
  have key : ∑ r : ZMod p,
      ((‖∑ a : ZMod p, (c a : ℂ) * (ZMod.stdAddChar (N := p)) (a * r)‖ ^ 2 : ℝ) : ℂ) =
      ((p * ∑ a, c a ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ r : ZMod p,
        ((‖∑ a : ZMod p, (c a : ℂ) * (ZMod.stdAddChar (N := p)) (a * r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ b, (c a : ℂ) * c b * (ZMod.stdAddChar (N := p)) (r * (a - b)) := by
      intro r
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, mul_mul_mul_comm,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring
    have h2 : ∀ a : ZMod p, ∑ r : ZMod p, ∑ b,
        (c a : ℂ) * c b * (ZMod.stdAddChar (N := p)) (r * (a - b)) = p * (c a : ℂ) ^ 2 := by
      intro a
      rw [sum_comm]
      simp_rw [← mul_sum, orth, sub_eq_zero]
      simp [pow_two]
      ring
    simp_rw [h1]
    rw [sum_comm]
    simp_rw [h2]
    push_cast
    rw [mul_sum]
  exact_mod_cast key

theorem u2 {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p,
        g x * g (x + a) * (g (x + b) * g (x + a + b)) ≤
      p * ‖∑ x : ZMod p, (g x : ℂ) * (ZMod.stdAddChar (N := p)) (x * ξ)‖ ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set c : ZMod p → ℝ := fun a => ∑ x, g x * g (x + a) with hc
  set P : ZMod p → ℝ := fun r => ‖∑ x : ZMod p, (g x : ℂ) * (ZMod.stdAddChar (N := p)) (x * r)‖ ^ 2
    with hP
  -- (i)
  have h1 : ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p,
      g x * g (x + a) * (g (x + b) * g (x + a + b)) = ∑ a, c a ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, pow_two, hc]
    simp only
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun b => ?_
    simp only [Equiv.coe_addLeft]
    congr 2
    ring
  -- (ii)
  have h2 : ∀ r : ZMod p, ((P r : ℝ) : ℂ) =
      ∑ a, (c a : ℂ) * (ZMod.stdAddChar (N := p)) (a * r) := by
    intro r
    rw [hP]
    simp only
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, sum_comm]
    have : ∀ x : ZMod p, ∑ y : ZMod p, (g y : ℂ) * (ZMod.stdAddChar (N := p)) (y * r) *
        (starRingEnd ℂ) ((g x : ℂ) * (ZMod.stdAddChar (N := p)) (x * r)) =
        ∑ a : ZMod p, ((g x * g (x + a) : ℝ) : ℂ) * (ZMod.stdAddChar (N := p)) (a * r) := by
      intro x
      refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_).symm
      simp only [Equiv.coe_addLeft]
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, mul_mul_mul_comm,
        ← AddChar.map_add_eq_mul]
      push_cast
      rw [mul_comm (g (x + a) : ℂ)]
      congr 2
      ring
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [hc]
    simp only
    push_cast
    rw [sum_mul]
  have hPnn : ∀ r, 0 ≤ P r := fun r => by rw [hP]; positivity
  -- (iii)
  have h3 : ∑ r, P r ^ 2 = p * ∑ a, c a ^ 2 := by
    rw [← parseval c]
    refine sum_congr rfl fun r _ => ?_
    rw [← h2 r, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hPnn r)]
  have h4 : ∑ r, P r = p * c 0 := by
    have : ((∑ r, P r : ℝ) : ℂ) = ((p * c 0 : ℝ) : ℂ) := by
      push_cast
      simp_rw [h2]
      rw [sum_comm]
      simp_rw [← mul_sum, orth']
      simp
      ring
    exact_mod_cast this
  have h5 : c 0 ≤ p := by
    simpa [hc, ZMod.card] using sum_le_sum fun x (_ : x ∈ univ) =>
      show g x * g (x + 0) ≤ 1 by rw [add_zero]; nlinarith [abs_le.mp (hg x)]
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_max_image (univ : Finset (ZMod p)) P ⟨0, mem_univ _⟩
  refine ⟨ξ, ?_⟩
  rw [h1]
  change ∑ a, c a ^ 2 ≤ p * P ξ
  have h6 : ∑ r, P r ^ 2 ≤ P ξ * ∑ r, P r := by
    rw [mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hξ r (mem_univ _)) (hPnn r)
  have h7 : p * ∑ a, c a ^ 2 ≤ p * (p * P ξ) := by
    rw [← h3]
    refine h6.trans ?_
    rw [h4]
    nlinarith [hPnn ξ, mul_nonneg (hPnn ξ) hp.le]
  exact le_of_mul_le_mul_left h7 hp

end OMA.U2

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1.H3 := by
  intro p _ f hf
  have hg (h₁ h₂ : ZMod p) (x) : |f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)| ≤ 1 := by
    simp only [abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hf _) (abs_nonneg _) (hf _)) (abs_nonneg _)
      (hf _)) (abs_nonneg _) (hf _)
  choose ξ hξ using fun h₁ h₂ : ZMod p =>
    OMA.U2.u2 (fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) (hg h₁ h₂)
  refine ⟨ξ, ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun h₁ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h₂ _ => ?_
  have h := hξ h₁ h₂
  simp_rw [← ZMod.toCircle_apply, ← ZMod.stdAddChar_apply]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun h₃ _ => sum_congr rfl fun h₄ _ => sum_congr rfl fun x _ => ?_
  simp only [add_left_comm, add_comm]
