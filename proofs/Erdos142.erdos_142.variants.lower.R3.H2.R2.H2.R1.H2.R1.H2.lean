import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1
import Mathlib
namespace OMA.S18
open Finset
theorem pars {p : ℕ} [Fact p.Prime] (G : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2
      = p * ∑ x : ZMod p, G x ^ 2 := by
  have key : ∑ r : ZMod p, (∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)) *
      (starRingEnd ℂ) (∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r))
      = (p : ℂ) * ∑ x : ZMod p, (G x : ℂ) ^ 2 := by
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∀ y : ZMod p, ∑ r : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r) *
        ((G y : ℂ) * ZMod.stdAddChar (-(y * r)))
        = (G x : ℂ) * (G y : ℂ) * (if x - y = 0 then (p : ℂ) else 0) := by
      intro y
      have h2 := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) (x - y)
        (ZMod.isPrimitive_stdAddChar p)
      rw [ZMod.card] at h2
      have h3 : (if x - y = 0 then (p : ℂ) else 0)
          = ∑ r : ZMod p, ZMod.stdAddChar (N := p) (r * (x - y)) := by
        rw [h2]; split_ifs <;> simp
      rw [h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : r * (x - y) = x * r + -(y * r) := by ring
      rw [this, AddChar.map_add_eq_mul]; ring
    simp_rw [h1]
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hy
      have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      simp [this]
    · simp
  have h4 : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h4] at key
  have := congrArg Complex.re key
  rw [← Complex.ofReal_sum] at this
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re] at this
  exact this
theorem core {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r : ZMod p, ∑ a : ZMod p, ∑ x : ZMod p, ∑ b : ZMod p,
        g x * g (x + a) * (g (x + b) * g (x + b + a))
      ≤ p * ‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2 := by
  set F : ZMod p → ℂ := fun r => ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r) with hF
  set A : ZMod p → ℝ := fun a => ∑ x : ZMod p, g x * g (x + a) with hA
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hAF : ∀ r : ZMod p, ∑ a : ZMod p, (A a : ℂ) * ZMod.stdAddChar (a * r)
      = ((‖F r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, hF]
    simp only [hA, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_
    simp only [Equiv.coe_addLeft]
    have : a * r = -(x * r) + (x + a) * r := by ring
    rw [this, AddChar.map_add_eq_mul]; ring
  have h1 := pars A
  simp_rw [hAF] at h1
  have h2 := pars g
  have hU : ∑ a : ZMod p, ∑ x : ZMod p, ∑ b : ZMod p,
        g x * g (x + a) * (g (x + b) * g (x + b + a)) = ∑ a : ZMod p, A a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pow_two, hA, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.addLeft x).symm _ _ fun b => ?_
    simp
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image (univ : Finset (ZMod p)) (fun r => ‖F r‖)
    Finset.univ_nonempty
  refine ⟨r, ?_⟩
  rw [hU]
  have hg2 : ∑ x : ZMod p, g x ^ 2 ≤ p := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            have := hg x; rw [abs_le] at this; nlinarith [this.1, this.2]
      _ = p := by simp
  have h3 : ∑ s : ZMod p, ‖((‖F s‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ ‖F r‖ ^ 2 * ∑ s : ZMod p, ‖F s‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_two]
    have := hr s (Finset.mem_univ s)
    have h0 : 0 ≤ ‖F s‖ := norm_nonneg _
    gcongr
  rw [h1] at h3
  have h2' : ∑ s : ZMod p, ‖F s‖ ^ 2 = p * ∑ x : ZMod p, g x ^ 2 := h2
  rw [h2'] at h3
  have h5 : ‖F r‖ ^ 2 * (p * ∑ x : ZMod p, g x ^ 2) ≤ ‖F r‖ ^ 2 * (p * p) := by
    gcongr
  have h6 : (p : ℝ) * ∑ a : ZMod p, A a ^ 2 ≤ p * (p * ‖F r‖ ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h6 hp
theorem expform {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar j := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
theorem core2 {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p,
        g x * g (x + a) * (g (x + b) * g (x + b + a))
      ≤ p * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * r).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  obtain ⟨r, hr⟩ := core g hg
  refine ⟨r, ?_⟩
  simp_rw [expform]
  refine le_trans (le_of_eq ?_) hr
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
theorem m1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
end OMA.S18
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro p _ f hf g1 g2 g3 g4
  have hg : ∀ h₁ h₂ h₃ : ZMod p, ∀ x, |g3 h₁ h₂ h₃ x| ≤ 1 := by
    intro h₁ h₂ h₃ x
    simp only [g3, g2, g1]
    exact OMA.S18.m1 (OMA.S18.m1 (OMA.S18.m1 (hf _) (hf _)) (OMA.S18.m1 (hf _) (hf _)))
      (OMA.S18.m1 (OMA.S18.m1 (hf _) (hf _)) (OMA.S18.m1 (hf _) (hf _)))
  choose ξ hξ using fun h₁ h₂ h₃ => OMA.S18.core2 (g3 h₁ h₂ h₃) (hg h₁ h₂ h₃)
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₃ _ => ?_
  refine le_trans (le_of_eq ?_) (hξ h₁ h₂ h₃)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => ?_
  simp only [g4]
