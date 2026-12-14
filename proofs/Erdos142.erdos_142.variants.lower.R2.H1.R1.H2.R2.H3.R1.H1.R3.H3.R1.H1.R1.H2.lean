import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1

open Finset

private lemma pars {p : ℕ} [Fact p.Prime] (G : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2 = p * ∑ x, G x ^ 2 := by
  have key : ∑ r : ZMod p, (∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)) *
      starRingEnd ℂ (∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)) =
      (p : ℂ) * ∑ x : ZMod p, (G x : ℂ) ^ 2 := by
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    have h1 (y : ZMod p) : ∑ r : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r) *
        ((G y : ℂ) * ZMod.stdAddChar (-(y * r))) =
        (G x : ℂ) * (G y : ℂ) * if x - y = 0 then (p : ℂ) else 0 := by
      have h2 := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) (x - y) (ZMod.isPrimitive_stdAddChar p)
      rw [ZMod.card] at h2
      have h3 : (if x - y = 0 then (p : ℂ) else 0) =
          ∑ r : ZMod p, ZMod.stdAddChar (N := p) (r * (x - y)) := by rw [h2]; split_ifs <;> simp
      rw [h3, mul_sum]
      exact sum_congr rfl fun r _ => by
        rw [show r * (x - y) = x * r + -(y * r) by ring, AddChar.map_add_eq_mul]; ring
    simp_rw [h1]
    rw [sum_eq_single x]
    · simp; ring
    · intro y _ hy; simp [sub_ne_zero.mpr (Ne.symm hy)]
    · simp
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at key
  have := congrArg Complex.re key
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re] at this
  exact this

private lemma core {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p,
        g x * g (x + a) * (g (x + b) * g (x + b + a)) ≤
      p * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * r).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  set F : ZMod p → ℂ := fun r => ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r) with hF
  set A : ZMod p → ℝ := fun a => ∑ x : ZMod p, g x * g (x + a) with hA
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hAF (r : ZMod p) : ∑ a : ZMod p, (A a : ℂ) * ZMod.stdAddChar (a * r) = ((‖F r‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, hF]
    simp only [hA, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
      Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_
    simp only [Equiv.coe_addLeft]
    rw [show a * r = -(x * r) + (x + a) * r by ring, AddChar.map_add_eq_mul]; ring
  have h1 := pars A; simp_rw [hAF] at h1
  have hU : ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p,
      g x * g (x + a) * (g (x + b) * g (x + b + a)) = ∑ a, A a ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, pow_two, hA, sum_mul_sum]
    exact sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.addLeft x).symm _ _ fun b => by simp).symm
  obtain ⟨r, -, hr⟩ := exists_max_image (univ : Finset (ZMod p)) (fun r => ‖F r‖) univ_nonempty
  refine ⟨r, ?_⟩
  have hexp (j : ZMod p) :
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar j := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hFr : ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r) = F r := rfl
  simp_rw [hexp]
  rw [hU, hFr]
  have hg2 : ∑ x : ZMod p, g x ^ 2 ≤ p := calc
    ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
      sum_le_sum fun x _ => by have := abs_le.mp (hg x); nlinarith
    _ = p := by simp [ZMod.card]
  have h3 : ∑ s : ZMod p, ‖((‖F s‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ ‖F r‖ ^ 2 * ∑ s, ‖F s‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_two]
    have := hr s (mem_univ s); have : 0 ≤ ‖F s‖ := norm_nonneg _; gcongr
  rw [h1, pars g] at h3
  have h5 : ‖F r‖ ^ 2 * (p * ∑ x, g x ^ 2) ≤ ‖F r‖ ^ 2 * (p * p) := by gcongr
  exact le_of_mul_le_mul_left (by nlinarith : (p : ℝ) * ∑ a, A a ^ 2 ≤ p * (p * ‖F r‖ ^ 2)) hp

private lemma m1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1.H2 := by
  intro p _ f hf
  let g h₁ h₂ x := f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)
  choose ξ hξ using fun h₁ h₂ => core (g h₁ h₂) fun x => m1 (m1 (m1 (hf _) (hf _)) (hf _)) (hf _)
  refine ⟨ξ, ?_⟩
  simp_rw [mul_sum]
  refine sum_le_sum fun h₁ _ => sum_le_sum fun h₂ _ => (le_of_eq ?_).trans (hξ h₁ h₂)
  refine sum_congr rfl fun h₃ _ => sum_congr rfl fun h₄ _ => sum_congr rfl fun x _ => ?_
  dsimp only [g]
  simp only [add_left_comm, add_comm]
