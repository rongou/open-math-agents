-- Upstream: statements/mo-162697.lean (declaration OMA.S_mo_162697.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_162697
import Mathlib

namespace OMA.S_mo_162697

theorem sb_zero {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (h : IsSymmBilinear B) (y : V) : B 0 y = 0 := by
  have := h.2.1 0 0 y
  rwa [zero_smul, zero_mul] at this

theorem sb_nonneg {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (h : IsSymmBilinear B) (hp : IsPosDef B) (x : V) : 0 ≤ B x x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (sb_zero h 0).ge
  · exact (hp x hx).le

theorem sb_prod {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : V₁ → V₁ → ℝ} {B₂ : V₂ → V₂ → ℝ} (h₁ : IsSymmBilinear B₁) (h₂ : IsSymmBilinear B₂) :
    IsSymmBilinear (prodBilinear B₁ B₂) := by
  obtain ⟨a1, s1, c1⟩ := h₁
  obtain ⟨a2, s2, c2⟩ := h₂
  refine ⟨fun x y z => ?_, fun c x y => ?_, fun x y => ?_⟩ <;> simp only [prodBilinear]
  · rw [Prod.fst_add, Prod.snd_add, a1, a2]; ring
  · rw [Prod.smul_fst, Prod.smul_snd, s1, s2]; ring
  · rw [c1, c2]

theorem sb_main :
    (∀ (lam R₀ f₀ gNormSq : ℝ) (R_val f_val gradSq : ℝ → ℝ),
      (∀ t, ∃ dR df dg,
        (∀ h, R_val (t + h) - R_val t = dR * h) ∧
        (∀ h, f_val (t + h) - f_val t = df * h) ∧
        (∀ h, gradSq (t + h) - gradSq t = dg * h) ∧
        dR + dg = 2 * lam * df) →
      R_val 0 = R₀ → f_val 0 = f₀ → gradSq 0 = gNormSq →
      ∀ t : ℝ, R_val t + gradSq t - 2 * lam * f_val t = R₀ + gNormSq - 2 * lam * f₀) ∧
    (∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
      (lam : ℝ) (g₁ Ric₁ H₁ : V₁ → V₁ → ℝ) (g₂ Ric₂ H₂ : V₂ → V₂ → ℝ),
      IsSymmBilinear g₁ → IsSymmBilinear Ric₁ → IsSymmBilinear H₁ →
      IsSymmBilinear g₂ → IsSymmBilinear Ric₂ → IsSymmBilinear H₂ →
      IsPosDef g₁ → IsPosDef g₂ →
      HasNonnegRicci Ric₁ → HasNonnegRicci Ric₂ →
      IsShrinkingSoliton lam g₁ Ric₁ H₁ → IsShrinkingSoliton lam g₂ Ric₂ H₂ →
      IsSymmBilinear (prodBilinear g₁ g₂) ∧
      IsPosDef (prodBilinear g₁ g₂) ∧
      HasNonnegRicci (prodBilinear Ric₁ Ric₂) ∧
      IsShrinkingSoliton lam (prodBilinear g₁ g₂) (prodBilinear Ric₁ Ric₂) (prodBilinear H₁ H₂) ∧
      ((∃ u : V₁, Ric₁ u u ≠ 0 ∧ Ric₁ u u ≠ lam * g₁ u u) →
        ¬ HasEinsteinProductRicci lam (prodBilinear g₁ g₂) (prodBilinear Ric₁ Ric₂))) ∧
    (∀ (k : ℕ) (lam : ℝ), 0 < lam →
      IsSymmBilinear (euclDot k) ∧
      IsPosDef (euclDot k) ∧
      HasNonnegRicci (fun _ _ : Fin k → ℝ => 0) ∧
      IsShrinkingSoliton lam (euclDot k) (fun _ _ => 0) (fun u v => lam * euclDot k u v) ∧
      (∀ x : Fin k → ℝ,
        0 + euclDot k (lam • x) (lam • x) - 2 * lam * gaussianPotential k lam x = 0)) ∧
    (∀ (lam : ℝ), 0 < lam →
      let gP := prodBilinear stdR2Dot (euclDot 1)
      let ricP := prodBilinear (nonEinsteinRic lam) (fun _ _ : Fin 1 → ℝ => 0)
      let hessP := prodBilinear (nonEinsteinHess lam) (fun u v : Fin 1 → ℝ => lam * euclDot 1 u v)
      IsPosDef gP ∧
      HasNonnegRicci ricP ∧
      IsShrinkingSoliton lam gP ricP hessP ∧
      (∃ v_flat : (ℝ × ℝ) × (Fin 1 → ℝ), v_flat ≠ 0 ∧ ricP v_flat v_flat = 0) ∧
      (∃ v_pos : (ℝ × ℝ) × (Fin 1 → ℝ),
        0 < ricP v_pos v_pos ∧ ricP v_pos v_pos < lam * gP v_pos v_pos) ∧
      ¬ HasEinsteinProductRicci lam gP ricP) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam R₀ f₀ gN R f g hd h0 h1 h2 t
    obtain ⟨dR, df, dg, hR, hf, hg, hs⟩ := hd 0
    have a := hR t
    have b := hf t
    have c := hg t
    rw [zero_add] at a b c
    subst h0 h1 h2
    linear_combination a + c - 2 * lam * b + t * hs
  · intro V₁ V₂ _ _ _ _ lam g₁ Ric₁ H₁ g₂ Ric₂ H₂ hg1 hR1 _ hg2 hR2 _ pg1 pg2 nR1 nR2 s1 s2
    refine ⟨sb_prod hg1 hg2, ?_, fun x => add_nonneg (nR1 x.1) (nR2 x.2), ⟨s1.1, fun x y => ?_⟩, ?_⟩
    · rintro ⟨a, b⟩ h
      simp only [prodBilinear]
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := by rintro rfl; exact h rfl
        have := pg2 b hb
        rw [sb_zero hg1]
        linarith
      · have := pg1 a ha
        have := sb_nonneg hg2 pg2 b
        linarith
    · simp only [prodBilinear]
      linear_combination s1.2 x.1 y.1 + s2.2 x.2 y.2
    · rintro ⟨u, hu1, hu2⟩ hE
      rcases hE (u, 0) with h | h <;> dsimp only [prodBilinear] at h <;>
        rw [sb_zero hR2, add_zero] at h
      · exact hu1 h
      · rw [sb_zero hg2, add_zero] at h
        exact hu2 h
  · intro k lam hl
    refine ⟨⟨fun x y z => ?_, fun c x y => ?_, fun x y => ?_⟩, fun x hx => ?_,
      fun _ => le_refl 0, ⟨hl, fun x y => by ring⟩, fun x => ?_⟩
    · simp only [euclDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · simp only [euclDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    · simp only [euclDot, mul_comm]
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hn
        push_neg at hn
        exact hx (funext hn)
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
    · simp only [gaussianPotential, euclDot, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ i, lam * x i * (lam * x i) = lam ^ 2 * ∑ i, x i * x i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      ring
  · intro lam hl
    dsimp only
    refine ⟨?_, ?_, ⟨hl, fun x y => ?_⟩, ⟨((0, 0), fun _ => 1), fun h => ?_, ?_⟩,
      ⟨((1, 0), 0), ?_, ?_⟩, fun hE => ?_⟩
    · rintro ⟨⟨a, b⟩, c⟩ h
      simp only [prodBilinear, stdR2Dot, euclDot, Fin.sum_univ_one]
      by_contra hn
      have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (c 0)]
      have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (c 0)]
      have hc : c 0 * c 0 = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (c 0)]
      have hc' : c = 0 := funext fun i => by rw [Subsingleton.elim i 0]; exact mul_self_eq_zero.1 hc
      rw [mul_self_eq_zero.1 ha, mul_self_eq_zero.1 hb, hc'] at h
      exact h rfl
    · rintro ⟨⟨a, b⟩, c⟩
      simp only [prodBilinear, nonEinsteinRic]
      have := mul_nonneg hl.le (mul_self_nonneg a)
      have := mul_nonneg hl.le (mul_self_nonneg b)
      nlinarith
    · simp only [prodBilinear, nonEinsteinRic, nonEinsteinHess, stdR2Dot]
      ring
    · have := congrFun (congrArg Prod.snd h) 0
      simp at this
    · simp [prodBilinear, nonEinsteinRic]
    · simp [prodBilinear, nonEinsteinRic]
      linarith
    · simp [prodBilinear, nonEinsteinRic, stdR2Dot, euclDot]
      linarith
    · rcases hE ((1, 0), 0) with h | h <;> simp [prodBilinear, nonEinsteinRic, stdR2Dot, euclDot] at h <;>
        linarith

end OMA.S_mo_162697

theorem OMA.solution : type_of% @OMA.S_mo_162697.main := OMA.S_mo_162697.sb_main
