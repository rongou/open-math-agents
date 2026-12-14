import OMAStatements.S_arxiv_2502_13771
import Mathlib

-- Problem: arxiv-2502.13771
-- Upstream: https://arxiv.org/abs/2502.13771
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_arxiv_2502_13771

open OMA.S_arxiv_2502_13771

theorem expLinDeriv (c t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (c * x)) (Real.exp (c * t) * c) t := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).exp

theorem nonincrease {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hle : ∀ t ≥ 0, f' t ≤ 0) :
    ∀ t ≥ 0, f t ≤ f 0 := by
  have hanti : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf t).deriv]
        exact hle t (interior_subset ht))
  intro t ht
  exact hanti (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) ht ht

theorem expGrowth {f f' : ℝ → ℝ} (A : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hle : ∀ t ≥ 0, f' t ≤ A * f t) :
    ∀ t ≥ 0, f t ≤ Real.exp (A * t) * f 0 := by
  have hg (t : ℝ) : HasDerivAt (fun x => Real.exp (-A * x) * f x)
      (Real.exp (-A * t) * (f' t - A * f t)) t := by
    apply ((expLinDeriv (-A) t).mul (hf t)).congr_deriv
    ring
  have hanti := nonincrease hg (fun t ht =>
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hle t ht)))
  intro t ht
  have h := hanti t ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (A * t)).le
  rw [← mul_assoc, ← Real.exp_add, show A * t + -A * t = 0 by ring,
    Real.exp_zero, one_mul] at hh
  exact hh

theorem coercivity {M : ℕ} (lam u : Fin M → ℝ) (s lamMin : ℝ)
    (hmin : 0 < lamMin) (hle : ∀ k, lamMin ≤ lam k) (hs : 0 < s) :
    lamMin ^ s * modeNormSq u ≤ fracEnergy lam s u := by
  unfold modeNormSq fracEnergy modeDot specFracLap
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hmin.le (hle k) hs.le) (mul_self_nonneg _)

theorem normDeriv {M : ℕ} (u u' : Fin M → ℝ → ℝ) (t : ℝ)
    (hu : ∀ k, HasDerivAt (u k) (u' k t) t) :
    HasDerivAt (fun x => modeNormSq (fun k => u k x))
      (2 * ∑ k : Fin M, u k t * u' k t) t := by
  unfold modeNormSq modeDot
  have h : HasDerivAt (fun x => ∑ k : Fin M, u k x * u k x)
      (∑ k : Fin M, (u' k t * u k t + u k t * u' k t)) t :=
    HasDerivAt.fun_sum (fun k _ => (hu k).mul (hu k))
  apply h.congr_deriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem energyEq {M : ℕ} (lam u : Fin M → ℝ) (d s : ℝ) :
    (∑ k : Fin M, u k * (-d * specFracLap lam s u k)) =
      -d * fracEnergy lam s u := by
  unfold fracEnergy modeDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem scalarDuhamel (u u' F : ℝ → ℝ) (c : ℝ)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hF : Continuous F)
    (hode : ∀ t, u' t + c * u t = F t) (t : ℝ) :
    u t = Real.exp (-c * t) * u 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * F τ := by
  have hder (x : ℝ) : HasDerivAt (fun y => Real.exp (c * y) * u y)
      (Real.exp (c * x) * F x) x := by
    apply ((expLinDeriv c x).mul (hu x)).congr_deriv
    rw [← hode x]
    ring
  have hcont : Continuous (fun y => Real.exp (c * y) * F y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hF
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hder x) (hcont.intervalIntegrable 0 t)
  change (∫ y in (0 : ℝ)..t, Real.exp (c * y) * F y) =
    Real.exp (c * t) * u t - Real.exp (c * 0) * u 0 at hFTC
  simp only [mul_zero, Real.exp_zero, one_mul] at hFTC
  have hint :
      (∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * F τ) =
      Real.exp (-c * t) * ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * F τ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change Real.exp (-c * (t - x)) * F x = Real.exp (-c * t) * (Real.exp (c * x) * F x)
    rw [show -c * (t - x) = -c * t + c * x by ring, Real.exp_add, mul_assoc]
  rw [hint, hFTC, mul_sub, ← mul_assoc, ← Real.exp_add,
    show -c * t + c * t = 0 by ring, Real.exp_zero, one_mul]
  ring

theorem massDeriv {m : ℕ} (a : Fin m → ℝ) (mass mass' : Fin m → ℝ → ℝ)
    (hmass : ∀ i t, HasDerivAt (mass i) (mass' i t) t) (t : ℝ) :
    HasDerivAt (weightedMass a mass) (∑ i : Fin m, a i * mass' i t) t := by
  unfold weightedMass
  exact HasDerivAt.fun_sum (fun i _ => (hmass i t).const_mul (a i))

end OMA.Aux_arxiv_2502_13771

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_13771.main := by
  open OMA.S_arxiv_2502_13771 OMA.Aux_arxiv_2502_13771 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M lam u v s s₁ s₂ lamMin hpos hmin hle hs _
    refine ⟨?_, ?_, coercivity lam u s lamMin hmin hle hs⟩
    · unfold modeDot specFracLap
      apply Finset.sum_congr rfl
      intro k _
      ring
    · funext k
      simp only [specFracLap, Real.rpow_add (hpos k)]
      ring
  · intro M lam u₀ d s lamMin hd hs _ hmin hle
    have hmode (k : Fin M) (t : ℝ) :
        HasDerivAt (fun τ => fracHeatSemigroup lam d s τ u₀ k)
          (-d * specFracLap lam s (fracHeatSemigroup lam d s t u₀) k) t := by
      unfold fracHeatSemigroup specFracLap
      apply ((expLinDeriv (-d * lam k ^ s) t).mul_const (u₀ k)).congr_deriv
      ring
    have hn (t : ℝ) :
        HasDerivAt (fun τ => modeNormSq (fracHeatSemigroup lam d s τ u₀))
          (2 * (-d * fracEnergy lam s (fracHeatSemigroup lam d s t u₀))) t := by
      have h := normDeriv (fun k τ => fracHeatSemigroup lam d s τ u₀ k)
        (fun k τ => -d * specFracLap lam s (fracHeatSemigroup lam d s τ u₀) k) t
        (fun k => hmode k t)
      convert h using 1
      rw [energyEq]
    refine ⟨hmode, ?_, ?_⟩
    · intro t
      apply ((hn t).const_mul (1 / 2 : ℝ)).congr_deriv
      ring
    · intro t ht
      have hg := expGrowth (-2 * d * lamMin ^ s) hn (fun x _ => by
        have h := coercivity lam (fracHeatSemigroup lam d s x u₀) s lamMin hmin hle hs
        have h' := mul_le_mul_of_nonpos_left h (show -d ≤ 0 by linarith)
        linarith only [h'])
      have hzero : fracHeatSemigroup lam d s 0 u₀ = u₀ := by
        funext k
        simp [fracHeatSemigroup]
      simpa only [hzero] using hg t ht
  · intro m a mass mass' K₁ K₂ hm hconstraint
    have hW := massDeriv a mass mass' hm
    constructor
    · intro h₁ h₂
      apply nonincrease hW
      intro t ht
      simpa only [h₁, h₂, zero_mul, add_zero] using hconstraint t ht
    · intro h₁ t ht
      have hg (x : ℝ) := (hW x).add_const (K₂ / K₁)
      have hmul : K₁ * (K₂ / K₁) = K₂ := by
        field_simp
      have hbound := expGrowth K₁ hg (fun x hx => by
        rw [mul_add, hmul]
        exact hconstraint x hx) t ht
      linarith only [hbound]
  · intro M lam u u' F d s lamMin C hd hs _ hmin hle hu hF hode
    constructor
    · intro k t
      simpa only [neg_mul] using scalarDuhamel (u k) (u' k) (F k) (d * lam k ^ s) (hu k)
        (hF k) (hode k) t
    · intro hreact
      have hn (t : ℝ) := normDeriv u u' t (fun k => hu k t)
      apply expGrowth (2 * (C - d * lamMin ^ s)) hn
      intro t ht
      have hco := coercivity lam (fun k => u k t) s lamMin hmin hle hs
      have hsum : (∑ k : Fin M, u k t * u' k t) =
          (∑ k : Fin M, u k t * F k t) - d * fracEnergy lam s (fun k => u k t) := by
        unfold fracEnergy modeDot specFracLap
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [← hode k t]
        ring
      rw [hsum]
      have hco' := mul_le_mul_of_nonneg_left hco hd.le
      have hr := hreact t ht
      linarith only [hco', hr]
