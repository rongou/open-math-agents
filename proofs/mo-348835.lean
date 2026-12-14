import OMAStatements.S_mo_348835
import Mathlib

-- Problem: mo-348835
-- Upstream: https://mathoverflow.net/questions/348835
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_348835

open OMA.S_mo_348835

lemma gron {f d : ℝ → ℝ} {K C : ℝ}
    (hd : ∀ t, HasDerivAt f (d t) t)
    (hb : ∀ t, 0 ≤ t → d t ≤ K * f t + C)
    (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ gronwallBound (f 0) K C t := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (a := 0) (b := t) (f' := d) (K := K) (ε := C)
    hc.continuousOn
    (fun x _ r hr => by
      simpa only [slope_def_module, smul_eq_mul] using
        ((hd x).hasDerivWithinAt (s := Set.Ici x)).liminf_right_slope_le hr)
    (le_refl (f 0)) (fun x hx => hb x hx.1) t ⟨ht, le_rfl⟩
  simpa using h

lemma h_l2_deriv {M : ℕ} {u d : Fin M → ℝ → ℝ}
    (hd : ∀ k t, HasDerivAt (u k) (d k t) t) (t : ℝ) :
    HasDerivAt (fun τ => l2NormSq (fun k => u k τ))
      (∑ k : Fin M, 2 * u k t * d k t) t := by
  unfold l2NormSq
  refine HasDerivAt.fun_sum (A := fun k τ => u k τ ^ 2)
    (A' := fun k => 2 * u k t * d k t) ?_
  intro k _
  convert (hd k t).fun_pow 2 using 1 <;> first | rfl | ring

lemma h_h1_deriv {M : ℕ} (lam : Fin M → ℝ) {u d : Fin M → ℝ → ℝ}
    (hd : ∀ k t, HasDerivAt (u k) (d k t) t) (t : ℝ) :
    HasDerivAt (fun τ => h1NormSq lam (fun k => u k τ))
      (∑ k : Fin M, 2 * lam k * u k t * d k t) t := by
  unfold h1NormSq
  refine HasDerivAt.fun_sum (A := fun k τ => lam k * u k τ ^ 2)
    (A' := fun k => 2 * lam k * u k t * d k t) ?_
  intro k _
  convert ((hd k t).fun_pow 2).const_mul (lam k) using 1 <;> first | rfl | ring

lemma h_l2_nonneg {M : ℕ} (u : Fin M → ℝ) : 0 ≤ l2NormSq u := by
  unfold l2NormSq
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

lemma h_h1_nonneg {M : ℕ} (lam u : Fin M → ℝ) (hl : ∀ k, 0 < lam k) :
    0 ≤ h1NormSq lam u := by
  unfold h1NormSq
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hl k).le (sq_nonneg _)

lemma h_l2_cont {M : ℕ} {u : Fin M → ℝ → ℝ} (hu : ∀ k, Continuous (u k)) :
    Continuous (fun t => l2NormSq (fun k => u k t)) := by
  unfold l2NormSq
  exact continuous_finsetSum _ (fun k _ => (hu k).pow 2)

lemma part_one (F F' : ℝ → ℝ) (L : ℝ) (_hL : 0 ≤ L)
    (hd : ∀ s, HasDerivAt F (F' s) s) (hb : ∀ s, |F' s| ≤ L) :
    (∀ x y, |F x - F y| ≤ L * |x - y|) ∧
    (∀ x, F x ^ 2 ≤ 2 * F 0 ^ 2 + 2 * L ^ 2 * x ^ 2) := by
  have hLip : ∀ x y, |F x - F y| ≤ L * |x - y| := by
    intro x y
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.univ) (fun z _ => (hd z).hasDerivWithinAt)
        (fun z _ => by simpa only [Real.norm_eq_abs] using hb z)
        convex_univ (Set.mem_univ y) (Set.mem_univ x))
  refine ⟨hLip, fun x => ?_⟩
  have h := hLip x 0
  rw [sub_zero] at h
  have hs := pow_le_pow_left₀ (abs_nonneg (F x - F 0)) h 2
  rw [sq_abs, mul_pow, sq_abs] at hs
  nlinarith [sq_nonneg (F x - 2 * F 0)]

lemma part_two {M : ℕ} (lam : Fin M → ℝ) (u d F : Fin M → ℝ → ℝ)
    (C₀ C₁ : ℝ) (hl : ∀ k, 0 < lam k) (_h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (hd : ∀ k t, HasDerivAt (u k) (d k t) t)
    (he : ∀ k t, d k t + lam k * u k t = F k t)
    (hb : ∀ t, 0 ≤ t → l2NormSq (fun k => F k t) ≤
      C₀ + C₁ * l2NormSq (fun k => u k t)) :
    (∀ t, 0 ≤ t →
      HasDerivAt (fun τ => l2NormSq (fun k => u k τ))
        (∑ k : Fin M, 2 * u k t * d k t) t ∧
      (∑ k : Fin M, 2 * u k t * d k t) + 2 * h1NormSq lam (fun k => u k t) ≤
        C₀ + (1 + C₁) * l2NormSq (fun k => u k t)) ∧
    (∀ t, 0 ≤ t → l2NormSq (fun k => u k t) ≤
      Real.exp ((1 + C₁) * t) * l2NormSq (fun k => u k 0) +
        (C₀ / (1 + C₁)) * (Real.exp ((1 + C₁) * t) - 1)) := by
  have henergy : ∀ t, 0 ≤ t →
      (∑ k : Fin M, 2 * u k t * d k t) + 2 * h1NormSq lam (fun k => u k t) ≤
        C₀ + (1 + C₁) * l2NormSq (fun k => u k t) := by
    intro t ht
    have h : (∑ k : Fin M, (2 * u k t * d k t + 2 * (lam k * u k t ^ 2))) ≤
        ∑ k : Fin M, ((F k t)^2 + (u k t)^2) := by
      apply Finset.sum_le_sum
      intro k _
      rw [← he k t]
      nlinarith [sq_nonneg (d k t + lam k * u k t - u k t)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have h' := hb t ht
    unfold h1NormSq l2NormSq at *
    linarith
  refine ⟨fun t ht => ⟨h_l2_deriv hd t, henergy t ht⟩, fun t ht => ?_⟩
  have hgd := gron (K := 1 + C₁) (C := C₀) (h_l2_deriv hd)
    (fun s hs => by
      have hh := henergy s hs
      have hn := h_h1_nonneg lam (fun k => u k s) hl
      linarith) t ht
  rw [gronwallBound_of_K_ne_0 (by linarith : 1 + C₁ ≠ 0)] at hgd
  simpa only [mul_comm (l2NormSq (fun k => u k 0))] using hgd

lemma part_three {M : ℕ} (lam : Fin M → ℝ) (u d F : Fin M → ℝ → ℝ)
    (_hl : ∀ k, 0 < lam k)
    (hd : ∀ k t, HasDerivAt (u k) (d k t) t)
    (hcd : ∀ k, Continuous (d k)) (hcF : ∀ k, Continuous (F k))
    (he : ∀ k t, d k t + lam k * u k t = F k t)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => d k τ)) + h1NormSq lam (fun k => u k t) ≤
      h1NormSq lam (fun k => u k 0) + ∫ τ in (0 : ℝ)..t, l2NormSq (fun k => F k τ) ∧
    (∫ τ in (0 : ℝ)..t, h2NormSq lam (fun k => u k τ)) ≤
      2 * (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => F k τ)) +
      2 * (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => d k τ)) := by
  have hcu : ∀ k, Continuous (u k) := fun k =>
    continuous_iff_continuousAt.mpr fun s => (hd k s).continuousAt
  have hcd2 := h_l2_cont hcd
  have hcF2 := h_l2_cont hcF
  let D : ℝ → ℝ := fun s => ∑ k : Fin M, 2 * lam k * u k s * d k s
  have hcD : Continuous D := by
    unfold D
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul (hcu k)).mul (hcd k))
  have hD : (∫ τ in (0 : ℝ)..t, D τ) =
      h1NormSq lam (fun k => u k t) - h1NormSq lam (fun k => u k 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => h_h1_deriv lam hd s) (hcD.intervalIntegrable 0 t)
  constructor
  · have hpoint : ∀ s, l2NormSq (fun k => d k s) + D s ≤ l2NormSq (fun k => F k s) := by
      intro s
      unfold l2NormSq D
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      dsimp only
      rw [← he k s]
      nlinarith [sq_nonneg (lam k * u k s)]
    have hi := intervalIntegral.integral_mono (μ := MeasureTheory.volume) ht
      ((hcd2.add hcD).intervalIntegrable 0 t) (hcF2.intervalIntegrable 0 t) hpoint
    simp only [Pi.add_apply] at hi
    rw [intervalIntegral.integral_add (hcd2.intervalIntegrable 0 t)
      (hcD.intervalIntegrable 0 t), hD] at hi
    linarith
  · have hh2 : Continuous (fun s => h2NormSq lam (fun k => u k s)) := by
      unfold h2NormSq
      exact continuous_finsetSum _ fun k _ => (continuous_const.mul (hcu k)).pow 2
    have hpoint : ∀ s, h2NormSq lam (fun k => u k s) ≤
        2 * l2NormSq (fun k => F k s) + 2 * l2NormSq (fun k => d k s) := by
      intro s
      unfold h2NormSq l2NormSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      dsimp only
      rw [← he k s]
      nlinarith [sq_nonneg (2 * d k s + lam k * u k s)]
    have hF : Continuous (fun s => 2 * l2NormSq (fun k => F k s)) :=
      continuous_const.mul hcF2
    have hd2 : Continuous (fun s => 2 * l2NormSq (fun k => d k s)) :=
      continuous_const.mul hcd2
    have hi := intervalIntegral.integral_mono (μ := MeasureTheory.volume) ht
      (hh2.intervalIntegrable 0 t) ((hF.add hd2).intervalIntegrable 0 t) hpoint
    simp only [Pi.add_apply] at hi
    rw [intervalIntegral.integral_add (hF.intervalIntegrable 0 t) (hd2.intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
    exact hi

lemma cs_bound {M : ℕ} (w F : Fin M → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hb : l2NormSq F ≤ L ^ 2 * l2NormSq w) :
    (∑ k : Fin M, w k * F k) ≤ L * l2NormSq w := by
  have hw := h_l2_nonneg w
  have hf := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hf
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ w F
  change (∑ k : Fin M, w k * F k) ≤
    Real.sqrt (l2NormSq w) * Real.sqrt (l2NormSq F) at h
  calc
    (∑ k : Fin M, w k * F k) ≤ _ := h
    _ ≤ Real.sqrt (l2NormSq w) * (L * Real.sqrt (l2NormSq w)) :=
      mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)
    _ = L * l2NormSq w := by
      calc
        Real.sqrt (l2NormSq w) * (L * Real.sqrt (l2NormSq w)) =
            L * Real.sqrt (l2NormSq w) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hw]

lemma part_four {M : ℕ} (lam : Fin M → ℝ)
    (u du Fu v dv Fv : Fin M → ℝ → ℝ) (L : ℝ)
    (hl : ∀ k, 0 < lam k) (hL : 0 ≤ L)
    (hu : ∀ k t, HasDerivAt (u k) (du k t) t)
    (hv : ∀ k t, HasDerivAt (v k) (dv k t) t)
    (heu : ∀ k t, du k t + lam k * u k t = Fu k t)
    (hev : ∀ k t, dv k t + lam k * v k t = Fv k t)
    (hb : ∀ t, 0 ≤ t → l2NormSq (fun k => Fu k t - Fv k t) ≤
      L ^ 2 * l2NormSq (fun k => u k t - v k t)) :
    (∀ t, 0 ≤ t → l2NormSq (fun k => u k t - v k t) ≤
      Real.exp (2 * L * t) * l2NormSq (fun k => u k 0 - v k 0)) ∧
    ((∀ k, u k 0 = v k 0) → ∀ k t, 0 ≤ t → u k t = v k t) := by
  let w : Fin M → ℝ → ℝ := fun k t => u k t - v k t
  let d : Fin M → ℝ → ℝ := fun k t => du k t - dv k t
  let F : Fin M → ℝ → ℝ := fun k t => Fu k t - Fv k t
  have hd : ∀ k t, HasDerivAt (w k) (d k t) t := fun k t => (hu k t).sub (hv k t)
  have he : ∀ k t, d k t + lam k * w k t = F k t := by
    intro k t
    dsimp [w, d, F]
    linarith [heu k t, hev k t, mul_sub (lam k) (u k t) (v k t)]
  have henergy : ∀ t, 0 ≤ t →
      (∑ k : Fin M, 2 * w k t * d k t) ≤ 2 * L * l2NormSq (fun k => w k t) + 0 := by
    intro t ht
    have h := cs_bound (fun k => w k t) (fun k => F k t) L hL (hb t ht)
    have hs : (∑ k : Fin M, 2 * w k t * d k t) ≤
        ∑ k : Fin M, 2 * (w k t * F k t) := by
      apply Finset.sum_le_sum
      intro k _
      rw [← he k t]
      nlinarith [mul_nonneg (hl k).le (sq_nonneg (w k t))]
    rw [← Finset.mul_sum] at hs
    linarith
  have hbound : ∀ t, 0 ≤ t → l2NormSq (fun k => w k t) ≤
      Real.exp (2 * L * t) * l2NormSq (fun k => w k 0) := by
    intro t ht
    have h := gron (K := 2 * L) (C := 0) (h_l2_deriv hd) henergy t ht
    rwa [gronwallBound_ε0, mul_comm] at h
  refine ⟨hbound, fun h0 k t ht => ?_⟩
  have hz : l2NormSq (fun k => w k 0) = 0 := by
    simp [l2NormSq, w, h0]
  have hh := hbound t ht
  rw [hz, mul_zero] at hh
  have hk : w k t ^ 2 ≤ l2NormSq (fun k => w k t) := by
    unfold l2NormSq
    exact Finset.single_le_sum (fun i _ => sq_nonneg (w i t)) (Finset.mem_univ k)
  have hw : w k t = 0 := by nlinarith
  exact sub_eq_zero.mp hw

end OMA.Aux_mo_348835

theorem OMA.solution : type_of% @OMA.S_mo_348835.main := by
  refine ⟨OMA.Aux_mo_348835.part_one, ?_, ?_, ?_⟩
  · intro M
    exact OMA.Aux_mo_348835.part_two
  · intro M
    exact OMA.Aux_mo_348835.part_three
  · intro M
    exact OMA.Aux_mo_348835.part_four
