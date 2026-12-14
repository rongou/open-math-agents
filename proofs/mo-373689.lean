import OMAStatements.S_mo_373689
import Mathlib

open MeasureTheory

private lemma periodD {f : ℝ → ℝ} {l : ℝ} (hf : Differentiable ℝ f)
    (hp : Function.Periodic f l) : Function.Periodic (deriv f) l := by
  intro t
  have he : (fun y : ℝ => f (y + l)) = f := funext hp
  have hs := (hf (t + l)).hasDerivAt.comp t ((hasDerivAt_id t).add_const l)
  have hh : HasDerivAt (fun y : ℝ => f (y + l)) (deriv f (t + l)) t := by
    convert hs using 1 <;> first | rfl | simp
  rw [he] at hh
  exact hh.unique (hf t).hasDerivAt

 theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hfc := hf.continuous
  have hdc := hf.continuous_deriv (by simp)
  let p : ℝ → ℝ := fun t => (f t) ^ 2 + (deriv f t) ^ 2
  let r : ℝ → ℝ := fun t => 2 * f t * deriv f t
  have hpc : Continuous p := (hfc.pow 2).add (hdc.pow 2)
  have hrc : Continuous r := (continuous_const.mul hfc).mul hdc
  have hpper : Function.Periodic p ℓ := by
    intro t
    simp only [p, hper t, periodD hfd hper t]
  have hder (t : ℝ) : HasDerivAt (f ^ 2) (r t) t := by
    simpa [r] using (hfd t).hasDerivAt.pow 2
  let I := ∫ t in x..x + ℓ, p t
  have hbase : I = ∫ t in (0 : ℝ)..ℓ, p t := by
    simpa [I] using hpper.intervalIntegral_add_eq x 0
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc x (x + ℓ)) : f x ^ 2 - I ≤ p t := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ^ 2)
      (fun y _ => hder y) (hrc.intervalIntegrable (μ := volume) t (x + ℓ))
    change (∫ y in t..x + ℓ, r y) = f (x + ℓ) ^ 2 - f t ^ 2 at hft
    rw [hper x] at hft
    have hmono : (∫ y in t..x + ℓ, r y) ≤ ∫ y in t..x + ℓ, p y := by
      apply intervalIntegral.integral_mono_on ht.2 (hrc.intervalIntegrable _ _) (hpc.intervalIntegrable _ _)
      intro y hy
      dsimp [r, p]
      nlinarith [sq_nonneg (f y - deriv f y)]
    have hsub : (∫ y in t..x + ℓ, p y) ≤ I := by
      apply intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl _ (hpc.intervalIntegrable _ _)
      exact Filter.Eventually.of_forall (fun y => add_nonneg (sq_nonneg (f y)) (sq_nonneg (deriv f y)))
    dsimp [p]
    linarith [sq_nonneg (deriv f t)]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := x) (b := x + ℓ)
    (by linarith) (continuous_const.intervalIntegrable _ _) (hpc.intervalIntegrable _ _) hpoint
  change (∫ _ in x..x + ℓ, f x ^ 2 - I) ≤ I at hi
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith : x ≤ x + ℓ)
    (fun t _ => add_nonneg (sq_nonneg (f t)) (sq_nonneg (deriv f t)))
  change f x ^ 2 ≤ (ℓ / 2 + 2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, p t
  rw [← hbase]
  have hc : 1 + 1 / ℓ ≤ ℓ / 2 + 2 / ℓ := by
    field_simp
    nlinarith [sq_nonneg (ℓ - 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hI)
  field_simp
  nlinarith
