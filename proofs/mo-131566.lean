import OMAStatements.S_mo_131566
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory ProbabilityTheory

namespace OMA.PerelmanProof

private theorem entropy (M : Type) [MeasurableSpace M] (μ : Measure M)
    (n : ℕ) (τ : ℝ) (f : M → ℝ) (hτ : 0 < τ) :
    let u : M → ℝ := fun x => (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f x)
    Integrable u μ → Integrable (fun x => f x * u x) μ → ∫ x, u x ∂μ = 1 →
    ∫ x, (-f x + (n : ℝ) / 2) * u x ∂μ =
      -(-(∫ x, u x * Real.log (u x) ∂μ)) +
        ((n : ℝ) / 2) * (1 + Real.log (4 * Real.pi * τ)) := by
  intro u hu hfu hmass
  let c : ℝ := (n : ℝ) / 2
  let b : ℝ := 4 * Real.pi * τ
  have hb : 0 < b := by dsimp [b]; positivity
  have hlog (x : M) : Real.log (u x) = -f x + (-c * Real.log b) := by
    change Real.log (b ^ (-(n : ℝ) / 2) * Real.exp (-f x)) = _
    rw [Real.log_mul (Real.rpow_pos_of_pos hb _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hb, Real.log_exp]
    dsimp [c]
    ring
  have hneg : Integrable (fun x => -(f x * u x)) μ := hfu.neg
  have hleft : (fun x => (-f x + c) * u x) =
      fun x => -(f x * u x) + c * u x := by
    funext x
    ring
  have hright : (fun x => u x * Real.log (u x)) =
      fun x => -(f x * u x) + (-c * Real.log b) * u x := by
    funext x
    rw [hlog]
    ring
  change ∫ x, (-f x + c) * u x ∂μ =
    -(-(∫ x, u x * Real.log (u x) ∂μ)) + c * (1 + Real.log b)
  rw [hleft, hright, integral_add hneg (hu.const_mul c),
    integral_add hneg (hu.const_mul (-c * Real.log b)),
    integral_const_mul c u, integral_const_mul (-c * Real.log b) u, hmass]
  ring

private theorem gaussian_moment (τ : ℝ) (hτ : 0 < τ) :
    let g : ℝ → ℝ := fun x =>
      (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (4 * τ))
    Integrable g ∧ (∫ x, g x) = 1 ∧
      (∫ x, (x ^ 2 / (4 * τ)) * g x) = 1 / 2 := by
  intro g
  let v : NNReal := ⟨2 * τ, by positivity⟩
  have hv : v ≠ 0 := by
    intro h
    have hh := congrArg (fun w : NNReal => (w : ℝ)) h
    change 2 * τ = 0 at hh
    linarith
  have hb : 0 < 4 * Real.pi * τ := by positivity
  have hg : g = gaussianPDFReal 0 v := by
    rw [gaussianPDFReal_def]
    funext x
    change (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (4 * τ)) =
      (Real.sqrt (2 * Real.pi * (2 * τ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (2 * τ)))
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
    simp only [sub_zero]
    congr 3 <;> ring
  have hvar : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
    have h := variance_eq_integral (μ := gaussianReal 0 v) measurable_id.aemeasurable
    rw [variance_id_gaussianReal] at h
    simpa only [id_eq, integral_id_gaussianReal, sub_zero] using h.symm
  have hscaled :
      (∫ x : ℝ, (fun t : ℝ => t ^ 2 / (4 * τ)) x ∂gaussianReal 0 v) = 1 / 2 := by
    rw [integral_div, hvar]
    change 2 * τ / (4 * τ) = 1 / 2
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul hv] at hscaled
  rw [hg]
  refine ⟨integrable_gaussianPDFReal 0 v, integral_gaussianPDFReal_eq_one 0 hv, ?_⟩
  simpa only [smul_eq_mul, mul_comm] using hscaled

private theorem euclidean (n : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    let f : (Fin n → ℝ) → ℝ := fun x => (∑ i : Fin n, (x i) ^ 2) / (4 * τ)
    let u : (Fin n → ℝ) → ℝ := fun x =>
      (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f x)
    ∫ x : Fin n → ℝ, u x = 1 ∧
    ∫ x : Fin n → ℝ, f x * u x = (n : ℝ) / 2 ∧
    ∫ x : Fin n → ℝ, (-f x + (n : ℝ) / 2) * u x = 0 := by
  intro f u
  let b := 4 * Real.pi * τ
  let g : ℝ → ℝ := fun x => b ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (4 * τ))
  let q : ℝ → ℝ := fun x => (x ^ 2 / (4 * τ)) * g x
  have ⟨hg, hgm, hqm⟩ : Integrable g ∧ (∫ x, g x) = 1 ∧
      (∫ x, q x) = 1 / 2 := gaussian_moment τ hτ
  have hq : Integrable q := by
    by_contra hn
    rw [integral_undef hn] at hqm
    norm_num at hqm
  have hb : 0 < b := by dsimp [b]; positivity
  have hprod : u = fun x => ∏ i : Fin n, g (x i) := by
    funext x
    change b ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i : Fin n, x i ^ 2) / (4 * τ))) =
      ∏ i : Fin n, b ^ (-(1 : ℝ) / 2) * Real.exp (-(x i) ^ 2 / (4 * τ))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_mul_natCast hb.le, ← Real.exp_sum]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← neg_div]
    congr 2
    ring
  have hu : Integrable u := by
    rw [hprod, volume_pi]
    exact Integrable.fintype_prod_dep (f := fun _ : Fin n => g) fun _ => hg
  have hm : (∫ x, u x) = 1 := by
    rw [hprod, integral_fintype_prod_volume_eq_prod (fun _ : Fin n => g)]
    simp [hgm]
  let F (i : Fin n) : Fin n → ℝ → ℝ := Function.update (fun _ => g) i q
  have hF (i : Fin n) : Integrable (fun x : Fin n → ℝ => ∏ j, F i j (x j)) := by
    rw [volume_pi]
    apply Integrable.fintype_prod_dep
    intro j
    by_cases h : j = i
    · subst j
      simpa [F] using hq
    · simpa [F, Function.update_of_ne h] using hg
  have hFm (i : Fin n) :
      (∫ x : Fin n → ℝ, ∏ j, F i j (x j)) = 1 / 2 := by
    rw [integral_fintype_prod_volume_eq_prod (F i)]
    rw [Finset.prod_eq_single i]
    · simpa [F] using hqm
    · intro j _ hj
      simpa [F, Function.update_of_ne hj] using hgm
    · simp
  have hterm (i : Fin n) (x : Fin n → ℝ) :
      (x i ^ 2 / (4 * τ)) * u x = ∏ j, F i j (x j) := by
    rw [hprod]
    have he : (fun j => F i j (x j)) =
        Function.update (fun j => g (x j)) i (q (x i)) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [F]
      · simp [F, Function.update_of_ne h]
    change (x i ^ 2 / (4 * τ)) * (∏ j, g (x j)) = _
    rw [he, Finset.prod_update_of_mem (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => g (x j)) (Finset.mem_univ i)]
    simp only [q, Finset.sdiff_singleton_eq_erase, mul_assoc]
  have hsum : (fun x => f x * u x) =
      fun x => ∑ i : Fin n, ∏ j, F i j (x j) := by
    funext x
    change ((∑ i : Fin n, x i ^ 2) / (4 * τ)) * u x = _
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hterm i x
  have hi : Integrable (fun x => f x * u x) := by
    rw [hsum]
    exact integrable_finsetSum _ fun i _ => hF i
  have hmu : (∫ x, f x * u x) = (n : ℝ) / 2 := by
    rw [hsum, integral_finsetSum _ (fun i _ => hF i)]
    simp [hFm, div_eq_mul_inv]
  refine ⟨hm, hmu, ?_⟩
  have he : (fun x => (-f x + (n : ℝ) / 2) * u x) =
      fun x => -(f x * u x) + ((n : ℝ) / 2) * u x := by
    funext x
    ring
  have hin : Integrable (fun x => -(f x * u x)) := hi.neg
  rw [he, integral_add hin (hu.const_mul ((n : ℝ) / 2)),
    integral_neg, integral_const_mul ((n : ℝ) / 2) u, hm, hmu]
  ring

end OMA.PerelmanProof

theorem OMA.solution : type_of% @OMA.S_mo_131566.main :=
  ⟨OMA.PerelmanProof.entropy, OMA.PerelmanProof.euclidean⟩
