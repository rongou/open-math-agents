import OMAStatements.S_mo_375406
open OMA.S_mo_375406
open MeasureTheory SchwartzMap Filter Set
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace Topology

namespace WaveProof
open Polynomial.Chebyshev
open scoped BigOperators
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

lemma sin_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases h : x = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h]
  field_simp

lemma cos_sinc (x : ℝ) : 1 - Real.cos x = x ^ 2 / 2 * Real.sinc (x / 2) ^ 2 := by
  have H := Real.cos_two_mul' (x / 2)
  rw [show 2 * (x / 2) = x by ring] at H
  rw [H]
  have he := Real.sin_sq_add_cos_sq (x / 2)
  rw [sin_sinc] at he ⊢
  nlinarith

def steps (n : ℕ) : ℝ := (n : ℝ) + 1

lemma steps_pos (n : ℕ) : 0 < steps n := by unfold steps; positivity

lemma steps_top : Tendsto steps atTop atTop := by
  exact Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma cosine_limit (a : ℝ) :
    Tendsto (fun n => steps n ^ 2 * (1 - Real.cos (a / steps n))) atTop (𝓝 (a ^ 2 / 2)) := by
  have H := (Real.continuous_sinc.tendsto 0).comp
    (show Tendsto (fun n => a / steps n / 2) atTop (𝓝 0) by
      simpa using (steps_top.const_div_atTop a).div_const 2)
  simp only [zero_div, Real.sinc_zero, Function.comp_def] at H
  have H' := (H.pow 2).const_mul (a ^ 2 / 2)
  simp only [one_pow, mul_one] at H'
  apply H'.congr
  intro n
  rw [cos_sinc]
  have hn := (steps_pos n).ne'
  field_simp

lemma product_limit (a : ι → ℝ) (s : Finset ι) :
    Tendsto (fun n => steps n ^ 2 * (1 - ∏ i ∈ s, Real.cos (a i / steps n)))
      atTop (𝓝 (∑ i ∈ s, a i ^ 2 / 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have hc := (Real.continuous_cos.tendsto 0).comp (steps_top.const_div_atTop (a i))
    simp only [Real.cos_zero, Function.comp_def] at hc
    have H := (cosine_limit (a i)).add (hc.mul ih)
    rw [one_mul] at H
    exact H.congr (fun n => by ring)

lemma sin_nat_bound (n : ℕ) (x : ℝ) :
    |Real.sin ((n : ℝ) * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc
      _ ≤ |Real.sin ((n : ℝ) * x) * Real.cos x| +
          |Real.cos ((n : ℝ) * x) * Real.sin x| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, add_mul, one_mul]
        exact add_le_add
          ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

lemma cheb_bound (n : ℕ) (c : ℝ) (hc : |c| ≤ 1) :
    |(U ℝ (n : ℤ)).eval c| ≤ steps n := by
  have h := abs_le.mp hc
  by_cases h₁ : c = 1
  · simp [h₁, U_eval_one, steps, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  by_cases h₂ : c = -1
  · rw [h₂, U_eval_neg_one, abs_mul]
    norm_cast
    simp [steps, abs_of_nonneg (le_of_lt (steps_pos n))]
  let θ := Real.arccos c
  have hs : 0 < Real.sin θ := by
    rw [Real.sin_arccos]
    exact Real.sqrt_pos.2 (by nlinarith [lt_of_le_of_ne h.2 h₁, lt_of_le_of_ne h.1 (Ne.symm h₂)])
  have he := U_real_cos θ (n : ℤ)
  rw [Real.cos_arccos h.1 h.2] at he
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hs.ne')
  rw [← abs_mul, he]
  simpa [steps, Nat.cast_succ] using sin_nat_bound (n + 1) θ

lemma cheb_limit {c : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ n, |c n| ≤ 1) (hc₁ : Tendsto c atTop (𝓝 1))
    (hlim : Tendsto (fun n => steps n ^ 2 * (1 - c n)) atTop (𝓝 (a ^ 2 / 2))) :
    Tendsto (fun n : ℕ => (U ℝ (n : ℤ)).eval (c n) / steps n) atTop (𝓝 (Real.sinc a)) := by
  let θ (n : ℕ) := Real.arccos (c n)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa [θ, Function.comp_def] using (Real.continuous_arccos.tendsto 1).comp hc₁
  have hh : Tendsto (fun n => Real.sinc (θ n / 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto (0 / 2)).comp (hθ.div_const 2)
  have hcos n : Real.cos (θ n) = c n :=
    Real.cos_arccos (abs_le.mp (hc n)).1 (abs_le.mp (hc n)).2
  have hroot n :
      Real.sqrt (steps n ^ 2 * (1 - c n) / 2) = steps n * Real.sin (θ n / 2) := by
    have H := Real.cos_two_mul' (θ n / 2)
    rw [show 2 * (θ n / 2) = θ n by ring, hcos] at H
    have E : steps n ^ 2 * (1 - c n) / 2 = (steps n * Real.sin (θ n / 2)) ^ 2 := by
      have E' := Real.sin_sq_add_cos_sq (θ n / 2)
      linear_combination -(steps n ^ 2 / 2) * (H + E')
    rw [E, Real.sqrt_sq (mul_nonneg (steps_pos n).le (Real.sin_nonneg_of_nonneg_of_le_pi
      (by exact div_nonneg (Real.arccos_nonneg _) (by norm_num)) (by linarith [Real.arccos_le_pi (c n), Real.pi_pos])))]
  have hsqrt := ((Real.continuous_sqrt.tendsto (a ^ 2 / 2 / 2)).comp (hlim.div_const 2)).const_mul 2
  have ha' : 2 * Real.sqrt (a ^ 2 / 2 / 2) = a := by
    rw [show a ^ 2 / 2 / 2 = (a / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  rw [ha'] at hsqrt
  have hscaled : Tendsto (fun n => steps n * θ n) atTop (𝓝 a) := by
    have H := hsqrt.div hh one_ne_zero
    rw [div_one] at H
    apply H.congr'
    filter_upwards [hh.eventually_ne one_ne_zero] with n hn
    dsimp [Function.comp_def] at *
    rw [hroot, sin_sinc, mul_left_comm (steps n)]
    field_simp
  have hd : Tendsto (fun n => Real.sinc (θ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp hθ
  have H := ((Real.continuous_sinc.tendsto a).comp hscaled).div hd one_ne_zero
  rw [div_one] at H
  apply H.congr'
  filter_upwards [hd.eventually_ne one_ne_zero] with n hn
  change Real.sinc (steps n * θ n) / Real.sinc (θ n) = _
  by_cases h : θ n = 0
  · have E := hcos n
    rw [h, Real.cos_zero] at E
    simp [h, ← E, U_eval_one, steps, show (n : ℝ) + 1 ≠ 0 by positivity]
  have E := U_real_cos (θ n) (n : ℤ)
  rw [hcos, Int.cast_natCast, sin_sinc (θ n), sin_sinc ((↑n + 1) * θ n)] at E
  change _ * _ = (steps n * θ n) * _ at E
  apply (div_eq_div_iff hn (steps_pos n).ne').2
  apply mul_right_cancel₀ h
  unfold steps at E ⊢
  linear_combination -E

noncomputable def phase (x ξ : V) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * inner ℝ ξ x) * Complex.I)

lemma phase_add (x y : V) : phase (x + y) = phase x * phase y := by
  funext ξ
  simp only [phase, Pi.mul_apply, inner_add_right]
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma phase_zero : phase (0 : V) = 1 := by
  funext ξ
  simp [phase]

def band (u : V) (r : ℝ) : Submodule ℂ (V → ℂ) :=
  Submodule.span ℂ (phase '' {x | |inner ℝ x u| ≤ r})

lemma phase_mem (u x : V) {r : ℝ} (h : |inner ℝ x u| ≤ r) : phase x ∈ band u r :=
  Submodule.subset_span ⟨x, h, rfl⟩

lemma band_mono (u : V) {r s : ℝ} (h : r ≤ s) : band u r ≤ band u s :=
  Submodule.span_mono (Set.image_mono (fun _ hx => le_trans hx h))

lemma band_one (u : V) : 1 ∈ band u 0 := by
  rw [← phase_zero]
  exact phase_mem u 0 (by simp)

lemma band_mul {u : V} {r s : ℝ} {f g : V → ℂ}
    (hf : f ∈ band u r) (hg : g ∈ band u s) : f * g ∈ band u (r + s) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, hx, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨y, hy, rfl⟩ := hg
      rw [← phase_add]
      exact phase_mem u (x + y) (by
        rw [inner_add_left]
        exact (abs_add_le _ _).trans (add_le_add hx hy))
    | zero => simp
    | add f g _ _ hf hg => simpa [mul_add] using (band u (r + s)).add_mem hf hg
    | smul a f _ hf => simpa [mul_smul_comm] using (band u (r + s)).smul_mem a hf
  | zero => simp
  | add f g _ _ hf hg => simpa [add_mul] using (band u (r + s)).add_mem hf hg
  | smul a f _ hf => simpa [smul_mul_assoc] using (band u (r + s)).smul_mem a hf

lemma band_cos (u x : V) :
    (fun ξ => (Real.cos (2 * Real.pi * inner ℝ ξ x) : ℂ)) ∈ band u |inner ℝ x u| := by
  have E : (fun ξ => (Real.cos (2 * Real.pi * inner ℝ ξ x) : ℂ)) =
      (2 : ℂ)⁻¹ • (phase x + phase (-x)) := by
    funext ξ
    simp only [Complex.ofReal_cos, Complex.cos, phase, Pi.smul_apply, Pi.add_apply,
      inner_neg_right, smul_eq_mul, div_eq_mul_inv]
    push_cast
    ring_nf
  rw [E]
  exact (band u _).smul_mem _ ((band u _).add_mem (phase_mem u x le_rfl)
    (phase_mem u (-x) (by simp)))

noncomputable def stencil (b : ι → V) (h : ℝ) (ξ : V) : ℝ :=
  ∏ i, Real.cos (2 * Real.pi * h * inner ℝ ξ (b i))

lemma band_stencil (b : ι → V) (u : V) (h : ℝ) :
    (fun ξ => (stencil b h ξ : ℂ)) ∈ band u (∑ i, |inner ℝ (h • b i) u|) := by
  classical
  unfold stencil
  have H (s : Finset ι) : (fun ξ => (↑(∏ i ∈ s,
      Real.cos (2 * Real.pi * h * inner ℝ ξ (b i))) : ℂ)) ∈
      band u (∑ i ∈ s, |inner ℝ (h • b i) u|) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Complex.ofReal_one]
      exact band_one u
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi, Complex.ofReal_mul]
      have E : (fun ξ => (Real.cos (2 * Real.pi * h * inner ℝ ξ (b i)) : ℂ)) =
          (fun ξ => (Real.cos (2 * Real.pi * inner ℝ ξ (h • b i)) : ℂ)) := by
        funext ξ
        rw [real_inner_smul_right]
        ring_nf
      exact band_mul (E.symm ▸ band_cos u (h • b i)) ih
  exact H Finset.univ

lemma band_cheb (u : V) {h : ℝ} (hh : 0 ≤ h) (c : V → ℝ)
    (hc : (fun ξ => (c ξ : ℂ)) ∈ band u h) (n : ℕ) :
    (fun ξ => (↑((U ℝ (n : ℤ)).eval (c ξ)) : ℂ)) ∈ band u ((n : ℝ) * h) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, U_zero, Polynomial.eval_one, Complex.ofReal_one, zero_mul]
    exact band_one u
  | one =>
    simp only [Nat.cast_one, Int.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Complex.ofReal_mul, Complex.ofReal_ofNat, one_mul]
    exact (band u h).smul_mem (2 : ℂ) hc
  | more n hn hm =>
    simp only [Nat.cast_succ]
    rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega, U_add_two]
    have H := (band u (h + ((n + 1 : ℕ) : ℝ) * h)).smul_mem (2 : ℂ) (band_mul hc hm)
    have E : h + ((n + 1 : ℕ) : ℝ) * h = ((n : ℝ) + 1 + 1) * h := by push_cast; ring
    rw [E] at H
    have Hn := band_mono u (show (n : ℝ) * h ≤ ((n : ℝ) + 1 + 1) * h by nlinarith) hn
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
    convert (band u _).sub_mem H Hn using 1
    funext ξ
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Nat.cast_succ]
    ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

lemma phase_integrable (f : 𝓢(V,ℂ)) (x : V) :
    Integrable (fun ξ => phase x ξ * f ξ) := by
  apply f.integrable.bdd_mul
  · exact (show Continuous (phase x) by unfold phase; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall (fun ξ => (Complex.norm_exp_ofReal_mul_I _).le)

lemma phase_pair (f : 𝓢(V,ℂ)) (x : V) :
    (∫ ξ, phase x ξ * (𝓕⁻ f) ξ) = f x := by
  have H := congrArg (fun g : 𝓢(V,ℂ) => g x) (FourierInvPair.fourier_fourierInv_eq (F := 𝓢(V,ℂ)) f)
  simpa only [SchwartzMap.fourier_coe, Real.fourier_eq', phase, smul_eq_mul] using H

lemma band_pair {u : V} {r : ℝ} (f : 𝓢(V,ℂ)) (g : V → ℂ) (hg : g ∈ band u r)
    (hf : ∀ x, |inner ℝ x u| ≤ r → f x = 0) : (∫ ξ, g ξ * (𝓕⁻ f) ξ) = 0 := by
  suffices H : Integrable (fun ξ => g ξ * (𝓕⁻ f) ξ) ∧ (∫ ξ, g ξ * (𝓕⁻ f) ξ) = 0 from H.2
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x, hx, rfl⟩ := hg
    exact ⟨phase_integrable _ _, (phase_pair f x).trans (hf x hx)⟩
  | zero => simp
  | add g k _ _ hg hk =>
    simp only [Pi.add_apply, add_mul]
    exact ⟨hg.1.add hk.1, by rw [integral_add hg.1 hk.1, hg.2, hk.2, add_zero]⟩
  | smul a g _ hg =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact ⟨hg.1.const_mul _, by rw [integral_const_mul, hg.2, mul_zero]⟩

lemma abs_stencil (b : ι → V) (h : ℝ) (ξ : V) : |stencil b h ξ| ≤ 1 := by
  rw [stencil, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

lemma stencil_limit (b : OrthonormalBasis ι ℝ V) (r : ℝ) (hr : 0 ≤ r) (ξ : V) :
    Tendsto (fun n : ℕ => (U ℝ (n : ℤ)).eval (stencil b (r / steps n) ξ) / steps n) atTop
      (𝓝 (Real.sinc (r * (2 * Real.pi * ‖ξ‖)))) := by
  let a i := r * (2 * Real.pi * inner ℝ ξ (b i))
  have E n : stencil b (r / steps n) ξ = ∏ i, Real.cos (a i / steps n) := by
    unfold stencil
    congr 1
    funext i
    congr 1
    dsimp [a]
    ring
  simp_rw [E]
  apply cheb_limit (by positivity)
  · intro n
    rw [← E]
    exact abs_stencil _ _ _
  · have H (i : ι) := (Real.continuous_cos.tendsto 0).comp (steps_top.const_div_atTop (a i))
    simpa [Function.comp_def] using tendsto_finset_prod Finset.univ (fun i _ => H i)
  · have H := product_limit a Finset.univ
    have Hnorm : ∑ i, inner ℝ ξ (b i) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner ξ ξ]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (b i) ξ, pow_two]
    convert H using 2
    rw [show (r * (2 * Real.pi * ‖ξ‖)) ^ 2 / 2 =
        (r * (2 * Real.pi)) ^ 2 / 2 * ‖ξ‖ ^ 2 by ring, ← Hnorm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring

lemma stencil_band_basis (b : OrthonormalBasis ι ℝ V) (j : ι) {h : ℝ} (hh : 0 ≤ h) :
    (fun ξ => (stencil b h ξ : ℂ)) ∈ band (b j) h := by
  classical
  convert band_stencil b (b j) h using 2
  simp [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal, mul_ite, abs_ite, abs_of_nonneg hh]

lemma multiplier_pair (b : OrthonormalBasis ι ℝ V) (j : ι) (t : ℝ) (f : 𝓢(V,ℂ))
    (hf : ∀ x, |inner ℝ x (b j)| ≤ max t 0 → f x = 0) :
    (∫ ξ, multiplier t ξ * (𝓕⁻ f) ξ) = 0 := by
  let r := max t 0
  have hr : 0 ≤ r := le_max_right _ _
  let c (n : ℕ) := stencil b (r / steps n)
  let g (n : ℕ) (ξ : V) : ℂ := ↑((U ℝ (n : ℤ)).eval (c n ξ))
  have hg (n : ℕ) : g n ∈ band (b j) r := by
    have H := band_cheb (b j) (div_nonneg hr (steps_pos n).le) (c n)
      (stencil_band_basis b j (div_nonneg hr (steps_pos n).le)) n
    apply band_mono _ _ H
    rw [← mul_div_assoc, div_le_iff₀ (steps_pos n)]
    unfold steps
    nlinarith
  let F (n : ℕ) (ξ : V) : ℂ := (↑(r / steps n) * g n ξ) * (𝓕⁻ f) ξ
  have hzero (n : ℕ) : (∫ ξ, F n ξ) = 0 := by
    change (∫ ξ, (↑(r / steps n) * g n ξ) * _) = 0
    simp_rw [mul_assoc, integral_const_mul, band_pair f _ (hg n) hf, mul_zero]
  have hlim : Tendsto (fun n => ∫ ξ, F n ξ) atTop
      (𝓝 (∫ ξ, multiplier t ξ * (𝓕⁻ f) ξ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ => r * ‖(𝓕⁻ f) ξ‖)
    · intro n
      apply Continuous.aestronglyMeasurable
      have hc : Continuous (c n) := continuous_finset_prod _ (fun i _ =>
        Real.continuous_cos.comp (continuous_const.mul (by fun_prop)))
      unfold F g
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        ((U ℝ (n : ℤ)).continuous.comp hc))).mul (SchwartzMap.continuous _)
    · exact (SchwartzMap.integrable (𝓕⁻ f)).norm.const_mul _
    · intro n
      apply Eventually.of_forall
      intro ξ
      have H := cheb_bound n (c n ξ) (abs_stencil _ _ _)
      simp only [F, g, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr (steps_pos n).le)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ r / steps n * steps n := mul_le_mul_of_nonneg_left H (div_nonneg hr (steps_pos n).le)
        _ = r := div_mul_cancel₀ _ (steps_pos n).ne'
    · apply Eventually.of_forall
      intro ξ
      have H := Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((stencil_limit b r hr ξ).const_mul r)
      have H' := H.mul_const ((𝓕⁻ f) ξ)
      simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_div, multiplier,
        F, g, c, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, r] using H'
  have H₀ : Tendsto (fun n => ∫ ξ, F n ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (hzero n).symm)
  exact tendsto_nhds_unique hlim H₀

lemma exists_basis_vector (u : V) (hu : ‖u‖ = 1) :
    ∃ (w : Finset V) (b : OrthonormalBasis (↥w) ℝ V) (j : ↥w), b j = u := by
  classical
  have ho : Orthonormal ℝ (Subtype.val : ({u} : Set V) → V) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : V) = u := i.property
    have hj : (j : V) = u := j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    simp [hi, hj, hij, real_inner_self_eq_norm_sq, hu]
  obtain ⟨w, b, hw, hb⟩ := ho.exists_orthonormalBasis_extension
  let j : w := ⟨u, hw (by simp)⟩
  exact ⟨w, b, j, congrFun hb j⟩

lemma vanishes_slice (f : 𝓢(ℝ × V,ℂ)) {s : Set (ℝ × V)}
    (hf : tsupport (f : (ℝ × V) → ℂ) ⊆ sᶜ) {t : ℝ} {x : V} (hx : (t,x) ∈ s) :
    slice t f x = 0 := by
  change f (t,x) = 0
  by_contra h
  exact (hf (subset_closure h)) hx

lemma dsupport_wave {q : ℝ × V} (hq : q ∈ Distribution.dsupport (wave : 𝓢'(ℝ × V,ℂ))) :
    ‖q.2‖ ≤ q.1 := by
  classical
  unfold Distribution.dsupport at hq
  have hw (s : Set (ℝ × V)) (hs : IsClosed s)
      (hv : Distribution.IsVanishingOn (wave : 𝓢'(ℝ × V,ℂ)) sᶜ) : q ∈ s :=
    Set.mem_sInter.mp hq s ⟨hv, hs⟩
  have ht : 0 ≤ q.1 := by
    apply hw {p | 0 ≤ p.1} (isClosed_le continuous_const continuous_fst)
    intro f hf
    change (∫ t : ℝ, ∫ ξ : V, multiplier t ξ * (𝓕⁻ (slice t f)) ξ) = 0
    suffices H : ∀ t : ℝ, (∫ ξ : V, multiplier t ξ * (𝓕⁻ (slice t f)) ξ) = 0 by
      simp_rw [H, integral_zero]
    intro t
    by_cases h : 0 ≤ t
    · have H : slice t f = 0 := by
        ext x
        exact vanishes_slice f hf h
      simp [H]
    · simp [multiplier, max_eq_right (le_of_not_ge h)]
  by_contra! h
  have hx : 0 < ‖q.2‖ := ht.trans_lt h
  let u := ‖q.2‖⁻¹ • q.2
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, abs_of_nonneg (inv_nonneg.mpr hx.le), hx.ne']
  obtain ⟨w, b, j, hb⟩ := exists_basis_vector u hu
  have hmem : q ∈ {p : ℝ × V | |inner ℝ p.2 u| ≤ max p.1 0} := by
    apply hw _ (isClosed_le (continuous_snd.inner continuous_const).abs
      (continuous_fst.max continuous_const))
    intro f hf
    change (∫ t : ℝ, ∫ ξ : V, multiplier t ξ * (𝓕⁻ (slice t f)) ξ) = 0
    suffices H : ∀ t : ℝ, (∫ ξ : V, multiplier t ξ * (𝓕⁻ (slice t f)) ξ) = 0 by
      simp_rw [H, integral_zero]
    intro t
    apply multiplier_pair b j t
    intro x hx'
    rw [hb] at hx'
    exact vanishes_slice f hf hx'
  change |inner ℝ q.2 u| ≤ max q.1 0 at hmem
  rw [max_eq_left ht, show inner ℝ q.2 u = ‖q.2‖ by
    rw [show u = ‖q.2‖⁻¹ • q.2 from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp, abs_of_nonneg hx.le] at hmem
  exact (not_le_of_gt h) hmem
end WaveProof

theorem OMA.solution : type_of% @OMA.S_mo_375406.main := by
  intro n q hq
  exact WaveProof.dsupport_wave hq
