import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

-- Proof of SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R2.H1
-- Credit: @longvvy

/-!
# Spectral Completeness from Arbitrarily Dense Orthogonal Cubes

Proves `SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R2.H1`.
-/

namespace OMA.SpectralSetProductR2H1

open MeasureTheory Filter Topology Real Complex
open scoped BigOperators InnerProductSpace ENNReal

section BasicHelpers

lemma conj_exponentialCharacter {d : ℕ} (ξ x : Fin d → ℝ) :
    star (exponentialCharacter ξ x) = exponentialCharacter (-ξ) x := by
  change (starRingEnd ℂ) (exponentialCharacter ξ x) = exponentialCharacter (-ξ) x
  dsimp [exponentialCharacter]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hsum : (∑ i : Fin d, (-ξ) i * x i) = -∑ i : Fin d, ξ i * x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [Pi.neg_apply, neg_mul]
  erw [hsum, Complex.ofReal_neg]
  ring

lemma inner_toLp_exponentialCharacter {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_fin : volume Ω ≠ ⊤) (ξ₁ ξ₂ : Fin d → ℝ) :
    ⟪MemLp.toLp (exponentialCharacter ξ₁) (exponentialCharacter_memLp hΩ_fin ξ₁),
      MemLp.toLp (exponentialCharacter ξ₂) (exponentialCharacter_memLp hΩ_fin ξ₂)⟫_ℂ =
      ∫ x in Ω, exponentialCharacter (ξ₂ - ξ₁) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have h1 := MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ₁)
  have h2 := MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ₂)
  filter_upwards [h1, h2] with x hx1 hx2
  change inner ℂ (MemLp.toLp (exponentialCharacter ξ₁) _ x)
    (MemLp.toLp (exponentialCharacter ξ₂) _ x) = _
  rw [hx1, hx2, RCLike.inner_apply, ← RCLike.star_def, conj_exponentialCharacter]
  dsimp [exponentialCharacter]
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_neg]
  simp_rw [neg_mul, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib]
  ring

lemma norm_sq_toLp_exponentialCharacter {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_fin : volume Ω ≠ ⊤) (ξ : Fin d → ℝ) :
    ‖MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)‖ ^ 2 =
      volume.real Ω := by
  have h := inner_toLp_exponentialCharacter hΩ_fin ξ ξ
  have hsub : ξ - ξ = 0 := sub_self ξ
  have h0 : ∀ x : Fin d → ℝ, exponentialCharacter (0 : Fin d → ℝ) x = 1 := by
    intro x; simp [exponentialCharacter]
  rw [hsub] at h
  simp_rw [h0] at h
  rw [integral_const, Complex.real_smul, mul_one,
    inner_self_eq_norm_sq_to_K, measureReal_def, Measure.restrict_apply_univ] at h
  norm_cast at h
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, measureReal_def, mul_one] using
    Complex.ofReal_inj.mp h

/-- Uniform separation of any `B`-orthogonal pairs on a bounded measurable set of positive finite measure. -/
lemma spectrum_separated_exists {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ₁ ξ₂ : Fin d → ℝ,
      (∫ x in Ω, exponentialCharacter (ξ₂ - ξ₁) x) = 0 → δ < dist ξ₁ ξ₂ := by
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.subset_closedBall (0 : Fin d → ℝ)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let δ : ℝ := 1 / (12 * (d + 1 : ℝ) * M)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun ξ₁ ξ₂ hzero => ?_⟩
  by_contra! hle
  have hdist : dist ξ₁ ξ₂ ≤ δ := hle
  have hpi_dist : ∀ i : Fin d, |ξ₂ i - ξ₁ i| ≤ δ := fun i => by
    have hi : dist (ξ₁ i) (ξ₂ i) ≤ dist ξ₁ ξ₂ := dist_le_pi_dist ξ₁ ξ₂ i
    rw [Real.dist_eq, abs_sub_comm] at hi
    exact hi.trans hdist
  have hbound : ∀ x ∈ Ω, (1 / 2 : ℝ) ≤ (exponentialCharacter (ξ₂ - ξ₁) x).re := by
    intro x hx
    have hx_norm : ‖x‖ ≤ M := by
      have h1 : ‖x‖ ≤ M₀ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hM₀ hx
      exact h1.trans (le_max_left M₀ 1)
    have hx_coord : ∀ i : Fin d, |x i| ≤ M := fun i =>
      (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hx_norm
    let θ : ℝ := 2 * Real.pi * ∑ i : Fin d, (ξ₂ - ξ₁) i * x i
    have hθ_abs : |θ| ≤ 2 * Real.pi * ((d : ℝ) * (δ * M)) := by
      dsimp [θ]
      rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |∑ i : Fin d, (ξ₂ - ξ₁) i * x i|
          ≤ ∑ i : Fin d, |(ξ₂ - ξ₁) i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |ξ₂ i - ξ₁ i| * |x i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Pi.sub_apply, abs_mul]
        _ ≤ ∑ _i : Fin d, (δ * M) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul (hpi_dist i) (hx_coord i) (abs_nonneg _) hδ_pos.le
        _ = (d : ℝ) * (δ * M) := by simp
    have hθ_small : |θ| ≤ Real.pi / 3 := by
      have hdm : (d : ℝ) * (δ * M) ≤ 1 / 12 := by
        dsimp [δ]
        have hd1 : (d : ℝ) ≤ d + 1 := by linarith
        have hMne : M ≠ 0 := hM_pos.ne'
        have hd1pos : (0 : ℝ) < d + 1 := by positivity
        calc (d : ℝ) * (1 / (12 * (d + 1 : ℝ) * M) * M)
            = (d : ℝ) / (12 * (d + 1 : ℝ)) := by field_simp
          _ ≤ (d + 1 : ℝ) / (12 * (d + 1 : ℝ)) := by gcongr
          _ = 1 / 12 := by field_simp
      calc |θ| ≤ 2 * Real.pi * ((d : ℝ) * (δ * M)) := hθ_abs
        _ ≤ 2 * Real.pi * (1 / 12) := by gcongr
        _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
    have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have hpi3 := abs_le.mp hθ_small
      have hcos_mono : Real.cos (Real.pi / 3) ≤ Real.cos θ := by
        rcases le_total 0 θ with h0 | h0
        · exact Real.strictAntiOn_cos.antitoneOn
            ⟨h0, hpi3.2.trans (by linarith [Real.pi_pos])⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hpi3.2
        · rw [← Real.cos_neg θ]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith, by linarith [Real.pi_pos, hpi3.1]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hpi3.1])
      linarith [Real.cos_pi_div_three]
    have hexp_re : (exponentialCharacter (ξ₂ - ξ₁) x).re = Real.cos θ := by
      unfold exponentialCharacter
      have harg : (2 * ↑Real.pi * Complex.I * ↑(∑ i : Fin d, (ξ₂ - ξ₁) i * x i) : ℂ) =
          (θ : ℂ) * Complex.I := by
        dsimp [θ]
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
          Complex.ofReal_sub]
        ring
      rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        mul_comm, Complex.I_mul_re, Complex.sin_ofReal_im]
      ring
    rwa [hexp_re]
  have hΩ_isFin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ_fin.lt_top⟩
  have hle_int : (1 / 2 : ℝ) * volume.real Ω ≤ ∫ x in Ω, (exponentialCharacter (ξ₂ - ξ₁) x).re := by
    have hint : IntegrableOn (exponentialCharacter (ξ₂ - ξ₁)) Ω volume :=
      (exponentialCharacter_memLp hΩ_fin (ξ₂ - ξ₁)).integrable one_le_two
    have hint1 : IntegrableOn (fun _ : Fin d → ℝ => (1 / 2 : ℝ)) Ω volume :=
      integrableOn_const hΩ_fin
    have hint2 : IntegrableOn (fun x => (exponentialCharacter (ξ₂ - ξ₁) x).re) Ω volume :=
      Complex.reCLM.integrable_comp hint
    have hmono := setIntegral_mono_on hint1 hint2 hΩ_meas hbound
    simpa [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
      measureReal_def, mul_comm] using hmono
  have hint : IntegrableOn (exponentialCharacter (ξ₂ - ξ₁)) Ω volume :=
    (exponentialCharacter_memLp hΩ_fin (ξ₂ - ξ₁)).integrable one_le_two
  have hzero_re : (∫ x in Ω, (exponentialCharacter (ξ₂ - ξ₁) x).re) = 0 := by
    have hre := congrArg Complex.re hzero
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hre
    exact hre
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin
  linarith

/-- Box-counting bound for any `δ`-separated set in `[a, a + R]^d`. -/
lemma separated_box_finite_ncard {d : ℕ} {Λ : Set (Fin d → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → δ < dist ξ₁ ξ₂)
    (a : Fin d → ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    let box := {u : Fin d → ℝ | ∀ i, a i ≤ u i ∧ u i ≤ a i + R}
    (Λ ∩ box).Finite ∧ (Λ ∩ box).ncard ≤ (Nat.floor (R / δ) + 1) ^ d := by
  intro box
  let N : ℕ := Nat.floor (R / δ) + 1
  let f : ↥(Λ ∩ box) → (Fin d → Fin N) := fun u i =>
    ⟨min (Nat.floor ((u.1 i - a i) / δ)) (N - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (Nat.succ_pos _) zero_lt_one)⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hne_val : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    have hdist : δ < dist u.1 v.1 := hsep u.1 u.2.1 v.1 v.2.1 hne_val
    obtain ⟨i, hi⟩ : ∃ i : Fin d, δ < |u.1 i - v.1 i| := by
      by_contra! hall
      have hpi : dist u.1 v.1 ≤ δ := by
        rw [dist_pi_le_iff hδ.le]
        intro i
        rw [Real.dist_eq]
        exact hall i
      linarith
    have hfi : (f u i).1 = (f v i).1 := congrArg (fun g => (g i).1) huv
    have hu_in := u.2.2 i
    have hv_in := v.2.2 i
    have hu_nn : 0 ≤ (u.1 i - a i) / δ := div_nonneg (sub_nonneg.mpr hu_in.1) hδ.le
    have hv_nn : 0 ≤ (v.1 i - a i) / δ := div_nonneg (sub_nonneg.mpr hv_in.1) hδ.le
    have hu_le : (u.1 i - a i) / δ ≤ R / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    have hv_le : (v.1 i - a i) / δ ≤ R / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    have hu_fl : Nat.floor ((u.1 i - a i) / δ) ≤ N - 1 := by
      change Nat.floor ((u.1 i - a i) / δ) ≤ Nat.floor (R / δ)
      exact Nat.floor_mono hu_le
    have hv_fl : Nat.floor ((v.1 i - a i) / δ) ≤ N - 1 := by
      change Nat.floor ((v.1 i - a i) / δ) ≤ Nat.floor (R / δ)
      exact Nat.floor_mono hv_le
    have hfl_eq : Nat.floor ((u.1 i - a i) / δ) = Nat.floor ((v.1 i - a i) / δ) := by
      simpa [f, min_eq_left hu_fl, min_eq_left hv_fl] using hfi
    let k : ℕ := Nat.floor ((u.1 i - a i) / δ)
    have huk : (k : ℝ) ≤ (u.1 i - a i) / δ ∧ (u.1 i - a i) / δ < k + 1 :=
      ⟨Nat.floor_le hu_nn, Nat.lt_floor_add_one _⟩
    have hvk : (k : ℝ) ≤ (v.1 i - a i) / δ ∧ (v.1 i - a i) / δ < k + 1 := by
      have hvk0 : (Nat.floor ((v.1 i - a i) / δ) : ℝ) ≤ (v.1 i - a i) / δ ∧
          (v.1 i - a i) / δ < (Nat.floor ((v.1 i - a i) / δ) : ℝ) + 1 :=
        ⟨Nat.floor_le hv_nn, Nat.lt_floor_add_one _⟩
      rwa [← hfl_eq] at hvk0
    have hdiff : |(u.1 i - a i) / δ - (v.1 i - a i) / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiv : |u.1 i - v.1 i| / δ < 1 := by
      have : (u.1 i - a i) / δ - (v.1 i - a i) / δ = (u.1 i - v.1 i) / δ := by ring
      rwa [this, abs_div, abs_of_pos hδ] at hdiff
    have hle_δ : |u.1 i - v.1 i| < δ := (div_lt_one hδ).mp hdiv
    linarith
  have hfin_sub : Finite ↥(Λ ∩ box) := Finite.of_injective f hf_inj
  have hfin : (Λ ∩ box).Finite := Set.toFinite _
  refine ⟨hfin, ?_⟩
  have hcard : Nat.card ↥(Λ ∩ box) ≤ Nat.card (Fin d → Fin N) :=
    Nat.card_le_card_of_injective f hf_inj
  simpa [Set.ncard_def, Nat.card_fun, Nat.card_fin] using hcard

/-- Bessel's inequality for any finite `Ω`-orthogonal frequency set `D`. -/
lemma bessel_exponentialCharacter {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {D : Finset (Fin d → ℝ)}
    (horth : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → (∫ x in Ω, exponentialCharacter (v - u) x) = 0)
    (y : Fin d → ℝ) :
    ∑ u ∈ D, ‖∫ x in Ω, exponentialCharacter (u - y) x‖ ^ 2 ≤ (volume.real Ω) ^ 2 := by
  let e : (Fin d → ℝ) → Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
    MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin
  let c : ℝ := (Real.sqrt (volume.real Ω))⁻¹
  have hc_pos : 0 < c := by positivity
  let u_vec : D → Lp ℂ 2 (volume.restrict Ω) := fun ξ => (c : ℂ) • e ξ.1
  have hu_ortho : Orthonormal ℂ u_vec := by
    rw [orthonormal_iff_ite]
    intro ξ₁ ξ₂
    by_cases h : ξ₁ = ξ₂
    · subst h
      have hne_sq : ‖MemLp.toLp (exponentialCharacter ξ₁.1) (exponentialCharacter_memLp hΩ_fin ξ₁.1)‖ ^ 2 =
          volume.real Ω := norm_sq_toLp_exponentialCharacter hΩ_fin ξ₁.1
      dsimp only [u_vec, e]
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      norm_cast
      rw [hne_sq]
      dsimp [c]
      have hsqrt : Real.sqrt (volume.real Ω) ^ 2 = volume.real Ω := Real.sq_sqrt hvol_pos.le
      have hsne : Real.sqrt (volume.real Ω) ≠ 0 := (Real.sqrt_pos.mpr hvol_pos).ne'
      simp only [↓reduceIte]
      exact_mod_cast (calc (Real.sqrt (volume.real Ω))⁻¹ * ((Real.sqrt (volume.real Ω))⁻¹ * volume.real Ω)
          = (Real.sqrt (volume.real Ω))⁻¹ * ((Real.sqrt (volume.real Ω))⁻¹ *
              (Real.sqrt (volume.real Ω) * Real.sqrt (volume.real Ω))) := by rw [← sq, hsqrt]
        _ = 1 := by field_simp)
    · simp only [u_vec, e, h, ↓reduceIte, inner_smul_left, inner_smul_right]
      have hne : ξ₁.1 ≠ ξ₂.1 := fun heq => h (Subtype.ext heq)
      rw [inner_toLp_exponentialCharacter hΩ_fin ξ₁.1 ξ₂.1,
        horth ξ₁.1 ξ₁.2 ξ₂.1 ξ₂.2 hne, mul_zero, mul_zero]
  have hbessel := hu_ortho.sum_inner_products_le (e y) (s := Finset.univ)
  have hnorm_ey : ‖e y‖ ^ 2 = volume.real Ω := norm_sq_toLp_exponentialCharacter hΩ_fin y
  have hterm : ∀ ξ : D,
      ‖⟪u_vec ξ, e y⟫_ℂ‖ ^ 2 =
        (volume.real Ω)⁻¹ * ‖∫ x in Ω, exponentialCharacter (ξ.1 - y) x‖ ^ 2 := by
    intro ξ
    have h_inner : ⟪u_vec ξ, e y⟫_ℂ =
        (c : ℂ) * ∫ x in Ω, exponentialCharacter (y - ξ.1) x := by
      dsimp only [u_vec, e]
      rw [inner_smul_left, Complex.conj_ofReal, inner_toLp_exponentialCharacter hΩ_fin ξ.1 y]
    have hnorm_eq : ‖∫ x in Ω, exponentialCharacter (y - ξ.1) x‖ =
        ‖∫ x in Ω, exponentialCharacter (ξ.1 - y) x‖ := by
      have hc1 : star (∫ x in Ω, exponentialCharacter (ξ.1 - y) x) =
          ∫ x in Ω, exponentialCharacter (y - ξ.1) x := by
        rw [RCLike.star_def, ← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change star (exponentialCharacter (ξ.1 - y) x) = _
        rw [conj_exponentialCharacter, neg_sub]
      rw [← hc1, RCLike.star_def, Complex.norm_conj]
    rw [h_inner, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow, hnorm_eq]
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hvol_pos.le]
  simp_rw [hterm, ← Finset.mul_sum] at hbessel
  have hsum_univ : (∑ ξ : D, ‖∫ x in Ω, exponentialCharacter (ξ.1 - y) x‖ ^ 2) =
      ∑ u ∈ D, ‖∫ x in Ω, exponentialCharacter (u - y) x‖ ^ 2 := by
    rw [← Finset.sum_coe_sort D]
  rw [hsum_univ, hnorm_ey] at hbessel
  have hmul := mul_le_mul_of_nonneg_left hbessel hvol_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul, ← sq] at hmul

end BasicHelpers

section GaussianAndPlancherel

/-- Gaussian kernel `K_ε(x, y) = (π / ε)^{d/2} * exp(-(π^2 / ε) * |x - y|^2)`. -/
noncomputable def gaussKernel (d : ℕ) (ε : ℝ) (x y : Fin d → ℝ) : ℝ :=
  (Real.pi / ε) ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / ε) * ∑ i, (x i - y i) ^ 2)

lemma gaussKernel_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x y : Fin d → ℝ) :
    0 ≤ gaussKernel d ε x y := by
  dsimp [gaussKernel]
  positivity

lemma gaussKernel_integral_eq_one {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) :
    ∫ y : Fin d → ℝ, gaussKernel d ε x y = 1 := by
  let C : ℝ := (Real.pi / ε) ^ ((d : ℝ) / 2)
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) x
  have hch : (∫ y : Fin d → ℝ, gaussKernel d ε x y) =
      C * ∫ u : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / ε) * (u i) ^ 2) := by
    have h1 : (fun y : Fin d → ℝ => gaussKernel d ε x y) =
        (fun u : Fin d → ℝ => C * ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / ε) * (u i) ^ 2)) ∘
          (fun y => x - y) := by
      ext y
      dsimp [gaussKernel, C]
      congr 1
      simp_rw [Finset.mul_sum, ← Real.exp_sum]
    rw [h1]
    exact (hmp.integral_comp (Homeomorph.subLeft x).measurableEmbedding
      (fun u : Fin d → ℝ => C * ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / ε) * (u i) ^ 2))).trans
      (integral_const_mul _ _)
  have hprod_int := integral_fintype_prod_volume_eq_prod
    (fun (_ : Fin d) (t : ℝ) => Real.exp (-(Real.pi ^ 2 / ε) * t ^ 2))
  rw [hch, hprod_int]
  simp_rw [integral_gaussian]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsqrt_eq : Real.sqrt (Real.pi / (Real.pi ^ 2 / ε)) = (ε / Real.pi) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hsqrt_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  dsimp [C]
  have hexp_eq : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
  rw [hexp_eq, ← Real.mul_rpow (by positivity) (by positivity)]
  have hprod1 : (Real.pi / ε) * (ε / Real.pi) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
  rw [hprod1, Real.one_rpow]

/-- Gaussian-damped `L^2` identity for any bounded continuous real weight `h` on measurable `Ω`. -/
lemma gaussian_integral_weighted_eq {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (h : (Fin d → ℝ) → ℝ)
    (h_cont : Continuous h) {M : ℝ} (h_bdd : ∀ x ∈ Ω, |h x| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ η : Fin d → ℝ, Real.exp (-ε * ∑ i, (η i) ^ 2) *
        ‖∫ x in Ω, (h x : ℂ) * exponentialCharacter η x‖ ^ 2 =
      ∫ x in Ω, ∫ y in Ω, h x * h y * gaussKernel d ε x y := by
  let Ψ : (Fin d → ℝ) → ℂ := fun η => ∫ x in Ω, (h x : ℂ) * exponentialCharacter η x
  let μ : Measure (Fin d → ℝ) := volume
  let ν : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := (volume.restrict Ω).prod (volume.restrict Ω)
  have hΩ_isFin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ_fin.lt_top⟩
  have hν_isFin : IsFiniteMeasure ν := inferInstance
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have h_bdd' : ∀ x ∈ Ω, |h x| ≤ M' := fun x hx => (h_bdd x hx).trans (le_max_left M 0)
  let f : (Fin d → ℝ) → ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ := fun η xy =>
    ((h xy.1 : ℂ) * (h xy.2 : ℂ)) * Complex.exp (-(ε : ℂ) * ∑ i, (η i : ℂ) ^ 2 +
      ∑ i, (2 * Real.pi * Complex.I * ((xy.1 i - xy.2 i : ℝ) : ℂ)) * (η i : ℂ))
  have hf_cont : Continuous (Function.uncurry f) := by
    dsimp [Function.uncurry, f]
    fun_prop
  have hf_norm : ∀ η xy, ‖f η xy‖ = |h xy.1 * h xy.2| * Real.exp (-ε * ∑ i, (η i) ^ 2) := by
    intro η xy
    dsimp [f]
    have hexp : (-↑ε * ∑ i, (↑(η i) : ℂ) ^ 2 +
          ∑ i, 2 * ↑Real.pi * Complex.I * ↑(xy.1 i - xy.2 i) * ↑(η i)) =
        (((-ε * ∑ i, (η i) ^ 2 : ℝ) : ℂ) +
          ((∑ i, 2 * Real.pi * (xy.1 i - xy.2 i) * η i : ℝ) : ℂ) * Complex.I) := by
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
        Complex.ofReal_ofNat, Complex.ofReal_sub, Finset.sum_mul]
      ring
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ← abs_mul, hexp, Complex.norm_exp]
    congr 2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hg_int : Integrable (fun η : Fin d → ℝ => M' ^ 2 * Real.exp (-ε * ∑ i, (η i) ^ 2)) μ := by
    have hprod : (fun η : Fin d → ℝ => Real.exp (-ε * ∑ i, (η i) ^ 2)) =
        fun η => ∏ i : Fin d, Real.exp (-ε * (η i) ^ 2) := by
      ext η
      rw [← Real.exp_sum, Finset.mul_sum]
    refine Integrable.const_mul ?_ (M' ^ 2)
    rw [hprod]
    exact MeasureTheory.Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-ε * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq hε
  have hf_int : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hdom : Integrable (fun p : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        M' ^ 2 * Real.exp (-ε * ∑ i, (p.1 i) ^ 2)) (μ.prod ν) :=
      hg_int.comp_fst ν
    have hν_ae : ∀ᵐ xy ∂ν, xy ∈ Ω ×ˢ Ω := by
      dsimp [ν]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (hΩ_meas.prod hΩ_meas)
    have hprod_ae : ∀ᵐ p : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) ∂(μ.prod ν),
        p.2 ∈ Ω ×ˢ Ω := Measure.quasiMeasurePreserving_snd.ae hν_ae
    refine hdom.mono hf_cont.aestronglyMeasurable ?_
    filter_upwards [hprod_ae] with ⟨η, xy⟩ hxy
    change ‖f η xy‖ ≤ ‖M' ^ 2 * Real.exp (-ε * ∑ i, (η i) ^ 2)‖
    rw [hf_norm, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [abs_mul, sq]
    exact mul_le_mul (h_bdd' xy.1 hxy.1) (h_bdd' xy.2 hxy.2) (abs_nonneg _) hM'_nn
  have hswap := integral_integral_swap hf_int
  have hlhs : (∫ η, ∫ xy, f η xy ∂ν ∂μ).re =
      ∫ η : Fin d → ℝ, Real.exp (-ε * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2 := by
    have hinner : ∀ η : Fin d → ℝ,
        ∫ xy, f η xy ∂ν = (Real.exp (-ε * ∑ i, (η i) ^ 2) : ℂ) * (Ψ η * star (Ψ η)) := by
      intro η
      have hsplit : ∀ xy : (Fin d → ℝ) × (Fin d → ℝ),
          f η xy = (Real.exp (-ε * ∑ i, (η i) ^ 2) : ℂ) *
            (((h xy.1 : ℂ) * exponentialCharacter η xy.1) *
              star ((h xy.2 : ℂ) * exponentialCharacter η xy.2)) := by
        intro ⟨x, y⟩
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← RCLike.star_def,
          conj_exponentialCharacter]
        have hexp_mul : (Real.exp (-ε * ∑ i, (η i) ^ 2) : ℂ) *
            (exponentialCharacter η x * exponentialCharacter (-η) y) =
            Complex.exp (-(ε : ℂ) * ∑ i, (η i : ℂ) ^ 2 +
              ∑ i, (2 * Real.pi * Complex.I * ((x i - y i : ℝ) : ℂ)) * (η i : ℂ)) := by
          dsimp [exponentialCharacter]
          rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
            Complex.ofReal_sub, neg_mul, mul_neg, Finset.mul_sum]
          congr 1
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        dsimp [f]
        calc (h x : ℂ) * (h y : ℂ) *
              Complex.exp (-(ε : ℂ) * ∑ i, (η i : ℂ) ^ 2 +
                ∑ i, (2 * Real.pi * Complex.I * ((x i - y i : ℝ) : ℂ)) * (η i : ℂ))
            = (h x : ℂ) * (h y : ℂ) * ((Real.exp (-ε * ∑ i, (η i) ^ 2) : ℂ) *
                (exponentialCharacter η x * exponentialCharacter (-η) y)) := by
              rw [hexp_mul]
          _ = (Real.exp (-ε * ∑ i, (η i) ^ 2) : ℂ) *
                (((h x : ℂ) * exponentialCharacter η x) *
                  (exponentialCharacter (-η) y * (h y : ℂ))) := by
              ring
      simp_rw [hsplit, integral_const_mul]
      congr 1
      dsimp [ν, Ψ]
      have hpm := integral_prod_mul (μ := volume.restrict Ω) (ν := volume.restrict Ω)
        (fun x => (h x : ℂ) * exponentialCharacter η x)
        (fun y => (starRingEnd ℂ) ((h y : ℂ) * exponentialCharacter η y))
      rw [hpm, integral_conj]
    simp_rw [hinner]
    have hreal : ∀ η : Fin d → ℝ,
        ((Real.exp (-ε * ∑ i, (η i) ^ 2) : ℂ) * (Ψ η * star (Ψ η))) =
          ((Real.exp (-ε * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2 : ℝ) : ℂ) := by
      intro η
      have hmul : Ψ η * (starRingEnd ℂ) (Ψ η) = ((‖Ψ η‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change _ * (Ψ η * (starRingEnd ℂ) (Ψ η)) = _
      rw [hmul, ← Complex.ofReal_mul]
    simp_rw [hreal, integral_complex_ofReal]
    rfl
  have hrhs : (∫ xy, ∫ η, f η xy ∂μ ∂ν).re =
      ∫ x in Ω, ∫ y in Ω, h x * h y * gaussKernel d ε x y := by
    have hinner : ∀ xy : (Fin d → ℝ) × (Fin d → ℝ),
        ∫ η, f η xy ∂μ =
          ((h xy.1 * h xy.2 * gaussKernel d ε xy.1 xy.2 : ℝ) : ℂ) := by
      intro ⟨x, y⟩
      dsimp [f, μ]
      rw [integral_const_mul]
      have hεc : (0 : ℝ) < (ε : ℂ).re := by simpa using hε
      have hg := GaussianFourier.integral_cexp_neg_mul_sum_add hεc
        (fun i : Fin d => 2 * Real.pi * Complex.I * ((x i - y i : ℝ) : ℂ))
      rw [hg]
      have hpow : ((Real.pi : ℂ) / (ε : ℂ)) ^ (Fintype.card (Fin d) / 2 : ℂ) =
          (((Real.pi / ε) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
        rw [Fintype.card_fin, ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
        push_cast
        rfl
      have hexp : Complex.exp ((∑ i : Fin d,
          (2 * ↑Real.pi * Complex.I * ((x i - y i : ℝ) : ℂ)) ^ 2) / (4 * (ε : ℂ))) =
          ((Real.exp (-(Real.pi ^ 2 / ε) * ∑ i : Fin d, (x i - y i) ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        have hterm : ∀ i : Fin d,
            (2 * ↑Real.pi * Complex.I * ((x i - y i : ℝ) : ℂ)) ^ 2 =
              -4 * (Real.pi : ℂ) ^ 2 * ((x i - y i : ℝ) : ℂ) ^ 2 := by
          intro i
          ring_nf
          rw [Complex.I_sq]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        push_cast
        have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        field_simp
      rw [hpow, hexp]
      dsimp [gaussKernel]
      simp only [← Complex.ofReal_mul, mul_assoc]
    simp_rw [hinner, integral_complex_ofReal, Complex.ofReal_re]
    let G : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y => h x * h y * gaussKernel d ε x y
    have hG_cont : Continuous (Function.uncurry G) := by
      dsimp [Function.uncurry, G, gaussKernel]
      fun_prop
    have hG_int : Integrable (Function.uncurry G) ν := by
      let C : ℝ := (Real.pi / ε) ^ ((d : ℝ) / 2)
      have hC_nn : 0 ≤ C := by dsimp [C]; positivity
      have hν_ae : ∀ᵐ xy ∂ν, xy ∈ Ω ×ˢ Ω := by
        dsimp [ν]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (hΩ_meas.prod hΩ_meas)
      refine (integrable_const (M' ^ 2 * C)).mono hG_cont.aestronglyMeasurable ?_
      filter_upwards [hν_ae] with ⟨x, y⟩ hxy
      change ‖G x y‖ ≤ ‖M' ^ 2 * C‖
      have hK_le : gaussKernel d ε x y ≤ C := by
        dsimp [gaussKernel, C]
        refine mul_le_of_le_one_right hC_nn ?_
        rw [Real.exp_le_one_iff]
        have hsum : 0 ≤ ∑ i : Fin d, (x i - y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hcoef : 0 ≤ Real.pi ^ 2 / ε := by positivity
        nlinarith
      have hK_nn := gaussKernel_nonneg hε x y
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hC_nn)]
      calc |G x y| = |h x| * |h y| * gaussKernel d ε x y := by
              dsimp [G]; rw [abs_mul, abs_mul, abs_of_nonneg hK_nn]
        _ ≤ M' * M' * C := by
              refine mul_le_mul (mul_le_mul (h_bdd' x hxy.1) (h_bdd' y hxy.2) (abs_nonneg _) hM'_nn)
                hK_le hK_nn (mul_nonneg hM'_nn hM'_nn)
        _ = M' ^ 2 * C := by rw [sq]
    change (∫ z : (Fin d → ℝ) × (Fin d → ℝ), Function.uncurry G z ∂ν) = _
    rw [integral_prod _ hG_int]
    rfl
  rw [← hlhs, hswap, hrhs]

lemma gaussKernel_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x y : Fin d → ℝ) :
    gaussKernel d ε x y ≤ (Real.pi / ε) ^ ((d : ℝ) / 2) := by
  dsimp [gaussKernel]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ i : Fin d, (x i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoef : 0 ≤ Real.pi ^ 2 / ε := by positivity
  nlinarith

lemma gaussKernel_symm {d : ℕ} (ε : ℝ) (x y : Fin d → ℝ) :
    gaussKernel d ε x y = gaussKernel d ε y x := by
  dsimp [gaussKernel]
  have hsum : ∑ i : Fin d, (x i - y i) ^ 2 = ∑ i : Fin d, (y i - x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]

/-- Weighted `L^2` bound for the Fourier transform of `h * 1_Ω`. -/
lemma lintegral_norm_sq_weighted_fourier_le {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (h : (Fin d → ℝ) → ℝ) (h_cont : Continuous h) {M : ℝ} (h_bdd : ∀ x ∈ Ω, |h x| ≤ M) :
    ∫⁻ η : Fin d → ℝ, ENNReal.ofReal (‖∫ x in Ω, (h x : ℂ) * exponentialCharacter η x‖ ^ 2) ≤
      ENNReal.ofReal (∫ x in Ω, h x ^ 2) := by
  let Ψ : (Fin d → ℝ) → ℂ := fun η => ∫ x in Ω, (h x : ℂ) * exponentialCharacter η x
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have h_bdd' : ∀ x ∈ Ω, |h x| ≤ M' := fun x hx => (h_bdd x hx).trans (le_max_left M 0)
  have hΩ_isFin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ_fin.lt_top⟩
  have h_int_sq : IntegrableOn (fun x => h x ^ 2) Ω volume := by
    refine Integrable.mono (integrableOn_const (s := Ω) (C := M' ^ 2) hΩ_fin)
      (h_cont.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    rw [Real.norm_eq_abs, abs_sq, Real.norm_of_nonneg (by positivity), ← sq_abs (h x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h_bdd' x hx) 2
  have hε_bound : ∀ {ε : ℝ}, 0 < ε →
      ∫ η : Fin d → ℝ, Real.exp (-ε * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2 ≤ ∫ x in Ω, h x ^ 2 := by
    intro ε hε
    rw [gaussian_integral_weighted_eq hΩ_meas hΩ_fin h h_cont h_bdd hε]
    let ν : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := (volume.restrict Ω).prod (volume.restrict Ω)
    have hν_ae : ∀ᵐ xy ∂ν, xy ∈ Ω ×ˢ Ω := by
      dsimp [ν]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (hΩ_meas.prod hΩ_meas)
    let C := (Real.pi / ε) ^ ((d : ℝ) / 2)
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hK_cont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => gaussKernel d ε p.1 p.2) := by
      dsimp [gaussKernel]; fun_prop
    have hInt_lhs : Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
        h xy.1 * h xy.2 * gaussKernel d ε xy.1 xy.2) ν := by
      refine (integrable_const (M' ^ 2 * C)).mono
        (((h_cont.comp continuous_fst).mul (h_cont.comp continuous_snd)).mul hK_cont).aestronglyMeasurable ?_
      filter_upwards [hν_ae] with ⟨x, y⟩ hxy
      have hK := gaussKernel_nonneg hε x y
      have hK_le : gaussKernel d ε x y ≤ C := gaussKernel_le hε x y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hC_nn)]
      calc |h x| * |h y| * gaussKernel d ε x y
          ≤ M' * M' * C := mul_le_mul (mul_le_mul (h_bdd' x hxy.1) (h_bdd' y hxy.2) (abs_nonneg _) hM'_nn)
              hK_le hK (mul_nonneg hM'_nn hM'_nn)
        _ = M' ^ 2 * C := by rw [sq]
    have hInt_mid : Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
        (1 / 2 : ℝ) * (h xy.1 ^ 2 * gaussKernel d ε xy.1 xy.2) +
        (1 / 2 : ℝ) * (h xy.2 ^ 2 * gaussKernel d ε xy.1 xy.2)) ν := by
      refine (integrable_const (M' ^ 2 * C)).mono
        ((continuous_const.mul (((h_cont.comp continuous_fst).pow 2).mul hK_cont)).add
          (continuous_const.mul (((h_cont.comp continuous_snd).pow 2).mul hK_cont))).aestronglyMeasurable ?_
      filter_upwards [hν_ae] with ⟨x, y⟩ hxy
      have hK := gaussKernel_nonneg hε x y
      have hK_le : gaussKernel d ε x y ≤ C := gaussKernel_le hε x y
      have hx2 : h x ^ 2 ≤ M' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_bdd' x hxy.1) 2
      have hy2 : h y ^ 2 ≤ M' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_bdd' y hxy.2) 2
      rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hK))
          (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hK))),
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hC_nn)]
      have ha : (1 / 2 : ℝ) * (h x ^ 2 * gaussKernel d ε x y) ≤ (1 / 2 : ℝ) * (M' ^ 2 * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hx2 hK_le hK (sq_nonneg _)) (by positivity)
      have hb : (1 / 2 : ℝ) * (h y ^ 2 * gaussKernel d ε x y) ≤ (1 / 2 : ℝ) * (M' ^ 2 * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hy2 hK_le hK (sq_nonneg _)) (by positivity)
      linarith
    have hprod_le : ∫ xy, h xy.1 * h xy.2 * gaussKernel d ε xy.1 xy.2 ∂ν ≤
        ∫ xy, ((1 / 2 : ℝ) * (h xy.1 ^ 2 * gaussKernel d ε xy.1 xy.2) +
          (1 / 2 : ℝ) * (h xy.2 ^ 2 * gaussKernel d ε xy.1 xy.2)) ∂ν := by
      refine integral_mono hInt_lhs hInt_mid (fun ⟨x, y⟩ => ?_)
      have hK := gaussKernel_nonneg hε x y
      have hab := two_mul_le_add_sq (h x) (h y)
      nlinarith
    have hInt_p1 : Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
        (1 / 2 : ℝ) * (h xy.1 ^ 2 * gaussKernel d ε xy.1 xy.2)) ν := by
      refine (integrable_const ((1 / 2 : ℝ) * (M' ^ 2 * C))).mono
        (continuous_const.mul (((h_cont.comp continuous_fst).pow 2).mul hK_cont)).aestronglyMeasurable ?_
      filter_upwards [hν_ae] with ⟨x, y⟩ hxy
      have hK := gaussKernel_nonneg hε x y
      have hK_le : gaussKernel d ε x y ≤ C := gaussKernel_le hε x y
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hK)),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hC_nn))]
      have hx2 : h x ^ 2 ≤ M' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_bdd' x hxy.1) 2
      gcongr
    have hInt_p2 : Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
        (1 / 2 : ℝ) * (h xy.2 ^ 2 * gaussKernel d ε xy.1 xy.2)) ν := by
      refine (integrable_const ((1 / 2 : ℝ) * (M' ^ 2 * C))).mono
        (continuous_const.mul (((h_cont.comp continuous_snd).pow 2).mul hK_cont)).aestronglyMeasurable ?_
      filter_upwards [hν_ae] with ⟨x, y⟩ hxy
      have hK := gaussKernel_nonneg hε x y
      have hK_le : gaussKernel d ε x y ≤ C := gaussKernel_le hε x y
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hK)),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hC_nn))]
      have hy2 : h y ^ 2 ≤ M' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_bdd' y hxy.2) 2
      gcongr
    rw [← integral_prod _ hInt_lhs]
    refine hprod_le.trans ?_
    rw [integral_add hInt_p1 hInt_p2]
    have hswap2 := integral_integral_swap (f := fun x y => (1 / 2 : ℝ) * (h y ^ 2 * gaussKernel d ε x y)) hInt_p2
    rw [integral_prod _ hInt_p1, integral_prod _ hInt_p2]
    have hp1_le : ∫ x in Ω, ∫ y in Ω, (1 / 2 : ℝ) * (h x ^ 2 * gaussKernel d ε x y) ≤
        (1 / 2 : ℝ) * ∫ x in Ω, h x ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono (hInt_p1.integral_prod_left) (h_int_sq.const_mul _) (fun x => ?_)
      rw [integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle := setIntegral_le_integral (s := Ω) (by
        have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) x
        have h1 : (fun y => gaussKernel d ε x y) =
            (fun u => (Real.pi / ε) ^ ((d : ℝ) / 2) *
              ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / ε) * (u i) ^ 2)) ∘ (fun y => x - y) := by
          ext y; dsimp [gaussKernel]; congr 1; simp_rw [Finset.mul_sum, ← Real.exp_sum]
        change Integrable (fun y => gaussKernel d ε x y) volume
        rw [h1, hmp.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding]
        refine Integrable.const_mul ?_ _
        exact MeasureTheory.Integrable.fintype_prod
          (f := fun _ (t : ℝ) => Real.exp (-(Real.pi ^ 2 / ε) * t ^ 2))
          fun _ => integrable_exp_neg_mul_sq (by positivity))
        (ae_of_all _ fun y => gaussKernel_nonneg hε x y)
      rw [gaussKernel_integral_eq_one hε x] at hle
      exact mul_le_of_le_one_right (sq_nonneg _) hle
    have hp2_le : ∫ x in Ω, ∫ y in Ω, (1 / 2 : ℝ) * (h y ^ 2 * gaussKernel d ε x y) ≤
        (1 / 2 : ℝ) * ∫ y in Ω, h y ^ 2 := by
      have hswap_eq : ∫ x in Ω, ∫ y in Ω, (1 / 2 : ℝ) * (h y ^ 2 * gaussKernel d ε x y) =
          ∫ y in Ω, ∫ x in Ω, (1 / 2 : ℝ) * (h y ^ 2 * gaussKernel d ε y x) := by
        rw [hswap2]
        refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
        dsimp only
        rw [gaussKernel_symm ε x y]
      rw [hswap_eq, ← integral_const_mul]
      refine integral_mono (hInt_p1.integral_prod_left) (h_int_sq.const_mul _) (fun y => ?_)
      rw [integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle := setIntegral_le_integral (s := Ω) (by
        have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) y
        have h1 : (fun x => gaussKernel d ε y x) =
            (fun u => (Real.pi / ε) ^ ((d : ℝ) / 2) *
              ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / ε) * (u i) ^ 2)) ∘ (fun x => y - x) := by
          ext x; dsimp [gaussKernel]; congr 1; simp_rw [Finset.mul_sum, ← Real.exp_sum]
        change Integrable (fun x => gaussKernel d ε y x) volume
        rw [h1, hmp.integrable_comp_emb (Homeomorph.subLeft y).measurableEmbedding]
        refine Integrable.const_mul ?_ _
        exact MeasureTheory.Integrable.fintype_prod
          (f := fun _ (t : ℝ) => Real.exp (-(Real.pi ^ 2 / ε) * t ^ 2))
          fun _ => integrable_exp_neg_mul_sq (by positivity))
        (ae_of_all _ fun x => gaussKernel_nonneg hε y x)
      rw [gaussKernel_integral_eq_one hε y] at hle
      exact mul_le_of_le_one_right (sq_nonneg _) hle
    linarith
  let g : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun k η =>
    ENNReal.ofReal (Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2)
  have hΨ_cont : Continuous (fun η : Fin d → ℝ => ‖Ψ η‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    refine continuous_of_dominated (bound := fun _ => M') ?_ ?_ ?_ ?_
    · intro η
      exact ((Complex.continuous_ofReal.comp h_cont).mul (continuous_exponentialCharacter η)).aestronglyMeasurable
    · intro η
      filter_upwards [ae_restrict_mem hΩ_meas] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exponentialCharacter, mul_one]
      exact h_bdd' x hx
    · exact integrableOn_const hΩ_fin
    · filter_upwards [ae_restrict_mem hΩ_meas] with x _
      dsimp [exponentialCharacter]
      fun_prop
  have hg_meas : ∀ k, Measurable (g k) := fun k =>
    Measurable.ennreal_ofReal (Measurable.mul (by fun_prop) hΨ_cont.measurable)
  have hg_mono : Monotone g := by
    intro k₁ k₂ hk η
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [Real.exp_le_exp]
    have hsum : 0 ≤ ∑ i : Fin d, (η i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hinv : (1 / ((k₂ : ℝ) + 1)) ≤ 1 / ((k₁ : ℝ) + 1) := by
      gcongr
    nlinarith
  have hg_tendsto : ∀ η, Tendsto (fun k => g k η) atTop (𝓝 (ENNReal.ofReal (‖Ψ η‖ ^ 2))) := by
    intro η
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hexp0 : Tendsto (fun k : ℕ => Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2)) atTop (𝓝 1) := by
      have ht0 : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (h1.neg.mul_const (∑ i, (η i) ^ 2))
      have h_comp := Real.continuous_exp.continuousAt.tendsto.comp ht0
      simpa only [Function.comp_def, Real.exp_zero] using h_comp
    simpa using hexp0.mul_const (‖Ψ η‖ ^ 2)
  have h_tend := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure (Fin d → ℝ)))
    (fun k => (hg_meas k).aemeasurable)
    (ae_of_all _ fun η k₁ k₂ hk => hg_mono hk η) (ae_of_all _ hg_tendsto)
  refine le_of_tendsto h_tend (Eventually.of_forall fun k => ?_)
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hint_k : Integrable (fun η : Fin d → ℝ =>
      Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2) volume := by
    have hbd : ∀ η : Fin d → ℝ, ‖Ψ η‖ ^ 2 ≤ (M' * volume.real Ω) ^ 2 := by
      intro η
      have hn : ‖Ψ η‖ ≤ M' * volume.real Ω := by
        calc ‖∫ x in Ω, (h x : ℂ) * exponentialCharacter η x‖
            ≤ ∫ x in Ω, ‖(h x : ℂ) * exponentialCharacter η x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _x in Ω, M' := by
              refine setIntegral_mono_on ?_ (integrableOn_const (s := Ω) hΩ_fin) hΩ_meas ?_
              · refine Integrable.mono (integrableOn_const (s := Ω) (C := M') hΩ_fin) ?_ ?_
                · exact ((Complex.continuous_ofReal.comp h_cont).mul
                    (continuous_exponentialCharacter η)).norm.aestronglyMeasurable
                · filter_upwards [ae_restrict_mem hΩ_meas] with x hx
                  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hM'_nn,
                    norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exponentialCharacter, mul_one]
                  exact h_bdd' x hx
              · intro x hx
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exponentialCharacter, mul_one]
                exact h_bdd' x hx
          _ = M' * volume.real Ω := by
              simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
                measureReal_def, mul_comm]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hexp_int : Integrable (fun η : Fin d → ℝ =>
        Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2)) volume := by
      have hprod : (fun η : Fin d → ℝ => Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2)) =
          fun η => ∏ i : Fin d, Real.exp (-(1 / ((k : ℝ) + 1)) * (η i) ^ 2) := by
        ext η; rw [← Real.exp_sum, Finset.mul_sum]
      rw [hprod]
      exact MeasureTheory.Integrable.fintype_prod
        (f := fun _ (t : ℝ) => Real.exp (-(1 / ((k : ℝ) + 1)) * t ^ 2))
        fun _ => integrable_exp_neg_mul_sq hk_pos
    refine (hexp_int.const_mul ((M' * volume.real Ω) ^ 2)).mono ?_ ?_
    · exact (Measurable.mul (by fun_prop) hΨ_cont.measurable).aestronglyMeasurable
    · filter_upwards with η
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      rw [mul_comm ((M' * volume.real Ω) ^ 2)]
      exact mul_le_mul_of_nonneg_left (hbd η) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hε_bound hk_pos)

/-- Exact Plancherel identity for `1_Ω`: `∫⁻ η, ENNReal.ofReal (‖Ψ η‖^2) = ENNReal.ofReal (volume.real Ω)`. -/
lemma lintegral_norm_sq_fourier_eq {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) :
    ∫⁻ η : Fin d → ℝ, ENNReal.ofReal (‖∫ x in Ω, exponentialCharacter η x‖ ^ 2) =
      ENNReal.ofReal (volume.real Ω) := by
  let Ψ : (Fin d → ℝ) → ℂ := fun η => ∫ x in Ω, exponentialCharacter η x
  have hle : ∫⁻ η, ENNReal.ofReal (‖Ψ η‖ ^ 2) ≤ ENNReal.ofReal (volume.real Ω) := by
    have h1 := lintegral_norm_sq_weighted_fourier_le hΩ_meas hΩ_fin (fun _ => (1 : ℝ))
      continuous_const (M := 1) (fun _ _ => by simp)
    simpa [Ψ, integral_const, Measure.restrict_apply_univ, measureReal_def] using h1
  refine le_antisymm hle ?_
  rw [ENNReal.ofReal_le_iff_le_toReal (by
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne)]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- Step 1: approximate `1_Ω` in `L^1` by `g` continuous with compact support.
  let f : (Fin d → ℝ) → ℝ := Ω.indicator (fun _ => (1 : ℝ))
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff hΩ_meas).mpr (integrableOn_const (s := Ω) (C := (1 : ℝ)) hΩ_fin)
  have hf_mem1 : MemLp f (ENNReal.ofReal 1) volume := by
    rw [ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.mpr hf_int
  obtain ⟨g, hg_supp, hg_l1, hg_cont, _hg_mem⟩ :=
    hf_mem1.exists_hasCompactSupport_integral_rpow_sub_le zero_lt_one (ε := δ / 8) (by positivity)
  have hg_l1' : ∫ x, |f x - g x| ≤ δ / 8 := by
    simpa only [Real.rpow_one, Real.norm_eq_abs] using hg_l1
  -- Support of `g` lies in a closed ball of radius `R_g`.
  obtain ⟨R_g0, hR_g0⟩ := hg_supp.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let R_g : ℝ := max R_g0 0
  have hR_g_nn : 0 ≤ R_g := le_max_right R_g0 0
  have hg_zero_out : ∀ x, R_g < ‖x‖ → g x = 0 := by
    intro x hx
    by_contra hgx
    have hmem : x ∈ tsupport g := subset_tsupport g hgx
    have hball : ‖x‖ ≤ R_g0 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR_g0 hmem
    linarith [le_max_left R_g0 0]
  let K_g : Set (Fin d → ℝ) := Metric.closedBall 0 (R_g + 1)
  have hK_g_fin : volume K_g ≠ ⊤ := measure_closedBall_lt_top.ne
  have hK_g_meas : MeasurableSet K_g := measurableSet_closedBall
  let η₁ : ℝ := δ / (8 * (volume.real K_g + 1))
  have hη₁_pos : 0 < η₁ := by positivity
  have hg_unif : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuous_iff.mp hg_unif η₁ hη₁_pos
  let r₁ : ℝ := min r₀ 1
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos zero_lt_one
  -- For `‖v‖ < r₁`, `∫ x, |f x - f (x - v)| ≤ 3 * δ / 8`.
  have htrans_f : ∀ v : Fin d → ℝ, ‖v‖ < r₁ → ∫ x, |f x - f (x - v)| ≤ 3 * δ / 8 := by
    intro v hv
    have hv1 : ‖v‖ ≤ 1 := (hv.le).trans (min_le_right _ _)
    have hvr₀ : ‖v‖ < r₀ := lt_of_lt_of_le hv (min_le_left _ _)
    have hg_diff_int : Integrable (fun x => |g x - g (x - v)|) volume := by
      have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
      have hmp := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (-v)
      have hgv : Integrable (fun x => g (x - v)) volume := by
        have h_eq : (fun x : Fin d → ℝ => g (x - v)) = g ∘ (fun x => x + (-v)) := by
          ext x; simp [sub_eq_add_neg]
        rw [h_eq]
        exact (hmp.integrable_comp_emb (Homeomorph.addRight (-v)).measurableEmbedding).mpr hg_int
      exact (hg_int.sub hgv).abs
    have hg_diff_le : ∫ x, |g x - g (x - v)| ≤ δ / 8 := by
      have hsub_K : ∀ x ∉ K_g, |g x - g (x - v)| = 0 := by
        intro x hx
        have hnx : R_g + 1 < ‖x‖ := by
          simpa [K_g, Metric.mem_closedBall, dist_zero_right, not_le] using hx
        have h1 : g x = 0 := hg_zero_out x (by linarith)
        have h2 : g (x - v) = 0 := hg_zero_out (x - v) (by
          have := norm_sub_norm_le x v
          linarith)
        simp [h1, h2]
      have h_eq : (∫ x, |g x - g (x - v)|) = ∫ x in K_g, |g x - g (x - v)| := by
        rw [← integral_indicator hK_g_meas]
        congr 1; ext x
        by_cases hx : x ∈ K_g
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, hsub_K x hx]
      rw [h_eq]
      calc ∫ x in K_g, |g x - g (x - v)|
          ≤ ∫ _x in K_g, η₁ := by
            refine setIntegral_mono_on (hg_diff_int.integrableOn) (integrableOn_const hK_g_fin)
              hK_g_meas fun x _ => ?_
            have hd : dist x (x - v) < r₀ := by simpa [dist_eq_norm] using hvr₀
            exact (hr₀ hd).le
        _ = η₁ * volume.real K_g := by
            simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
              measureReal_def, mul_comm]
        _ ≤ δ / 8 := by
            dsimp [η₁]
            have hv_nn : 0 ≤ volume.real K_g := ENNReal.toReal_nonneg
            have hden : 0 < volume.real K_g + 1 := by linarith
            calc δ / (8 * (volume.real K_g + 1)) * volume.real K_g
                = (δ / 8) * (volume.real K_g / (volume.real K_g + 1)) := by field_simp
              _ ≤ (δ / 8) * 1 := by
                  gcongr
                  exact (div_le_one hden).mpr (by linarith)
              _ = δ / 8 := mul_one _
    have hmp := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (-v)
    have hfg_shift : ∫ x, |f (x - v) - g (x - v)| = ∫ x, |f x - g x| := by
      have h1 : (fun x => |f (x - v) - g (x - v)|) = (fun x => |f x - g x|) ∘ (fun x => x + (-v)) := by
        ext x; simp [sub_eq_add_neg]
      rw [h1]
      exact hmp.integral_comp (Homeomorph.addRight (-v)).measurableEmbedding (fun x => |f x - g x|)
    have h_tri_int : Integrable (fun x => |f x - g x| + |g x - g (x - v)| + |f (x - v) - g (x - v)|) volume := by
      have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
      have hfg_int : Integrable (fun x => |f x - g x|) volume := (hf_int.sub hg_int).abs
      have hfgv_int : Integrable (fun x => |f (x - v) - g (x - v)|) volume := by
        have h_eq : (fun x => |f (x - v) - g (x - v)|) = (fun x => |f x - g x|) ∘ (fun x => x + (-v)) := by
          ext x; simp [sub_eq_add_neg]
        rw [h_eq]
        exact (hmp.integrable_comp_emb (Homeomorph.addRight (-v)).measurableEmbedding).mpr hfg_int
      exact (hfg_int.add hg_diff_int).add hfgv_int
    have hf_diff_int : Integrable (fun x => |f x - f (x - v)|) volume := by
      have hfv_int : Integrable (fun x => f (x - v)) volume := by
        have h_eq : (fun x => f (x - v)) = f ∘ (fun x => x + (-v)) := by
          ext x; simp [sub_eq_add_neg]
        rw [h_eq]
        exact (hmp.integrable_comp_emb (Homeomorph.addRight (-v)).measurableEmbedding).mpr hf_int
      exact (hf_int.sub hfv_int).abs
    calc ∫ x, |f x - f (x - v)|
        ≤ ∫ x, (|f x - g x| + |g x - g (x - v)| + |f (x - v) - g (x - v)|) := by
          refine integral_mono hf_diff_int h_tri_int fun x => ?_
          have h1 : f x - f (x - v) = (f x - g x) + (g x - g (x - v)) - (f (x - v) - g (x - v)) := by ring
          rw [h1]
          calc |f x - g x + (g x - g (x - v)) - (f (x - v) - g (x - v))|
              ≤ |f x - g x + (g x - g (x - v))| + |f (x - v) - g (x - v)| := abs_sub _ _
            _ ≤ |f x - g x| + |g x - g (x - v)| + |f (x - v) - g (x - v)| := by
                gcongr; exact abs_add_le _ _
      _ = (∫ x, |f x - g x|) + (∫ x, |g x - g (x - v)|) + (∫ x, |f (x - v) - g (x - v)|) := by
          have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
          have hfg_int : Integrable (fun x => |f x - g x|) volume := (hf_int.sub hg_int).abs
          have hfgv_int : Integrable (fun x => |f (x - v) - g (x - v)|) volume := by
            have h_eq : (fun x => |f (x - v) - g (x - v)|) = (fun x => |f x - g x|) ∘ (fun x => x + (-v)) := by
              ext x; simp [sub_eq_add_neg]
            rw [h_eq]
            exact (hmp.integrable_comp_emb (Homeomorph.addRight (-v)).measurableEmbedding).mpr hfg_int
          rw [integral_add (f := fun x => |f x - g x| + |g x - g (x - v)|)
              (g := fun x => |f (x - v) - g (x - v)|) (hfg_int.add hg_diff_int) hfgv_int,
            integral_add (f := fun x => |f x - g x|) (g := fun x => |g x - g (x - v)|)
              hfg_int hg_diff_int]
      _ ≤ δ / 8 + δ / 8 + δ / 8 := by rw [hfg_shift]; linarith
      _ = 3 * δ / 8 := by ring
  -- Step 2: Gaussian density `G(u) = gaussKernel d 1 0 u`, pick `R₁` so tail ≤ `δ / 2`.
  let G : (Fin d → ℝ) → ℝ := fun u => gaussKernel d 1 0 u
  have hG_nn : ∀ u, 0 ≤ G u := fun u => gaussKernel_nonneg one_pos 0 u
  have hG_int1 : ∫ u, G u = 1 := gaussKernel_integral_eq_one one_pos 0
  have hG_int : Integrable G volume := by
    have h1 : G = fun u => (Real.pi / 1) ^ ((d : ℝ) / 2) *
        ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / 1) * (u i) ^ 2) := by
      ext u; dsimp [G, gaussKernel]; congr 1
      have h0 : ∀ i : Fin d, (0 - u i) ^ 2 = (u i) ^ 2 := fun i => by ring
      simp_rw [h0, Finset.mul_sum, ← Real.exp_sum]
    rw [h1]
    refine Integrable.const_mul ?_ _
    exact MeasureTheory.Integrable.fintype_prod
      (f := fun _ (t : ℝ) => Real.exp (-(Real.pi ^ 2 / 1) * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq (by positivity)
  have hG_tail : ∃ R₁ : ℝ, 1 ≤ R₁ ∧
      ∫ u, (if R₁ < ‖u‖ then G u * volume.real Ω else 0) ≤ δ / 2 := by
    have hG_cont : Continuous G := by dsimp [G, gaussKernel]; fun_prop
    have hlim : Tendsto (fun n : ℕ => ∫ u, (if (n : ℝ) < ‖u‖ then G u * volume.real Ω else 0))
        atTop (𝓝 0) := by
      have h_td := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (Fin d → ℝ)))
        (F := fun (n : ℕ) (u : Fin d → ℝ) => if (n : ℝ) < ‖u‖ then G u * volume.real Ω else 0)
        (f := fun _ => (0 : ℝ))
        (fun u => G u * volume.real Ω)
        (fun n => (Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
          (hG_cont.measurable.mul measurable_const) measurable_const).aestronglyMeasurable)
        (hG_int.mul_const _)
        (fun n => ae_of_all _ fun u => by
          have hnn : 0 ≤ G u * volume.real Ω := mul_nonneg (hG_nn u) ENNReal.toReal_nonneg
          by_cases hu : (n : ℝ) < ‖u‖
          · rw [if_pos hu, Real.norm_of_nonneg hnn]
          · rw [if_neg hu, norm_zero]; exact hnn)
        (ae_of_all _ fun u => by
          obtain ⟨N, hN⟩ := exists_nat_gt ‖u‖
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hn' : ¬ ((n : ℝ) < ‖u‖) := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          rw [if_neg hn'])
      simpa only [integral_zero] using h_td
    obtain ⟨N, hN⟩ := (tendsto_order.mp hlim).2 (δ / 2) (by positivity) |>.exists_forall_of_atTop
    refine ⟨max (N : ℝ) 1, le_max_right _ _, ?_⟩
    have hN0 := (hN N le_rfl).le
    refine (integral_mono ?_ ?_ fun u => ?_).trans hN0
    · refine (hG_int.mul_const (volume.real Ω)).mono ?_ ?_
      · exact (Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
          (hG_cont.measurable.mul measurable_const) measurable_const).aestronglyMeasurable
      · filter_upwards with u
        have hnn : 0 ≤ G u * volume.real Ω := mul_nonneg (hG_nn u) ENNReal.toReal_nonneg
        rw [Real.norm_of_nonneg hnn]
        by_cases hu : max (N : ℝ) 1 < ‖u‖
        · rw [if_pos hu, Real.norm_of_nonneg hnn]
        · rw [if_neg hu, norm_zero]; exact hnn
    · refine (hG_int.mul_const (volume.real Ω)).mono ?_ ?_
      · exact (Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
          (hG_cont.measurable.mul measurable_const) measurable_const).aestronglyMeasurable
      · filter_upwards with u
        have hnn : 0 ≤ G u * volume.real Ω := mul_nonneg (hG_nn u) ENNReal.toReal_nonneg
        rw [Real.norm_of_nonneg hnn]
        by_cases hu : (N : ℝ) < ‖u‖
        · rw [if_pos hu, Real.norm_of_nonneg hnn]
        · rw [if_neg hu, norm_zero]; exact hnn
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (lt_of_le_of_lt (le_max_left (N : ℝ) 1) h1)
      · exact mul_nonneg (hG_nn u) ENNReal.toReal_nonneg
      · exact le_rfl
  obtain ⟨R₁, hR₁_ge1, hR₁⟩ := hG_tail
  let ε : ℝ := (r₁ / (2 * R₁)) ^ 2
  have hε_pos : 0 < ε := by positivity
  have hsqrt_ε : Real.sqrt ε = r₁ / (2 * R₁) := Real.sqrt_sq (by positivity)
  -- Step 3: change of variables `y = x - √ε • u`.
  have hch_x : ∀ x : Fin d → ℝ,
      ∫ y in Ω, gaussKernel d ε x y = ∫ u : Fin d → ℝ, f (x - Real.sqrt ε • u) * G u := by
    intro x
    rw [← integral_indicator hΩ_meas]
    have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) x
    have h_sub : (∫ y : Fin d → ℝ, Ω.indicator (fun y => gaussKernel d ε x y) y) =
        ∫ v : Fin d → ℝ, f (x - v) * gaussKernel d ε 0 v := by
      have h1 : ∀ y : Fin d → ℝ,
          Ω.indicator (fun y => gaussKernel d ε x y) y =
            (fun v => f (x - v) * gaussKernel d ε 0 v) (x - y) := by
        intro y
        dsimp [f, gaussKernel]
        by_cases hy : y ∈ Ω
        · rw [Set.indicator_of_mem hy, sub_sub_cancel, Set.indicator_of_mem hy, one_mul]
          have hsum : ∑ i : Fin d, (x i - y i) ^ 2 = ∑ i : Fin d, (0 - (x i - y i)) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [hsum]
        · rw [Set.indicator_of_notMem hy, sub_sub_cancel, Set.indicator_of_notMem hy, zero_mul]
      simp_rw [h1]
      exact hmp.integral_comp (Homeomorph.subLeft x).measurableEmbedding
        (fun v => f (x - v) * gaussKernel d ε 0 v)
    rw [h_sub]
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hmap := Measure.map_addHaar_smul (volume : Measure (Fin d → ℝ)) hsq_pos.ne'
    have h_int_map : ∫ v : Fin d → ℝ, f (x - v) * gaussKernel d ε 0 v =
        ((|(Real.sqrt ε) ^ Module.finrank ℝ (Fin d → ℝ)|)⁻¹)⁻¹ *
          ∫ v : Fin d → ℝ, f (x - v) * gaussKernel d ε 0 v ∂(Measure.map (Real.sqrt ε • ·) volume) := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, abs_inv]
      have hne : |(Real.sqrt ε) ^ Module.finrank ℝ (Fin d → ℝ)| ≠ 0 := by positivity
      field_simp
    have h_scale_G : ∀ u : Fin d → ℝ,
        (|(Real.sqrt ε) ^ Module.finrank ℝ (Fin d → ℝ)|) * gaussKernel d ε 0 (Real.sqrt ε • u) = G u := by
      intro u
      rw [Module.finrank_fin_fun, abs_pow, abs_of_pos hsq_pos]
      dsimp [gaussKernel, G]
      have hpow_eq : (Real.sqrt ε) ^ d = ε ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]
        congr 1; ring
      have harg : -(Real.pi ^ 2 / ε) * ∑ i : Fin d, (0 - Real.sqrt ε * u i) ^ 2 =
          -(Real.pi ^ 2 / 1) * ∑ i : Fin d, (0 - u i) ^ 2 := by
        have hsum : ∑ i : Fin d, (0 - Real.sqrt ε * u i) ^ 2 = ε * ∑ i : Fin d, (0 - u i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [zero_sub, neg_sq, mul_pow, Real.sq_sqrt hε_pos.le]
        rw [hsum]
        have hεne : ε ≠ 0 := hε_pos.ne'
        field_simp
      rw [hpow_eq, harg, div_one (Real.pi), Real.div_rpow Real.pi_pos.le hε_pos.le]
      have hε_pow_ne : ε ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε_pos _).ne'
      rw [← mul_assoc, mul_div_cancel₀ _ hε_pow_ne]
    rw [h_int_map]
    have h_comp := integral_map (μ := (volume : Measure (Fin d → ℝ)))
      (measurable_const_smul (Real.sqrt ε)).aemeasurable
      (f := fun v => f (x - v) * gaussKernel d ε 0 v)
      ((Measurable.mul
        ((measurable_const.indicator hΩ_meas).comp (measurable_const.sub measurable_id))
        ((by unfold gaussKernel; fun_prop : Continuous (gaussKernel d ε 0)).measurable)).aestronglyMeasurable)
    change ((|(Real.sqrt ε) ^ Module.finrank ℝ (Fin d → ℝ)|)⁻¹)⁻¹ *
        ∫ v : Fin d → ℝ, f (x - v) * gaussKernel d ε 0 v ∂Measure.map (Real.sqrt ε • ·) volume = _
    rw [h_comp, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [inv_inv, mul_left_comm, h_scale_G u]
  -- Step 4: swap integrals on `(volume.restrict Ω).prod volume` and bound `volume.real Ω - ∫_Ω ∫_Ω K_ε`.
  have hΩ_isFin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ_fin.lt_top⟩
  let ν₁ : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := (volume.restrict Ω).prod volume
  let ψ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x u => f (x - Real.sqrt ε • u) * G u
  have hψ_meas : Measurable (Function.uncurry ψ) := by
    dsimp [Function.uncurry, ψ, f]
    have hG_m : Measurable G := (by dsimp [G, gaussKernel]; fun_prop : Continuous G).measurable
    have h_smul_m : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => Real.sqrt ε • p.2) :=
      ((continuous_const (y := Real.sqrt ε)).smul continuous_snd).measurable
    exact ((measurable_const.indicator hΩ_meas).comp (measurable_fst.sub h_smul_m)).mul
      (hG_m.comp measurable_snd)
  have hψ_int : Integrable (Function.uncurry ψ) ν₁ := by
    have hdom : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => G p.2) ν₁ :=
      hG_int.comp_snd (volume.restrict Ω)
    refine hdom.mono hψ_meas.aestronglyMeasurable ?_
    filter_upwards with ⟨x, u⟩
    change |f (x - Real.sqrt ε • u) * G u| ≤ |G u|
    rw [abs_mul, abs_of_nonneg (hG_nn u)]
    have hf1 : |f (x - Real.sqrt ε • u)| ≤ 1 := by
      dsimp [f]
      by_cases hx : x - Real.sqrt ε • u ∈ Ω <;> simp [hx]
    exact mul_le_of_le_one_left (hG_nn u) hf1
  have hswap := integral_integral_swap hψ_int
  have h_double : (∫ x in Ω, ∫ y in Ω, gaussKernel d ε x y) =
      ∫ u : Fin d → ℝ, G u * ∫ x in Ω, f (x - Real.sqrt ε • u) := by
    calc ∫ x in Ω, ∫ y in Ω, gaussKernel d ε x y
        = ∫ x in Ω, ∫ u : Fin d → ℝ, f (x - Real.sqrt ε • u) * G u := by
            refine integral_congr_ae (ae_of_all _ fun x => hch_x x)
      _ = ∫ u : Fin d → ℝ, ∫ x in Ω, f (x - Real.sqrt ε • u) * G u := hswap
      _ = ∫ u : Fin d → ℝ, G u * ∫ x in Ω, f (x - Real.sqrt ε • u) := by
            refine integral_congr_ae (ae_of_all _ fun u => ?_)
            simp_rw [mul_comm (f (_ - _)) (G u)]
            exact integral_const_mul _ _
  have h_diff_le : ∀ u : Fin d → ℝ,
      volume.real Ω - ∫ x in Ω, f (x - Real.sqrt ε • u) ≤
        if R₁ < ‖u‖ then volume.real Ω else 3 * δ / 8 := by
    intro u
    have hf_sub_int : IntegrableOn (fun x => f (x - Real.sqrt ε • u)) Ω volume := by
      refine Integrable.mono (integrableOn_const (s := Ω) (C := (1 : ℝ)) hΩ_fin) ?_ ?_
      · exact ((measurable_const.indicator hΩ_meas).comp
          (measurable_id.sub_const (Real.sqrt ε • u))).aestronglyMeasurable
      · filter_upwards with x
        dsimp [f]; by_cases hx : x - Real.sqrt ε • u ∈ Ω <;> simp [hx]
    have hf_sub_nn : 0 ≤ ∫ x in Ω, f (x - Real.sqrt ε • u) := by
      refine setIntegral_nonneg hΩ_meas fun x _ => ?_
      dsimp [f]; by_cases hx : x - Real.sqrt ε • u ∈ Ω <;> simp [hx]
    split_ifs with hu
    · linarith
    · have hnorm_u : ‖Real.sqrt ε • u‖ < r₁ := by
        have hle : ‖u‖ ≤ R₁ := not_lt.mp hu
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsqrt_ε]
        have hR₁_pos : 0 < R₁ := by linarith
        calc (r₁ / (2 * R₁)) * ‖u‖ ≤ (r₁ / (2 * R₁)) * R₁ := by gcongr
          _ = r₁ / 2 := by field_simp
          _ < r₁ := half_lt_self hr₁_pos
      have hdiff_1 := htrans_f (Real.sqrt ε • u) hnorm_u
      have hsub_eq : volume.real Ω - ∫ x in Ω, f (x - Real.sqrt ε • u) =
          ∫ x in Ω, (f x - f (x - Real.sqrt ε • u)) := by
        have h1 : ∫ x in Ω, f x = volume.real Ω := by
          rw [← integral_indicator hΩ_meas]
          simp only [f]
          have : Ω.indicator (fun x => Ω.indicator (fun _ => (1 : ℝ)) x) = Ω.indicator (fun _ => (1 : ℝ)) := by
            ext x; by_cases hx : x ∈ Ω <;> simp [hx]
          rw [this, integral_indicator hΩ_meas]
          simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
            measureReal_def]
        rw [← h1, integral_sub (hf_int.integrableOn) hf_sub_int]
      rw [hsub_eq]
      calc ∫ x in Ω, (f x - f (x - Real.sqrt ε • u))
          ≤ ∫ x in Ω, |f x - f (x - Real.sqrt ε • u)| :=
            integral_mono ((hf_int.integrableOn).sub hf_sub_int)
              ((hf_int.integrableOn).sub hf_sub_int).abs fun x => le_abs_self _
        _ ≤ ∫ x, |f x - f (x - Real.sqrt ε • u)| := by
            refine setIntegral_le_integral ?_ (ae_of_all _ fun _ => abs_nonneg _)
            have hmp := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (-(Real.sqrt ε • u))
            have hfv : Integrable (fun x => f (x - Real.sqrt ε • u)) volume := by
              have h_eq : (fun x => f (x - Real.sqrt ε • u)) = f ∘ (fun x => x + (-(Real.sqrt ε • u))) := by
                ext x; simp [sub_eq_add_neg]
              rw [h_eq]
              exact (hmp.integrable_comp_emb (Homeomorph.addRight _).measurableEmbedding).mpr hf_int
            exact (hf_int.sub hfv).abs
        _ ≤ 3 * δ / 8 := hdiff_1
  have h_gap : volume.real Ω - ∫ x in Ω, ∫ y in Ω, gaussKernel d ε x y ≤ δ := by
    have h_eq1 : volume.real Ω = ∫ u : Fin d → ℝ, G u * volume.real Ω := by
      rw [integral_mul_const, hG_int1, one_mul]
    have hψ_right_int : Integrable (fun u : Fin d → ℝ => G u * ∫ x in Ω, f (x - Real.sqrt ε • u)) volume := by
      refine hψ_int.integral_prod_right.congr (ae_of_all _ fun u => ?_)
      dsimp only [ψ, Function.uncurry]
      rw [integral_mul_const, mul_comm]
    rw [h_double, h_eq1, ← integral_sub (hG_int.mul_const _) hψ_right_int]
    have h_eq2 : (fun u : Fin d → ℝ => G u * volume.real Ω - G u * ∫ x in Ω, f (x - Real.sqrt ε • u)) =
        fun u => G u * (volume.real Ω - ∫ x in Ω, f (x - Real.sqrt ε • u)) := by
      ext u; ring
    rw [h_eq2]
    have h_rhs_int : Integrable (fun u : Fin d → ℝ =>
        (if R₁ < ‖u‖ then G u * volume.real Ω else 0) + G u * (3 * δ / 8)) volume := by
      refine Integrable.add ?_ (hG_int.mul_const _)
      refine (hG_int.mul_const (volume.real Ω)).mono ?_ ?_
      · exact (Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
          ((by dsimp [G, gaussKernel]; fun_prop : Continuous G).measurable.mul measurable_const)
          measurable_const).aestronglyMeasurable
      · filter_upwards with u
        have hnn : 0 ≤ G u * volume.real Ω := mul_nonneg (hG_nn u) ENNReal.toReal_nonneg
        rw [Real.norm_of_nonneg hnn]
        by_cases hu : R₁ < ‖u‖
        · rw [if_pos hu, Real.norm_of_nonneg hnn]
        · rw [if_neg hu, norm_zero]; exact hnn
    have h_lhs_int : Integrable (fun u : Fin d → ℝ =>
        G u * (volume.real Ω - ∫ x in Ω, f (x - Real.sqrt ε • u))) volume := by
      have h1 : (fun u : Fin d → ℝ => G u * (volume.real Ω - ∫ x in Ω, f (x - Real.sqrt ε • u))) =
          fun u => G u * volume.real Ω - G u * ∫ x in Ω, f (x - Real.sqrt ε • u) := by ext u; ring
      rw [h1]
      exact (hG_int.mul_const _).sub hψ_right_int
    calc ∫ u : Fin d → ℝ, G u * (volume.real Ω - ∫ x in Ω, f (x - Real.sqrt ε • u))
        ≤ ∫ u : Fin d → ℝ, ((if R₁ < ‖u‖ then G u * volume.real Ω else 0) + G u * (3 * δ / 8)) := by
          refine integral_mono h_lhs_int h_rhs_int fun u => ?_
          have hu := mul_le_mul_of_nonneg_left (h_diff_le u) (hG_nn u)
          split_ifs at hu ⊢
          · exact le_add_of_le_of_nonneg hu (mul_nonneg (hG_nn u) (by positivity))
          · exact le_add_of_nonneg_of_le (le_refl 0) hu
      _ = (∫ u : Fin d → ℝ, (if R₁ < ‖u‖ then G u * volume.real Ω else 0)) +
            (∫ u : Fin d → ℝ, G u * (3 * δ / 8)) := by
          refine integral_add ?_ (hG_int.mul_const _)
          refine (hG_int.mul_const (volume.real Ω)).mono ?_ ?_
          · exact (Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
              ((by dsimp [G, gaussKernel]; fun_prop : Continuous G).measurable.mul measurable_const)
              measurable_const).aestronglyMeasurable
          · filter_upwards with u
            have hnn : 0 ≤ G u * volume.real Ω := mul_nonneg (hG_nn u) ENNReal.toReal_nonneg
            rw [Real.norm_of_nonneg hnn]
            by_cases hu : R₁ < ‖u‖
            · rw [if_pos hu, Real.norm_of_nonneg hnn]
            · rw [if_neg hu, norm_zero]; exact hnn
      _ ≤ δ / 2 + 3 * δ / 8 := by
          rw [integral_mul_const, hG_int1, one_mul]
          exact add_le_add hR₁ le_rfl
      _ ≤ δ := by linarith
  -- Step 5: compare with `∫⁻ η, ENNReal.ofReal (‖Ψ η‖^2)`.
  have h_gauss_eq := gaussian_integral_weighted_eq hΩ_meas hΩ_fin (fun _ => (1 : ℝ))
    continuous_const (M := 1) (fun _ _ => by simp) hε_pos
  simp only [one_mul, Complex.ofReal_one] at h_gauss_eq
  have hΨ_cont : Continuous (fun η : Fin d → ℝ => ‖Ψ η‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro η; exact (continuous_exponentialCharacter η).aestronglyMeasurable
    · intro η; exact ae_of_all _ fun x => by simp [norm_exponentialCharacter]
    · exact integrableOn_const hΩ_fin
    · refine ae_of_all _ fun x => ?_; dsimp [exponentialCharacter]; fun_prop
  have hint_ε : Integrable (fun η : Fin d → ℝ => Real.exp (-ε * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2) volume := by
    have hbd : ∀ η, ‖Ψ η‖ ^ 2 ≤ (volume.real Ω) ^ 2 := fun η => by
      have hn : ‖Ψ η‖ ≤ volume.real Ω := by
        calc ‖∫ x in Ω, exponentialCharacter η x‖
            ≤ ∫ x in Ω, ‖exponentialCharacter η x‖ := norm_integral_le_integral_norm _
          _ = ∫ _x in Ω, (1 : ℝ) := by
              refine integral_congr_ae (ae_of_all _ fun x => norm_exponentialCharacter η x)
          _ = volume.real Ω := by
              simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
                measureReal_def]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hexp_int : Integrable (fun η : Fin d → ℝ => Real.exp (-ε * ∑ i, (η i) ^ 2)) volume := by
      have hprod : (fun η : Fin d → ℝ => Real.exp (-ε * ∑ i, (η i) ^ 2)) =
          fun η => ∏ i : Fin d, Real.exp (-ε * (η i) ^ 2) := by
        ext η; rw [← Real.exp_sum, Finset.mul_sum]
      rw [hprod]
      exact MeasureTheory.Integrable.fintype_prod
        (f := fun _ (t : ℝ) => Real.exp (-ε * t ^ 2))
        fun _ => integrable_exp_neg_mul_sq hε_pos
    refine (hexp_int.const_mul ((volume.real Ω) ^ 2)).mono ?_ ?_
    · exact (Measurable.mul (by fun_prop) hΨ_cont.measurable).aestronglyMeasurable
    · filter_upwards with η
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        mul_comm ((volume.real Ω) ^ 2)]
      exact mul_le_mul_of_nonneg_left (hbd η) (Real.exp_pos _).le
  have h_le_full : ENNReal.ofReal (∫ η : Fin d → ℝ, Real.exp (-ε * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2) ≤
      ∫⁻ η : Fin d → ℝ, ENNReal.ofReal (‖Ψ η‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ε
      (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    refine lintegral_mono fun η => ENNReal.ofReal_le_ofReal ?_
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [Real.exp_le_one_iff]
    have hsum : 0 ≤ ∑ i : Fin d, (η i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have h_toReal := ENNReal.toReal_mono (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne h_le_full
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
    h_gauss_eq] at h_toReal
  linarith

end GaussianAndPlancherel

section TailBound

/-- Uniform Gaussian tail bound for any `δ`-separated finite set `Γ`. -/
lemma gaussian_tail_uniform {d : ℕ} (hd : 0 < d) {Ω : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) (η₀ : Fin d → ℝ) {ε_tail : ℝ} (hε_tail : 0 < ε_tail) :
    ∃ R_tail : ℕ, ∀ (Γ : Finset (Fin d → ℝ)),
      (∀ u ∈ Γ, ∀ v ∈ Γ, u ≠ v → δ < dist u v) →
      ∑ u ∈ Γ.filter (fun u => ∃ i : Fin d, (R_tail : ℝ) < |u i|),
        ‖∫ x in Ω, exponentialCharacter (u - η₀) x‖ ^ 2 ≤ ε_tail := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let h : (Fin d → ℝ) → ℝ := fun x => Real.exp (Real.pi * ∑ i, (x i) ^ 2)
  have h_cont : Continuous h := by dsimp [h]; fun_prop
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.subset_closedBall (0 : Fin d → ℝ)
  let M : ℝ := Real.exp (Real.pi * (d : ℝ) * (max M₀ 0) ^ 2)
  have h_bdd : ∀ x ∈ Ω, |h x| ≤ M := by
    intro x hx
    rw [abs_of_pos (Real.exp_pos _)]
    dsimp [h, M]
    rw [Real.exp_le_exp]
    have hx_norm0 : ‖x‖ ≤ M₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hM₀ hx
    have hx_norm : ‖x‖ ≤ max M₀ 0 := hx_norm0.trans (le_max_left M₀ 0)
    have hsum : ∑ i : Fin d, (x i) ^ 2 ≤ (d : ℝ) * (max M₀ 0) ^ 2 := by
      calc ∑ i : Fin d, (x i) ^ 2
          ≤ ∑ _i : Fin d, (max M₀ 0) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : |x i| ≤ max M₀ 0 :=
              (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hx_norm
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (d : ℝ) * (max M₀ 0) ^ 2 := by simp
    nlinarith [Real.pi_pos]
  let Ψ : (Fin d → ℝ) → ℂ := fun η => ∫ x in Ω, exponentialCharacter η x
  let Ψh : (Fin d → ℝ) → ℂ := fun t => ∫ x in Ω, (h x : ℂ) * exponentialCharacter t x
  have hΨh_lint := lintegral_norm_sq_weighted_fourier_le hΩ_meas hΩ_fin h h_cont h_bdd
  have hΩ_isFin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ_fin.lt_top⟩
  have hΨh_cont : Continuous (fun t : Fin d → ℝ => ‖Ψh t‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
    · intro t
      exact ((Complex.continuous_ofReal.comp h_cont).mul (continuous_exponentialCharacter t)).aestronglyMeasurable
    · intro t
      filter_upwards [ae_restrict_mem hΩ_meas] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exponentialCharacter, mul_one]
      exact h_bdd x hx
    · exact integrableOn_const hΩ_fin
    · filter_upwards [ae_restrict_mem hΩ_meas] with x _
      dsimp [exponentialCharacter]; fun_prop
  have hΨh_int : Integrable (fun t : Fin d → ℝ => ‖Ψh t‖ ^ 2) volume := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hΨh_cont.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact (lt_of_le_of_lt hΨh_lint ENNReal.ofReal_lt_top).ne
  -- Convolution identity: `Ψ η = ∫ t, Ψh t * exp(-π ∑ (η i - t i)^2)`.
  have hexp_char_cont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      exponentialCharacter p.1 p.2) := by
    dsimp [exponentialCharacter]; fun_prop
  have hconv : ∀ η : Fin d → ℝ,
      Ψ η = ∫ t : Fin d → ℝ, Ψh t * (Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) : ℂ) := by
    intro η
    let f : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun t x =>
      ((h x : ℂ) * exponentialCharacter t x) * (Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) : ℂ)
    have hf_cont : Continuous (Function.uncurry f) :=
      ((Complex.continuous_ofReal.comp (h_cont.comp continuous_snd)).mul hexp_char_cont).mul
        (by fun_prop)
    have hf_int : Integrable (Function.uncurry f) (volume.prod (volume.restrict Ω)) := by
      have hg_int : Integrable (fun t : Fin d → ℝ => M * Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2)) volume := by
        refine Integrable.const_mul ?_ M
        have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) η
        have h1 : (fun t : Fin d → ℝ => Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2)) =
            (fun u : Fin d → ℝ => ∏ i : Fin d, Real.exp (-Real.pi * (u i) ^ 2)) ∘ (fun t => η - t) := by
          ext t; simp only [Function.comp_apply, Pi.sub_apply, Finset.mul_sum, ← Real.exp_sum]
        change Integrable (fun t : Fin d → ℝ => Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2)) volume
        rw [h1, hmp.integrable_comp_emb (Homeomorph.subLeft η).measurableEmbedding]
        exact MeasureTheory.Integrable.fintype_prod
          (f := fun _ (s : ℝ) => Real.exp (-Real.pi * s ^ 2))
          fun _ => integrable_exp_neg_mul_sq Real.pi_pos
      have hdom := hg_int.comp_fst (volume.restrict Ω)
      have h_ae : ∀ᵐ p : (Fin d → ℝ) × (Fin d → ℝ) ∂(volume.prod (volume.restrict Ω)), p.2 ∈ Ω :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hΩ_meas)
      refine hdom.mono hf_cont.aestronglyMeasurable ?_
      filter_upwards [h_ae] with ⟨t, x⟩ hx
      change ‖f t x‖ ≤ ‖M * Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2)‖
      have hM_nn : 0 ≤ M := by dsimp [M]; positivity
      have h_lhs : ‖f t x‖ = |h x| * Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) := by
        dsimp [f]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          norm_exponentialCharacter, mul_one, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      have h_rhs : ‖M * Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2)‖ =
          M * Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) :=
        Real.norm_of_nonneg (mul_nonneg hM_nn (Real.exp_pos _).le)
      rw [h_lhs, h_rhs]
      exact mul_le_mul_of_nonneg_right (h_bdd x hx) (Real.exp_pos _).le
    have hswap := integral_integral_swap hf_int
    have hlhs : ∫ t : Fin d → ℝ, ∫ x in Ω, f t x =
        ∫ t : Fin d → ℝ, Ψh t * (Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp [f, Ψh]
      exact integral_mul_const _ _
    have hrhs : ∫ x in Ω, ∫ t : Fin d → ℝ, f t x = Ψ η := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp [f]
      have h1 : (fun t : Fin d → ℝ =>
          ((h x : ℂ) * exponentialCharacter t x) * (Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) : ℂ)) =
          fun t => (h x : ℂ) * (exponentialCharacter t x * (Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) : ℂ)) := by
        ext t; ring
      rw [h1, integral_const_mul]
      have hmp := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (-η)
      have hsub : (fun t : Fin d → ℝ =>
          exponentialCharacter t x * (Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) : ℂ)) =
          (fun u : Fin d → ℝ => exponentialCharacter η x *
            Complex.exp (-(Real.pi : ℂ) * ∑ i, (u i : ℂ) ^ 2 +
              ∑ i, (2 * Real.pi * Complex.I * (x i : ℂ)) * (u i : ℂ))) ∘ (fun t => t - η) := by
        ext t
        dsimp [exponentialCharacter]
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum,
          Complex.ofReal_pow, Complex.ofReal_sub, Finset.mul_sum]
        simp only [sub_eq_add_neg, mul_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h_eq_shift : ∫ t : Fin d → ℝ,
          exponentialCharacter t x * (Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) : ℂ) =
          exponentialCharacter η x * ∫ u : Fin d → ℝ,
            Complex.exp (-(Real.pi : ℂ) * ∑ i, (u i : ℂ) ^ 2 +
              ∑ i, (2 * Real.pi * Complex.I * (x i : ℂ)) * (u i : ℂ)) := by
        have h_inv : (fun t : Fin d → ℝ => t - η) = (fun t : Fin d → ℝ => t + (-η)) := by
          ext t; simp [sub_eq_add_neg]
        rw [hsub, h_inv]
        have hmp' := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (-η)
        have hc := hmp'.integral_comp (Homeomorph.addRight (-η)).measurableEmbedding
          (fun u : Fin d → ℝ => exponentialCharacter η x *
            Complex.exp (-(Real.pi : ℂ) * ∑ i, (u i : ℂ) ^ 2 +
              ∑ i, (2 * Real.pi * Complex.I * (x i : ℂ)) * (u i : ℂ)))
        exact hc.trans (integral_const_mul _ _)
      rw [h_eq_shift]
      have hπc : (0 : ℝ) < (Real.pi : ℂ).re := by simpa using Real.pi_pos
      have hg := GaussianFourier.integral_cexp_neg_mul_sum_add hπc
        (fun i : Fin d => 2 * Real.pi * Complex.I * (x i : ℂ))
      rw [hg]
      have hpow1 : ((Real.pi : ℂ) / (Real.pi : ℂ)) ^ (Fintype.card (Fin d) / 2 : ℂ) = 1 := by
        rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow]
      have hexp1 : Complex.exp ((∑ i : Fin d, (2 * ↑Real.pi * Complex.I * (x i : ℂ)) ^ 2) / (4 * (Real.pi : ℂ))) =
          ((Real.exp (-Real.pi * ∑ i : Fin d, (x i) ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        have hterm : ∀ i : Fin d, (2 * ↑Real.pi * Complex.I * (x i : ℂ)) ^ 2 =
            -4 * (Real.pi : ℂ) ^ 2 * (x i : ℂ) ^ 2 := by
          intro i; ring_nf; rw [Complex.I_sq]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        push_cast
        have hpine : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp
      rw [hpow1, one_mul, hexp1, mul_comm (exponentialCharacter η x), ← mul_assoc, ← Complex.ofReal_mul]
      have hcancel : h x * Real.exp (-Real.pi * ∑ i, (x i) ^ 2) = 1 := by
        dsimp [h]; rw [← Real.exp_add]; simp
      rw [hcancel, Complex.ofReal_one, one_mul]
    rw [← hlhs, hswap, hrhs]
  -- Pointwise Cauchy-Schwarz: `‖Ψ η‖^2 ≤ ∫ t, ‖Ψh t‖^2 * exp(-π ∑ (η i - t i)^2)`.
  have hCS : ∀ η : Fin d → ℝ,
      ‖Ψ η‖ ^ 2 ≤ ∫ t : Fin d → ℝ, ‖Ψh t‖ ^ 2 * Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2) := by
    intro η
    let k : (Fin d → ℝ) → ℝ := fun t => Real.exp (-Real.pi * ∑ i, (η i - t i) ^ 2)
    have hk_nn : ∀ t, 0 ≤ k t := fun t => (Real.exp_pos _).le
    have hk_le1 : ∀ t, k t ≤ 1 := fun t => by
      dsimp [k]; rw [Real.exp_le_one_iff]
      have hsum : 0 ≤ ∑ i : Fin d, (η i - t i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [Real.pi_pos]
    have hk_int1 : ∫ t : Fin d → ℝ, k t = 1 := by
      have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) η
      have h1 : k = (fun u : Fin d → ℝ => ∏ i : Fin d, Real.exp (-Real.pi * (u i) ^ 2)) ∘ (fun t => η - t) := by
        ext t; simp only [k, Function.comp_apply, Pi.sub_apply, Finset.mul_sum, ← Real.exp_sum]
      change (∫ t : Fin d → ℝ, k t) = 1
      rw [h1]
      have hc := hmp.integral_comp (Homeomorph.subLeft η).measurableEmbedding
        (fun u : Fin d → ℝ => ∏ i : Fin d, Real.exp (-Real.pi * (u i) ^ 2))
      dsimp only [Function.comp_def] at hc ⊢
      rw [hc, integral_fintype_prod_volume_eq_prod (fun (_ : Fin d) (s : ℝ) => Real.exp (-Real.pi * s ^ 2))]
      simp_rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one, Finset.prod_const_one]
    have hk_int : Integrable k volume := by
      have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) η
      have h1 : k = (fun u : Fin d → ℝ => ∏ i : Fin d, Real.exp (-Real.pi * (u i) ^ 2)) ∘ (fun t => η - t) := by
        ext t; simp only [k, Function.comp_apply, Pi.sub_apply, Finset.mul_sum, ← Real.exp_sum]
      change Integrable k volume
      rw [h1, hmp.integrable_comp_emb (Homeomorph.subLeft η).measurableEmbedding]
      exact MeasureTheory.Integrable.fintype_prod
        (f := fun _ (s : ℝ) => Real.exp (-Real.pi * s ^ 2))
        fun _ => integrable_exp_neg_mul_sq Real.pi_pos
    have h1_int : Integrable (fun t => ‖Ψh t‖ * k t) volume := by
      have h_sq_le : ∀ t, ‖Ψh t‖ * k t ≤ (1 / 2 : ℝ) * (‖Ψh t‖ ^ 2 + k t) := by
        intro t
        have h1 : ‖Ψh t‖ * k t ≤ ‖Ψh t‖ * Real.sqrt (k t) * Real.sqrt (k t) := by
          rw [mul_assoc, Real.mul_self_sqrt (hk_nn t)]
        have h2 : 2 * (‖Ψh t‖ * Real.sqrt (k t)) * Real.sqrt (k t) ≤
            (‖Ψh t‖ * Real.sqrt (k t)) ^ 2 + (Real.sqrt (k t)) ^ 2 :=
          two_mul_le_add_sq _ _
        have hk_le_sq : (‖Ψh t‖ * Real.sqrt (k t)) ^ 2 ≤ ‖Ψh t‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hk_nn t)]
          exact mul_le_of_le_one_right (sq_nonneg _) (hk_le1 t)
        rw [Real.sq_sqrt (hk_nn t)] at h2
        linarith
      refine ((hΨh_int.add hk_int).const_mul (1 / 2 : ℝ)).mono ?_ ?_
      · have h_eq_fn : (fun t => ‖Ψh t‖ * k t) = fun t => Real.sqrt (‖Ψh t‖ ^ 2) * k t := by
          ext t; rw [Real.sqrt_sq (norm_nonneg _)]
        rw [h_eq_fn]
        exact ((Continuous.sqrt hΨh_cont).mul (by dsimp [k]; fun_prop)).aestronglyMeasurable
      · filter_upwards with t
        change ‖‖Ψh t‖ * k t‖ ≤ ‖(1 / 2 : ℝ) * (‖Ψh t‖ ^ 2 + k t)‖
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hk_nn t)),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (hk_nn t)))]
        exact h_sq_le t
    have h2_int : Integrable (fun t => ‖Ψh t‖ ^ 2 * k t) volume := by
      refine hΨh_int.mono (hΨh_cont.mul (by dsimp [k]; fun_prop)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hk_nn t)), Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (hk_le1 t)
    have hnorm_le : ‖Ψ η‖ ≤ ∫ t : Fin d → ℝ, ‖Ψh t‖ * k t := by
      rw [hconv η]
      calc ‖∫ t : Fin d → ℝ, Ψh t * (k t : ℂ)‖
          ≤ ∫ t : Fin d → ℝ, ‖Ψh t * (k t : ℂ)‖ := norm_integral_le_integral_norm _
        _ = ∫ t : Fin d → ℝ, ‖Ψh t‖ * k t := by
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            change ‖Ψh t * (k t : ℂ)‖ = _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk_nn t)]
    let b : ℝ := ∫ t : Fin d → ℝ, ‖Ψh t‖ * k t
    have h_var_nonneg : 0 ≤ ∫ t : Fin d → ℝ, (‖Ψh t‖ - b) ^ 2 * k t := by
      refine integral_nonneg fun t => mul_nonneg (sq_nonneg _) (hk_nn t)
    have h_expand : (fun t : Fin d → ℝ => (‖Ψh t‖ - b) ^ 2 * k t) =
        fun t => (‖Ψh t‖ ^ 2 * k t - 2 * b * (‖Ψh t‖ * k t)) + b ^ 2 * k t := by
      ext t; ring
    have h_sub_int : Integrable (fun t : Fin d → ℝ => ‖Ψh t‖ ^ 2 * k t - 2 * b * (‖Ψh t‖ * k t)) volume :=
      h2_int.sub (h1_int.const_mul (2 * b))
    rw [h_expand, integral_add h_sub_int (hk_int.const_mul (b ^ 2)),
      integral_sub h2_int (h1_int.const_mul (2 * b)), integral_const_mul, integral_const_mul,
      hk_int1, mul_one] at h_var_nonneg
    have hb_sq : b ^ 2 ≤ ∫ t : Fin d → ℝ, ‖Ψh t‖ ^ 2 * k t := by
      change 0 ≤ (∫ t, ‖Ψh t‖ ^ 2 * k t) - 2 * b * b + b ^ 2 at h_var_nonneg
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hb_sq
  -- Uniform `ℤ^d` unit-cube bound for ANY `δ`-separated `Γ`.
  let N₁ : ℕ := (Nat.floor (1 / δ) + 1) ^ d
  let g1d : ℤ → ℝ := fun z => Real.exp (-(Real.pi / 2) * (max ((|z| : ℝ) - 1) 0) ^ 2)
  have hg1d_nn : ∀ z : ℤ, 0 ≤ g1d z := fun z => (Real.exp_pos _).le
  let q_geom : ℝ := Real.exp (-(Real.pi / 2))
  have hq_pos : 0 < q_geom := Real.exp_pos _
  have hq_lt1 : q_geom < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have h_nat_bound : ∀ M_n : ℕ, ∑ k ∈ Finset.range M_n, Real.exp (-(Real.pi / 2) * (k : ℝ) ^ 2) ≤
      1 / (1 - q_geom) := by
    intro M_n
    calc ∑ k ∈ Finset.range M_n, Real.exp (-(Real.pi / 2) * (k : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range M_n, q_geom ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [q_geom]
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
            rcases k with _ | k
            · simp
            · nlinarith [show (1 : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast Nat.succ_pos k]
          nlinarith [Real.pi_pos]
      _ ≤ 1 / (1 - q_geom) := by
          rw [geom_sum_eq hq_lt1.ne]
          have h1q : 0 < 1 - q_geom := sub_pos.mpr hq_lt1
          have heq_div : (q_geom ^ M_n - 1) / (q_geom - 1) = (1 - q_geom ^ M_n) / (1 - q_geom) := by
            rw [← neg_div_neg_eq]; ring_nf
          rw [heq_div, div_le_div_iff_of_pos_right h1q]
          linarith [pow_nonneg hq_pos.le M_n]
  let C1d : ℝ := 1 + 2 / (1 - q_geom)
  have hC1d_pos : 0 < C1d := by
    have : 0 < 1 - q_geom := sub_pos.mpr hq_lt1
    positivity
  have h_Icc_bound : ∀ L : ℕ, ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g1d z ≤ C1d := by
    intro L
    have hsplit : Finset.Icc (-(L : ℤ)) (L : ℤ) ⊆
        ({0} : Finset ℤ) ∪ ((Finset.range L).image (fun k : ℕ => (k + 1 : ℤ))) ∪
          ((Finset.range L).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ))) := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.natAbs - 1, ?_, ?_⟩)
        · rw [Finset.mem_range]; omega
        · omega
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.natAbs - 1, ?_, ?_⟩))
        · rw [Finset.mem_range]; omega
        · omega
    have h_pos_sum : ∑ z ∈ (Finset.range L).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)), g1d z ≤
        1 / (1 - q_geom) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine (Finset.sum_le_sum fun k _ => ?_).trans (h_nat_bound L)
      dsimp [g1d]
      push_cast
      rw [abs_of_nonneg (by positivity), add_sub_cancel_right, max_eq_left (Nat.cast_nonneg k)]
    have h_neg_sum : ∑ z ∈ (Finset.range L).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ)), g1d z ≤
        1 / (1 - q_geom) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine (Finset.sum_le_sum fun k _ => ?_).trans (h_nat_bound L)
      dsimp [g1d]
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity), add_sub_cancel_right, max_eq_left (Nat.cast_nonneg k)]
    have h_union_le : ∀ (A B : Finset ℤ), ∑ z ∈ A ∪ B, g1d z ≤ ∑ z ∈ A, g1d z + ∑ z ∈ B, g1d z := by
      intro A B
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => hg1d_nn _)
    calc ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g1d z
        ≤ ∑ z ∈ ({0} : Finset ℤ) ∪ ((Finset.range L).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ))) ∪
            ((Finset.range L).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ))), g1d z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => hg1d_nn _
      _ ≤ (∑ z ∈ ({0} : Finset ℤ) ∪ ((Finset.range L).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ))), g1d z) +
            (∑ z ∈ (Finset.range L).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ)), g1d z) :=
          h_union_le _ _
      _ ≤ (g1d 0 + ∑ z ∈ (Finset.range L).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)), g1d z) +
            (∑ z ∈ (Finset.range L).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ)), g1d z) := by
          gcongr
          simpa using h_union_le {0} ((Finset.range L).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)))
      _ ≤ 1 + 1 / (1 - q_geom) + 1 / (1 - q_geom) := by
          have hg0 : g1d 0 = 1 := by dsimp [g1d]; simp
          linarith
      _ = C1d := by dsimp [C1d]; ring
  let C_unif : ℝ := (N₁ : ℝ) * C1d ^ d
  have hC_unif_nn : 0 ≤ C_unif := by positivity
  have h_sum_unif : ∀ (Γ : Finset (Fin d → ℝ)) (hΓ : ∀ u ∈ Γ, ∀ v ∈ Γ, u ≠ v → δ < dist u v)
      (t : Fin d → ℝ),
      ∑ u ∈ Γ, Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) ≤ C_unif := by
    intro Γ hΓ t
    let cell : (Fin d → ℝ) → (Fin d → ℤ) := fun u i => Int.floor (u i - η₀ i - t i)
    let Z : Finset (Fin d → ℤ) := Γ.image cell
    let M_z : ℕ := Z.sup (fun z => Finset.univ.sup (fun i => z i |>.natAbs))
    let BoxZ : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(M_z : ℤ)) (M_z : ℤ)
    have hZ_sub : Z ⊆ BoxZ := by
      intro z hz
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hi : (z i).natAbs ≤ M_z :=
        (Finset.le_sup (Finset.mem_univ i) (f := fun i => (z i).natAbs)).trans
          (Finset.le_sup hz (f := fun z => Finset.univ.sup (fun i => (z i).natAbs)))
      omega
    have h_fib : ∀ z : Fin d → ℤ,
        ∑ u ∈ Γ.filter (fun u => cell u = z),
          Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) ≤
          (N₁ : ℝ) * ∏ i : Fin d, g1d (z i) := by
      intro z
      let a : Fin d → ℝ := fun i => η₀ i + t i + (z i : ℝ)
      have hbox := separated_box_finite_ncard (Λ := (Γ : Set (Fin d → ℝ))) hδ
        (fun u hu v hv => hΓ u hu v hv) a zero_le_one
      have hsub_box : (Γ.filter (fun u => cell u = z) : Set (Fin d → ℝ)) ⊆
          (Γ : Set (Fin d → ℝ)) ∩ {u | ∀ i, a i ≤ u i ∧ u i ≤ a i + 1} := by
        intro u hu
        rw [Finset.mem_coe, Finset.mem_filter] at hu
        refine ⟨hu.1, fun i => ?_⟩
        have hfl : cell u i = z i := congrArg (fun f => f i) hu.2
        dsimp [cell] at hfl
        have h1 : (z i : ℝ) ≤ u i - η₀ i - t i := by
          rw [← hfl]; exact Int.floor_le _
        have h2 : u i - η₀ i - t i < (z i : ℝ) + 1 := by
          rw [← hfl]; exact Int.lt_floor_add_one _
        dsimp [a]; constructor <;> linarith
      have hcard_le : (Γ.filter (fun u => cell u = z)).card ≤ N₁ := by
        rw [← Set.ncard_coe_finset]
        exact (Set.ncard_le_ncard hsub_box hbox.1).trans hbox.2
      have hterm_le : ∀ u ∈ Γ.filter (fun u => cell u = z),
          Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) ≤ ∏ i : Fin d, g1d (z i) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        have hfl : ∀ i, cell u i = z i := fun i => congrArg (fun f => f i) hu.2
        dsimp [g1d]
        rw [Finset.mul_sum, ← Real.exp_sum, Real.exp_le_exp]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (z i : ℝ) ≤ u i - η₀ i - t i := by rw [← hfl i]; exact Int.floor_le _
        have h2 : u i - η₀ i - t i < (z i : ℝ) + 1 := by rw [← hfl i]; exact Int.lt_floor_add_one _
        have h_abs : max ((|(z i : ℤ)| : ℝ) - 1) 0 ≤ |u i - η₀ i - t i| := by
          refine max_le ?_ (abs_nonneg _)
          have hzi_abs : (|(z i : ℤ)| : ℝ) = |(z i : ℝ)| := by simp
          rw [hzi_abs]
          rcases le_total 0 (z i : ℝ) with hz0 | hz0
          · rw [abs_of_nonneg hz0, abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos hz0]
            have hle1 : (z i : ℝ) + 1 ≤ 0 ∨ 0 < (z i : ℝ) + 1 := le_or_gt _ _
            rcases hle1 with hle1 | hgt1
            · rw [abs_of_nonpos (by linarith)]; linarith
            · have : -(z i : ℝ) - 1 ≤ 0 := by linarith
              exact this.trans (abs_nonneg _)
        have hsq : (max ((|(z i : ℤ)| : ℝ) - 1) 0) ^ 2 ≤ (u i - η₀ i - t i) ^ 2 := by
          rw [← sq_abs (u i - η₀ i - t i)]
          exact pow_le_pow_left₀ (le_max_right _ _) h_abs 2
        nlinarith [Real.pi_pos]
      calc ∑ u ∈ Γ.filter (fun u => cell u = z),
              Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2)
          ≤ ∑ _u ∈ Γ.filter (fun u => cell u = z), ∏ i : Fin d, g1d (z i) :=
            Finset.sum_le_sum hterm_le
        _ = ((Γ.filter (fun u => cell u = z)).card : ℝ) * ∏ i : Fin d, g1d (z i) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N₁ : ℝ) * ∏ i : Fin d, g1d (z i) := by
            gcongr
    calc ∑ u ∈ Γ, Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2)
        = ∑ z ∈ Z, ∑ u ∈ Γ.filter (fun u => cell u = z),
            Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) :=
          (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem cell hu) _).symm
      _ ≤ ∑ z ∈ Z, (N₁ : ℝ) * ∏ i : Fin d, g1d (z i) := Finset.sum_le_sum fun z _ => h_fib z
      _ ≤ ∑ z ∈ BoxZ, (N₁ : ℝ) * ∏ i : Fin d, g1d (z i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hZ_sub fun z _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => hg1d_nn _)
      _ = (N₁ : ℝ) * ∑ z ∈ BoxZ, ∏ i : Fin d, g1d (z i) := by rw [Finset.mul_sum]
      _ = (N₁ : ℝ) * ∏ _i : Fin d, ∑ z ∈ Finset.Icc (-(M_z : ℤ)) (M_z : ℤ), g1d z := by
          congr 1
          dsimp [BoxZ]
          rw [← Finset.prod_univ_sum]
      _ = (N₁ : ℝ) * (∑ z ∈ Finset.Icc (-(M_z : ℤ)) (M_z : ℤ), g1d z) ^ d := by
          simp [Finset.prod_const]
      _ ≤ C_unif := by
          dsimp [C_unif]
          gcongr
          exact h_Icc_bound M_z
  -- Choose `R_box` so `C_unif * ∫_{|t|_∞ > R_box} ‖Ψh t‖^2 ≤ ε_tail / 2`, then pick `R_tail`.
  have hset_meas : ∀ R : ℝ, MeasurableSet {t : Fin d → ℝ | ∃ i : Fin d, R < |t i|} := fun R => by
    have h_eq : {t : Fin d → ℝ | ∃ i : Fin d, R < |t i|} = ⋃ i : Fin d, {t : Fin d → ℝ | R < |t i|} := by
      ext t; simp
    rw [h_eq]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable
  have h_tail_t : ∃ R_box : ℝ, 1 ≤ R_box ∧
      C_unif * ∫ t : Fin d → ℝ, (if ∃ i : Fin d, R_box < |t i| then ‖Ψh t‖ ^ 2 else 0) ≤
        ε_tail / 2 := by
    have hlim : Tendsto (fun n : ℕ => ∫ t : Fin d → ℝ,
        (if ∃ i : Fin d, (n : ℝ) < |t i| then ‖Ψh t‖ ^ 2 else 0)) atTop (𝓝 0) := by
      have h_td := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (Fin d → ℝ)))
        (F := fun (n : ℕ) (t : Fin d → ℝ) => if ∃ i : Fin d, (n : ℝ) < |t i| then ‖Ψh t‖ ^ 2 else 0)
        (f := fun _ => (0 : ℝ))
        (fun t => ‖Ψh t‖ ^ 2)
        (fun n => (Measurable.ite (hset_meas n) hΨh_cont.measurable measurable_const).aestronglyMeasurable)
        hΨh_int
        (fun n => ae_of_all _ fun t => by
          by_cases ht : ∃ i : Fin d, (n : ℝ) < |t i|
          · rw [if_pos ht, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [if_neg ht, norm_zero]; exact sq_nonneg _)
        (ae_of_all _ fun t => by
          let M_t : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d => |t i|)
          obtain ⟨N, hN⟩ := exists_nat_gt M_t
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hnot : ¬ ∃ i : Fin d, (n : ℝ) < |t i| := by
            rintro ⟨i, hi⟩
            have hle1 : |t i| ≤ M_t := Finset.le_sup' (fun i => |t i|) (Finset.mem_univ i)
            have hle2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          rw [if_neg hnot])
      simpa only [integral_zero] using h_td
    rcases eq_or_lt_of_le hC_unif_nn with h0 | hpos
    · refine ⟨1, le_rfl, ?_⟩
      rw [← h0, zero_mul]
      exact div_nonneg hε_tail.le zero_le_two
    · obtain ⟨N, hN⟩ := (tendsto_order.mp hlim).2 (ε_tail / (2 * C_unif)) (by positivity)
        |>.exists_forall_of_atTop
      refine ⟨max (N : ℝ) 1, le_max_right _ _, ?_⟩
      have hN0 := (hN N le_rfl).le
      have hint_le : ∫ t : Fin d → ℝ, (if ∃ i : Fin d, max (N : ℝ) 1 < |t i| then ‖Ψh t‖ ^ 2 else 0) ≤
          ∫ t : Fin d → ℝ, (if ∃ i : Fin d, (N : ℝ) < |t i| then ‖Ψh t‖ ^ 2 else 0) := by
        refine integral_mono ?_ ?_ fun t => ?_
        · refine hΨh_int.mono (Measurable.ite (hset_meas (max (N : ℝ) 1))
            hΨh_cont.measurable measurable_const).aestronglyMeasurable ?_
          filter_upwards with t
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases ht : ∃ i : Fin d, max (N : ℝ) 1 < |t i|
          · rw [if_pos ht, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [if_neg ht, norm_zero]; exact sq_nonneg _
        · refine hΨh_int.mono (Measurable.ite (hset_meas N)
            hΨh_cont.measurable measurable_const).aestronglyMeasurable ?_
          filter_upwards with t
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases ht : ∃ i : Fin d, (N : ℝ) < |t i|
          · rw [if_pos ht, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [if_neg ht, norm_zero]; exact sq_nonneg _
        · split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso; rcases h1 with ⟨i, hi⟩; exact h2 ⟨i, lt_of_le_of_lt (le_max_left (N : ℝ) 1) hi⟩
          · exact sq_nonneg _
          · exact le_rfl
      calc C_unif * ∫ t, (if ∃ i, max (N : ℝ) 1 < |t i| then ‖Ψh t‖ ^ 2 else 0)
          ≤ C_unif * (ε_tail / (2 * C_unif)) := mul_le_mul_of_nonneg_left (hint_le.trans hN0) hpos.le
        _ = ε_tail / 2 := by field_simp
  obtain ⟨R_box, hR_box1, hR_box⟩ := h_tail_t
  let M_η₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d => |η₀ i|)
  have hM_η₀_nn : 0 ≤ M_η₀ :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |η₀ i|) (Finset.mem_univ ⟨0, hd⟩))
  let I_Ψh : ℝ := ∫ t : Fin d → ℝ, ‖Ψh t‖ ^ 2
  have hI_Ψh_nn : 0 ≤ I_Ψh := integral_nonneg fun _ => sq_nonneg _
  have h_small_S : ∃ S : ℝ, 0 < S ∧
      Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif * (I_Ψh + 1) ≤ ε_tail / 2 := by
    have ht0 : Tendsto (fun s : ℝ => Real.exp (-(Real.pi / 2) * s ^ 2) * C_unif * (I_Ψh + 1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => -(Real.pi / 2) * s ^ 2) atTop atBot := by
        have hp : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        exact Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0) hp
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa using (h2.mul_const C_unif).mul_const (I_Ψh + 1)
    obtain ⟨S0, hS0⟩ := (tendsto_order.mp ht0).2 (ε_tail / 2) (by positivity) |>.exists_forall_of_atTop
    exact ⟨max S0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      (hS0 (max S0 1) (le_max_left _ _)).le⟩
  obtain ⟨S, hS_pos, hS_bd⟩ := h_small_S
  let R_tail : ℕ := Nat.ceil (R_box + M_η₀ + S)
  refine ⟨R_tail, fun Γ hΓ => ?_⟩
  let Γ_out := Γ.filter (fun u => ∃ i : Fin d, (R_tail : ℝ) < |u i|)
  have h_le_int : ∑ u ∈ Γ_out, ‖Ψ (u - η₀)‖ ^ 2 ≤
      ∫ t : Fin d → ℝ, ‖Ψh t‖ ^ 2 *
        (∑ u ∈ Γ_out, Real.exp (-Real.pi * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2)) := by
    have h_term_int : ∀ u ∈ Γ_out,
        Integrable (fun t : Fin d → ℝ =>
          ‖Ψh t‖ ^ 2 * Real.exp (-Real.pi * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2)) volume := by
      intro u _
      refine hΨh_int.mono (hΨh_cont.mul (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards with t
      have hexp_nn : 0 ≤ Real.exp (-Real.pi * ∑ i, (u i - η₀ i - t i) ^ 2) := (Real.exp_pos _).le
      have hexp_le1 : Real.exp (-Real.pi * ∑ i, (u i - η₀ i - t i) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hsum : 0 ≤ ∑ i : Fin d, (u i - η₀ i - t i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [Real.pi_pos]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hexp_nn), Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) hexp_le1
    calc ∑ u ∈ Γ_out, ‖Ψ (u - η₀)‖ ^ 2
        ≤ ∑ u ∈ Γ_out, ∫ t : Fin d → ℝ,
            ‖Ψh t‖ ^ 2 * Real.exp (-Real.pi * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) :=
          Finset.sum_le_sum fun u _ => by
            simpa only [Pi.sub_apply, sub_sub] using hCS (u - η₀)
      _ = ∫ t : Fin d → ℝ, ∑ u ∈ Γ_out,
            ‖Ψh t‖ ^ 2 * Real.exp (-Real.pi * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) :=
          (integral_finsetSum Γ_out h_term_int).symm
      _ = ∫ t : Fin d → ℝ, ‖Ψh t‖ ^ 2 *
            (∑ u ∈ Γ_out, Real.exp (-Real.pi * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2)) := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          dsimp only
          rw [Finset.mul_sum]
  let S_sum : (Fin d → ℝ) → ℝ := fun t =>
    ∑ u ∈ Γ_out, Real.exp (-Real.pi * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2)
  have hS_nn : ∀ t, 0 ≤ S_sum t := fun t => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hS_le_unif : ∀ t, S_sum t ≤ C_unif := by
    intro t
    have h1 : S_sum t ≤ ∑ u ∈ Γ_out, Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Real.exp_le_exp]
      have hsum : 0 ≤ ∑ i : Fin d, (u i - η₀ i - t i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [Real.pi_pos]
    have h2 := h_sum_unif Γ_out (fun u hu v hv => hΓ u (Finset.filter_subset _ _ hu) v
      (Finset.filter_subset _ _ hv)) t
    exact h1.trans h2
  have hS_small_box : ∀ t : Fin d → ℝ, (¬ ∃ i : Fin d, R_box < |t i|) →
      S_sum t ≤ Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif := by
    intro t ht
    have ht_le : ∀ i : Fin d, |t i| ≤ R_box := fun i => by
      by_contra! hgt
      exact ht ⟨i, hgt⟩
    have h_term : ∀ u ∈ Γ_out,
        Real.exp (-Real.pi * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) ≤
          Real.exp (-(Real.pi / 2) * S ^ 2) *
            Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) := by
      intro u hu
      rw [← Real.exp_add, Real.exp_le_exp]
      obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hu).2
      have hR_tail_ge : R_box + M_η₀ + S ≤ (R_tail : ℝ) := Nat.le_ceil _
      have hη₀_le : |η₀ i₀| ≤ M_η₀ := Finset.le_sup' (fun i => |η₀ i|) (Finset.mem_univ i₀)
      have h_abs_u : S ≤ |u i₀ - η₀ i₀ - t i₀| := by
        have h1 : |u i₀| - |η₀ i₀| - |t i₀| ≤ |u i₀ - η₀ i₀ - t i₀| := by
          have ha := abs_sub_abs_le_abs_sub (u i₀ - η₀ i₀) (t i₀)
          have hb := abs_sub_abs_le_abs_sub (u i₀) (η₀ i₀)
          linarith
        have ht_i₀ : |t i₀| ≤ R_box := ht_le i₀
        linarith
      have h_sq_u : S ^ 2 ≤ ∑ i : Fin d, (u i - η₀ i - t i) ^ 2 := by
        have h1 : S ^ 2 ≤ (u i₀ - η₀ i₀ - t i₀) ^ 2 := by
          rw [← sq_abs (u i₀ - η₀ i₀ - t i₀)]
          exact pow_le_pow_left₀ hS_pos.le h_abs_u 2
        exact h1.trans (Finset.single_le_sum (fun i _ => sq_nonneg (u i - η₀ i - t i)) (Finset.mem_univ i₀))
      nlinarith [Real.pi_pos]
    calc S_sum t
        ≤ ∑ u ∈ Γ_out, Real.exp (-(Real.pi / 2) * S ^ 2) *
            Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) :=
          Finset.sum_le_sum h_term
      _ = Real.exp (-(Real.pi / 2) * S ^ 2) *
            ∑ u ∈ Γ_out, Real.exp (-(Real.pi / 2) * ∑ i : Fin d, (u i - η₀ i - t i) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif := by
          gcongr
          exact h_sum_unif Γ_out (fun u hu v hv => hΓ u (Finset.filter_subset _ _ hu) v
            (Finset.filter_subset _ _ hv)) t
  have h_pt : ∀ t : Fin d → ℝ,
      ‖Ψh t‖ ^ 2 * S_sum t ≤
        (if ∃ i : Fin d, R_box < |t i| then C_unif * ‖Ψh t‖ ^ 2 else 0) +
          Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif * ‖Ψh t‖ ^ 2 := by
    intro t
    by_cases ht : ∃ i : Fin d, R_box < |t i|
    · rw [if_pos ht]
      have h1 : ‖Ψh t‖ ^ 2 * S_sum t ≤ C_unif * ‖Ψh t‖ ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hS_le_unif t) (sq_nonneg _)
      exact le_add_of_le_of_nonneg h1 (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC_unif_nn) (sq_nonneg _))
    · rw [if_neg ht, zero_add]
      have h1 : ‖Ψh t‖ ^ 2 * S_sum t ≤ Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif * ‖Ψh t‖ ^ 2 := by
        rw [mul_comm (‖Ψh t‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right (hS_small_box t ht) (sq_nonneg _)
      exact h1
  have hint_lhs : Integrable (fun t : Fin d → ℝ => ‖Ψh t‖ ^ 2 * S_sum t) volume := by
    refine (hΨh_int.const_mul C_unif).mono ?_ ?_
    · exact (hΨh_cont.mul (by dsimp [S_sum]; fun_prop)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hS_nn t)),
        Real.norm_of_nonneg (mul_nonneg hC_unif_nn (sq_nonneg _)), mul_comm C_unif]
      exact mul_le_mul_of_nonneg_left (hS_le_unif t) (sq_nonneg _)
  have hint_tail : Integrable (fun t : Fin d → ℝ =>
      if ∃ i : Fin d, R_box < |t i| then C_unif * ‖Ψh t‖ ^ 2 else 0) volume := by
    refine (hΨh_int.const_mul C_unif).mono ?_ ?_
    · exact (Measurable.ite (hset_meas R_box)
        (measurable_const.mul hΨh_cont.measurable) measurable_const).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (mul_nonneg hC_unif_nn (sq_nonneg _))]
      by_cases ht : ∃ i : Fin d, R_box < |t i|
      · rw [if_pos ht, Real.norm_of_nonneg (mul_nonneg hC_unif_nn (sq_nonneg _))]
      · rw [if_neg ht, norm_zero]; exact mul_nonneg hC_unif_nn (sq_nonneg _)
  have hint_box : Integrable (fun t : Fin d → ℝ =>
      Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif * ‖Ψh t‖ ^ 2) volume :=
    hΨh_int.const_mul _
  refine h_le_int.trans ?_
  calc ∫ t : Fin d → ℝ, ‖Ψh t‖ ^ 2 * S_sum t
      ≤ ∫ t : Fin d → ℝ,
          ((if ∃ i : Fin d, R_box < |t i| then C_unif * ‖Ψh t‖ ^ 2 else 0) +
            Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif * ‖Ψh t‖ ^ 2) :=
        integral_mono hint_lhs (hint_tail.add hint_box) h_pt
    _ = (∫ t : Fin d → ℝ, if ∃ i : Fin d, R_box < |t i| then C_unif * ‖Ψh t‖ ^ 2 else 0) +
          (∫ t : Fin d → ℝ, Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif * ‖Ψh t‖ ^ 2) :=
        integral_add hint_tail hint_box
    _ ≤ ε_tail / 2 + ε_tail / 2 := by
        refine add_le_add ?_ ?_
        · have h_eq_mul : (fun t : Fin d → ℝ =>
              if ∃ i : Fin d, R_box < |t i| then C_unif * ‖Ψh t‖ ^ 2 else 0) =
              fun t => C_unif * (if ∃ i : Fin d, R_box < |t i| then ‖Ψh t‖ ^ 2 else 0) := by
            ext t; split_ifs <;> ring
          rw [h_eq_mul, integral_const_mul]
          exact hR_box
        · rw [integral_const_mul]
          change Real.exp (-(Real.pi / 2) * S ^ 2) * C_unif * I_Ψh ≤ ε_tail / 2
          refine le_trans ?_ hS_bd
          refine mul_le_mul_of_nonneg_left (by linarith) ?_
          exact mul_nonneg (Real.exp_pos _).le hC_unif_nn
    _ = ε_tail := by ring

end TailBound

section CompactnessAndCompleteness

/-- Diagonal subsequence extraction for countably many compact first-countable spaces. -/
lemma diagonal_seq_compact {X : ℕ → Type*} [∀ r, TopologicalSpace (X r)]
    [∀ r, CompactSpace (X r)] [∀ r, FirstCountableTopology (X r)]
    (seq : ℕ → ∀ r, X r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ∀ r, X r,
      ∀ r, Tendsto (fun n => seq (φ n) r) atTop (𝓝 (L r)) := by
  have hstep : ∀ (r : ℕ) (ψ : ℕ → ℕ),
      ∃ (χ : ℕ → ℕ) (l : X r), StrictMono χ ∧
        Tendsto (fun n => seq (ψ (χ n)) r) atTop (𝓝 l) := by
    intro r ψ
    obtain ⟨l, _, χ, hχ_mono, hχ_lim⟩ := isCompact_univ.isSeqCompact (x := fun n => seq (ψ n) r)
      (fun _ => Set.mem_univ _)
    exact ⟨χ, l, hχ_mono, hχ_lim⟩
  choose sub_step lim_step hsub_mono hsub_lim using hstep
  let S : ℕ → (ℕ → ℕ) := Nat.rec id (fun r ψ => ψ ∘ sub_step r ψ)
  have hS_mono : ∀ r, StrictMono (S r) := by
    intro r
    induction r with
    | zero => exact strictMono_id
    | succ r ih => exact ih.comp (hsub_mono r (S r))
  have hS_sub : ∀ r k, r ≤ k → ∃ tail : ℕ → ℕ, StrictMono tail ∧ S k = S r ∘ tail := by
    intro r k hrk
    induction k with
    | zero =>
      obtain rfl : r = 0 := by omega
      exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      rcases eq_or_lt_of_le hrk with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨t, ht_mono, ht_eq⟩ := ih (Nat.lt_succ_iff.mp hlt)
        refine ⟨t ∘ sub_step k (S k), ht_mono.comp (hsub_mono k (S k)), ?_⟩
        change S k ∘ sub_step k (S k) = S r ∘ (t ∘ sub_step k (S k))
        rw [ht_eq, Function.comp_assoc]
  let φ : ℕ → ℕ := fun n => S (n + 1) n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change S (n + 1) n < S (n + 2) (n + 1)
    have h_eq : S (n + 2) = S (n + 1) ∘ sub_step (n + 1) (S (n + 1)) := rfl
    rw [h_eq, Function.comp_apply]
    have hge : n + 1 ≤ sub_step (n + 1) (S (n + 1)) (n + 1) :=
      (hsub_mono (n + 1) (S (n + 1))).id_le (n + 1)
    exact (hS_mono (n + 1)) (lt_of_lt_of_le (Nat.lt_succ_self n) hge)
  refine ⟨φ, hφ_mono, fun r => lim_step r (S r), fun r => ?_⟩
  have h_lim_r : Tendsto (fun m => seq (S (r + 1) m) r) atTop (𝓝 (lim_step r (S r))) :=
    hsub_lim r (S r)
  have h_ev : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ n ≥ r, φ n = S (r + 1) (f n) := by
    let tail_fn : ℕ → ℕ := fun n =>
      if h : r ≤ n then
        (Classical.choose (hS_sub (r + 1) (n + 1) (by omega))) n
      else 0
    refine ⟨tail_fn, ?_, fun n hn => ?_⟩
    · rw [tendsto_atTop_atTop]
      intro M
      refine ⟨max M r, fun n hn => ?_⟩
      have hrn : r ≤ n := (le_max_right M r).trans hn
      dsimp [tail_fn]
      rw [dif_pos hrn]
      have hm := (Classical.choose_spec (hS_sub (r + 1) (n + 1) (by omega))).1.id_le n
      exact (le_max_left M r).trans (hn.trans hm)
    · dsimp [tail_fn, φ]
      rw [dif_pos hn]
      have heq := (Classical.choose_spec (hS_sub (r + 1) (n + 1) (by omega))).2
      exact congrFun heq n
  obtain ⟨f, hf_top, hf_eq⟩ := h_ev
  refine (h_lim_r.comp hf_top).congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  exact (congrArg (fun k => seq k r) (hf_eq n hn)).symm

/-- Completeness in `L^2(Ω)` when every rational exponential character is in the closed span. -/
lemma span_eq_top_of_rational_mem {d : ℕ} (hd : 0 < d) {Ω Λ : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (h_rat : ∀ q : Fin d → ℚ,
      MemLp.toLp (exponentialCharacter (fun i => (q i : ℝ)))
        (exponentialCharacter_memLp hΩ_fin (fun i => (q i : ℝ))) ∈
        Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (ξ : Λ) =>
          MemLp.toLp (exponentialCharacter ξ.1) (exponentialCharacter_memLp hΩ_fin ξ.1)))) :
    Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (ξ : Λ) =>
      MemLp.toLp (exponentialCharacter ξ.1) (exponentialCharacter_memLp hΩ_fin ξ.1))) = ⊤ := by
  let e : (Fin d → ℝ) → Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
    MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)
  let S := Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (ξ : Λ) => e ξ.1))
  have hS_closed : IsClosed (S : Set (Lp ℂ 2 (volume.restrict Ω))) :=
    Submodule.isClosed_topologicalClosure _
  -- Step 1: `ξ ↦ e ξ` is continuous, so `e ξ ∈ S` for all `ξ : Fin d → ℝ`.
  have he_cont : Continuous e := by
    rw [continuous_iff_seqContinuous]
    intro ξ_seq ξ hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_int_lim : Tendsto (fun n : ℕ => ∫ x in Ω, ‖exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x in Ω, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
        (fun n => ((continuous_exponentialCharacter (ξ_seq n)).sub
          (continuous_exponentialCharacter ξ)).norm.pow 2 |>.aestronglyMeasurable)
        (integrableOn_const hΩ_fin)
        (fun n => ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x‖ ≤ 2 := by
            calc ‖exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x‖
                ≤ ‖exponentialCharacter (ξ_seq n) x‖ + ‖exponentialCharacter ξ x‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_exponentialCharacter, norm_exponentialCharacter]; norm_num
          nlinarith [norm_nonneg (exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x)])
        (ae_of_all _ fun x => by
          have hc : Continuous (fun η : Fin d → ℝ => ‖exponentialCharacter η x - exponentialCharacter ξ x‖ ^ 2) := by
            dsimp [exponentialCharacter]; fun_prop
          have h_at := hc.continuousAt.tendsto.comp hlim
          rw [Function.comp_def, sub_self, norm_zero, zero_pow two_ne_zero] at h_at
          exact h_at)
    have h_norm_eq : ∀ n : ℕ,
        ‖e (ξ_seq n) - e ξ‖ ^ 2 = ∫ x in Ω, ‖exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x‖ ^ 2 := by
      intro n
      have hsub_lp : e (ξ_seq n) - e ξ =
          MemLp.toLp (fun x => exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x)
            ((exponentialCharacter_memLp hΩ_fin (ξ_seq n)).sub (exponentialCharacter_memLp hΩ_fin ξ)) :=
        (MemLp.toLp_sub _ _).symm
      rw [hsub_lp, ← Complex.ofReal_inj]
      have hin := L2.inner_def (𝕜 := ℂ)
        (MemLp.toLp (fun x => exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x)
          ((exponentialCharacter_memLp hΩ_fin (ξ_seq n)).sub (exponentialCharacter_memLp hΩ_fin ξ)))
        (MemLp.toLp (fun x => exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x)
          ((exponentialCharacter_memLp hΩ_fin (ξ_seq n)).sub (exponentialCharacter_memLp hΩ_fin ξ)))
      rw [@inner_self_eq_norm_sq_to_K ℂ (Lp ℂ 2 (volume.restrict Ω))] at hin
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow] at hin
      rw [hin, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      have hcoe := MemLp.coeFn_toLp ((exponentialCharacter_memLp hΩ_fin (ξ_seq n)).sub
        (exponentialCharacter_memLp hΩ_fin ξ))
      filter_upwards [hcoe] with x hx
      have hx' : MemLp.toLp (fun x => exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x)
          ((exponentialCharacter_memLp hΩ_fin (ξ_seq n)).sub (exponentialCharacter_memLp hΩ_fin ξ)) x =
          exponentialCharacter (ξ_seq n) x - exponentialCharacter ξ x := hx
      change inner ℂ _ _ = _
      rw [hx', RCLike.inner_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
    have h_sq_lim : Tendsto (fun n => ‖e (ξ_seq n) - e ξ‖ ^ 2) atTop (𝓝 0) :=
      h_int_lim.congr (fun n => (h_norm_eq n).symm)
    have h_sqrt := Real.continuous_sqrt.continuousAt.tendsto.comp h_sq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h_sqrt
  have he_mem : ∀ ξ : Fin d → ℝ, e ξ ∈ S := by
    intro ξ
    have h_rat_seq : ∀ n : ℕ, ∃ q : Fin d → ℚ, ∀ i : Fin d,
        ξ i - 1 / ((n : ℝ) + 1) < (q i : ℝ) ∧ (q i : ℝ) < ξ i + 1 / ((n : ℝ) + 1) := by
      intro n
      have h_i : ∀ i : Fin d, ∃ q : ℚ,
          ξ i - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < ξ i + 1 / ((n : ℝ) + 1) := fun i =>
        exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose q hq using h_i
      exact ⟨q, hq⟩
    choose q_seq hq_seq using h_rat_seq
    have hq_lim : Tendsto (fun n => fun i => (q_seq n i : ℝ)) atTop (𝓝 ξ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, abs_lt]
      have h1 := hq_seq n i
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      constructor <;> linarith
    exact hS_closed.mem_of_tendsto (he_cont.continuousAt.tendsto.comp hq_lim)
      (Eventually.of_forall fun n => h_rat (q_seq n))
  -- Step 2: Every `f ∈ L^2(Ω)` is in `S`.
  rw [Submodule.eq_top_iff']
  intro f
  change f ∈ (S : Set (Lp ℂ 2 (volume.restrict Ω)))
  rw [← hS_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let f₀ : (Fin d → ℝ) → ℂ := Ω.indicator (f : (Fin d → ℝ) → ℂ)
  have hf_mem_Ω : MemLp (f : (Fin d → ℝ) → ℂ) 2 (volume.restrict Ω) := Lp.memLp f
  have hf₀_mem : MemLp f₀ (ENNReal.ofReal 2) volume := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
    exact (memLp_indicator_iff_restrict hΩ_meas).mpr hf_mem_Ω
  obtain ⟨g, _hg_supp, hg_l2, hg_cont, _hg_mem⟩ :=
    hf₀_mem.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2)
      (ε := (ε / 2) ^ 2) (by positivity)
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.subset_closedBall (0 : Fin d → ℝ)
  let R_B : ℝ := max M₀ 1
  have hR_B_pos : 0 < R_B := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R_B) R_B
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hΩ_sub_K : Ω ⊆ K := fun x hx i _ => by
    have h1 : ‖x‖ ≤ M₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ hx
    have h2 : |x i| ≤ R_B := (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans (h1.trans (le_max_left _ _))
    exact abs_le.mp h2
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let eK : (Fin d → ℝ) → C(K, ℂ) := fun η =>
    ⟨fun x => exponentialCharacter η x.1, (continuous_exponentialCharacter η).comp continuous_subtype_val⟩
  have heK_zero : eK 0 = 1 := by
    ext x; simp [eK, exponentialCharacter]
  have heK_mul : ∀ η₁ η₂, eK η₁ * eK η₂ = eK (η₁ + η₂) := by
    intro η₁ η₂; ext x
    change exponentialCharacter η₁ x.1 * exponentialCharacter η₂ x.1 =
      exponentialCharacter (η₁ + η₂) x.1
    dsimp [exponentialCharacter]
    rw [← Complex.exp_add]
    congr 1
    simp [add_mul, Finset.sum_add_distrib]
    ring
  have heK_star : ∀ η, star (eK η) = eK (-η) := by
    intro η; ext x
    exact conj_exponentialCharacter η x.1
  let W_span : Submodule ℂ C(K, ℂ) := Submodule.span ℂ (Set.range eK)
  let A_alg : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := W_span
      zero_mem' := W_span.zero_mem
      add_mem' := W_span.add_mem
      one_mem' := heK_zero ▸ Submodule.subset_span ⟨0, rfl⟩
      mul_mem' := by
        intro a b ha hb
        change a ∈ W_span at ha
        change b ∈ W_span at hb
        change a * b ∈ W_span
        induction ha using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨η₁, rfl⟩ := h
          induction hb using Submodule.span_induction with
          | mem _ h' =>
            obtain ⟨η₂, rfl⟩ := h'
            rw [heK_mul]
            exact Submodule.subset_span ⟨η₁ + η₂, rfl⟩
          | zero => simpa only [mul_zero] using Submodule.zero_mem _
          | add _ _ _ _ ih1 ih2 => simpa only [mul_add] using Submodule.add_mem _ ih1 ih2
          | smul c _ _ ih => simpa only [mul_smul_comm] using Submodule.smul_mem _ c ih
        | zero => simpa only [zero_mul] using Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 => simpa only [add_mul] using Submodule.add_mem _ ih1 ih2
        | smul c _ _ ih => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c ih
      algebraMap_mem' := fun c => by
        change algebraMap ℂ C(K, ℂ) c ∈ W_span
        rw [Algebra.algebraMap_eq_smul_one, ← heK_zero]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
      star_mem' := by
        intro a ha
        change a ∈ W_span at ha
        change star a ∈ W_span
        induction ha using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨η, rfl⟩ := h
          rw [heK_star]
          exact Submodule.subset_span ⟨-η, rfl⟩
        | zero => simpa only [star_zero] using Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 => simpa only [star_add] using Submodule.add_mem _ ih1 ih2
        | smul c _ _ ih => simpa only [star_smul] using Submodule.smul_mem _ (star c) ih }
  have hA_sep : A_alg.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i : Fin d, x.1 i ≠ y.1 i := by
      by_contra! hall; exact hne (funext hall)
    let η : Fin d → ℝ := Pi.single i (1 / (3 * R_B))
    refine ⟨⇑(eK η), ⟨eK η, ?_, rfl⟩, ?_⟩
    · change eK η ∈ W_span
      exact Submodule.subset_span ⟨η, rfl⟩
    intro heq
    change exponentialCharacter η x.1 = exponentialCharacter η y.1 at heq
    dsimp [exponentialCharacter] at heq
    have harg : ∀ z : K, ∑ j : Fin d, η j * z.1 j = (1 / (3 * R_B)) * z.1 i := fun z => by
      simp [η, Pi.single_apply]
    rw [harg x, harg y, Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have h_diff_im : 2 * Real.pi * ((1 / (3 * R_B)) * (x.1 i - y.1 i)) = 2 * Real.pi * (k : ℝ) := by
      have him := congrArg Complex.im hk
      simp [Complex.mul_im, Complex.mul_re] at him
      calc 2 * Real.pi * ((1 / (3 * R_B)) * (x.1 i - y.1 i))
          = 2 * Real.pi * (R_B⁻¹ * 3⁻¹ * x.1 i) - 2 * Real.pi * (R_B⁻¹ * 3⁻¹ * y.1 i) := by ring
        _ = 2 * Real.pi * (k : ℝ) := by linarith
    have hk_zero : k = 0 := by
      have hx_in := x.2 i (Set.mem_univ i)
      have hy_in := y.2 i (Set.mem_univ i)
      have h_abs : |(1 / (3 * R_B)) * (x.1 i - y.1 i)| ≤ 2 / 3 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hxy_abs : |x.1 i - y.1 i| ≤ 2 * R_B := by
          rw [abs_le]; constructor <;> linarith [hx_in.1, hx_in.2, hy_in.1, hy_in.2]
        calc (1 / (3 * R_B)) * |x.1 i - y.1 i| ≤ (1 / (3 * R_B)) * (2 * R_B) := by gcongr
          _ = 2 / 3 := by field_simp
      have hk_eq : (k : ℝ) = (1 / (3 * R_B)) * (x.1 i - y.1 i) := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        linarith [mul_left_cancel₀ hpi h_diff_im]
      rw [← hk_eq] at h_abs
      have hk_abs : |k| < 1 := by
        have : (|k| : ℝ) ≤ 2 / 3 := by simpa using h_abs
        exact_mod_cast (by linarith : (|k| : ℝ) < 1)
      rw [abs_lt] at hk_abs
      omega
    subst hk_zero
    simp only [Int.cast_zero, mul_zero] at h_diff_im
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have h0 : (1 / (3 * R_B)) * (x.1 i - y.1 i) = 0 := by nlinarith [Real.pi_pos]
    rcases mul_eq_zero.mp h0 with h | h
    · linarith [show (0 : ℝ) < 1 / (3 * R_B) by positivity]
    · exact hi (sub_eq_zero.mp h)
  have hSW := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A_alg hA_sep
  let gK : C(K, ℂ) := ⟨fun x => g x.1, hg_cont.comp continuous_subtype_val⟩
  have hgK_mem : gK ∈ A_alg.topologicalClosure := by rw [hSW]; exact StarSubalgebra.mem_top
  let δ_unif : ℝ := ε / (2 * Real.sqrt (volume.real Ω + 1))
  have hδ_unif_pos : 0 < δ_unif := by positivity
  have hgK_cl : gK ∈ closure (A_alg : Set C(K, ℂ)) := by
    rw [← A_alg.topologicalClosure_coe]
    exact hgK_mem
  obtain ⟨h_alg, hh_mem, hh_dist⟩ := Metric.mem_closure_iff.mp hgK_cl δ_unif hδ_unif_pos
  have hh_mem_span : h_alg ∈ W_span := hh_mem
  have h_lift_all : ∀ φ ∈ W_span, ∃ s : Lp ℂ 2 (volume.restrict Ω), s ∈ S ∧
      ∀ᵐ x ∂(volume.restrict Ω), ∀ hx : x ∈ Ω, s x = φ ⟨x, hΩ_sub_K hx⟩ := by
    intro φ hφ_mem
    induction hφ_mem using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨η, rfl⟩ := hφ
      refine ⟨e η, he_mem η, ?_⟩
      filter_upwards [MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin η)] with x hx _
      exact hx
    | zero =>
      refine ⟨0, Submodule.zero_mem S, ?_⟩
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx _
      exact hx
    | add φ₁ φ₂ _ _ ih1 ih2 =>
      obtain ⟨s₁, hs₁, h1⟩ := ih1
      obtain ⟨s₂, hs₂, h2⟩ := ih2
      refine ⟨s₁ + s₂, Submodule.add_mem S hs₁ hs₂, ?_⟩
      filter_upwards [Lp.coeFn_add s₁ s₂, h1, h2] with x hadd h1x h2x hx
      rw [hadd, Pi.add_apply, h1x hx, h2x hx]
      rfl
    | smul c φ _ ih =>
      obtain ⟨s₁, hs₁, h1⟩ := ih
      refine ⟨c • s₁, Submodule.smul_mem S c hs₁, ?_⟩
      filter_upwards [Lp.coeFn_smul c s₁, h1] with x hsmul h1x hx
      rw [hsmul, Pi.smul_apply, h1x hx]
      rfl
  obtain ⟨s, hs_S, hs_ae⟩ := h_lift_all h_alg hh_mem_span
  refine ⟨s, hs_S, ?_⟩
  rw [dist_eq_norm]
  -- Bound `‖f - s‖ ≤ ‖f - g‖_{L^2(Ω)} + ‖g - s‖_{L^2(Ω)} < ε`.
  have hg_mem_Ω : MemLp g 2 (volume.restrict Ω) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact _hg_mem.restrict Ω
  let gLp : Lp ℂ 2 (volume.restrict Ω) := MemLp.toLp g hg_mem_Ω
  have hfg_dist : ‖f - gLp‖ ≤ ε / 2 := by
    have h_eq : ‖f - gLp‖ ^ 2 = ∫ x in Ω, ‖(f : (Fin d → ℝ) → ℂ) x - g x‖ ^ 2 := by
      have hcoe1 : (f - gLp : Lp ℂ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
          fun x => (f : (Fin d → ℝ) → ℂ) x - g x := by
        filter_upwards [Lp.coeFn_sub f gLp, MemLp.coeFn_toLp hg_mem_Ω] with x hx hgx
        rw [hx, Pi.sub_apply, hgx]
      rw [← Complex.ofReal_inj]
      have hin := L2.inner_def (𝕜 := ℂ) (f - gLp) (f - gLp)
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hin
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow] at hin
      rw [hin, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hcoe1] with x hx
      change inner ℂ ((f - gLp) x) ((f - gLp) x) = _
      rw [hx, RCLike.inner_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
    have h_le_full : ∫ x in Ω, ‖(f : (Fin d → ℝ) → ℂ) x - g x‖ ^ 2 ≤
        ∫ x : Fin d → ℝ, ‖f₀ x - g x‖ ^ (2 : ℝ) := by
      have h_eq_on : ∫ x in Ω, ‖(f : (Fin d → ℝ) → ℂ) x - g x‖ ^ 2 =
          ∫ x in Ω, ‖f₀ x - g x‖ ^ (2 : ℝ) := by
        refine setIntegral_congr_ae hΩ_meas (ae_of_all _ fun x hx => ?_)
        dsimp [f₀]
        rw [Set.indicator_of_mem hx, Real.rpow_two]
      rw [h_eq_on]
      refine setIntegral_le_integral ?_ (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hsub := hf₀_mem.sub _hg_mem
      have h_int := hsub.integrable_norm_rpow (by simp : (ENNReal.ofReal 2 : ℝ≥0∞) ≠ 0) ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Pi.sub_apply] using h_int
    have h_sq_le : ‖f - gLp‖ ^ 2 ≤ (ε / 2) ^ 2 := h_eq ▸ h_le_full.trans hg_l2
    have h1 : ‖f - gLp‖ ≤ Real.sqrt ((ε / 2) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt h_sq_le
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hgs_dist : ‖gLp - s‖ < ε / 2 := by
    have h_eq : ‖gLp - s‖ ^ 2 = ∫ x in Ω, ‖g x - s x‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      have hin := L2.inner_def (𝕜 := ℂ) (gLp - s) (gLp - s)
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hin
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow] at hin
      rw [hin, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub gLp s, MemLp.coeFn_toLp hg_mem_Ω] with x hx hgx
      change inner ℂ ((gLp - s) x) ((gLp - s) x) = _
      rw [hx, Pi.sub_apply, hgx, RCLike.inner_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
    have h_pt_lt : ∀ᵐ x ∂(volume.restrict Ω), ‖g x - s x‖ ^ 2 ≤ δ_unif ^ 2 := by
      filter_upwards [ae_restrict_mem hΩ_meas, hs_ae] with x hx hsx
      rw [hsx hx]
      have hd : dist (gK ⟨x, hΩ_sub_K hx⟩) (h_alg ⟨x, hΩ_sub_K hx⟩) < δ_unif :=
        (ContinuousMap.dist_apply_le_dist _).trans_lt hh_dist
      rw [dist_eq_norm] at hd
      exact pow_le_pow_left₀ (norm_nonneg _) hd.le 2
    have h_int_lt : ‖gLp - s‖ ^ 2 ≤ δ_unif ^ 2 * volume.real Ω := by
      rw [h_eq]
      have hint_gs : IntegrableOn (fun x => ‖g x - s x‖ ^ 2) Ω volume := by
        have h_mem := hg_mem_Ω.sub (Lp.memLp s)
        change Integrable (fun x => ‖g x - s x‖ ^ 2) (volume.restrict Ω)
        simpa only [Pi.sub_apply] using h_mem.norm.integrable_sq
      calc ∫ x in Ω, ‖g x - s x‖ ^ 2
          ≤ ∫ _x in Ω, δ_unif ^ 2 := by
            refine integral_mono_ae hint_gs (integrableOn_const hΩ_fin) h_pt_lt
        _ = δ_unif ^ 2 * volume.real Ω := by
            simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
              measureReal_def, mul_comm]
    have h_lt_eps : δ_unif ^ 2 * volume.real Ω < (ε / 2) ^ 2 := by
      dsimp [δ_unif]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hvol_nn : 0 ≤ volume.real Ω := ENNReal.toReal_nonneg
      have hden : 0 < volume.real Ω + 1 := by linarith
      calc (ε ^ 2 / (2 ^ 2 * (volume.real Ω + 1))) * volume.real Ω
          = (ε / 2) ^ 2 * (volume.real Ω / (volume.real Ω + 1)) := by field_simp
        _ < (ε / 2) ^ 2 * 1 := by
            gcongr
            exact (div_lt_one hden).mpr (by linarith)
        _ = (ε / 2) ^ 2 := mul_one _
    have h1 : ‖gLp - s‖ ^ 2 < (ε / 2) ^ 2 := h_int_lt.trans_lt h_lt_eps
    nlinarith [norm_nonneg (gLp - s), hε]
  calc ‖f - s‖
      = ‖(f - gLp) + (gLp - s)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖f - gLp‖ + ‖gLp - s‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hfg_dist hgs_dist
    _ = ε := by ring

lemma nat_add_one_mul_zpow_neg_le (c ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1) * 2 ^ (-(k : ℤ)) * c ^ 2 ≤ ε₀ / 2 := by
  have h_le_geom : ∀ k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ 2 * (2 / 3 : ℝ) ^ k := by
    intro k
    have h_nat : ((k : ℝ) + 1) ≤ 2 * (4 / 3 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rcases k with _ | _ | k
        · norm_num
        · norm_num
        · have h_step : ((k : ℝ) + 1 + 1 + 1) + 1 ≤ ((k : ℝ) + 1 + 1 + 1) * (4 / 3 : ℝ) := by linarith
          calc (((k + 1 + 1 + 1 : ℕ) : ℝ) + 1)
              = ((k : ℝ) + 1 + 1 + 1) + 1 := by push_cast; ring
            _ ≤ ((k : ℝ) + 1 + 1 + 1) * (4 / 3 : ℝ) := h_step
            _ ≤ (2 * (4 / 3 : ℝ) ^ (k + 1 + 1)) * (4 / 3 : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                simpa [Nat.cast_add, Nat.cast_one] using ih
            _ = 2 * (4 / 3 : ℝ) ^ (k + 1 + 1 + 1) := by rw [pow_succ]; ring
    calc ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k
        ≤ (2 * (4 / 3 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k := by gcongr
      _ = 2 * ((4 / 3 : ℝ) * (1 / 2 : ℝ)) ^ k := by rw [mul_assoc, ← mul_pow]
      _ = 2 * (2 / 3 : ℝ) ^ k := by norm_num
  have h_lim_geom : Tendsto (fun k : ℕ => 2 * (2 / 3 : ℝ) ^ k * c ^ 2) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
    simpa using (ht.const_mul 2).mul_const (c ^ 2)
  have h_ev_geom := (tendsto_order.mp h_lim_geom).2 (ε₀ / 2) (by positivity)
  filter_upwards [h_ev_geom] with k hk
  have h_eq : ((k : ℝ) + 1) * 2 ^ (-(k : ℤ)) * c ^ 2 =
      (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) * c ^ 2 := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h_eq]
  exact (mul_le_mul_of_nonneg_right (h_le_geom k) (sq_nonneg _)).trans hk.le

end CompactnessAndCompleteness

end OMA.SpectralSetProductR2H1

open MeasureTheory Filter Topology Real Complex
open scoped BigOperators InnerProductSpace ENNReal
open OMA.SpectralSetProductR2H1

theorem OMA.solution : OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2.H1 := by
  classical
  intro m hm B hB_bdd hB_meas hB_real_pos hPack
  have hB_fin : volume B ≠ ⊤ := hB_bdd.measure_lt_top.ne
  have hB_pos : 0 < volume B := by
    by_contra! hle
    have h0 : volume B = 0 := le_antisymm hle bot_le
    have : volume.real B = 0 := by simp [measureReal_def, h0]
    linarith
  obtain ⟨δ, hδ_pos, hsep_all⟩ := spectrum_separated_exists hB_meas hB_bdd hB_pos hB_fin
  -- Enumerate `ℚ^m` as `ξ : ℕ → (Fin m → ℝ)`.
  have h_surj : ∃ ξ_q : ℕ → (Fin m → ℚ), Function.Surjective ξ_q :=
    exists_surjective_nat (Fin m → ℚ)
  obtain ⟨ξ_q, hξ_q_surj⟩ := h_surj
  let ξ : ℕ → (Fin m → ℝ) := fun n i => (ξ_q n i : ℝ)
  let Ψ : (Fin m → ℝ) → ℂ := fun η => ∫ x in B, exponentialCharacter η x
  let F : (Fin m → ℝ) → ℝ := fun η => ‖Ψ η‖ ^ 2
  have hF_nn : ∀ η, 0 ≤ F η := fun η => sq_nonneg _
  have hΨ_cont : Continuous Ψ := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro η; exact (continuous_exponentialCharacter η).aestronglyMeasurable
    · intro η; exact ae_of_all _ fun x => by simp [norm_exponentialCharacter]
    · exact integrableOn_const hB_fin
    · refine ae_of_all _ fun x => ?_; dsimp [exponentialCharacter]; fun_prop
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hF_full := lintegral_norm_sq_fourier_eq hB_meas hB_fin
  -- For each `n : ℕ`, choose `r_n`, `k_n`, `R_n`, `D_n`, and shift `y_n`.
  have h_choose_step : ∀ n : ℕ, ∃ (R_n : ℕ) (D_n : Finset (Fin m → ℝ)) (y_n : Fin m → ℝ),
      (∀ u ∈ D_n, ∀ v ∈ D_n, u ≠ v → δ < dist u v) ∧
      (∀ u ∈ D_n, ∀ v ∈ D_n, u ≠ v → (∫ z in B, exponentialCharacter (v - u) z) = 0) ∧
      ∀ j ≤ n, (volume.real B) ^ 2 - (n + 1 : ℝ) * 2 ^ (-(n : ℤ)) * (volume.real B) ^ 2 ≤
        ∑ u ∈ D_n, F (u - (y_n + ξ j)) := by
    intro n
    -- Pick `r_n` so `∫_{[-r_n, r_n]^m} F ≥ (1 - 2^(-(n+2))) * volume.real B`.
    let box_F : ℕ → Set (Fin m → ℝ) := fun r => Set.pi Set.univ fun _ => Set.Icc (-(r : ℝ)) r
    have hbox_meas : ∀ r, MeasurableSet (box_F r) := fun r => MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hbox_mono : Monotone box_F := fun a b hab x hx i _ => by
      have h1 := hx i (Set.mem_univ i)
      simp only [Set.mem_Icc] at h1 ⊢
      have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
      constructor <;> linarith
    have hbox_union : ⋃ r : ℕ, box_F r = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨M, hM⟩ := exists_nat_gt (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i : Fin m => |x i|)
      refine ⟨M, fun i _ => abs_le.mp ((Finset.le_sup' (fun i => |x i|) (Finset.mem_univ i)).trans hM.le)⟩
    have hsup_int : ⨆ r : ℕ, ∫⁻ η in box_F r, ENNReal.ofReal (F η) = ENNReal.ofReal (volume.real B) := by
      have h_eq_ind : ∀ r : ℕ, ∫⁻ η in box_F r, ENNReal.ofReal (F η) =
          ∫⁻ η, (box_F r).indicator (fun η => ENNReal.ofReal (F η)) η := fun r =>
        (lintegral_indicator (hbox_meas r) (fun η => ENNReal.ofReal (F η))).symm
      simp_rw [h_eq_ind]
      rw [← lintegral_iSup (fun r => (hF_cont.measurable.ennreal_ofReal).indicator (hbox_meas r))
        (fun a b hab η => by
          by_cases hη : η ∈ box_F a
          · rw [Set.indicator_of_mem hη, Set.indicator_of_mem (hbox_mono hab hη)]
          · rw [Set.indicator_of_notMem hη]; exact bot_le)]
      have h_iSup_eq : (⨆ r : ℕ, (box_F r).indicator (fun η => ENNReal.ofReal (F η))) =
          fun η => ENNReal.ofReal (F η) := by
        ext η
        rw [iSup_apply]
        have h_mem : ∃ r : ℕ, η ∈ box_F r := by
          have : η ∈ ⋃ r : ℕ, box_F r := by rw [hbox_union]; trivial
          exact Set.mem_iUnion.mp this
        obtain ⟨r₀, hr₀⟩ := h_mem
        apply le_antisymm
        · exact iSup_le fun r => by
            by_cases h : η ∈ box_F r
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h]; exact bot_le
        · exact (le_iSup (fun r : ℕ => (box_F r).indicator (fun η => ENNReal.ofReal (F η)) η) r₀).trans'
            (by rw [Set.indicator_of_mem hr₀])
      have h_iSup_pt : ∀ η : Fin m → ℝ,
          (⨆ r : ℕ, (box_F r).indicator (fun η => ENNReal.ofReal (F η)) η) = ENNReal.ofReal (F η) := fun η =>
        iSup_apply.symm.trans (congrFun h_iSup_eq η)
      simp_rw [h_iSup_pt]
      exact hF_full
    let tol_pow : ℝ := 2 ^ (-(n + 2 : ℤ))
    have htol_pos : 0 < tol_pow := by positivity
    have htol_lt1 : tol_pow < 1 := by
      dsimp [tol_pow]
      rw [zpow_neg, inv_lt_one_iff₀]
      right
      have h_nat : (1 : ℕ) < 2 ^ (n + 2) := Nat.one_lt_pow (by omega) (by omega)
      exact_mod_cast h_nat
    have hlt_int : ENNReal.ofReal ((1 - tol_pow) * volume.real B) < ENNReal.ofReal (volume.real B) := by
      rw [ENNReal.ofReal_lt_ofReal_iff hB_real_pos]
      nlinarith
    rw [← hsup_int, lt_iSup_iff] at hlt_int
    obtain ⟨r_n, hr_n⟩ := hlt_int
    have h_box_int_ge : (1 - tol_pow) * volume.real B ≤ ∫ η in box_F r_n, F η := by
      have h_F_int_box : IntegrableOn F (box_F r_n) volume := by
        refine hF_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
      have h_eq_ofReal : ∫⁻ η in box_F r_n, ENNReal.ofReal (F η) =
          ENNReal.ofReal (∫ η in box_F r_n, F η) :=
        (ofReal_integral_eq_lintegral_ofReal h_F_int_box (ae_of_all _ fun _ => hF_nn _)).symm
      rw [h_eq_ofReal] at hr_n
      by_contra! hle
      exact hr_n.not_ge (ENNReal.ofReal_le_ofReal hle.le)
    let S_n : ℝ := ∑ j ∈ Finset.range (n + 1), ∑ i : Fin m, |ξ j i|
    have hS_n_nn : 0 ≤ S_n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS_n_bd : ∀ j ≤ n, ∀ i : Fin m, |ξ j i| ≤ S_n := fun j hj i => by
      have hi : |ξ j i| ≤ ∑ i' : Fin m, |ξ j i'| :=
        Finset.single_le_sum (f := fun i' : Fin m => |ξ j i'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hj' : ∑ i' : Fin m, |ξ j i'| ≤ S_n :=
        Finset.single_le_sum (f := fun j' => ∑ i' : Fin m, |ξ j' i'|)
          (fun j' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact hi.trans hj'
    -- Choose `k_n ≥ 1` so `(k_n/(k_n+1))^2 ≥ 1 - tol_pow` and `(R/(R+2*r_n+2*S_n))^m ≥ 1 - tol_pow` for `R ≥ k_n`.
    have h_lim_k : Tendsto (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have ht : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at ht
        have hinv := ht.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp
      simpa using h1.pow 2
    let shift_len : ℝ := 2 * (r_n : ℝ) + 2 * S_n
    have h_shift_nn : 0 ≤ shift_len := by positivity
    have h_lim_R : Tendsto (fun R : ℕ => ((R : ℝ) / ((R : ℝ) + shift_len)) ^ m) atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℕ => (R : ℝ) / ((R : ℝ) + shift_len)) atTop (𝓝 1) := by
        have ht : Tendsto (fun R : ℕ => (1 : ℝ) + shift_len / (R : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at ht
        have hinv := ht.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with R hR
        have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
        field_simp
      simpa using h1.pow m
    obtain ⟨K₁, hK₁⟩ := ((tendsto_order.mp h_lim_k).1 (1 - tol_pow) (by linarith)).exists_forall_of_atTop
    obtain ⟨K₂, hK₂⟩ := ((tendsto_order.mp h_lim_R).1 (1 - tol_pow) (by linarith)).exists_forall_of_atTop
    let k_n : ℕ := max 1 (max K₁ K₂)
    have hk_n_pos : 0 < k_n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨R_n, hR_n_ge, D_n, hD_box, hD_orth, hD_card⟩ := hPack k_n hk_n_pos
    have hR_n_pos : (0 : ℝ) < R_n := by
      have : 1 ≤ R_n := le_trans hk_n_pos hR_n_ge
      exact_mod_cast this
    have hD_sep : ∀ u ∈ D_n, ∀ v ∈ D_n, u ≠ v → δ < dist u v := fun u hu v hv huv =>
      hsep_all u v (hD_orth u hu v hv huv)
    -- Average over `Q_n = [-(R_n/2 + r_n + S_n), R_n/2 + r_n + S_n]^m`.
    let H_n : ℝ := (R_n : ℝ) / 2 + (r_n : ℝ) + S_n
    have hH_n_pos : 0 < H_n := by positivity
    let Q_n : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-H_n) H_n
    have hQ_n_meas : MeasurableSet Q_n := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hQ_n_comp : IsCompact Q_n := isCompact_univ_pi fun _ => isCompact_Icc
    have hQ_n_vol : volume Q_n = ENNReal.ofReal (((R_n : ℝ) + shift_len) ^ m) := by
      dsimp [Q_n]
      rw [MeasureTheory.volume_pi_pi]
      have hterm : volume (Set.Icc (-H_n) H_n) = ENNReal.ofReal ((R_n : ℝ) + shift_len) := by
        rw [Real.volume_Icc]
        congr 1
        dsimp [H_n, shift_len]
        ring
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
    have hQ_n_real_vol : volume.real Q_n = ((R_n : ℝ) + shift_len) ^ m := by
      rw [measureReal_def, hQ_n_vol, ENNReal.toReal_ofReal (by positivity)]
    have hQ_n_vol_pos : 0 < volume.real Q_n := by rw [hQ_n_real_vol]; positivity
    have h_avg_j : ∀ j ≤ n,
        (1 - tol_pow) ^ 3 * (volume.real B) ^ 2 * volume.real Q_n ≤
          ∫ y in Q_n, ∑ u ∈ D_n, F (u - (y + ξ j)) := by
      intro j hj
      have h_int_sum : ∫ y in Q_n, ∑ u ∈ D_n, F (u - (y + ξ j)) =
          ∑ u ∈ D_n, ∫ y in Q_n, F (u - (y + ξ j)) := by
        refine integral_finsetSum D_n fun u _ => ?_
        exact (hF_cont.comp (continuous_const.sub (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
          hQ_n_comp
      have h_term_ge : ∀ u ∈ D_n, (1 - tol_pow) * volume.real B ≤ ∫ y in Q_n, F (u - (y + ξ j)) := by
        intro u hu
        have h_sub_Q : (fun y : Fin m → ℝ => u - (y + ξ j)) ⁻¹' box_F r_n ⊆ Q_n := by
          intro y hy i _
          have h1 := hy i (Set.mem_univ i)
          simp only [Set.mem_Icc] at h1 ⊢
          have hu_i := abs_le.mp (hD_box u hu i)
          have hξ_i := abs_le.mp (hS_n_bd j hj i)
          change -(r_n : ℝ) ≤ u i - (y i + ξ j i) ∧ u i - (y i + ξ j i) ≤ (r_n : ℝ) at h1
          dsimp [H_n]
          constructor <;> linarith
        have hmp1 := Measure.measurePreserving_sub_left (volume : Measure (Fin m → ℝ)) u
        have hmp2 := measurePreserving_add_right (volume : Measure (Fin m → ℝ)) (ξ j)
        let T_homeo : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) :=
          (Homeomorph.addRight (ξ j)).trans (Homeomorph.subLeft u)
        have hT_mp : MeasurePreserving (fun y : Fin m → ℝ => u - (y + ξ j)) volume volume :=
          hmp1.comp hmp2
        have h_eq_ind : ∫ y in Q_n, F (u - (y + ξ j)) =
            ∫ y : Fin m → ℝ, Q_n.indicator (fun y => F (u - (y + ξ j))) y :=
          (integral_indicator hQ_n_meas).symm
        have h_box_le : ∫ η in box_F r_n, F η ≤ ∫ y in Q_n, F (u - (y + ξ j)) := by
          rw [← integral_indicator (hbox_meas r_n), h_eq_ind]
          have h_ch : ∫ η : Fin m → ℝ, (box_F r_n).indicator F η =
              ∫ y : Fin m → ℝ, ((fun y => u - (y + ξ j)) ⁻¹' box_F r_n).indicator
                (fun y => F (u - (y + ξ j))) y := by
            have h1 : (fun y : Fin m → ℝ => ((fun y => u - (y + ξ j)) ⁻¹' box_F r_n).indicator
                (fun y => F (u - (y + ξ j))) y) =
                ((box_F r_n).indicator F) ∘ (fun y => u - (y + ξ j)) := rfl
            rw [h1]
            exact (hT_mp.integral_comp T_homeo.measurableEmbedding ((box_F r_n).indicator F)).symm
          rw [h_ch]
          refine integral_mono ?_ ?_ fun y => ?_
          · have h1 : (fun y : Fin m → ℝ => ((fun y => u - (y + ξ j)) ⁻¹' box_F r_n).indicator
                (fun y => F (u - (y + ξ j))) y) =
                ((box_F r_n).indicator F) ∘ (fun y => u - (y + ξ j)) := rfl
            change Integrable (fun y : Fin m → ℝ => ((fun y => u - (y + ξ j)) ⁻¹' box_F r_n).indicator
                (fun y => F (u - (y + ξ j))) y) volume
            rw [h1]
            exact (hT_mp.integrable_comp_emb T_homeo.measurableEmbedding).mpr
              ((hF_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).integrable_indicator
                (hbox_meas r_n))
          · exact ((hF_cont.comp (continuous_const.sub (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
              hQ_n_comp).integrable_indicator hQ_n_meas
          · simp only [Set.indicator, Set.mem_preimage]
            by_cases hy : u - (y + ξ j) ∈ box_F r_n
            · rw [if_pos hy, if_pos (h_sub_Q hy)]
            · rw [if_neg hy]
              split_ifs
              · exact hF_nn _
              · exact le_rfl
        exact h_box_int_ge.trans h_box_le
      rw [h_int_sum]
      have h_D_ge : (1 - tol_pow) * volume.real B * (R_n : ℝ) ^ m ≤ (D_n.card : ℝ) := by
        have hk_bd := hK₁ k_n ((le_max_left K₁ K₂).trans (le_max_right _ _))
        have hk1_pos : (0 : ℝ) < (k_n : ℝ) + 1 := by positivity
        have h_card1 : ((k_n : ℝ) / ((k_n : ℝ) + 1)) ^ 2 * volume.real B * (R_n : ℝ) ^ m ≤ (D_n.card : ℝ) := by
          have hd' : (k_n : ℝ) ^ 2 * volume.real B * (R_n : ℝ) ^ m ≤ ((k_n : ℝ) + 1) ^ 2 * D_n.card := hD_card
          rw [div_pow]
          have hmul : ((k_n : ℝ) ^ 2 / ((k_n : ℝ) + 1) ^ 2) * volume.real B * (R_n : ℝ) ^ m =
              ((k_n : ℝ) ^ 2 * volume.real B * (R_n : ℝ) ^ m) / ((k_n : ℝ) + 1) ^ 2 := by ring
          rw [hmul, div_le_iff₀ (pow_pos hk1_pos 2)]
          linarith
        calc (1 - tol_pow) * volume.real B * (R_n : ℝ) ^ m
            ≤ ((k_n : ℝ) / ((k_n : ℝ) + 1)) ^ 2 * volume.real B * (R_n : ℝ) ^ m := by
              gcongr
          _ ≤ (D_n.card : ℝ) := h_card1
      have h_R_ratio : (1 - tol_pow) * volume.real Q_n ≤ (R_n : ℝ) ^ m := by
        have hR_bd := hK₂ R_n ((le_max_right K₁ K₂ |>.trans (le_max_right _ _)).trans hR_n_ge)
        rw [hQ_n_real_vol]
        rw [div_pow] at hR_bd
        have hden : (0 : ℝ) < ((R_n : ℝ) + shift_len) ^ m := by positivity
        exact ((le_div_iff₀ hden).mp hR_bd.le)
      calc (1 - tol_pow) ^ 3 * (volume.real B) ^ 2 * volume.real Q_n
          = (1 - tol_pow) * volume.real B * ((1 - tol_pow) * volume.real B * ((1 - tol_pow) * volume.real Q_n)) := by ring
        _ ≤ (1 - tol_pow) * volume.real B * ((1 - tol_pow) * volume.real B * (R_n : ℝ) ^ m) := by
            gcongr
        _ ≤ (1 - tol_pow) * volume.real B * (D_n.card : ℝ) := by
            gcongr
        _ = (D_n.card : ℝ) * ((1 - tol_pow) * volume.real B) := by ring
        _ = ∑ _u ∈ D_n, (1 - tol_pow) * volume.real B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ D_n, ∫ y in Q_n, F (u - (y + ξ j)) := Finset.sum_le_sum h_term_ge
    -- Now pick `y_n ∈ Q_n` where the sum over `j ≤ n` of Bessel deficits is bounded.
    let def_fn : (Fin m → ℝ) → ℝ := fun y =>
      ∑ j ∈ Finset.range (n + 1), ((volume.real B) ^ 2 - ∑ u ∈ D_n, F (u - (y + ξ j)))
    have h_def_nn : ∀ y, 0 ≤ def_fn y := fun y =>
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr (bessel_exponentialCharacter hB_pos hB_fin hD_orth (y + ξ j))
    have h_def_cont : Continuous def_fn := by
      dsimp [def_fn]
      refine continuous_finsetSum _ fun j _ => continuous_const.sub ?_
      exact continuous_finsetSum _ fun u _ =>
        hF_cont.comp (continuous_const.sub (continuous_id.add continuous_const))
    have h_pow3 : (1 - tol_pow) ^ 3 ≥ 1 - 4 * tol_pow := by
      have h0 : 0 ≤ tol_pow := htol_pos.le
      have h1 : tol_pow ≤ 1 := htol_lt1.le
      nlinarith [sq_nonneg tol_pow]
    have h_def_int : ∫ y in Q_n, def_fn y ≤
        ((n + 1 : ℝ) * 2 ^ (-(n : ℤ)) * (volume.real B) ^ 2) * volume.real Q_n := by
      have h_eq_sum : ∫ y in Q_n, def_fn y =
          ∑ j ∈ Finset.range (n + 1),
            ((volume.real B) ^ 2 * volume.real Q_n - ∫ y in Q_n, ∑ u ∈ D_n, F (u - (y + ξ j))) := by
        dsimp [def_fn]
        have h_term_int : ∀ j ∈ Finset.range (n + 1),
            IntegrableOn (fun y => (volume.real B) ^ 2 - ∑ u ∈ D_n, F (u - (y + ξ j))) Q_n volume := by
          intro j _
          exact (continuous_const.sub (continuous_finsetSum _ fun u _ =>
            hF_cont.comp (continuous_const.sub (continuous_id.add continuous_const)))).continuousOn.integrableOn_compact hQ_n_comp
        rw [integral_finsetSum (Finset.range (n + 1)) h_term_int]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h_sum_int : IntegrableOn (fun y => ∑ u ∈ D_n, F (u - (y + ξ j))) Q_n volume :=
          (continuous_finsetSum _ fun u _ =>
            hF_cont.comp (continuous_const.sub (continuous_id.add continuous_const))).continuousOn.integrableOn_compact hQ_n_comp
        rw [integral_sub (integrableOn_const (s := Q_n) (C := (volume.real B) ^ 2) hQ_n_comp.measure_lt_top.ne) h_sum_int]
        simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
          measureReal_def, mul_comm]
      rw [h_eq_sum]
      have h_each : ∀ j ∈ Finset.range (n + 1),
          (volume.real B) ^ 2 * volume.real Q_n - ∫ y in Q_n, ∑ u ∈ D_n, F (u - (y + ξ j)) ≤
            4 * tol_pow * (volume.real B) ^ 2 * volume.real Q_n := by
        intro j hj
        have h1 := h_avg_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        have h2 : (1 - 4 * tol_pow) * (volume.real B) ^ 2 * volume.real Q_n ≤
            (1 - tol_pow) ^ 3 * (volume.real B) ^ 2 * volume.real Q_n := by
          gcongr
        linarith
      calc ∑ j ∈ Finset.range (n + 1),
              ((volume.real B) ^ 2 * volume.real Q_n - ∫ y in Q_n, ∑ u ∈ D_n, F (u - (y + ξ j)))
          ≤ ∑ _j ∈ Finset.range (n + 1), (4 * tol_pow * (volume.real B) ^ 2 * volume.real Q_n) :=
            Finset.sum_le_sum h_each
        _ = (n + 1 : ℝ) * (4 * tol_pow * (volume.real B) ^ 2 * volume.real Q_n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ = ((n + 1 : ℝ) * 2 ^ (-(n : ℤ)) * (volume.real B) ^ 2) * volume.real Q_n := by
            have h4 : 4 * tol_pow = 2 ^ (-(n : ℤ)) := by
              dsimp [tol_pow]
              rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; omega
            rw [h4]; ring
    have h_exists_y : ∃ y ∈ Q_n, def_fn y ≤ (n + 1 : ℝ) * 2 ^ (-(n : ℤ)) * (volume.real B) ^ 2 := by
      have hQ_ne : Q_n.Nonempty := ⟨0, fun i _ => ⟨by simp; linarith, by simp; linarith⟩⟩
      obtain ⟨y_min, hy_min_mem, hy_min⟩ := hQ_n_comp.exists_isMinOn hQ_ne h_def_cont.continuousOn
      refine ⟨y_min, hy_min_mem, ?_⟩
      have h_lb : def_fn y_min * volume.real Q_n ≤ ∫ y in Q_n, def_fn y := by
        have h_c_eq : def_fn y_min * volume.real Q_n = ∫ _y in Q_n, def_fn y_min := by
          simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
            measureReal_def, mul_comm]
        rw [h_c_eq]
        exact setIntegral_mono_on (integrableOn_const hQ_n_comp.measure_lt_top.ne)
          (h_def_cont.continuousOn.integrableOn_compact hQ_n_comp) hQ_n_meas
          (fun y hy => hy_min hy)
      exact le_of_mul_le_mul_right (h_lb.trans h_def_int) hQ_n_vol_pos
    obtain ⟨y_n, _hy_n, hy_bd⟩ := h_exists_y
    refine ⟨R_n, D_n, y_n, hD_sep, hD_orth, fun j hj => ?_⟩
    have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have h_single : (volume.real B) ^ 2 - ∑ u ∈ D_n, F (u - (y_n + ξ j)) ≤ def_fn y_n :=
      Finset.single_le_sum (fun j' _ => sub_nonneg.mpr
        (bessel_exponentialCharacter hB_pos hB_fin hD_orth (y_n + ξ j'))) hj_mem
    linarith
  choose R_seq D_seq y_seq hD_sep hD_orth hD_bd using h_choose_step
  -- Shift each `D_n` by `y_n`.
  let E_seq : ℕ → Finset (Fin m → ℝ) := fun n => (D_seq n).image (fun u => u - y_seq n)
  have hE_sep : ∀ n, ∀ u ∈ E_seq n, ∀ v ∈ E_seq n, u ≠ v → δ < dist u v := by
    intro n u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have hne : u' ≠ v' := fun h => huv (by rw [h])
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hD_sep n u' hu' v' hv' hne
  have hE_orth : ∀ n, ∀ u ∈ E_seq n, ∀ v ∈ E_seq n, u ≠ v →
      (∫ z in B, exponentialCharacter (v - u) z) = 0 := by
    intro n u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have hne : u' ≠ v' := fun h => huv (by rw [h])
    have heq : (v' - y_seq n) - (u' - y_seq n) = v' - u' := by ring
    rw [heq]
    exact hD_orth n u' hu' v' hv' hne
  have hE_bd : ∀ (n j : ℕ), j ≤ n →
      (volume.real B) ^ 2 - (n + 1 : ℝ) * 2 ^ (-(n : ℤ)) * (volume.real B) ^ 2 ≤
        ∑ u ∈ E_seq n, F (u - ξ j) := by
    intro n j hj
    have h_eq : ∑ u ∈ E_seq n, F (u - ξ j) = ∑ u ∈ D_seq n, F (u - (y_seq n + ξ j)) := by
      dsimp [E_seq]
      rw [Finset.sum_image (fun a _ b _ h => by linear_combination h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1; ring
    rw [h_eq]
    exact hD_bd n j hj
  -- Extract locally convergent subsequence via `diagonal_seq_compact`.
  let box_r : ℕ → Set (Fin m → ℝ) := fun r => Set.pi Set.univ fun _ => Set.Icc (-(r : ℝ)) r
  let N_r : ℕ → ℕ := fun r => (Nat.floor ((2 * (r : ℝ)) / δ) + 1) ^ m
  have h_box_card : ∀ n r, ((E_seq n).filter (fun u => u ∈ box_r r)).card ≤ N_r r := by
    classical
    intro n r
    have hbox := separated_box_finite_ncard (Λ := (E_seq n : Set (Fin m → ℝ))) hδ_pos
      (fun u hu v hv => hE_sep n u hu v hv) (fun _ => -(r : ℝ)) (by positivity : 0 ≤ 2 * (r : ℝ))
    have h_eq_set : (((E_seq n).filter (fun u => u ∈ box_r r) : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) ⊆
        (E_seq n : Set (Fin m → ℝ)) ∩ {u | ∀ i, -(r : ℝ) ≤ u i ∧ u i ≤ -(r : ℝ) + 2 * (r : ℝ)} := by
      intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      refine ⟨hu.1, fun i => ?_⟩
      have h1 := hu.2 i (Set.mem_univ i)
      simp only [Set.mem_Icc] at h1
      constructor <;> linarith
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard h_eq_set hbox.1).trans hbox.2
  have : ∀ r : ℕ, CompactSpace (box_r r) := fun r =>
    isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_Icc)
  let X_sp : ℕ → Type := fun r => Fin (N_r r) → (box_r r × Bool)
  let zero_box : ∀ r, box_r r := fun r => ⟨0, fun i _ => ⟨by simp, by positivity⟩⟩
  let encode : ∀ n r, X_sp r := by
    classical
    intro n r
    let S_nr := (E_seq n).filter (fun u => u ∈ box_r r)
    let L_nr := S_nr.toList
    exact fun i => if hi : i.1 < L_nr.length then
      (⟨L_nr[i.1], (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hi))).2⟩, true)
    else (zero_box r, false)
  obtain ⟨φ, hφ_mono, L, hL_lim⟩ := diagonal_seq_compact encode
  let Λ : Set (Fin m → ℝ) :=
    {x : Fin m → ℝ | ∃ r : ℕ, ∃ i : Fin (N_r r), (L r i).2 = true ∧ (L r i).1.1 = x}
  -- Verify `Λ` is pairwise `B`-orthogonal and `δ`-separated.
  have hΛ_sep_orth : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
      δ ≤ dist u v ∧ (∫ z in B, exponentialCharacter (v - u) z) = 0 := by
    rintro u ⟨r₁, i₁, h1t, rfl⟩ v ⟨r₂, i₂, h2t, rfl⟩ huv
    have hlim1 : Tendsto (fun n => (encode (φ n) r₁ i₁).1.1) atTop (𝓝 (L r₁ i₁).1.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp ((continuous_fst.continuousAt.tendsto.comp
        ((continuous_apply i₁).continuousAt.tendsto.comp (hL_lim r₁))))
    have hlim2 : Tendsto (fun n => (encode (φ n) r₂ i₂).1.1) atTop (𝓝 (L r₂ i₂).1.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp ((continuous_fst.continuousAt.tendsto.comp
        ((continuous_apply i₂).continuousAt.tendsto.comp (hL_lim r₂))))
    have hbool1 : ∀ᶠ n in atTop, (encode (φ n) r₁ i₁).2 = true := by
      have ht := (continuous_snd.continuousAt.tendsto.comp
        ((continuous_apply i₁).continuousAt.tendsto.comp (hL_lim r₁)))
      rw [h1t] at ht
      exact ht (IsOpen.mem_nhds (isOpen_discrete ({true} : Set Bool)) (Set.mem_singleton true))
    have hbool2 : ∀ᶠ n in atTop, (encode (φ n) r₂ i₂).2 = true := by
      have ht := (continuous_snd.continuousAt.tendsto.comp
        ((continuous_apply i₂).continuousAt.tendsto.comp (hL_lim r₂)))
      rw [h2t] at ht
      exact ht (IsOpen.mem_nhds (isOpen_discrete ({true} : Set Bool)) (Set.mem_singleton true))
    have hne_ev : ∀ᶠ n in atTop,
        (encode (φ n) r₁ i₁).1.1 ≠ (encode (φ n) r₂ i₂).1.1 := by
      have hdist_pos : 0 < dist (L r₁ i₁).1.1 (L r₂ i₂).1.1 := dist_pos.mpr huv
      have h1 : ∀ᶠ n in atTop, dist (encode (φ n) r₁ i₁).1.1 (L r₁ i₁).1.1 <
          dist (L r₁ i₁).1.1 (L r₂ i₂).1.1 / 2 :=
        (tendsto_iff_dist_tendsto_zero.mp hlim1).eventually (gt_mem_nhds (half_pos hdist_pos))
      have h2 : ∀ᶠ n in atTop, dist (encode (φ n) r₂ i₂).1.1 (L r₂ i₂).1.1 <
          dist (L r₁ i₁).1.1 (L r₂ i₂).1.1 / 2 :=
        (tendsto_iff_dist_tendsto_zero.mp hlim2).eventually (gt_mem_nhds (half_pos hdist_pos))
      filter_upwards [h1, h2] with n hn1 hn2 heq
      rw [heq, dist_comm (encode (φ n) r₂ i₂).1.1] at hn1
      have htri := dist_triangle (L r₁ i₁).1.1 (encode (φ n) r₂ i₂).1.1 (L r₂ i₂).1.1
      linarith
    have hmem_E : ∀ r i n, (encode n r i).2 = true → (encode n r i).1.1 ∈ E_seq n := by
      intro r i n ht
      dsimp only [encode] at ht ⊢
      split_ifs at ht with hi
      rw [dif_pos hi]
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hi))).1
    have hev : ∀ᶠ n in atTop,
        δ ≤ dist (encode (φ n) r₁ i₁).1.1 (encode (φ n) r₂ i₂).1.1 ∧
        (∫ z in B, exponentialCharacter ((encode (φ n) r₂ i₂).1.1 - (encode (φ n) r₁ i₁).1.1) z) = 0 := by
      filter_upwards [hbool1, hbool2, hne_ev] with n hb1 hb2 hne
      have huE := hmem_E r₁ i₁ (φ n) hb1
      have hvE := hmem_E r₂ i₂ (φ n) hb2
      exact ⟨(hE_sep (φ n) _ huE _ hvE hne).le, hE_orth (φ n) _ huE _ hvE hne⟩
    refine ⟨?_, ?_⟩
    · have hdist_lim : Tendsto (fun n => dist (encode (φ n) r₁ i₁).1.1 (encode (φ n) r₂ i₂).1.1)
          atTop (𝓝 (dist (L r₁ i₁).1.1 (L r₂ i₂).1.1)) := hlim1.dist hlim2
      exact ge_of_tendsto hdist_lim (hev.mono fun _ h => h.1)
    · have hΨ_lim : Tendsto (fun n =>
          Ψ ((encode (φ n) r₂ i₂).1.1 - (encode (φ n) r₁ i₁).1.1))
          atTop (𝓝 (Ψ ((L r₂ i₂).1.1 - (L r₁ i₁).1.1))) :=
        hΨ_cont.continuousAt.tendsto.comp (hlim2.sub hlim1)
      exact tendsto_nhds_unique hΨ_lim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.2.symm))
  -- Build the `spectralPair B Λ`.
  refine ⟨Λ, hB_meas.nullMeasurableSet, hB_pos, hB_fin, ?_, ?_⟩
  · intro ξ₁ hξ₁ ξ₂ hξ₂ hne
    rw [inner_toLp_exponentialCharacter hB_fin ξ₁ ξ₂]
    exact (hΛ_sep_orth ξ₁ hξ₁ ξ₂ hξ₂ hne).2
  · -- Prove every rational character `e (ξ j)` lies in the closed span via Parseval equality.
    let e : (Fin m → ℝ) → Lp ℂ 2 (volume.restrict B) := fun η =>
      MemLp.toLp (exponentialCharacter η) (exponentialCharacter_memLp hB_fin η)
    let S_cl := Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (u : Λ) => e u.1))
    have hS_closed : IsClosed (S_cl : Set (Lp ℂ 2 (volume.restrict B))) :=
      Submodule.isClosed_topologicalClosure _
    refine span_eq_top_of_rational_mem hm hB_meas hB_bdd hB_fin fun q => ?_
    obtain ⟨j, hj⟩ := hξ_q_surj q
    have hq_eq : (fun i => (q i : ℝ)) = ξ j := by ext i; simp [ξ, hj]
    rw [hq_eq]
    have hvol_pos : 0 < volume.real B := hB_real_pos
    let c : ℝ := (Real.sqrt (volume.real B))⁻¹
    have hc_pos : 0 < c := by positivity
    let u_vec : Λ → Lp ℂ 2 (volume.restrict B) := fun u => (c : ℂ) • e u.1
    have hu_ortho : Orthonormal ℂ u_vec := by
      rw [orthonormal_iff_ite]
      intro u₁ u₂
      by_cases h : u₁ = u₂
      · subst h
        have hne_sq : ‖MemLp.toLp (exponentialCharacter u₁.1) (exponentialCharacter_memLp hB_fin u₁.1)‖ ^ 2 =
            volume.real B := norm_sq_toLp_exponentialCharacter hB_fin u₁.1
        dsimp only [u_vec, e]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
        norm_cast
        rw [hne_sq]
        dsimp [c]
        have hsqrt : Real.sqrt (volume.real B) ^ 2 = volume.real B := Real.sq_sqrt hvol_pos.le
        have hsne : Real.sqrt (volume.real B) ≠ 0 := (Real.sqrt_pos.mpr hvol_pos).ne'
        simp only [↓reduceIte]
        exact_mod_cast (calc (Real.sqrt (volume.real B))⁻¹ * ((Real.sqrt (volume.real B))⁻¹ * volume.real B)
            = (Real.sqrt (volume.real B))⁻¹ * ((Real.sqrt (volume.real B))⁻¹ *
                (Real.sqrt (volume.real B) * Real.sqrt (volume.real B))) := by rw [← sq, hsqrt]
          _ = 1 := by field_simp)
      · simp only [u_vec, e, h, ↓reduceIte, inner_smul_left, inner_smul_right]
        have hne : u₁.1 ≠ u₂.1 := fun heq => h (Subtype.ext heq)
        rw [inner_toLp_exponentialCharacter hB_fin u₁.1 u₂.1,
          (hΛ_sep_orth u₁.1 u₁.2 u₂.1 u₂.2 hne).2, mul_zero, mul_zero]
    -- Show `∀ ε₀ > 0, ∃ Γ : Finset Λ, (volume.real B)^2 - ε₀ ≤ ∑ u ∈ Γ, F (u.1 - ξ j)`.
    have h_parseval_ge : ∀ ε₀ : ℝ, 0 < ε₀ →
        ∃ Γ : Finset Λ, (volume.real B) ^ 2 - ε₀ ≤ ∑ u ∈ Γ, F (u.1 - ξ j) := by
      intro ε₀ hε₀
      classical
      obtain ⟨R_tail, hR_tail⟩ := gaussian_tail_uniform hm hB_meas hB_bdd hB_fin hδ_pos (ξ j)
        (ε_tail := ε₀ / 2) (by positivity)
      let S_R := {i : Fin (N_r R_tail) | (L R_tail i).2 = true}
      let Γ_raw : Finset (Fin (N_r R_tail)) := Finset.univ.filter (fun i => (L R_tail i).2 = true)
      have h_mem_L : ∀ i : Γ_raw, (L R_tail i.1).1.1 ∈ Λ := fun i =>
        ⟨R_tail, i.1, (Finset.mem_filter.mp i.2).2, rfl⟩
      have h_inj_L : Function.Injective (fun i : Γ_raw => (⟨(L R_tail i.1).1.1, h_mem_L i⟩ : Λ)) := by
        intro i₁ i₂ heq
        by_contra hne
        have hne_val : i₁.1 ≠ i₂.1 := fun h => hne (Subtype.ext h)
        have hlim1 : Tendsto (fun n => (encode (φ n) R_tail i₁.1).1.1) atTop (𝓝 (L R_tail i₁.1).1.1) :=
          continuous_subtype_val.continuousAt.tendsto.comp ((continuous_fst.continuousAt.tendsto.comp
            ((continuous_apply i₁.1).continuousAt.tendsto.comp (hL_lim R_tail))))
        have hlim2 : Tendsto (fun n => (encode (φ n) R_tail i₂.1).1.1) atTop (𝓝 (L R_tail i₂.1).1.1) :=
          continuous_subtype_val.continuousAt.tendsto.comp ((continuous_fst.continuousAt.tendsto.comp
            ((continuous_apply i₂.1).continuousAt.tendsto.comp (hL_lim R_tail))))
        have hb1 : ∀ᶠ n in atTop, (encode (φ n) R_tail i₁.1).2 = true := by
          have ht := continuous_snd.continuousAt.tendsto.comp
            ((continuous_apply i₁.1).continuousAt.tendsto.comp (hL_lim R_tail))
          rw [(Finset.mem_filter.mp i₁.2).2] at ht
          exact ht (IsOpen.mem_nhds (isOpen_discrete ({true} : Set Bool)) (Set.mem_singleton true))
        have hb2 : ∀ᶠ n in atTop, (encode (φ n) R_tail i₂.1).2 = true := by
          have ht := continuous_snd.continuousAt.tendsto.comp
            ((continuous_apply i₂.1).continuousAt.tendsto.comp (hL_lim R_tail))
          rw [(Finset.mem_filter.mp i₂.2).2] at ht
          exact ht (IsOpen.mem_nhds (isOpen_discrete ({true} : Set Bool)) (Set.mem_singleton true))
        have hev_dist : ∀ᶠ n in atTop,
            δ ≤ dist (encode (φ n) R_tail i₁.1).1.1 (encode (φ n) R_tail i₂.1).1.1 := by
          filter_upwards [hb1, hb2] with n h1t h2t
          dsimp only [encode] at h1t h2t ⊢
          split_ifs at h1t with hi1
          split_ifs at h2t with hi2
          rw [dif_pos hi1, dif_pos hi2]
          have hnodup := ((E_seq (φ n)).filter (fun u => u ∈ box_r R_tail)).nodup_toList
          have hne_pt : ((E_seq (φ n)).filter (fun u => u ∈ box_r R_tail)).toList[i₁.1.1] ≠
              ((E_seq (φ n)).filter (fun u => u ∈ box_r R_tail)).toList[i₂.1.1] :=
            fun heq_el => hne_val (Fin.ext ((hnodup.getElem_inj_iff).mp heq_el))
          have hm1 := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hi1))).1
          have hm2 := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hi2))).1
          exact (hE_sep (φ n) _ hm1 _ hm2 hne_pt).le
        have hdist_lim : Tendsto (fun n => dist (encode (φ n) R_tail i₁.1).1.1
            (encode (φ n) R_tail i₂.1).1.1) atTop
            (𝓝 (dist (L R_tail i₁.1).1.1 (L R_tail i₂.1).1.1)) := hlim1.dist hlim2
        have hle := ge_of_tendsto hdist_lim hev_dist
        have heq_val : (L R_tail i₁.1).1.1 = (L R_tail i₂.1).1.1 :=
          congrArg (Subtype.val : Λ → Fin m → ℝ) heq
        rw [heq_val, dist_self] at hle
        linarith
      let Γ : Finset Λ := (Finset.univ : Finset Γ_raw).image (fun i =>
        (⟨(L R_tail i.1).1.1, h_mem_L i⟩ : Λ))
      refine ⟨Γ, ?_⟩
      -- Show `∑ u ∈ Γ, F (u.1 - ξ j) = ∑ i ∈ Γ_raw, F ((L R_tail i).1.1 - ξ j)`.
      have hΓ_sum : ∑ u ∈ Γ, F (u.1 - ξ j) = ∑ i ∈ Γ_raw, F ((L R_tail i).1.1 - ξ j) := by
        dsimp [Γ]
        rw [Finset.sum_image (fun a _ b _ h => h_inj_L h)]
        exact Finset.sum_attach Γ_raw (fun i => F ((L R_tail i).1.1 - ξ j))
      -- Compare `∑ i ∈ Γ_raw, F ((encode (φ n) R_tail i).1.1 - ξ j)` with `∑ u ∈ E_{φ n} ∩ box_r R_tail`.
      have h_eq_slots : ∀ᶠ n in atTop,
          ∀ i : Fin (N_r R_tail), (encode (φ n) R_tail i).2 = (L R_tail i).2 := by
        rw [eventually_all]
        intro i
        have ht := continuous_snd.continuousAt.tendsto.comp
          ((continuous_apply i).continuousAt.tendsto.comp (hL_lim R_tail))
        exact ht (IsOpen.mem_nhds (isOpen_discrete ({(L R_tail i).2} : Set Bool)) (Set.mem_singleton _))
      have h_sum_encode : ∀ n,
          (∀ i : Fin (N_r R_tail), (encode (φ n) R_tail i).2 = (L R_tail i).2) →
          ∑ u ∈ (E_seq (φ n)).filter (fun u => u ∈ box_r R_tail), F (u - ξ j) =
            ∑ i ∈ Γ_raw, F ((encode (φ n) R_tail i).1.1 - ξ j) := by
        intro n hslots
        let S_nr := (E_seq (φ n)).filter (fun u => u ∈ box_r R_tail)
        have h_len_le : S_nr.toList.length ≤ N_r R_tail := by
          rw [Finset.length_toList]
          exact h_box_card (φ n) R_tail
        have h_sum_list : ∑ u ∈ S_nr, F (u - ξ j) =
            ∑ i : Fin S_nr.toList.length, F (S_nr.toList[i.1] - ξ j) := by
          have h1 : S_nr = Finset.image (fun i : Fin S_nr.toList.length => S_nr.toList[i.1]) Finset.univ := by
            ext u
            rw [Finset.mem_image]
            constructor
            · intro hu
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hu)
              exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
            · rintro ⟨⟨k, hk⟩, _, rfl⟩
              exact Finset.mem_toList.mp (List.getElem_mem hk)
          conv_lhs => rw [h1]
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Fin.ext ((S_nr.nodup_toList.getElem_inj_iff).mp hab)
        let f_i : Fin (N_r R_tail) → ℝ := fun i =>
          if hi : i.1 < S_nr.toList.length then F (S_nr.toList[i.1] - ξ j) else 0
        have h_embed : ∑ i : Fin S_nr.toList.length, F (S_nr.toList[i.1] - ξ j) =
            ∑ i : Fin (N_r R_tail), f_i i := by
          let g_emb : Fin S_nr.toList.length ↪ Fin (N_r R_tail) := Fin.castLEEmb h_len_le
          have h_sub_sum : ∑ i ∈ Finset.univ.map g_emb, f_i i = ∑ i : Fin (N_r R_tail), f_i i := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, g_emb] at hi
            have hnot : ¬ (i.1 < S_nr.toList.length) := fun hlt => hi ⟨i.1, hlt⟩ (Fin.ext rfl)
            exact dif_neg hnot
          rw [← h_sub_sum, Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [f_i, g_emb, Fin.castLEEmb, Function.Embedding.coeFn_mk, Fin.castLE]
          rw [dif_pos i.2]
        have h_eq_fi : ∑ i : Fin (N_r R_tail), f_i i =
            ∑ i : Fin (N_r R_tail),
              if i.1 < S_nr.toList.length then F ((encode (φ n) R_tail i).1.1 - ξ j) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [f_i]
          by_cases hi : i.1 < S_nr.toList.length
          · rw [dif_pos hi, if_pos hi]
            dsimp only [encode, S_nr]
            rw [dif_pos hi]
          · rw [dif_neg hi, if_neg hi]
        have h_filter_eq : Γ_raw =
            Finset.univ.filter (fun i : Fin (N_r R_tail) => i.1 < S_nr.toList.length) := by
          ext i
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, ← hslots i]
          dsimp only [encode, S_nr]
          split_ifs with hlt
          · exact iff_of_true rfl hlt
          · exact iff_of_false (by simp) hlt
        rw [h_sum_list, h_embed, h_eq_fi, h_filter_eq, Finset.sum_filter]
      have h_lim_sum : Tendsto (fun n => ∑ i ∈ Γ_raw, F ((encode (φ n) R_tail i).1.1 - ξ j))
          atTop (𝓝 (∑ i ∈ Γ_raw, F ((L R_tail i).1.1 - ξ j))) := by
        refine tendsto_finsetSum Γ_raw fun i _ => ?_
        have hlim_i : Tendsto (fun n => (encode (φ n) R_tail i).1.1) atTop (𝓝 (L R_tail i).1.1) :=
          continuous_subtype_val.continuousAt.tendsto.comp ((continuous_fst.continuousAt.tendsto.comp
            ((continuous_apply i).continuousAt.tendsto.comp (hL_lim R_tail))))
        exact hF_cont.continuousAt.tendsto.comp (hlim_i.sub tendsto_const_nhds)
      have h_err_small : ∀ᶠ k : ℕ in atTop,
          ((k : ℝ) + 1) * 2 ^ (-(k : ℤ)) * (volume.real B) ^ 2 ≤ ε₀ / 2 :=
        nat_add_one_mul_zpow_neg_le (volume.real B) ε₀ hε₀
      have h_ev_lb : ∀ᶠ n in atTop,
          (volume.real B) ^ 2 - ε₀ ≤
            ∑ i ∈ Γ_raw, F ((encode (φ n) R_tail i).1.1 - ξ j) := by
        filter_upwards [h_eq_slots, eventually_ge_atTop j, hφ_mono.tendsto_atTop.eventually h_err_small] with
          n hslots hjn herr
        have hjn' : j ≤ φ n := hjn.trans (hφ_mono.id_le n)
        have h_full_bd := hE_bd (φ n) j hjn'
        have h_tail_bd := hR_tail (E_seq (φ n)) (hE_sep (φ n))
        have h_split : ∑ u ∈ E_seq (φ n), F (u - ξ j) =
            ∑ u ∈ (E_seq (φ n)).filter (fun u => u ∈ box_r R_tail), F (u - ξ j) +
            ∑ u ∈ (E_seq (φ n)).filter (fun u => ¬ u ∈ box_r R_tail), F (u - ξ j) :=
          (Finset.sum_filter_add_sum_filter_not (E_seq (φ n)) (fun u => u ∈ box_r R_tail)
            (fun u => F (u - ξ j))).symm
        have h_out_sub : (E_seq (φ n)).filter (fun u => ¬ u ∈ box_r R_tail) ⊆
            (E_seq (φ n)).filter (fun u => ∃ i : Fin m, (R_tail : ℝ) < |u i|) := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          refine ⟨hu.1, ?_⟩
          by_contra! hall
          apply hu.2
          intro i _
          exact abs_le.mp (hall i)
        have h_out_le : ∑ u ∈ (E_seq (φ n)).filter (fun u => ¬ u ∈ box_r R_tail), F (u - ξ j) ≤ ε₀ / 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg h_out_sub fun _ _ _ => hF_nn _).trans h_tail_bd
        have h_in_le : (volume.real B) ^ 2 - ε₀ ≤
            ∑ u ∈ (E_seq (φ n)).filter (fun u => u ∈ box_r R_tail), F (u - ξ j) := by
          linarith [h_full_bd, h_split, h_out_le, herr]
        rwa [← h_sum_encode n hslots]
      rw [hΓ_sum]
      exact ge_of_tendsto h_lim_sum h_ev_lb
    -- Use `h_parseval_ge` and Pythagoras to show `e (ξ j) ∈ closure S_cl = S_cl`.
    change e (ξ j) ∈ (S_cl : Set (Lp ℂ 2 (volume.restrict B)))
    rw [← hS_closed.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨Γ, hΓ⟩ := h_parseval_ge (η ^ 2 * volume.real B / 2) (by positivity)
    let proj : Lp ℂ 2 (volume.restrict B) := ∑ u ∈ Γ, ⟪u_vec u, e (ξ j)⟫_ℂ • u_vec u
    have hproj_mem : proj ∈ S_cl := by
      refine Submodule.sum_mem S_cl fun u _ => ?_
      refine Submodule.smul_mem S_cl _ (Submodule.smul_mem S_cl _ ?_)
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, rfl⟩)
    refine ⟨proj, hproj_mem, ?_⟩
    rw [dist_eq_norm]
    have h_pyth : ‖e (ξ j) - proj‖ ^ 2 =
        ‖e (ξ j)‖ ^ 2 - ∑ u ∈ Γ, ‖⟪u_vec u, e (ξ j)⟫_ℂ‖ ^ 2 := by
      have h_inner_proj : ⟪e (ξ j), proj⟫_ℂ = ∑ u ∈ Γ, ((‖⟪u_vec u, e (ξ j)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [proj]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [inner_smul_right]
        nth_rw 1 [← inner_conj_symm (u_vec u) (e (ξ j))]
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
        congr 1
        rw [← inner_conj_symm (u_vec u) (e (ξ j)), Complex.norm_conj]
      have h_proj_sq : ‖proj‖ ^ 2 = ∑ u ∈ Γ, ‖⟪u_vec u, e (ξ j)⟫_ℂ‖ ^ 2 := by
        have h_sq_in : ((‖proj‖ ^ 2 : ℝ) : ℂ) = ⟪proj, proj⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
        rw [← Complex.ofReal_inj, h_sq_in]
        dsimp [proj]
        rw [sum_inner]
        push_cast
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [inner_smul_left, inner_sum]
        have h_orth_u : ∑ v ∈ Γ, ⟪u_vec u, ⟪u_vec v, e (ξ j)⟫_ℂ • u_vec v⟫_ℂ =
            ⟪u_vec u, e (ξ j)⟫_ℂ := by
          rw [Finset.sum_eq_single u]
          · rw [inner_smul_right, (orthonormal_iff_ite.mp hu_ortho) u u, if_pos rfl, mul_one]
          · intro v _ hvu
            rw [inner_smul_right, (orthonormal_iff_ite.mp hu_ortho) u v, if_neg hvu.symm, mul_zero]
          · intro hu'; exact (hu' hu).elim
        rw [h_orth_u, Complex.conj_mul']
      have h_sub_in : ((‖e (ξ j) - proj‖ ^ 2 : ℝ) : ℂ) = ⟪e (ξ j) - proj, e (ξ j) - proj⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
      have h_e_in : ⟪e (ξ j), e (ξ j)⟫_ℂ = ((‖e (ξ j)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
      have h_p_in : ⟪proj, proj⟫_ℂ = ((‖proj‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
      have h_inner_proj' : ⟪proj, e (ξ j)⟫_ℂ = ∑ u ∈ Γ, ((‖⟪u_vec u, e (ξ j)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm proj (e (ξ j)), h_inner_proj, map_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp
      rw [← Complex.ofReal_inj, h_sub_in, inner_sub_left, inner_sub_right, inner_sub_right,
        h_e_in, h_p_in, h_proj_sq, h_inner_proj, h_inner_proj']
      push_cast
      ring
    have h_sum_eq : ∑ u ∈ Γ, ‖⟪u_vec u, e (ξ j)⟫_ℂ‖ ^ 2 =
        (volume.real B)⁻¹ * ∑ u ∈ Γ, F (u.1 - ξ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h_in : ⟪u_vec u, e (ξ j)⟫_ℂ = (c : ℂ) * ∫ x in B, exponentialCharacter (ξ j - u.1) x := by
        dsimp only [u_vec, e]
        rw [inner_smul_left, Complex.conj_ofReal, inner_toLp_exponentialCharacter hB_fin u.1 (ξ j)]
      have hnorm_eq : ‖∫ x in B, exponentialCharacter (ξ j - u.1) x‖ =
          ‖∫ x in B, exponentialCharacter (u.1 - ξ j) x‖ := by
        have hc1 : star (∫ x in B, exponentialCharacter (u.1 - ξ j) x) =
            ∫ x in B, exponentialCharacter (ξ j - u.1) x := by
          rw [RCLike.star_def, ← integral_conj]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          change star (exponentialCharacter (u.1 - ξ j) x) = _
          rw [conj_exponentialCharacter, neg_sub]
        rw [← hc1, RCLike.star_def, Complex.norm_conj]
      rw [h_in, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow, hnorm_eq]
      dsimp [c, F, Ψ]
      rw [inv_pow, Real.sq_sqrt hvol_pos.le]
    have hnorm_e : ‖e (ξ j)‖ ^ 2 = volume.real B := norm_sq_toLp_exponentialCharacter hB_fin (ξ j)
    have h_sq_lt : ‖e (ξ j) - proj‖ ^ 2 < η ^ 2 := by
      rw [h_pyth, h_sum_eq, hnorm_e]
      have h1 : (volume.real B)⁻¹ * ((volume.real B) ^ 2 - η ^ 2 * volume.real B / 2) =
          volume.real B - η ^ 2 / 2 := by
        have hbne : volume.real B ≠ 0 := hvol_pos.ne'
        field_simp
      have h2 := mul_le_mul_of_nonneg_left hΓ (inv_nonneg.mpr hvol_pos.le)
      rw [h1] at h2
      linarith [sq_pos_of_pos hη]
    nlinarith [norm_nonneg (e (ξ j) - proj), hη]



