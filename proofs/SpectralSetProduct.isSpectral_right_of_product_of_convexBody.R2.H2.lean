import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

-- Problem: SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R2.H2
-- Credit: @longvvy

/-!
# Landau Lower Spectral Density for Spectral Product Sets

Every spectral pair `(Ω, Λ)` with `Ω = A × B` (`A` a convex body with nonempty interior,
`B` bounded and measurable) satisfies `vol(A) > 0`, `vol(B) > 0`, and for every `k ≥ 1`
and sufficiently large `R`, `#(Λ ∩ [-R/2, R/2]^{n+m}) ≥ (k / (k + 1)) * vol(A) * vol(B) * R^{n+m}`.
-/

namespace OMA.SpectralSetProductR2H2

open MeasureTheory SpectralSetProduct Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate

/-- Measure-preserving identification of `Fin (n + m) → ℝ` with `(Fin n → ℝ) × (Fin m → ℝ)`. -/
noncomputable def splitEquiv (n m : ℕ) :
    (Fin (n + m) → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin m → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ))

lemma splitEquiv_apply {n m : ℕ} (x : Fin (n + m) → ℝ) :
    splitEquiv n m x = (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd n j)) := by
  ext i <;> rfl

lemma volume_preserving_splitEquiv (n m : ℕ) :
    MeasurePreserving (splitEquiv n m) volume volume :=
  (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _).comp
    ((MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm _)

lemma volume_productSet {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume (productSet A B) = volume A * volume B := by
  have hpre : productSet A B = (splitEquiv n m) ⁻¹' (A ×ˢ B) := by
    ext x
    simp only [productSet, Set.mem_preimage, splitEquiv_apply, Set.mem_prod, Set.mem_ofPred_eq]
  rw [hpre, (volume_preserving_splitEquiv n m).measure_preimage (hA.prod hB).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]

lemma isBounded_productSet {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (productSet A B) := by
  obtain ⟨r, hr⟩ := hA.subset_closedBall (0 : Fin n → ℝ)
  obtain ⟨s, hs⟩ := hB.subset_closedBall (0 : Fin m → ℝ)
  let R := max 0 (max r s)
  refine (Metric.isBounded_closedBall (x := (0 : Fin (n + m) → ℝ)) (r := R)).subset ?_
  intro x hx
  change (fun i => x (Fin.castAdd m i)) ∈ A ∧ (fun j => x (Fin.natAdd n j)) ∈ B at hx
  have hl : ‖fun i : Fin n => x (Fin.castAdd m i)‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hr hx.1
  have hh : ‖fun j : Fin m => x (Fin.natAdd n j)‖ ≤ s := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs hx.2
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left 0 (max r s))]
  exact Fin.addCases
    (fun i => (norm_le_pi_norm _ i).trans (hl.trans ((le_max_left r s).trans (le_max_right _ _))))
    (fun j => (norm_le_pi_norm _ j).trans (hh.trans ((le_max_right r s).trans (le_max_right _ _))))

lemma measurableSet_productSet {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet (productSet A B) :=
  (hA.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castAdd m i))).inter
    (hB.preimage (measurable_pi_lambda _ fun j => measurable_pi_apply (Fin.natAdd n j)))

lemma conj_exponentialCharacter {d : ℕ} (ξ x : Fin d → ℝ) :
    star (exponentialCharacter ξ x) = exponentialCharacter (-ξ) x := by
  unfold exponentialCharacter
  change (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * ↑(∑ i, ξ i * x i))) =
    Complex.exp (2 * Real.pi * Complex.I * ↑(∑ i, (-ξ i) * x i))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg]
  ring

lemma exponentialCharacter_sub {d : ℕ} (ξ₁ ξ₂ x : Fin d → ℝ) :
    star (exponentialCharacter ξ₁ x) * exponentialCharacter ξ₂ x =
      exponentialCharacter (ξ₂ - ξ₁) x := by
  rw [conj_exponentialCharacter]
  unfold exponentialCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg, add_mul, Finset.sum_add_distrib, neg_mul,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum]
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
  rw [RCLike.inner_apply, hx1, hx2, mul_comm]
  exact exponentialCharacter_sub ξ₁ ξ₂ x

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

/-- Uniform separation of a spectrum on a bounded measurable set of positive finite measure. -/
lemma spectrum_separated {d : ℕ} {Ω Λ : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (horth : ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
      ⟪MemLp.toLp (exponentialCharacter ξ₁) (exponentialCharacter_memLp hΩ_fin ξ₁),
        MemLp.toLp (exponentialCharacter ξ₂) (exponentialCharacter_memLp hΩ_fin ξ₂)⟫_ℂ = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → δ < dist ξ₁ ξ₂ := by
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.subset_closedBall (0 : Fin d → ℝ)
  let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := 1 / (8 * (max d 1 : ℝ) * M)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  intro ξ₁ hξ₁ ξ₂ hξ₂ hne
  by_contra hle
  push Not at hle
  have hdist : dist ξ₁ ξ₂ ≤ δ := hle
  have hinner := horth ξ₁ hξ₁ ξ₂ hξ₂ hne
  rw [inner_toLp_exponentialCharacter hΩ_fin ξ₁ ξ₂] at hinner
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ_fin.lt_top⟩
  have hint : IntegrableOn (exponentialCharacter (ξ₂ - ξ₁)) Ω volume := by
    have hmem := exponentialCharacter_memLp hΩ_fin (ξ₂ - ξ₁)
    exact MeasureTheory.memLp_one_iff_integrable.mp
      (hmem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hint_re :
      (∫ x in Ω, exponentialCharacter (ξ₂ - ξ₁) x).re =
        ∫ x in Ω, (exponentialCharacter (ξ₂ - ξ₁) x).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  have hre_zero : ∫ x in Ω, (exponentialCharacter (ξ₂ - ξ₁) x).re = 0 := by
    rw [← hint_re, hinner, Complex.zero_re]
  have hbound : ∀ x ∈ Ω, (1 / 2 : ℝ) ≤ (exponentialCharacter (ξ₂ - ξ₁) x).re := by
    intro x hx
    have hxM : ‖x‖ ≤ M := by
      have := hM₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    let θ : ℝ := 2 * Real.pi * ∑ i : Fin d, (ξ₂ i - ξ₁ i) * x i
    have hθ_abs : |θ| ≤ 1 := by
      have hsum : |∑ i : Fin d, (ξ₂ i - ξ₁ i) * x i| ≤ (d : ℝ) * (δ * M) := by
        calc |∑ i : Fin d, (ξ₂ i - ξ₁ i) * x i|
            ≤ ∑ i : Fin d, |(ξ₂ i - ξ₁ i) * x i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin d, |ξ₂ i - ξ₁ i| * |x i| := by simp_rw [abs_mul]
          _ ≤ ∑ _i : Fin d, (δ * M) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hξi : |ξ₂ i - ξ₁ i| ≤ δ := by
                have := norm_le_pi_norm (ξ₂ - ξ₁) i
                rw [Real.norm_eq_abs, Pi.sub_apply] at this
                rw [dist_comm, dist_eq_norm] at hdist
                exact this.trans hdist
              have hxi : |x i| ≤ M := by
                have := norm_le_pi_norm x i
                rw [Real.norm_eq_abs] at this
                exact this.trans hxM
              exact mul_le_mul hξi hxi (abs_nonneg _) hδ.le
          _ = (d : ℝ) * (δ * M) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hd1 : (d : ℝ) ≤ (max d 1 : ℝ) := by exact_mod_cast le_max_left d 1
      have hdm : (d : ℝ) * (δ * M) ≤ 1 / 8 := by
        calc (d : ℝ) * (δ * M) ≤ (max d 1 : ℝ) * (δ * M) :=
              mul_le_mul_of_nonneg_right hd1 (by positivity)
          _ = 1 / 8 := by
              dsimp [δ]
              have : (max d 1 : ℝ) ≠ 0 := by positivity
              field_simp
      have hpi : Real.pi < 4 := Real.pi_lt_four
      calc |θ| = 2 * Real.pi * |∑ i : Fin d, (ξ₂ i - ξ₁ i) * x i| := by
            dsimp [θ]; rw [abs_mul, abs_of_pos (by positivity)]
        _ ≤ 2 * Real.pi * (1 / 8) := by
            exact mul_le_mul_of_nonneg_left (hsum.trans hdm) (by positivity)
        _ ≤ 2 * 4 * (1 / 8) := by nlinarith [hpi]
        _ = 1 := by norm_num
    have hcos : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
      have hsq : θ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hθ_abs]
      linarith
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
  have hle_int : (1 / 2 : ℝ) * volume.real Ω ≤ ∫ x in Ω, (exponentialCharacter (ξ₂ - ξ₁) x).re := by
    have hint1 : IntegrableOn (fun _ : Fin d → ℝ => (1 / 2 : ℝ)) Ω volume :=
      integrableOn_const hΩ_fin
    have hint2 : IntegrableOn (fun x => (exponentialCharacter (ξ₂ - ξ₁) x).re) Ω volume :=
      Complex.reCLM.integrable_comp hint
    have hmono := setIntegral_mono_on hint1 hint2 hΩ_meas hbound
    simpa [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
      smul_eq_mul, measureReal_def, mul_comm] using hmono
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin
  linarith

/-- Box counting for a uniformly separated set: finite intersection and explicit cardinality bound. -/
lemma separated_box_finite_ncard {d : ℕ} {Λ : Set (Fin d → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → δ < dist ξ₁ ξ₂)
    (a : Fin d → ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    let box := {u : Fin d → ℝ | ∀ i, a i ≤ u i ∧ u i ≤ a i + R}
    (Λ ∩ box).Finite ∧ (Λ ∩ box).ncard ≤ (Nat.floor (R / δ) + 1) ^ d := by
  intro box
  let K : ℕ := Nat.floor (R / δ) + 1
  let f : (Fin d → ℝ) → (Fin d → Fin K) := fun u i =>
    ⟨min (Nat.floor ((u i - a i) / δ)) (K - 1), by omega⟩
  have hinj : Set.InjOn f (Λ ∩ box) := by
    intro u hu v hv heq
    by_contra hne
    have hlt := hsep u hu.1 v hv.1 hne
    have hcoord : ∀ i : Fin d, dist (u i) (v i) < δ := by
      intro i
      have hfi := congrFun heq i
      have hval := congrArg Fin.val hfi
      dsimp only [f] at hval
      have hu_lo : 0 ≤ u i - a i := sub_nonneg.mpr (hu.2 i).1
      have hu_hi : (u i - a i) / δ ≤ R / δ :=
        div_le_div_of_nonneg_right (by linarith [(hu.2 i).2]) hδ.le
      have hv_lo : 0 ≤ v i - a i := sub_nonneg.mpr (hv.2 i).1
      have hv_hi : (v i - a i) / δ ≤ R / δ :=
        div_le_div_of_nonneg_right (by linarith [(hv.2 i).2]) hδ.le
      have hfu : Nat.floor ((u i - a i) / δ) ≤ K - 1 := by
        have := Nat.floor_mono hu_hi
        dsimp [K]
        omega
      have hfv : Nat.floor ((v i - a i) / δ) ≤ K - 1 := by
        have := Nat.floor_mono hv_hi
        dsimp [K]
        omega
      rw [min_eq_left hfu, min_eq_left hfv] at hval
      set k := Nat.floor ((u i - a i) / δ)
      have h1 : (k : ℝ) ≤ (u i - a i) / δ := Nat.floor_le (div_nonneg hu_lo hδ.le)
      have h2 : (u i - a i) / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (k : ℝ) ≤ (v i - a i) / δ := hval ▸ Nat.floor_le (div_nonneg hv_lo hδ.le)
      have h4 : (v i - a i) / δ < (k : ℝ) + 1 := hval ▸ Nat.lt_floor_add_one _
      have habs : |(u i - a i) / δ - (v i - a i) / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsub_eq : (u i - a i) / δ - (v i - a i) / δ = (u i - v i) / δ := by ring
      rw [hsub_eq, abs_div, abs_of_pos hδ, div_lt_one hδ] at habs
      simpa [Real.dist_eq] using habs
    have hdist_lt : dist u v < δ := (dist_pi_lt_iff hδ).mpr hcoord
    linarith
  have hfin : (Λ ∩ box).Finite :=
    Set.Finite.of_finite_image (Set.toFinite (f '' (Λ ∩ box))) hinj
  have hcard : (Λ ∩ box).ncard ≤ (Set.univ : Set (Fin d → Fin K)).ncard :=
    Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hinj (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin] at hcard
  exact ⟨hfin, hcard⟩

/-- A uniformly separated subset of `Fin d → ℝ` is countable. -/
lemma countable_of_separated {d : ℕ} {Λ : Set (Fin d → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → δ < dist ξ₁ ξ₂) :
    Λ.Countable := by
  let B : ℕ → Set (Fin d → ℝ) := fun k =>
    {u : Fin d → ℝ | ∀ i, -(k : ℝ) ≤ u i ∧ u i ≤ -(k : ℝ) + 2 * (k : ℝ)}
  have hcov : Λ = ⋃ k : ℕ, Λ ∩ B k := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hu
      obtain ⟨k, hk⟩ := exists_nat_ge ‖u‖
      refine ⟨k, hu, fun i => ?_⟩
      have hi : |u i| ≤ (k : ℝ) := by
        have := norm_le_pi_norm u i
        rw [Real.norm_eq_abs] at this
        exact this.trans hk
      have hle := abs_le.mp hi
      exact ⟨hle.1, by linarith [hle.2]⟩
    · rintro ⟨_, hu, _⟩
      exact hu
  rw [hcov]
  refine Set.countable_iUnion fun k => ?_
  exact (separated_box_finite_ncard hδ hsep (fun _ => -(k : ℝ)) (by positivity)).1.countable

/-- Parseval identity for exponential characters on a spectral set. -/
lemma parseval_exponentialCharacter {d : ℕ} {Ω Λ : Set (Fin d → ℝ)}
    (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (horth : ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
      ⟪MemLp.toLp (exponentialCharacter ξ₁) (exponentialCharacter_memLp hΩ_fin ξ₁),
        MemLp.toLp (exponentialCharacter ξ₂) (exponentialCharacter_memLp hΩ_fin ξ₂)⟫_ℂ = 0)
    (hspan : Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range fun ξ : Λ =>
        MemLp.toLp (exponentialCharacter ξ.1) (exponentialCharacter_memLp hΩ_fin ξ.1))) = ⊤)
    (y : Fin d → ℝ) :
    HasSum (fun ξ : Λ => ‖∫ x in Ω, exponentialCharacter (ξ.1 - y) x‖ ^ 2) ((volume.real Ω) ^ 2) := by
  let e : (Fin d → ℝ) → Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
    MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin
  let c : ℝ := (Real.sqrt (volume.real Ω))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hvol_pos)
  let u : Λ → Lp ℂ 2 (volume.restrict Ω) := fun ξ => (c : ℂ) • e ξ.1
  have hu_ortho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro ξ₁ ξ₂
    by_cases h : ξ₁ = ξ₂
    · subst h
      have hne_sq : ‖MemLp.toLp (exponentialCharacter ξ₁.1) (exponentialCharacter_memLp hΩ_fin ξ₁.1)‖ ^ 2 =
          volume.real Ω := norm_sq_toLp_exponentialCharacter hΩ_fin ξ₁.1
      dsimp only [u, e]
      simp only [↓reduceIte]
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      norm_cast
      rw [hne_sq]
      dsimp [c]
      have hsqrt : Real.sqrt (volume.real Ω) ^ 2 = volume.real Ω := Real.sq_sqrt hvol_pos.le
      have hsne : Real.sqrt (volume.real Ω) ≠ 0 := (Real.sqrt_pos.mpr hvol_pos).ne'
      exact_mod_cast (calc (Real.sqrt (volume.real Ω))⁻¹ * ((Real.sqrt (volume.real Ω))⁻¹ * volume.real Ω)
          = (Real.sqrt (volume.real Ω))⁻¹ * ((Real.sqrt (volume.real Ω))⁻¹ *
              (Real.sqrt (volume.real Ω) * Real.sqrt (volume.real Ω))) := by rw [← sq, hsqrt]
        _ = 1 := by field_simp)
    · simp only [u, h, ↓reduceIte, inner_smul_left, inner_smul_right]
      have hne : ξ₁.1 ≠ ξ₂.1 := fun heq => h (Subtype.ext heq)
      rw [horth ξ₁.1 ξ₁.2 ξ₂.1 ξ₂.2 hne, mul_zero, mul_zero]
  have hu_span : ⊤ ≤ (Submodule.span ℂ (Set.range u)).topologicalClosure := by
    have hrange : Submodule.span ℂ (Set.range fun ξ : Λ => e ξ.1) ≤ Submodule.span ℂ (Set.range u) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ξ, rfl⟩
      have heq : e ξ.1 = ((c⁻¹ : ℝ) : ℂ) • u ξ := by
        dsimp only [u]
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
      change e ξ.1 ∈ Submodule.span ℂ (Set.range u)
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ξ, rfl⟩)
    exact hspan.symm.le.trans (Submodule.topologicalClosure_mono hrange)
  let b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω)) := HilbertBasis.mk hu_ortho hu_span
  have hhasSum := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner (e y) (e y))
  have hnorm_ey : (⟪e y, e y⟫_ℂ).re = volume.real Ω := by
    rw [inner_self_eq_norm_sq_to_K]
    have hny : ‖MemLp.toLp (exponentialCharacter y) (exponentialCharacter_memLp hΩ_fin y)‖ ^ 2 =
        volume.real Ω := norm_sq_toLp_exponentialCharacter hΩ_fin y
    dsimp only [e]
    norm_cast
  have hterm : ∀ ξ : Λ,
      Complex.reCLM (⟪e y, b ξ⟫_ℂ * ⟪b ξ, e y⟫_ℂ) =
        (volume.real Ω)⁻¹ * ‖∫ x in Ω, exponentialCharacter (ξ.1 - y) x‖ ^ 2 := by
    intro ξ
    have hb : b ξ = u ξ := congrFun (HilbertBasis.coe_mk hu_ortho hu_span) ξ
    rw [hb]
    have hmul : ⟪e y, u ξ⟫_ℂ * ⟪u ξ, e y⟫_ℂ = ((‖⟪u ξ, e y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (u ξ) (e y), mul_comm]
      simpa [RCLike.star_def] using (RCLike.mul_conj ⟪u ξ, e y⟫_ℂ)
    change (⟪e y, u ξ⟫_ℂ * ⟪u ξ, e y⟫_ℂ).re = _
    rw [hmul, Complex.ofReal_re]
    change ‖⟪(c : ℂ) • e ξ.1, e y⟫_ℂ‖ ^ 2 = _
    rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc_pos, mul_pow]
    have hc_sq : c ^ 2 = (volume.real Ω)⁻¹ := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hvol_pos.le]
    rw [hc_sq]
    have hin : ⟪e ξ.1, e y⟫_ℂ = ∫ x in Ω, exponentialCharacter (y - ξ.1) x :=
      inner_toLp_exponentialCharacter hΩ_fin ξ.1 y
    rw [hin]
    have hconj_int : ∫ x in Ω, exponentialCharacter (y - ξ.1) x =
        star (∫ x in Ω, exponentialCharacter (ξ.1 - y) x) := by
      change ∫ x in Ω, exponentialCharacter (y - ξ.1) x =
        (starRingEnd ℂ) (∫ x in Ω, exponentialCharacter (ξ.1 - y) x)
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change exponentialCharacter (y - ξ.1) x = star (exponentialCharacter (ξ.1 - y) x)
      rw [conj_exponentialCharacter]
      congr 1
      abel
    rw [hconj_int, norm_star]
  have hhasSum' : HasSum (fun ξ : Λ => (volume.real Ω)⁻¹ *
      ‖∫ x in Ω, exponentialCharacter (ξ.1 - y) x‖ ^ 2) (volume.real Ω) := by
    convert hhasSum using 1
    · ext ξ; exact (hterm ξ).symm
    · exact hnorm_ey.symm
  have hmul := hhasSum'.mul_left (volume.real Ω)
  have hsimp : (fun ξ : Λ => volume.real Ω * ((volume.real Ω)⁻¹ *
      ‖∫ x in Ω, exponentialCharacter (ξ.1 - y) x‖ ^ 2)) =
      fun ξ : Λ => ‖∫ x in Ω, exponentialCharacter (ξ.1 - y) x‖ ^ 2 := by
    ext ξ
    rw [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
  rw [hsimp, ← sq] at hmul
  exact hmul

/-- Gaussian-damped `L^2` bound for the Fourier transform of `1_Ω`. -/
lemma gaussian_integral_le {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_fin : volume Ω ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∫ η : Fin d → ℝ, Real.exp (-ε * ∑ i, (η i) ^ 2) *
        ‖∫ x in Ω, exponentialCharacter η x‖ ^ 2 ≤ volume.real Ω := by
  let Ψ : (Fin d → ℝ) → ℂ := fun η => ∫ x in Ω, exponentialCharacter η x
  let μ : Measure (Fin d → ℝ) := volume
  let ν : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := (volume.restrict Ω).prod (volume.restrict Ω)
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ_fin.lt_top⟩
  have : IsFiniteMeasure ν := inferInstance
  let f : (Fin d → ℝ) → ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ := fun η xy =>
    Complex.exp (-(ε : ℂ) * ∑ i, (η i : ℂ) ^ 2 +
      ∑ i, (2 * Real.pi * Complex.I * ((xy.1 i - xy.2 i : ℝ) : ℂ)) * (η i : ℂ))
  have hf_cont : Continuous (Function.uncurry f) := by
    dsimp [Function.uncurry, f]
    fun_prop
  have hf_norm : ∀ η xy, ‖f η xy‖ = Real.exp (-ε * ∑ i, (η i) ^ 2) := by
    intro η xy
    dsimp [f]
    have hexp : (-↑ε * ∑ i, (↑(η i) : ℂ) ^ 2 +
          ∑ i, 2 * ↑Real.pi * Complex.I * ↑(xy.1 i - xy.2 i) * ↑(η i)) =
        (((-ε * ∑ i, (η i) ^ 2 : ℝ) : ℂ) +
          ((∑ i, 2 * Real.pi * (xy.1 i - xy.2 i) * η i : ℝ) : ℂ) * Complex.I) := by
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
        Complex.ofReal_ofNat, Complex.ofReal_sub, Finset.sum_mul]
      ring
    rw [hexp, Complex.norm_exp]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hg_int : Integrable (fun η : Fin d → ℝ => Real.exp (-ε * ∑ i, (η i) ^ 2)) μ := by
    have hprod : (fun η : Fin d → ℝ => Real.exp (-ε * ∑ i, (η i) ^ 2)) =
        fun η => ∏ i : Fin d, Real.exp (-ε * (η i) ^ 2) := by
      ext η
      rw [← Real.exp_sum, Finset.mul_sum]
    rw [hprod]
    exact MeasureTheory.Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-ε * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq hε
  have hf_int : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hdom : Integrable (fun p : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        Real.exp (-ε * ∑ i, (p.1 i) ^ 2)) (μ.prod ν) :=
      hg_int.comp_fst ν
    refine hdom.mono hf_cont.aestronglyMeasurable ?_
    filter_upwards with ⟨η, xy⟩
    change ‖f η xy‖ ≤ ‖Real.exp (-ε * ∑ i, η i ^ 2)‖
    rw [hf_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hswap := integral_integral_swap hf_int
  have hlhs : (∫ η, ∫ xy, f η xy ∂ν ∂μ).re =
      ∫ η : Fin d → ℝ, Real.exp (-ε * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2 := by
    have hinner : ∀ η : Fin d → ℝ,
        ∫ xy, f η xy ∂ν = (Real.exp (-ε * ∑ i, (η i) ^ 2) : ℂ) * (Ψ η * star (Ψ η)) := by
      intro η
      have hsplit : ∀ xy : (Fin d → ℝ) × (Fin d → ℝ),
          f η xy = (Real.exp (-ε * ∑ i, (η i) ^ 2) : ℂ) *
            (exponentialCharacter η xy.1 * star (exponentialCharacter η xy.2)) := by
        intro ⟨x, y⟩
        rw [conj_exponentialCharacter]
        dsimp [f, exponentialCharacter]
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_pow,
          Complex.ofReal_sub, Finset.mul_sum]
        simp_rw [mul_sub, sub_mul, sub_eq_add_neg]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsplit, integral_const_mul]
      congr 1
      dsimp [ν, Ψ]
      have hpm := integral_prod_mul (μ := volume.restrict Ω) (ν := volume.restrict Ω)
        (exponentialCharacter η) (fun y => (starRingEnd ℂ) (exponentialCharacter η y))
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
  have hrhs : (∫ xy, ∫ η, f η xy ∂μ ∂ν).re ≤ volume.real Ω := by
    have hinner : ∀ xy : (Fin d → ℝ) × (Fin d → ℝ),
        ∫ η, f η xy ∂μ =
          (((Real.pi / ε) ^ ((d : ℝ) / 2) *
            Real.exp (-(Real.pi ^ 2 / ε) * ∑ i, (xy.1 i - xy.2 i) ^ 2) : ℝ) : ℂ) := by
      intro ⟨x, y⟩
      have hεc : (0 : ℝ) < (ε : ℂ).re := by simpa using hε
      have hg := GaussianFourier.integral_cexp_neg_mul_sum_add hεc
        (fun i : Fin d => 2 * Real.pi * Complex.I * ((x i - y i : ℝ) : ℂ))
      dsimp [f, μ] at hg ⊢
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
      rw [hpow, hexp, ← Complex.ofReal_mul]
    simp_rw [hinner, integral_complex_ofReal, Complex.ofReal_re]
    let C : ℝ := (Real.pi / ε) ^ ((d : ℝ) / 2)
    let K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y =>
      C * Real.exp (-(Real.pi ^ 2 / ε) * ∑ i, (x i - y i) ^ 2)
    change ∫ xy : (Fin d → ℝ) × (Fin d → ℝ), K xy.1 xy.2 ∂ν ≤ volume.real Ω
    have hK_cont : Continuous (Function.uncurry K) := by
      dsimp [Function.uncurry, K]
      fun_prop
    have hK_nonneg : ∀ x y, 0 ≤ K x y := fun x y => by dsimp [K, C]; positivity
    have hK_leC : ∀ x y, K x y ≤ C := fun x y => by
      dsimp [K]
      have hexp : Real.exp (-(Real.pi ^ 2 / ε) * ∑ i, (x i - y i) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hsum : 0 ≤ ∑ i : Fin d, (x i - y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hcoef : 0 ≤ Real.pi ^ 2 / ε := by positivity
        nlinarith
      exact mul_le_of_le_one_right (by dsimp [C]; positivity) hexp
    have hK_int : Integrable (Function.uncurry K) ν := by
      refine (integrable_const C).mono hK_cont.aestronglyMeasurable ?_
      filter_upwards with ⟨x, y⟩
      change ‖K x y‖ ≤ ‖C‖
      rw [Real.norm_of_nonneg (hK_nonneg x y), Real.norm_of_nonneg (by dsimp [C]; positivity)]
      exact hK_leC x y
    change ∫ z : (Fin d → ℝ) × (Fin d → ℝ), Function.uncurry K z ∂(volume.restrict Ω).prod (volume.restrict Ω) ≤
      volume.real Ω
    rw [integral_prod _ hK_int]
    have hinner_le : ∀ x : Fin d → ℝ, (∫ y in Ω, K x y) ≤ 1 := by
      intro x
      have hKy_int : Integrable (K x) volume := by
        have hsub : (fun y : Fin d → ℝ => K x y) =
            (fun u : Fin d → ℝ => C * ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / ε) * (u i) ^ 2)) ∘
              (fun y => x - y) := by
          ext y
          dsimp [K]
          congr 1
          simp_rw [Finset.mul_sum, ← Real.exp_sum]
        change Integrable (fun y => K x y) volume
        rw [hsub]
        have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) x
        rw [hmp.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding]
        refine Integrable.const_mul ?_ C
        exact MeasureTheory.Integrable.fintype_prod
          (f := fun _ (t : ℝ) => Real.exp (-(Real.pi ^ 2 / ε) * t ^ 2))
          fun _ => integrable_exp_neg_mul_sq (by positivity)
      have hset_le := setIntegral_le_integral (s := Ω) hKy_int
        (ae_of_all _ fun y => hK_nonneg x y)
      refine hset_le.trans_eq ?_
      have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) x
      have hch : (∫ y : Fin d → ℝ, K x y) =
          C * ∫ u : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / ε) * (u i) ^ 2) := by
        have h1 : (fun y : Fin d → ℝ => K x y) =
            (fun u : Fin d → ℝ => C * ∏ i : Fin d, Real.exp (-(Real.pi ^ 2 / ε) * (u i) ^ 2)) ∘
              (fun y => x - y) := by
          ext y
          dsimp [K]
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
    have hint_one : Integrable (fun _ : Fin d → ℝ => (1 : ℝ)) (volume.restrict Ω) :=
      integrable_const 1
    have hint_left : Integrable (fun x : Fin d → ℝ => ∫ y in Ω, K x y) (volume.restrict Ω) :=
      hK_int.integral_prod_left
    calc ∫ x in Ω, ∫ y in Ω, K x y
        ≤ ∫ _x in Ω, (1 : ℝ) := integral_mono hint_left hint_one hinner_le
      _ = volume.real Ω := by
          simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
            measureReal_def]
  rw [← hlhs, hswap]
  exact hrhs

/-- Full `L^2` bound for the Fourier transform of `1_Ω`. -/
lemma lintegral_norm_sq_fourier_le {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_fin : volume Ω ≠ ⊤) :
    ∫⁻ η : Fin d → ℝ, ENNReal.ofReal (‖∫ x in Ω, exponentialCharacter η x‖ ^ 2) ≤
      ENNReal.ofReal (volume.real Ω) := by
  let Ψ : (Fin d → ℝ) → ℂ := fun η => ∫ x in Ω, exponentialCharacter η x
  let g : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun k η =>
    ENNReal.ofReal (Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2)
  have hg_meas : ∀ k, Measurable (g k) := by
    intro k
    dsimp [g, Ψ]
    refine Measurable.ennreal_ofReal (Measurable.mul (by fun_prop) ?_)
    have hcont : Continuous (fun η : Fin d → ℝ => ‖∫ x in Ω, exponentialCharacter η x‖ ^ 2) := by
      refine Continuous.pow (Continuous.norm ?_) 2
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro η; exact (continuous_exponentialCharacter η).aestronglyMeasurable
      · intro η; exact ae_of_all _ fun x => by simp [norm_exponentialCharacter]
      · exact integrableOn_const hΩ_fin
      · refine ae_of_all _ fun x => ?_
        unfold exponentialCharacter
        fun_prop
    exact hcont.measurable
  have hg_mono : Monotone g := by
    intro a b hab η
    dsimp [g]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    apply Real.exp_le_exp.mpr
    have hsum : 0 ≤ ∑ i : Fin d, (η i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le ha1 (by exact_mod_cast Nat.add_le_add_right hab 1)
    nlinarith
  have hsup : ∀ η : Fin d → ℝ,
      (⨆ k : ℕ, g k η) = ENNReal.ofReal (‖Ψ η‖ ^ 2) := by
    intro η
    have htend : Tendsto (fun k : ℕ => g k η) atTop (nhds (ENNReal.ofReal (‖Ψ η‖ ^ 2))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2) atTop (nhds 0) := by
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (hinv.neg).mul_const (∑ i, (η i) ^ 2)
      simpa using ((Real.continuous_exp.continuousAt.tendsto.comp h1).mul_const (‖Ψ η‖ ^ 2))
    have hmono_η : Monotone (fun k => g k η) := fun a b hab => hg_mono hab η
    exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono_η ⟨ENNReal.ofReal (‖Ψ η‖ ^ 2),
      fun y hy => by
        rcases hy with ⟨k, rfl⟩
        dsimp [g]
        refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) ?_)
        rw [Real.exp_le_one_iff]
        have hsum : 0 ≤ ∑ i : Fin d, (η i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hpos : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
        nlinarith⟩) htend
  calc ∫⁻ η : Fin d → ℝ, ENNReal.ofReal (‖Ψ η‖ ^ 2)
      = ∫⁻ η : Fin d → ℝ, ⨆ k : ℕ, g k η := by simp_rw [hsup]
    _ = ⨆ k : ℕ, ∫⁻ η : Fin d → ℝ, g k η := lintegral_iSup hg_meas hg_mono
    _ ≤ ENNReal.ofReal (volume.real Ω) := by
        refine iSup_le fun k => ?_
        have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hbd := gaussian_integral_le hΩ_fin hε
        have hnonneg : ∀ η : Fin d → ℝ,
            0 ≤ Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2) * ‖Ψ η‖ ^ 2 :=
          fun η => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · exact ENNReal.ofReal_le_ofReal hbd
        · have hcont_Ψ : Continuous Ψ := by
            dsimp [Ψ]
            refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
            · intro η; exact (continuous_exponentialCharacter η).aestronglyMeasurable
            · intro η; exact ae_of_all _ fun x => by simp [norm_exponentialCharacter]
            · exact integrableOn_const hΩ_fin
            · refine ae_of_all _ fun x => ?_
              unfold exponentialCharacter
              fun_prop
          have hΨ_bd : ∀ η, ‖Ψ η‖ ≤ volume.real Ω := by
            intro η
            have h1 : ‖∫ x in Ω, exponentialCharacter η x‖ ≤ ∫ x in Ω, ‖exponentialCharacter η x‖ :=
              norm_integral_le_integral_norm _
            refine h1.trans ?_
            simp_rw [norm_exponentialCharacter]
            simp [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
              measureReal_def]
          have hexp_int : Integrable (fun η : Fin d → ℝ =>
              Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2)) volume := by
            have hprod : (fun η : Fin d → ℝ =>
                Real.exp (-(1 / ((k : ℝ) + 1)) * ∑ i, (η i) ^ 2)) =
                fun η => ∏ i : Fin d, Real.exp (-(1 / ((k : ℝ) + 1)) * (η i) ^ 2) := by
              ext η
              simp_rw [← Real.exp_sum]
              congr 1
              rw [Finset.mul_sum]
            rw [hprod]
            exact MeasureTheory.Integrable.fintype_prod
              (f := fun _ (t : ℝ) => Real.exp (-(1 / ((k : ℝ) + 1)) * t ^ 2))
              fun _ => integrable_exp_neg_mul_sq hε
          refine (hexp_int.mul_const ((volume.real Ω) ^ 2)).mono ?_ ?_
          · exact ((Continuous.mul (by fun_prop) (hcont_Ψ.norm.pow 2)).aestronglyMeasurable)
          · filter_upwards with η
            rw [Real.norm_of_nonneg (hnonneg η), Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hΨ_bd η) 2) (Real.exp_pos _).le
        · exact ae_of_all _ hnonneg

end OMA.SpectralSetProductR2H2

section MainSolution
open MeasureTheory SpectralSetProduct Set Filter
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate

theorem OMA.solution : OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2.H2 := by
  classical
  intro n m hn hm A B hAint hBbd hBm Λ ⟨_, hΩpos, hΩfin, horth, hspan⟩
  have hAm : MeasurableSet (A : Set (Fin n → ℝ)) := A.isCompact.isClosed.measurableSet
  have hAbd : Bornology.IsBounded (A : Set (Fin n → ℝ)) := A.isCompact.isBounded
  have hApos : 0 < volume (A : Set (Fin n → ℝ)) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hAint) (measure_mono interior_subset)
  have hAfin : volume (A : Set (Fin n → ℝ)) ≠ ⊤ := hAbd.measure_lt_top.ne
  have hBfin : volume B ≠ ⊤ := hBbd.measure_lt_top.ne
  have hΩvol : volume (productSet (A : Set (Fin n → ℝ)) B) =
      volume (A : Set (Fin n → ℝ)) * volume B := OMA.SpectralSetProductR2H2.volume_productSet hAm hBm
  have hBpos : 0 < volume B := by
    by_contra h0
    have hB0 : volume B = 0 := le_antisymm (le_of_not_gt h0) bot_le
    rw [hB0, mul_zero] at hΩvol
    exact hΩpos.ne' hΩvol
  have hAreal : 0 < volume.real (A : Set (Fin n → ℝ)) := ENNReal.toReal_pos hApos.ne' hAfin
  have hBreal : 0 < volume.real B := ENNReal.toReal_pos hBpos.ne' hBfin
  refine ⟨hAreal, hBreal, ?_⟩
  let Ω := productSet (A : Set (Fin n → ℝ)) B
  have hΩmeas : MeasurableSet Ω := OMA.SpectralSetProductR2H2.measurableSet_productSet hAm hBm
  have hΩbdd : Bornology.IsBounded Ω := OMA.SpectralSetProductR2H2.isBounded_productSet hAbd hBbd
  have hΩreal : volume.real Ω = volume.real (A : Set (Fin n → ℝ)) * volume.real B := by
    simp only [Ω, measureReal_def, hΩvol, ENNReal.toReal_mul]
  have hΩreal_pos : 0 < volume.real Ω := by rw [hΩreal]; positivity
  obtain ⟨δ, hδ, hsep⟩ := OMA.SpectralSetProductR2H2.spectrum_separated hΩmeas hΩbdd hΩpos hΩfin horth
  have hΛ_cnt : Λ.Countable := OMA.SpectralSetProductR2H2.countable_of_separated hδ hsep
  have : Countable Λ := hΛ_cnt.to_subtype
  let Ψ : (Fin (n + m) → ℝ) → ℂ := fun η => ∫ x in Ω, exponentialCharacter η x
  let F : (Fin (n + m) → ℝ) → ℝ≥0∞ := fun η => ENNReal.ofReal (‖Ψ η‖ ^ 2)
  have hF_meas : Measurable F := by
    dsimp [F, Ψ]
    refine Measurable.ennreal_ofReal (Continuous.measurable (Continuous.pow (Continuous.norm ?_) 2))
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro η; exact (continuous_exponentialCharacter η).aestronglyMeasurable
    · intro η; exact ae_of_all _ fun x => by simp [norm_exponentialCharacter]
    · exact integrableOn_const hΩfin
    · refine ae_of_all _ fun x => ?_
      unfold exponentialCharacter
      fun_prop
  have hF_int : ∫⁻ η, F η ≤ ENNReal.ofReal (volume.real Ω) :=
    OMA.SpectralSetProductR2H2.lintegral_norm_sq_fourier_le hΩfin
  have hF_ne_top : ∫⁻ η, F η ≠ ⊤ := (lt_of_le_of_lt hF_int ENNReal.ofReal_lt_top).ne
  intro k hk
  let d := n + m
  let Cδ : ℝ := (2 / δ) ^ d
  have hCδ : 0 < Cδ := by positivity
  let tol : ℝ := (volume.real Ω) ^ 2 / (2 * ((k : ℝ) + 1) * Cδ)
  have htol : 0 < tol := by positivity
  let box_k : ℕ → Set (Fin d → ℝ) := fun r => Set.pi Set.univ fun _ => Set.Icc (-(r : ℝ)) (r : ℝ)
  have hbox_meas : ∀ r, MeasurableSet (box_k r) := fun r =>
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbox_mono : Monotone box_k := by
    intro a b hab η hη i hi
    have h1 := hη i hi
    simp only [Set.mem_Icc] at h1 ⊢
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact ⟨by linarith, by linarith⟩
  have hbox_union : (⋃ r : ℕ, box_k r) = Set.univ := by
    ext η
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨r, hr⟩ := exists_nat_ge ‖η‖
    refine ⟨r, fun i _ => ?_⟩
    have hi : |η i| ≤ (r : ℝ) := by
      have := norm_le_pi_norm η i
      rw [Real.norm_eq_abs] at this
      exact this.trans hr
    exact abs_le.mp hi
  have hsup_int : (⨆ r : ℕ, ∫⁻ η in box_k r, F η) = ∫⁻ η, F η := by
    have heq : ∀ η, (⨆ r : ℕ, (box_k r).indicator F η) = F η := by
      intro η
      have hmem : η ∈ ⋃ r : ℕ, box_k r := hbox_union.symm ▸ Set.mem_univ η
      obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp hmem
      apply le_antisymm
      · exact iSup_le fun r => Set.indicator_le_self _ _ _
      · exact le_iSup_of_le r₀ (by rw [Set.indicator_of_mem hr₀])
    have hmono_ind : Monotone (fun r => (box_k r).indicator F) := by
      intro a b hab η
      exact Set.indicator_le_indicator_of_subset (hbox_mono hab) (fun _ => bot_le) η
    have hmeas_ind : ∀ r, Measurable ((box_k r).indicator F) := fun r =>
      hF_meas.indicator (hbox_meas r)
    calc (⨆ r : ℕ, ∫⁻ η in box_k r, F η)
        = ⨆ r : ℕ, ∫⁻ η, (box_k r).indicator F η := by
          congr 1; ext r; rw [lintegral_indicator (hbox_meas r)]
      _ = ∫⁻ η, ⨆ r : ℕ, (box_k r).indicator F η := (lintegral_iSup hmeas_ind hmono_ind).symm
      _ = ∫⁻ η, F η := by simp_rw [heq]; rfl
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, ∫⁻ η in (box_k r₀)ᶜ, F η ≤ ENNReal.ofReal tol := by
    by_cases hzero : ∫⁻ η, F η = 0
    · exact ⟨0, le_trans (setLIntegral_le_lintegral _ _) (by rw [hzero]; exact bot_le)⟩
    · have htol_pos : 0 < ENNReal.ofReal tol := ENNReal.ofReal_pos.mpr htol
      have hlt : (∫⁻ η, F η) - ENNReal.ofReal tol < ∫⁻ η, F η :=
        ENNReal.sub_lt_self hF_ne_top hzero htol_pos.ne'
      rw [← hsup_int] at hlt
      obtain ⟨r₀, hr₀⟩ := lt_iSup_iff.mp hlt
      refine ⟨r₀, ?_⟩
      have hsplit := lintegral_add_compl (μ := volume) F (hbox_meas r₀)
      have hfin_box : ∫⁻ η in box_k r₀, F η ≠ ⊤ :=
        (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hF_ne_top.lt_top).ne
      rw [hsup_int] at hr₀
      have hhle : ∫⁻ η, F η ≤ (∫⁻ η in box_k r₀, F η) + ENNReal.ofReal tol :=
        tsub_le_iff_right.mp hr₀.le
      rw [← hsplit] at hhle
      exact ENNReal.le_of_add_le_add_left hfin_box hhle
  let h : ℝ := r₀
  have hh0 : 0 ≤ h := Nat.cast_nonneg r₀
  have htend_cube : Tendsto (fun R : ℕ => ((R : ℝ) - 2 * h) ^ d / (R : ℝ) ^ d) atTop (𝓝 1) := by
    have hsub : Tendsto (fun R : ℕ => (1 : ℝ) - 2 * h / (R : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub
    have hpow := hsub.pow d
    rw [one_pow] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← div_pow]
    congr 1
    field_simp
  have h1_lt : 1 - 1 / (2 * ((k : ℝ) + 1)) < 1 := by
    have : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend_cube.eventually (Ioi_mem_nhds h1_lt))
  let T : ℕ := max T₀ (max (Nat.ceil (2 * h) + 1) (Nat.ceil δ + 1))
  refine ⟨T, fun R hR => ?_⟩
  have hR_T0 : T₀ ≤ R := le_trans (le_max_left _ _) hR
  have hR_h : 2 * h + 1 ≤ (R : ℝ) := by
    have h1 : Nat.ceil (2 * h) + 1 ≤ R :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
    have h2 : 2 * h ≤ (Nat.ceil (2 * h) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (2 * h) + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hR_δ : δ ≤ (R : ℝ) := by
    have h1 : Nat.ceil δ + 1 ≤ R :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
    have h2 : δ ≤ (Nat.ceil δ : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil δ : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : Nat.ceil δ ≤ R)
    linarith
  have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le hδ hR_δ
  let Q_R : Set (Fin d → ℝ) := {u | ∀ i, |u i| ≤ (R : ℝ) / 2}
  have hQ_R_eq : Q_R = {u : Fin d → ℝ | ∀ i, -(R : ℝ) / 2 ≤ u i ∧ u i ≤ -(R : ℝ) / 2 + (R : ℝ)} := by
    ext u
    simp only [Q_R, Set.mem_ofPred_eq, abs_le]
    refine forall_congr' fun i => ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
  have hQ_R_fin : (Λ ∩ Q_R).Finite := by
    rw [hQ_R_eq]
    exact (OMA.SpectralSetProductR2H2.separated_box_finite_ncard hδ hsep
      (fun _ => -(R : ℝ) / 2) hR_pos.le).1
  let J : Finset (Fin d → ℝ) := hQ_R_fin.toFinset
  refine ⟨J, fun u hu => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset] at hu
    exact hu
  · let Q' : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-((R : ℝ) / 2 - h)) ((R : ℝ) / 2 - h)
    have hQ'_meas : MeasurableSet Q' := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hQ'_vol : volume Q' = ENNReal.ofReal (((R : ℝ) - 2 * h) ^ d) := by
      dsimp [Q']
      rw [MeasureTheory.volume_pi_pi]
      have hterm : volume (Set.Icc (-((R : ℝ) / 2 - h)) ((R : ℝ) / 2 - h)) =
          ENNReal.ofReal ((R : ℝ) - 2 * h) := by
        rw [Real.volume_Icc]
        congr 1
        ring
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnn : 0 ≤ (R : ℝ) - 2 * h := by linarith
      clear hterm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, pow_succ, ih, ← ENNReal.ofReal_mul (by positivity)]
    have hcube_ineq : (1 - 1 / (2 * ((k : ℝ) + 1))) * (R : ℝ) ^ d ≤ ((R : ℝ) - 2 * h) ^ d := by
      have hgt := hT₀ R hR_T0
      have hRd_pos : 0 < (R : ℝ) ^ d := pow_pos hR_pos d
      exact (lt_div_iff₀ hRd_pos).mp hgt |>.le
    have hParseval_eq : ∀ y : Fin d → ℝ,
        ENNReal.ofReal ((volume.real Ω) ^ 2) = ∑' ξ : Λ, F (ξ.1 - y) := by
      intro y
      have hhs := OMA.SpectralSetProductR2H2.parseval_exponentialCharacter hΩpos hΩfin horth hspan y
      rw [← hhs.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hhs.summable
    have hInt_lhs : ENNReal.ofReal ((volume.real Ω) ^ 2) * volume Q' =
        ∑' ξ : Λ, ∫⁻ y in Q', F (ξ.1 - y) := by
      calc ENNReal.ofReal ((volume.real Ω) ^ 2) * volume Q'
          = ∫⁻ _y in Q', ENNReal.ofReal ((volume.real Ω) ^ 2) := by
            rw [setLIntegral_const]
        _ = ∫⁻ y in Q', ∑' ξ : Λ, F (ξ.1 - y) := by
            refine setLIntegral_congr_fun hQ'_meas (fun y _ => hParseval_eq y)
        _ = ∑' ξ : Λ, ∫⁻ y in Q', F (ξ.1 - y) := by
            refine lintegral_tsum fun ξ => ?_
            exact (hF_meas.comp (measurable_const.sub measurable_id)).aemeasurable
    let p_in : Λ → Prop := fun ξ => ξ.1 ∈ J
    have hsplit_sum : (∑' ξ : Λ, ∫⁻ y in Q', F (ξ.1 - y)) =
        (∑' ξ : Λ, if p_in ξ then ∫⁻ y in Q', F (ξ.1 - y) else 0) +
        (∑' ξ : Λ, if ¬ p_in ξ then ∫⁻ y in Q', F (ξ.1 - y) else 0) := by
      rw [← ENNReal.tsum_add]
      congr 1; ext ξ
      by_cases hp : p_in ξ <;> simp [hp]
    have hJ_bound : (∑' ξ : Λ, if p_in ξ then ∫⁻ y in Q', F (ξ.1 - y) else 0) ≤
        (J.card : ℝ≥0∞) * ENNReal.ofReal (volume.real Ω) := by
      have hterm : ∀ ξ : Λ, ∫⁻ y in Q', F (ξ.1 - y) ≤ ENNReal.ofReal (volume.real Ω) := by
        intro ξ
        calc ∫⁻ y in Q', F (ξ.1 - y)
            ≤ ∫⁻ y, F (ξ.1 - y) := setLIntegral_le_lintegral _ _
          _ = ∫⁻ η, F η := by
              have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) ξ.1
              exact hmp.lintegral_comp_emb (Homeomorph.subLeft ξ.1).measurableEmbedding F
          _ ≤ ENNReal.ofReal (volume.real Ω) := hF_int
      let J_sub : Finset Λ := J.subtype (· ∈ Λ)
      have hsupp : (∑' ξ : Λ, if p_in ξ then ∫⁻ y in Q', F (ξ.1 - y) else 0) =
          ∑ ξ ∈ J_sub, ∫⁻ y in Q', F (ξ.1 - y) := by
        rw [tsum_eq_sum (s := J_sub)]
        · refine Finset.sum_congr rfl fun ξ hξ => ?_
          rw [Finset.mem_subtype] at hξ
          simp [p_in, hξ]
        · intro ξ hξ
          rw [Finset.mem_subtype] at hξ
          simp [p_in, hξ]
      have hcard_le : J_sub.card ≤ J.card :=
        Finset.card_le_card_of_injOn (fun x => x.1)
          (fun x hx => Finset.mem_subtype.mp hx)
          (fun _ _ _ _ h => Subtype.ext h)
      rw [hsupp]
      calc ∑ ξ ∈ J_sub, ∫⁻ y in Q', F (ξ.1 - y)
          ≤ ∑ _ξ ∈ J_sub, ENNReal.ofReal (volume.real Ω) :=
            Finset.sum_le_sum fun ξ _ => hterm ξ
        _ = (J_sub.card : ℝ≥0∞) * ENNReal.ofReal (volume.real Ω) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (J.card : ℝ≥0∞) * ENNReal.ofReal (volume.real Ω) := by
            gcongr
    have hTail_bound : (∑' ξ : Λ, if ¬ p_in ξ then ∫⁻ y in Q', F (ξ.1 - y) else 0) ≤
        ENNReal.ofReal ((volume.real Ω) ^ 2 / (2 * ((k : ℝ) + 1)) * (R : ℝ) ^ d) := by
      have hrewrite : ∀ ξ : Λ,
          (if ¬ p_in ξ then ∫⁻ y in Q', F (ξ.1 - y) else 0) =
            ∫⁻ η, (if ¬ p_in ξ ∧ ξ.1 - η ∈ Q' then (1 : ℝ≥0∞) else 0) * F η := by
        intro ξ
        by_cases hp : p_in ξ
        · simp [hp]
        · rw [if_pos hp, ← lintegral_indicator hQ'_meas]
          have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) ξ.1
          calc ∫⁻ y, Q'.indicator (fun y => F (ξ.1 - y)) y
              = ∫⁻ y, (if y ∈ Q' then F (ξ.1 - y) else 0) := rfl
            _ = ∫⁻ η, (if ξ.1 - η ∈ Q' then F (ξ.1 - (ξ.1 - η)) else 0) := by
                exact (hmp.lintegral_comp_emb (Homeomorph.subLeft ξ.1).measurableEmbedding
                  (fun y => if y ∈ Q' then F (ξ.1 - y) else 0)).symm
            _ = ∫⁻ η, (if ¬ p_in ξ ∧ ξ.1 - η ∈ Q' then (1 : ℝ≥0∞) else 0) * F η := by
                congr 1; ext η
                simp only [sub_sub_cancel, hp, not_false_eq_true, true_and]
                split_ifs <;> simp
      simp_rw [hrewrite]
      rw [← lintegral_tsum (fun ξ => by
        refine Measurable.aemeasurable (Measurable.mul ?_ hF_meas)
        by_cases hp : p_in ξ
        · simp [hp]
        · simp only [hp, not_false_eq_true, true_and]
          exact Measurable.ite ((measurable_const.sub measurable_id) hQ'_meas)
            measurable_const measurable_const)]
      have hpt : ∀ η : Fin d → ℝ,
          (∑' ξ : Λ, (if ¬ p_in ξ ∧ ξ.1 - η ∈ Q' then (1 : ℝ≥0∞) else 0) * F η) ≤
            (box_k r₀)ᶜ.indicator (fun η => ENNReal.ofReal (Cδ * (R : ℝ) ^ d) * F η) η := by
        intro η
        rw [ENNReal.tsum_mul_right]
        by_cases hη : η ∈ box_k r₀
        · have hzero : (∑' ξ : Λ,
              if ¬ p_in ξ ∧ ξ.1 - η ∈ Q' then (1 : ℝ≥0∞) else 0) = 0 := by
            rw [ENNReal.tsum_eq_zero]
            intro ξ
            by_cases hcond : ¬ p_in ξ ∧ ξ.1 - η ∈ Q'
            · exfalso
              have hQ_mem : ξ.1 ∈ Q_R := by
                intro i
                have h1 := Set.mem_Icc.mp (hcond.2 i (Set.mem_univ i))
                have h2 := Set.mem_Icc.mp (hη i (Set.mem_univ i))
                have hsub : ξ.1 i = (ξ.1 - η) i + η i := by simp
                rw [hsub]
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              have hJ_mem : p_in ξ := by
                dsimp [p_in, J]
                rw [Set.Finite.mem_toFinset]
                exact ⟨ξ.2, hQ_mem⟩
              exact hcond.1 hJ_mem
            · simp [hcond]
          rw [hzero, zero_mul]
          exact bot_le
        · have hnot_mem : η ∈ (box_k r₀)ᶜ := hη
          rw [Set.indicator_of_mem hnot_mem]
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          let a : Fin d → ℝ := fun i => η i - (R : ℝ) / 2 + h
          let R' : ℝ := (R : ℝ) - 2 * h
          have hR'0 : 0 ≤ R' := by dsimp [R']; linarith
          have hbox_bd := OMA.SpectralSetProductR2H2.separated_box_finite_ncard hδ hsep a hR'0
          let S : Set Λ := {ξ | ¬ p_in ξ ∧ ξ.1 - η ∈ Q'}
          have hS_sub : Subtype.val '' S ⊆
              Λ ∩ {u : Fin d → ℝ | ∀ i, a i ≤ u i ∧ u i ≤ a i + R'} := by
            rintro u ⟨ξ, hξS, rfl⟩
            refine ⟨ξ.2, fun i => ?_⟩
            have h1 := hξS.2 i (Set.mem_univ i)
            simp only [Set.mem_Icc] at h1
            change -(R / 2 - h) ≤ ξ.1 i - η i ∧ ξ.1 i - η i ≤ R / 2 - h at h1
            dsimp [a, R']
            constructor <;> linarith
          have hS_fin : S.Finite :=
            Set.Finite.of_finite_image (hbox_bd.1.subset hS_sub) Subtype.val_injective.injOn
          have hS_card : hS_fin.toFinset.card ≤ (Nat.floor (R' / δ) + 1) ^ d := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
              ← Set.ncard_image_of_injective S Subtype.val_injective]
            exact (Set.ncard_le_ncard hS_sub hbox_bd.1).trans hbox_bd.2
          have hC_bound : ((Nat.floor (R' / δ) + 1 : ℕ) : ℝ) ≤ (2 / δ) * (R : ℝ) := by
            have hfl : (Nat.floor (R' / δ) : ℝ) ≤ R' / δ := Nat.floor_le (div_nonneg hR'0 hδ.le)
            have hR'R : R' ≤ (R : ℝ) := by dsimp [R']; linarith
            have h1 : R' / δ ≤ (R : ℝ) / δ := div_le_div_of_nonneg_right hR'R hδ.le
            have h2 : (1 : ℝ) ≤ (R : ℝ) / δ := (one_le_div hδ).mpr hR_δ
            have h2R : (2 / δ) * (R : ℝ) = (R : ℝ) / δ + (R : ℝ) / δ := by ring
            push_cast
            linarith
          have hPow_bound : ((Nat.floor (R' / δ) + 1 : ℕ) ^ d : ℝ) ≤ Cδ * (R : ℝ) ^ d := by
            dsimp [Cδ]
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) hC_bound d
          have htsum_S : (∑' ξ : Λ,
              if ¬ p_in ξ ∧ ξ.1 - η ∈ Q' then (1 : ℝ≥0∞) else 0) = (hS_fin.toFinset.card : ℝ≥0∞) := by
            rw [tsum_eq_sum (s := hS_fin.toFinset) fun ξ hξ => by
              simp only [Set.Finite.mem_toFinset] at hξ
              exact if_neg hξ]
            have hsum_one : ∑ ξ ∈ hS_fin.toFinset,
                (if ¬ p_in ξ ∧ ξ.1 - η ∈ Q' then (1 : ℝ≥0∞) else 0) = ∑ _ξ ∈ hS_fin.toFinset, (1 : ℝ≥0∞) :=
              Finset.sum_congr rfl fun ξ hξ => by
                rw [Set.Finite.mem_toFinset] at hξ
                exact if_pos hξ
            rw [hsum_one, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [htsum_S]
          calc (hS_fin.toFinset.card : ℝ≥0∞)
              ≤ (((Nat.floor (R' / δ) + 1) ^ d : ℕ) : ℝ≥0∞) := by exact_mod_cast hS_card
            _ = ENNReal.ofReal ((((Nat.floor (R' / δ) + 1) ^ d : ℕ) : ℝ)) := by
                rw [ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (Cδ * (R : ℝ) ^ d) :=
                ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_pow] using hPow_bound)
      calc ∫⁻ η, ∑' ξ : Λ, (if ¬ p_in ξ ∧ ξ.1 - η ∈ Q' then (1 : ℝ≥0∞) else 0) * F η
          ≤ ∫⁻ η, (box_k r₀)ᶜ.indicator (fun η => ENNReal.ofReal (Cδ * (R : ℝ) ^ d) * F η) η :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (Cδ * (R : ℝ) ^ d) * ∫⁻ η in (box_k r₀)ᶜ, F η := by
            rw [lintegral_indicator (hbox_meas r₀).compl, lintegral_const_mul _ hF_meas]
        _ ≤ ENNReal.ofReal (Cδ * (R : ℝ) ^ d) * ENNReal.ofReal tol :=
            mul_le_mul_of_nonneg_left hr₀ bot_le
        _ = ENNReal.ofReal ((volume.real Ω) ^ 2 / (2 * ((k : ℝ) + 1)) * (R : ℝ) ^ d) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [tol]
            field_simp
    have hcomb : ENNReal.ofReal ((volume.real Ω) ^ 2) * ENNReal.ofReal (((R : ℝ) - 2 * h) ^ d) ≤
        (J.card : ℝ≥0∞) * ENNReal.ofReal (volume.real Ω) +
        ENNReal.ofReal ((volume.real Ω) ^ 2 / (2 * ((k : ℝ) + 1)) * (R : ℝ) ^ d) := by
      rw [← hQ'_vol, hInt_lhs, hsplit_sum]
      exact add_le_add hJ_bound hTail_bound
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hΩreal_pos.le) (by positivity)] at hcomb
    have hreal_ineq : (volume.real Ω) ^ 2 * ((R : ℝ) - 2 * h) ^ d ≤
        (J.card : ℝ) * volume.real Ω + (volume.real Ω) ^ 2 / (2 * ((k : ℝ) + 1)) * (R : ℝ) ^ d :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
    have hstep1 : (volume.real Ω) ^ 2 * ((1 - 1 / (2 * ((k : ℝ) + 1))) * (R : ℝ) ^ d) ≤
        (volume.real Ω) ^ 2 * ((R : ℝ) - 2 * h) ^ d :=
      mul_le_mul_of_nonneg_left hcube_ineq (sq_nonneg _)
    have hstep2 := hstep1.trans hreal_ineq
    have hstep3 : (volume.real Ω) ^ 2 * ((k : ℝ) / ((k : ℝ) + 1)) * (R : ℝ) ^ d ≤
        (J.card : ℝ) * volume.real Ω := by
      have hdiff : (volume.real Ω) ^ 2 * ((k : ℝ) / ((k : ℝ) + 1)) * (R : ℝ) ^ d =
          (volume.real Ω) ^ 2 * ((1 - 1 / (2 * ((k : ℝ) + 1))) * (R : ℝ) ^ d) -
            (volume.real Ω) ^ 2 / (2 * ((k : ℝ) + 1)) * (R : ℝ) ^ d := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    have hstep4 : (volume.real Ω) * ((k : ℝ) / ((k : ℝ) + 1)) * (R : ℝ) ^ d ≤ (J.card : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hΩreal_pos
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep5 := mul_le_mul_of_nonneg_left hstep4 hk1_pos.le
    dsimp [d] at hstep5
    have hfin : ((k : ℝ) + 1) * (volume.real Ω * ((k : ℝ) / ((k : ℝ) + 1)) * (R : ℝ) ^ (n + m)) =
        (k : ℝ) * volume.real Ω * (R : ℝ) ^ (n + m) := by
      field_simp
    rw [hfin, hΩreal] at hstep5
    linarith

end MainSolution
