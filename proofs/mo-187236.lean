import OMAStatements.S_mo_187236

-- Crux. For every characteristic zero nonarchimedean local field K,
-- continuous additive character ψ trivial on valuation < 1 but nontrivial
-- on valuation ≤ 1, additive Haar measure μ, a : K, and radii r s in the
-- value group with zero, if 0 < s ≤ r and valuation(a) * s^2 < 1,
-- the integral of ψ(a*x^2) over valuation(x) ≤ r equals its integral
-- over valuation(x) ≤ r and valuation(2*a*x)*s < 1.

open MeasureTheory ValuativeRel
open scoped ValuativeRel ComplexConjugate NNReal ENNReal
open OMA.S_mo_187236

namespace OMA.MO187236

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] [MeasurableSpace K] [BorelSpace K]

private local instance field_secondCountable : SecondCountableTopology K := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  open scoped Valued in
  letI : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  open scoped Valued in
  exact secondCountable_of_proper

def ball (r : ValueGroupWithZero K) : Set K := {x | valuation K x ≤ r}

lemma ball_compact (r : ValueGroupWithZero K) : IsCompact (ball r) :=
  IsNonarchimedeanLocalField.isCompact_closedBall K r

private local instance field_t2 : T2Space K := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : T0Space K := ValuedRing.separated
  infer_instance

lemma ball_meas (r : ValueGroupWithZero K) : MeasurableSet (ball r) :=
  by
    letI := IsTopologicalAddGroup.rightUniformSpace K
    letI := isUniformAddGroup_of_addCommGroup (G := K)
    obtain ⟨x, rfl⟩ := valuation_surjective r
    exact (show IsClosed (ball (valuation K x)) by
      simpa only [ball, ← (valuation K).restrict_le_iff, IsValuativeTopology.v_eq_valuation] using
        (Valued.isClosed_closedBall K ((Valued.v (R := K)).restrict x))).measurableSet

lemma ball_open {r : ValueGroupWithZero K} (hr : r ≠ 0) : IsOpen (ball r) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  obtain ⟨x, rfl⟩ := valuation_surjective r
  have hx : x ≠ 0 := by simpa using hr
  simpa only [ball, ← (valuation K).restrict_le_iff, IsValuativeTopology.v_eq_valuation] using
    (Valued.isOpen_closedBall K (r := (Valued.v (R := K)).restrict x) (by simpa using hx))

variable (μ : Measure K) [μ.IsAddHaarMeasure]

instance ball_finite (r : ValueGroupWithZero K) : IsFiniteMeasure (μ.restrict (ball r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (ball_compact r).measure_lt_top⟩

lemma ball_real_pos {r : ValueGroupWithZero K} (hr : r ≠ 0) : 0 < μ.real (ball r) := by
  exact ENNReal.toReal_pos ((ball_open hr).measure_pos μ ⟨0, by simp [ball]⟩).ne'
    (ball_compact r).measure_lt_top.ne

lemma ball_add {r : ValueGroupWithZero K} {x y : K} (hx : x ∈ ball r) (hy : y ∈ ball r) :
    x + y ∈ ball r :=
  ((valuation K).map_add x y).trans (max_le hx hy)

lemma translate_ball {r : ValueGroupWithZero K} {t : K} (ht : t ∈ ball r) (f : K → ℂ) :
    (∫ x in ball r, f (x + t) ∂μ) = ∫ x in ball r, f x ∂μ := by
  let e := MeasurableEquiv.addRight t
  have hm : MeasurePreserving e μ μ := ⟨e.measurable, map_add_right_eq_self μ t⟩
  have he : e ⁻¹' ball r = ball r := by
    ext x
    change x + t ∈ ball r ↔ x ∈ ball r
    refine ⟨fun hx => ?_, fun hx => ball_add hx ht⟩
    have hh : -t ∈ ball r := by simpa [ball] using ht
    simpa using ball_add hx hh
  have hh := hm.restrict_preimage (ball_meas r)
  rw [he] at hh
  exact hh.integral_comp e.measurableEmbedding f

variable (ψ : AddChar K Circle)

private lemma char_add (x y : K) : (ψ (x + y) : ℂ) = (ψ x : ℂ) * (ψ y : ℂ) := by
  rw [ψ.map_add_eq_mul, Circle.coe_mul]

private lemma char_one {x : K} (h : ψ x = 1) : (ψ x : ℂ) = 1 := by
  simpa using congrArg (fun z : Circle => (z : ℂ)) h

lemma int_linear {r : ValueGroupWithZero K} (d : K)
    (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) :
    (∫ x in ball r, (ψ (d * x) : ℂ) ∂μ) =
      if valuation K d * r < 1 then (μ.real (ball r) : ℂ) else 0 := by
  split_ifs with h
  · have H : (∫ x in ball r, (ψ (d * x) : ℂ) ∂μ) = ∫ _ in ball r, (1 : ℂ) ∂μ := by
      apply setIntegral_congr_fun (ball_meas r)
      intro x hx
      apply char_one ψ (hsmall _ _)
      rw [map_mul]
      exact (show valuation K d * valuation K x ≤ valuation K d * r by gcongr; exact hx).trans_lt h
    simpa [setIntegral_const, Complex.real_smul] using H
  · push_neg at h
    obtain ⟨z, hz, hψz⟩ := hnon
    have hd : d ≠ 0 := by
      intro hd
      simp [hd] at h
    let t := z / d
    have ht : t ∈ ball r := by
      change valuation K (z / d) ≤ r
      rw [map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr (by simpa using hd))]
      exact hz.trans (by simpa [mul_comm] using h)
    have he : d * t = z := by dsimp [t]; field_simp
    have H := translate_ball μ ht (fun x => (ψ (d * x) : ℂ))
    simp_rw [mul_add, char_add, he, integral_mul_const] at H
    have hz' : (ψ z : ℂ) ≠ 1 := by
      intro hz'
      exact hψz (Subtype.ext (by simpa using hz'))
    have HH : (∫ x in ball r, (ψ (d * x) : ℂ) ∂μ) * ((ψ z : ℂ) - 1) = 0 := by
      rw [mul_sub, mul_one, H, sub_self]
    exact (mul_eq_zero.mp HH).resolve_right (sub_ne_zero.mpr hz')

private lemma swap_ball_integral
    {r s : ValueGroupWithZero K} {f : K → K → ℂ}
    (hf : Measurable (fun p : K × K => f p.1 p.2)) (hb : ∀ x y, ‖f x y‖ ≤ 1) :
    (∫ x in ball r, ∫ y in ball s, f x y ∂μ ∂μ) =
      ∫ y in ball s, ∫ x in ball r, f x y ∂μ ∂μ := by
  have hi : Integrable (fun p : K × K => f p.1 p.2)
      ((μ.restrict (ball r)).prod (μ.restrict (ball s))) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => hb p.1 p.2)
  exact (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)

private lemma quad_expand (a x t : K) :
    (ψ (a * (x + t) ^ 2) : ℂ) =
      (ψ (a * x ^ 2) : ℂ) * (ψ (a * t ^ 2) : ℂ) * (ψ ((2 * a * x) * t) : ℂ) := by
  rw [show a * (x + t) ^ 2 = (a * x ^ 2 + a * t ^ 2) + (2 * a * x) * t by ring,
    char_add, char_add]

lemma localize (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) {a : K} {r s : ValueGroupWithZero K}
    (hs : s ≠ 0) (hsr : s ≤ r) (ha : valuation K a * s ^ 2 < 1)
    {T : Set K} (hT : MeasurableSet T)
    (hTe : ∀ x : K, x ∈ T ↔ valuation K (2 * a * x) * s < 1) :
    (∫ x in ball r, (ψ (a * x ^ 2) : ℂ) ∂μ) =
      ∫ x in ball r ∩ T, (ψ (a * x ^ 2) : ℂ) ∂μ := by
  have hc : Measurable (fun p : K × K => (ψ (a * (p.1 + p.2) ^ 2) : ℂ)) :=
    (continuous_subtype_val.comp hcont).measurable.comp (by fun_prop)
  have hk := swap_ball_integral μ (r := r) (s := s)
    (f := fun x y => (ψ (a * (x + y) ^ 2) : ℂ)) hc (fun _ _ => (Circle.norm_coe _).le)
  have hinner (x : K) : (∫ t in ball s, (ψ (a * (x + t) ^ 2) : ℂ) ∂μ) =
      (μ.real (ball s) : ℂ) * T.indicator (fun x => (ψ (a * x ^ 2) : ℂ)) x := by
    calc
      _ = ∫ t in ball s, (ψ (a * x ^ 2) : ℂ) * (ψ ((2 * a * x) * t) : ℂ) ∂μ := by
        apply setIntegral_congr_fun (ball_meas s)
        intro t ht
        have ht' : valuation K (a * t ^ 2) < 1 := by
          rw [map_mul, map_pow]
          exact (show valuation K a * valuation K t ^ 2 ≤ valuation K a * s ^ 2 by gcongr; exact ht).trans_lt ha
        change (ψ (a * (x + t) ^ 2) : ℂ) = _
        rw [quad_expand, char_one ψ (hsmall _ ht'), mul_one]
      _ = _ := by
        rw [integral_const_mul, int_linear μ ψ _ hsmall hnon]
        by_cases hx : x ∈ T
        · rw [if_pos ((hTe x).mp hx), Set.indicator_of_mem hx, mul_comm]
        · rw [if_neg (fun h => hx ((hTe x).mpr h)), Set.indicator_of_notMem hx, mul_zero, mul_zero]
  simp_rw [hinner, integral_const_mul, integral_indicator hT,
    Measure.restrict_restrict hT, Set.inter_comm T] at hk
  have hc' : (∫ t in ball s, ∫ x in ball r, (ψ (a * (x + t) ^ 2) : ℂ) ∂μ ∂μ) =
      (μ.real (ball s) : ℂ) * ∫ x in ball r, (ψ (a * x ^ 2) : ℂ) ∂μ := by
    calc
      _ = ∫ _ in ball s, (∫ x in ball r, (ψ (a * x ^ 2) : ℂ) ∂μ) ∂μ := by
        apply setIntegral_congr_fun (ball_meas s)
        intro t ht
        exact translate_ball μ (r := r) (show t ∈ ball r from (show valuation K t ≤ s from ht).trans hsr) (fun x => (ψ (a * x ^ 2) : ℂ))
      _ = _ := by rw [setIntegral_const, Complex.real_smul]
  rw [hc'] at hk
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ball_real_pos μ hs).ne') hk.symm

variable {π : K} (hπ : (valuation K).IsUniformizer π)

private lemma unit_val (z : 𝒪[K]ˣ) : valuation K (((z : 𝒪[K]) : K)) = 1 :=
  (Valuation.Integers.one_of_isUnit (Valuation.integer.integers (valuation K)) z.isUnit)

include hπ

private lemma uniformizer_irred :
    Irreducible (⟨π, hπ.val_lt_one.le⟩ : 𝒪[K]) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (Valuation.IsUniformizer.is_generator hπ)

private lemma val_two :
    valuation K (2 : K) = valuation K π ^ (cutoff (K := K) - 1) := by
  let P : 𝒪[K] := ⟨π, hπ.val_lt_one.le⟩
  have hP : Irreducible P := uniformizer_irred hπ
  have h2 : (2 : 𝒪[K]) ≠ 0 := by
    intro h
    have := congrArg (fun x : 𝒪[K] => (x : K)) h
    norm_num at this
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h2 hP
  have hc : cutoff (K := K) - 1 = k := by
    unfold cutoff
    rw [hu]
    simp [AddValuation.map_mul, AddValuation.map_pow,
      IsDiscreteValuationRing.addVal_eq_zero_of_unit, IsDiscreteValuationRing.addVal_uniformizer hP]
  rw [hc]
  have he := congrArg (fun x : 𝒪[K] => (x : K)) hu
  change (2 : K) = ((u : 𝒪[K]) : K) * π ^ k at he
  rw [he, map_mul, map_pow, unit_val, one_mul]

private lemma val_lt_iff_le_uniformizer (x : K) :
    valuation K x < 1 ↔ valuation K x ≤ valuation K π := by
  refine ⟨fun hx => ?_, fun hx => hx.trans_lt hπ.val_lt_one⟩
  let y : 𝒪[K] := ⟨x, hx.le⟩
  let P : 𝒪[K] := ⟨π, hπ.val_lt_one.le⟩
  have hm : y ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
    ((valuation K).mem_maximalIdeal_iff).mpr hx
  have hP : IsLocalRing.maximalIdeal 𝒪[K] = Ideal.span {P} :=
    Valuation.IsUniformizer.is_generator hπ
  rw [hP, Ideal.mem_span_singleton] at hm
  obtain ⟨k, hk⟩ := hm
  have he : x = π * (k : K) := congrArg (fun a : 𝒪[K] => (a : K)) hk
  rw [he, map_mul]
  calc
    _ ≤ valuation K π * 1 := by gcongr; exact k.property
    _ = _ := mul_one _

private lemma gaussian_ball (a : K) (m : ℕ) :
    gaussian ψ μ π m a =
      ∫ x in ball ((valuation K π ^ m)⁻¹), (ψ (a * x ^ 2) : ℂ) ∂μ := by
  unfold gaussian
  apply congrArg (fun S : Set K => ∫ x in S, (ψ (a * x ^ 2) : ℂ) ∂μ)
  ext x
  change valuation K (π ^ m * x) ≤ 1 ↔ valuation K x ≤ (valuation K π ^ m)⁻¹
  rw [map_mul, map_pow, mul_comm, ← le_div_iff₀ (pow_pos hπ.val_pos m), one_div]

private lemma stable_eval
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (n : ℕ) (z : 𝒪[K]ˣ)
    (m : ℕ) (hm : cutoff (K := K) + n ≤ m) :
    gaussian ψ μ π m (π ^ n * ((z : 𝒪[K]) : K)) =
      ∫ x in ball ((valuation K π ^ (cutoff (K := K) - 1 + n))⁻¹),
        (ψ ((π ^ n * ((z : 𝒪[K]) : K)) * x ^ 2) : ℂ) ∂μ := by
  let g := valuation K π
  let e := cutoff (K := K) - 1
  let a := π ^ n * ((z : 𝒪[K]) : K)
  have hg : 0 < g := hπ.val_pos
  have hg1 : g < 1 := hπ.val_lt_one
  have hga : valuation K a = g ^ n := by simp [a, g, unit_val]
  have hs (j : ℕ) : g ≤ (g ^ j)⁻¹ := by
    have he : (g ^ j) ≤ 1 := pow_le_one₀ hg.le hg1.le
    exact hg1.le.trans (by simpa using (inv_le_inv₀ (a := 1) zero_lt_one (pow_pos hg j)).mpr he)
  have hq : valuation K a * g ^ 2 < 1 := by
    rw [hga, ← pow_add]
    exact pow_lt_one₀ hg.le hg1 (by omega)
  have hTe (x : K) : x ∈ ball ((g ^ (e + n))⁻¹) ↔ valuation K (2 * a * x) * g < 1 := by
    change _ ↔ valuation K (2 * a * x) * valuation K π < 1
    rw [← map_mul, val_lt_iff_le_uniformizer hπ, map_mul]
    rw [mul_le_iff_le_one_left hg, map_mul, map_mul, val_two hπ, hga, ← pow_add]
    change valuation K x ≤ (g ^ (e + n))⁻¹ ↔ g ^ (e + n) * valuation K x ≤ 1
    rw [mul_comm, ← le_div_iff₀ (pow_pos hg _), one_div]
  have hsub : ball ((g ^ (e + n))⁻¹) ⊆ ball ((g ^ m)⁻¹) := by
    have hpow : g ^ m ≤ g ^ (e + n) := pow_right_anti₀ hg.le hg1.le (by dsimp [e]; omega)
    intro x hx
    exact (show valuation K x ≤ (g ^ (e + n))⁻¹ from hx).trans (inv_le_inv₀ (pow_pos hg _) (pow_pos hg _) |>.mpr hpow)
  rw [gaussian_ball μ ψ hπ]
  simpa only [Set.inter_eq_right.mpr hsub] using
    localize μ ψ hcont hsmall hnon hg.ne' (hs m) hq (ball_meas _) hTe


private lemma ball_lt_open (x : K) : IsOpen {t : K | valuation K t < valuation K x} := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  simpa only [← (valuation K).restrict_lt_iff, IsValuativeTopology.v_eq_valuation] using
    (Valued.isOpen_ball K ((Valued.v (R := K)).restrict x))

private lemma char_sub (x y : K) :
    (ψ (x - y) : ℂ) = (ψ x : ℂ) * conj (ψ y : ℂ) := by
  rw [sub_eq_add_neg, char_add, ψ.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private lemma gaussian_nonzero
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) :
    gaussian ψ μ π (cutoff (K := K)) 1 ≠ 0 := by
  rw [gaussian_ball μ ψ hπ]
  simp only [one_mul]
  let g := valuation K π
  let c := cutoff (K := K)
  let r := (g ^ c)⁻¹
  let T : Set K := {x | valuation K x < g}
  have hT : IsOpen T := ball_lt_open hπ π
  have hg : 0 < g := hπ.val_pos
  have hg1 : g < 1 := hπ.val_lt_one
  have hgr : g ≤ r := by
    exact hg1.le.trans (by simpa [r] using
      (inv_le_inv₀ (a := 1) zero_lt_one (pow_pos hg c)).mpr (pow_le_one₀ hg.le hg1.le))
  have hsub : T ⊆ ball r := fun x hx => (show valuation K x < g from hx).le.trans hgr
  have hcrit (x : K) : valuation K (2 * x) * r < 1 ↔ x ∈ T := by
    have hc : c = (c - 1) + 1 := by simp [c, cutoff]
    have h2 : valuation K (2 : K) * r = g⁻¹ := by
      rw [val_two hπ]
      change g ^ (c - 1) * (g ^ c)⁻¹ = _
      rw [show g ^ c = g ^ (c - 1) * g by conv_lhs => rw [hc, pow_succ]]
      rw [mul_inv_rev, ← mul_assoc, mul_comm (g ^ (c - 1)) g⁻¹, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hg.ne'), mul_one]
    rw [map_mul, mul_right_comm, h2, mul_comm g⁻¹, ← div_eq_mul_inv, div_lt_one₀ hg]
    rfl
  change (∫ x in ball r, (ψ (x ^ 2) : ℂ) ∂μ) ≠ 0
  let G : ℂ := ∫ x in ball r, (ψ (x ^ 2) : ℂ) ∂μ
  have H : (∫ y in ball r, ∫ x in ball r, (ψ (x ^ 2 - y ^ 2) : ℂ) ∂μ ∂μ) =
      G * conj G := by
    calc
      _ = ∫ y in ball r, ∫ x in ball r, (ψ (x ^ 2) : ℂ) * conj (ψ (y ^ 2) : ℂ) ∂μ ∂μ := by
        exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
          integral_congr_ae (Filter.Eventually.of_forall fun x => char_sub ψ hπ (x ^ 2) (y ^ 2)))
      _ = _ := by simp_rw [integral_mul_const, integral_const_mul, integral_conj]; rfl
  have Hshift : (∫ y in ball r, ∫ x in ball r, (ψ (x ^ 2 - y ^ 2) : ℂ) ∂μ ∂μ) =
      ∫ y in ball r, ∫ x in ball r, (ψ (x ^ 2 + (2 * x) * y) : ℂ) ∂μ ∂μ := by
    apply setIntegral_congr_fun (ball_meas r)
    intro y hy
    change (∫ x in ball r, (ψ (x ^ 2 - y ^ 2) : ℂ) ∂μ) = _
    rw [← translate_ball μ hy (fun x => (ψ (x ^ 2 - y ^ 2) : ℂ))]
    apply integral_congr_ae
    filter_upwards [] with x
    exact congrArg (fun b => (ψ b : ℂ)) (by ring)
  have hf : Measurable (fun p : K × K => (ψ (p.1 ^ 2 + (2 * p.1) * p.2) : ℂ)) :=
    (continuous_subtype_val.comp hcont).measurable.comp (by fun_prop)
  have Hswap := swap_ball_integral μ (r := r) (s := r)
    (f := fun x y => (ψ (x ^ 2 + (2 * x) * y) : ℂ)) hf (fun _ _ => (Circle.norm_coe _).le)
  rw [Hshift, ← Hswap] at H
  have Hi (x : K) :
      (∫ y in ball r, (ψ (x ^ 2 + (2 * x) * y) : ℂ) ∂μ) =
        T.indicator (fun _ => (μ.real (ball r) : ℂ)) x := by
    simp_rw [char_add, integral_const_mul, int_linear μ ψ _ hsmall hnon]
    by_cases hx : x ∈ T
    · rw [if_pos ((hcrit x).mpr hx), Set.indicator_of_mem hx]
      have hh : valuation K (x ^ 2) < 1 := by
        rw [map_pow]
        exact pow_lt_one₀ zero_le ((show valuation K x < g from hx).trans hg1) (by decide)
      rw [char_one ψ (hsmall _ hh), one_mul]
    · rw [if_neg (fun h => hx ((hcrit x).mp h)), Set.indicator_of_notMem hx, mul_zero]
  simp_rw [Hi, integral_indicator hT.measurableSet,
    Measure.restrict_restrict hT.measurableSet, Set.inter_eq_left.mpr hsub,
    setIntegral_const, Complex.real_smul] at H
  have hpos : 0 < μ.real T := ENNReal.toReal_pos
    (hT.measure_pos μ ⟨0, by simpa [T] using hg⟩).ne'
    ((measure_mono hsub).trans_lt (ball_compact r).measure_lt_top).ne
  change G ≠ 0
  intro hG
  rw [hG, zero_mul] at H
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
    (Complex.ofReal_ne_zero.mpr (ball_real_pos μ (inv_ne_zero (pow_ne_zero _ hg.ne'))).ne')) H

omit hπ in
private lemma scalar_measure (b : K) (hb : b ≠ 0) :
    ∃ c : ℝ≥0, μ.map (fun x => b * x) = c • μ := by
  let u := Units.mk0 b hb
  let f : K ≃+ K := DistribMulAction.toAddEquiv K u
  have hf : Continuous f := continuous_const.mul continuous_id
  have hf' : Continuous f.symm := by
    change Continuous (fun x : K => (b⁻¹ : K) * x)
    fun_prop
  haveI : (μ.map f).IsAddHaarMeasure := f.isAddHaarMeasure_map μ hf hf'
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul (μ.map f) μ⟩

omit hπ in
private lemma unit_measure (z : 𝒪[K]ˣ) :
    μ.map (fun x => (((z : 𝒪[K]) : K)) * x) = μ := by
  let b : K := ((z : 𝒪[K]) : K)
  have hb : valuation K b = 1 := unit_val z
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  obtain ⟨c, hc⟩ := scalar_measure μ b hb0
  have hp : (fun x => b * x) ⁻¹' ball 1 = ball 1 := by
    ext x
    change valuation K (b * x) ≤ 1 ↔ valuation K x ≤ 1
    rw [map_mul, hb, one_mul]
  have h := congrArg (fun m : Measure K => m (ball 1)) hc
  rw [Measure.map_apply (by fun_prop) (ball_meas _), hp, Measure.smul_apply] at h
  have h1 : (c : ℝ≥0∞) = 1 := by
    change μ (ball 1) = (c : ℝ≥0∞) * μ (ball 1) at h
    conv_lhs at h => rw [← one_mul (μ (ball 1))]
    exact ((ENNReal.mul_left_inj
      ((ball_open one_ne_zero).measure_pos μ ⟨0, by simp [ball]⟩).ne'
      (ball_compact (1 : ValueGroupWithZero K)).measure_lt_top.ne).mp h.symm)
  have hc1 : c = 1 := by exact_mod_cast h1
  simpa [hc1] using hc

omit hπ in
private lemma residue_eq_iff {x y : 𝒪[K]} :
    IsLocalRing.residue 𝒪[K] x = IsLocalRing.residue 𝒪[K] y ↔
      valuation K ((x : K) - (y : K)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact (valuation K).mem_maximalIdeal_iff

omit hπ in
private lemma units_residue_surj :
    Function.Surjective (Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom) :=
  IsLocalRing.surjective_units_map_of_local_ringHom _ IsLocalRing.residue_surjective inferInstance

private lemma measure_residue :
    μ (ball (1 : ValueGroupWithZero K)) =
      (Nat.card 𝓀[K] : ℝ≥0∞) * μ (ball (valuation K π)) := by
  classical
  letI := Fintype.ofFinite 𝓀[K]
  let rep : 𝓀[K] → 𝒪[K] := fun u => Classical.choose (IsLocalRing.residue_surjective u)
  have hr (u : 𝓀[K]) : IsLocalRing.residue 𝒪[K] (rep u) = u :=
    Classical.choose_spec (IsLocalRing.residue_surjective u)
  let F : 𝓀[K] → Set K := fun u =>
    (MeasurableEquiv.addRight (-((rep u : 𝒪[K]) : K))) ⁻¹' ball (valuation K π)
  have hFm (u : 𝓀[K]) : MeasurableSet (F u) :=
    (MeasurableEquiv.addRight _).measurable (ball_meas _)
  have hF (u : 𝓀[K]) {x : K} (hx : x ∈ ball 1) :
      x ∈ F u ↔ IsLocalRing.residue 𝒪[K] ⟨x, hx⟩ = u := by
    conv_rhs => rw [← hr u, residue_eq_iff, val_lt_iff_le_uniformizer hπ]
    simp [F, ball, sub_eq_add_neg]
  have hsub (u : 𝓀[K]) : F u ⊆ ball 1 := by
    intro x hx
    have hx' : x + -((rep u : 𝒪[K]) : K) ∈ ball (1 : ValueGroupWithZero K) :=
      (show valuation K (x + -((rep u : 𝒪[K]) : K)) ≤ _ from hx).trans hπ.val_lt_one.le
    simpa using ball_add hx' (show ((rep u : 𝒪[K]) : K) ∈ ball 1 from (rep u).property)
  have hdis : Pairwise (fun u w => Disjoint (F u) (F w)) := by
    intro u w huw
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact huw (((hF u (hsub u hx)).mp hx).symm.trans ((hF w (hsub u hx)).mp hx'))
  have hun : ⋃ u, F u = ball 1 := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨u, hu⟩ => hsub u hu, fun hx => ⟨_, (hF _ hx).mpr rfl⟩⟩
  have hmass (u : 𝓀[K]) : μ (F u) = μ (ball (valuation K π)) := by
    rw [← Measure.map_apply (MeasurableEquiv.addRight _).measurable (ball_meas _)]
    change (μ.map (fun x : K => x + -((rep u : 𝒪[K]) : K))) _ = _
    rw [map_add_right_eq_self]
  rw [← hun, measure_iUnion hdis hFm, tsum_fintype]
  simp [hmass, Nat.card_eq_fintype_card, nsmul_eq_mul]

private lemma pi_measure :
    μ.map (fun x => π * x) = (Nat.card 𝓀[K] : ℝ≥0∞) • μ := by
  obtain ⟨c, hc⟩ := scalar_measure μ π hπ.ne_zero
  have hp : (fun x => π * x) ⁻¹' ball (valuation K π) = ball 1 := by
    ext x
    change valuation K (π * x) ≤ valuation K π ↔ valuation K x ≤ 1
    rw [map_mul, mul_le_iff_le_one_right hπ.val_pos]
  have h := congrArg (fun m : Measure K => m (ball (valuation K π))) hc
  rw [Measure.map_apply (by fun_prop) (ball_meas _), hp, measure_residue μ hπ,
    Measure.smul_apply, ENNReal.smul_def] at h
  have h1 : (Nat.card 𝓀[K] : ℝ≥0∞) = (c : ℝ≥0∞) :=
    (ENNReal.mul_left_inj ((ball_open hπ.val_ne_zero).measure_pos μ ⟨0, by simp [ball]⟩).ne'
      (ball_compact (valuation K π)).measure_lt_top.ne).mp h
  rw [hc]
  change (c : ℝ≥0∞) • μ = _
  rw [← h1]

private lemma pi_pow_measure (k : ℕ) :
    μ.map (fun x => π ^ k * x) = ((Nat.card 𝓀[K] : ℝ≥0∞) ^ k) • μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (fun x : K => π ^ (k + 1) * x) = (fun x => π * x) ∘ (fun x => π ^ k * x) by
      funext x; simp [pow_succ', mul_assoc]]
    rw [← Measure.map_map (by fun_prop) (by fun_prop), ih, Measure.map_smul,
      pi_measure μ hπ, smul_smul, pow_succ]

private lemma gaussian_stable
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (n : ℕ) (z : 𝒪[K]ˣ)
    (m : ℕ) (hm : cutoff (K := K) + n ≤ m) :
    gaussian ψ μ π m (π ^ n * ((z : 𝒪[K]) : K)) =
      gaussian ψ μ π (cutoff (K := K) + n) (π ^ n * ((z : 𝒪[K]) : K)) := by
  rw [stable_eval μ ψ hπ hcont hsmall hnon n z m hm,
    stable_eval μ ψ hπ hcont hsmall hnon n z _ le_rfl]

private lemma gaussian_scale (a : K) (m k : ℕ) :
    gaussian ψ μ π (m + k) (a * (π ^ k) ^ 2) =
    (Nat.card 𝓀[K] : ℂ) ^ k * gaussian ψ μ π m a := by
  let E := MeasurableEquiv.mulLeft₀ (π ^ k) (pow_ne_zero _ hπ.ne_zero)
  let S : Set K := {x | valuation K (π ^ m * x) ≤ 1}
  let f : K → ℂ := fun x => (ψ (a * x ^ 2) : ℂ)
  have H := E.measurableEmbedding.setIntegral_map (μ := μ) f S
  change (∫ x in S, f x ∂μ.map (fun x => π ^ k * x)) =
      ∫ x in E ⁻¹' S, f (E x) ∂μ at H
  rw [pi_pow_measure μ hπ, Measure.restrict_smul, integral_smul_measure, Complex.real_smul] at H
  have he : E ⁻¹' S = {x | valuation K (π ^ (m + k) * x) ≤ 1} := by
    ext x
    change valuation K (π ^ m * (π ^ k * x)) ≤ 1 ↔ _
    simp [pow_add, mul_assoc]
  rw [he] at H
  have hF (x : K) : f (E x) = (ψ ((a * (π ^ k) ^ 2) * x ^ 2) : ℂ) := by
    change (ψ (a * (π ^ k * x) ^ 2) : ℂ) = _
    rw [mul_pow, mul_assoc]
  simp_rw [hF, ENNReal.toReal_pow, ENNReal.toReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_natCast] at H
  exact H.symm

private lemma index_reduce
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (r k : ℕ) (z : 𝒪[K]ˣ) :
    normalizedIndex ψ μ π (r + 2 * k) z = normalizedIndex ψ μ π r z := by
  let c := cutoff (K := K)
  let b : K := ((z : 𝒪[K]) : K)
  let q := (Nat.card 𝓀[K] : ℂ)
  let d := (Real.sqrt (Nat.card 𝓀[K]) : ℂ)
  have hq : d ^ 2 = q := by
    dsimp [d, q]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hq0 : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast (Nat.card_pos (α := 𝓀[K])).ne'
  have hd : d ≠ 0 := by
    intro h
    apply hq0
    simpa [h] using hq.symm
  have hF :
      gaussian ψ μ π (c + (r + 2 * k)) (π ^ (r + 2 * k) * b) =
        q ^ k * gaussian ψ μ π (c + r) (π ^ r * b) := by
    rw [show c + (r + 2 * k) = (c + r + k) + k by omega,
      show π ^ (r + 2 * k) * b = (π ^ r * b) * (π ^ k) ^ 2 by
        rw [pow_add, show 2 * k = k * 2 by omega, pow_mul]; ring,
      gaussian_scale μ ψ hπ]
    rw [gaussian_stable μ ψ hπ hcont hsmall hnon r z _ (by dsimp [c]; omega)]
  change (d ^ (r + 2 * k))⁻¹ * (_ / _) = (d ^ r)⁻¹ * (_ / _)
  rw [hF, pow_add, pow_mul, hq]
  field_simp
  rfl

omit hπ in
private lemma residue_two_unit (h : (2 : 𝓀[K]) ≠ 0) : valuation K (2 : K) = 1 := by
  have hn : (2 : 𝒪[K]) ∉ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_ofNat]
    exact h
  have hval : ¬ valuation K (2 : K) < 1 :=
    fun ht => hn ((valuation K).mem_maximalIdeal_iff.mpr ht)
  exact le_antisymm (show valuation K (2 : K) ≤ 1 from (2 : 𝒪[K]).property) (le_of_not_gt hval)

omit hπ in
private lemma cutoff_odd_residue (h : (2 : 𝓀[K]) ≠ 0) : cutoff (K := K) = 1 := by
  unfold cutoff
  have H : IsUnit (2 : 𝒪[K]) := by
    apply (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr
    exact residue_two_unit h
  simp [IsDiscreteValuationRing.addVal_eq_zero_iff.mpr H]

private lemma gaussian_even_residue
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (h : (2 : 𝓀[K]) ≠ 0) (z : 𝒪[K]ˣ) :
    gaussian ψ μ π (cutoff (K := K)) (((z : 𝒪[K]) : K)) =
      ∫ x in ball (1 : ValueGroupWithZero K), (ψ (((z : 𝒪[K]) : K) * x ^ 2) : ℂ) ∂μ := by
  simpa [cutoff_odd_residue h] using
    stable_eval μ ψ hπ hcont hsmall hnon 0 z (cutoff (K := K)) (by simp)

private lemma gaussian_odd_residue
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (h : (2 : 𝓀[K]) ≠ 0) (z : 𝒪[K]ˣ) :
    normalizedIndex ψ μ π 1 z = oddValue ψ μ π := by
  let g := valuation K π
  let c := cutoff (K := K)
  let r := (g ^ (c + 1))⁻¹
  let a := π * (((z : 𝒪[K]) : K))
  have hg : 0 < g := hπ.val_pos
  have ha : valuation K a = g := by simp [a, g, unit_val]
  have hr : 1 ≤ r := by
    simpa [r] using (inv_le_inv₀ (a := 1) zero_lt_one (pow_pos hg (c + 1))).mpr
      (pow_le_one₀ hg.le hπ.val_lt_one.le)
  have hTe (x : K) : x ∈ ball (1 : ValueGroupWithZero K) ↔ valuation K (2 * a * x) * 1 < 1 := by
    rw [mul_one, val_lt_iff_le_uniformizer hπ, map_mul, map_mul, residue_two_unit h, one_mul, ha,
      mul_le_iff_le_one_right hg]
    rfl
  have H := localize μ ψ hcont hsmall hnon one_ne_zero hr
    (by simpa [ha, g] using hπ.val_lt_one) (ball_meas 1) hTe
  have hsub : ball (1 : ValueGroupWithZero K) ⊆ ball r := fun x hx => (show valuation K x ≤ 1 from hx).trans hr
  rw [Set.inter_eq_right.mpr hsub] at H
  have H' : (∫ x in ball (1 : ValueGroupWithZero K), (ψ (a * x ^ 2) : ℂ) ∂μ) =
      (μ.real (ball (1 : ValueGroupWithZero K)) : ℂ) := by
    rw [← mul_one (μ.real (ball (1 : ValueGroupWithZero K)) : ℂ), ← Complex.real_smul,
      ← setIntegral_const]
    apply setIntegral_congr_fun (ball_meas 1)
    intro x hx
    apply char_one ψ (hsmall _ _)
    rw [map_mul, map_pow, ha]
    exact (show g * valuation K x ^ 2 ≤ g by
      simpa using (show g * valuation K x ^ 2 ≤ g * 1 by
        gcongr
        exact pow_le_one₀ zero_le hx)).trans_lt hπ.val_lt_one
  unfold normalizedIndex oddValue
  rw [pow_one, pow_one, gaussian_ball μ ψ hπ]
  change (_ : ℂ)⁻¹ * ((∫ x in ball r, (ψ (a * x ^ 2) : ℂ) ∂μ) / _) = _
  rw [H, H']
  change (_ : ℂ)⁻¹ * (_ / _) = (μ.real (ball (1 : ValueGroupWithZero K)) : ℂ) / (_ * _)
  ring

variable [MeasurableSpace 𝒪[K]ˣ] [BorelSpace 𝒪[K]ˣ]
variable (ν : Measure 𝒪[K]ˣ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

private local instance units_secondCountable : SecondCountableTopology 𝒪[K]ˣ := by
  letI : SecondCountableTopology 𝒪[K] := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : SecondCountableTopology (𝒪[K])ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

omit hπ in
private lemma unit_of_val {x : K} (hx : valuation K x = 1) :
    ∃ z : 𝒪[K]ˣ, ((z : 𝒪[K]) : K) = x := by
  let y : 𝒪[K] := ⟨x, hx.le⟩
  have hy : IsUnit y :=
    (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr hx
  obtain ⟨z, hz⟩ := hy
  exact ⟨z, congrArg (fun y : 𝒪[K] => (y : K)) hz⟩

private lemma shell_unit_iff (x : K) :
    x ∈ ball (1 : ValueGroupWithZero K) \ ball (valuation K π) ↔ valuation K x = 1 := by
  change (valuation K x ≤ 1 ∧ ¬ valuation K x ≤ valuation K π) ↔ _
  rw [← val_lt_iff_le_uniformizer hπ]
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2), fun h => by simp [h]⟩

omit hπ in
private lemma unit_coe_cont : Continuous (fun z : 𝒪[K]ˣ => (((z : 𝒪[K]) : K))) :=
  continuous_subtype_val.comp Units.continuous_val

private lemma unit_shell_integral (z : 𝒪[K]ˣ) (f : K → ℂ) :
    (∫ x in ball (1 : ValueGroupWithZero K) \ ball (valuation K π),
      f (((z : 𝒪[K]) : K) * x) ∂μ) =
      ∫ x in ball (1 : ValueGroupWithZero K) \ ball (valuation K π), f x ∂μ := by
  let b : K := ((z : 𝒪[K]) : K)
  let S := ball (1 : ValueGroupWithZero K) \ ball (valuation K π)
  have hb0 : b ≠ 0 := by intro h; simpa [b, h] using unit_val z
  let E := MeasurableEquiv.mulLeft₀ b hb0
  have H := E.measurableEmbedding.setIntegral_map (μ := μ) f S
  change (∫ y in S, f y ∂μ.map (fun x => b * x)) = ∫ x in E ⁻¹' S, f (E x) ∂μ at H
  have hE : E ⁻¹' S = S := by
    ext x
    change b * x ∈ S ↔ x ∈ S
    simp [S, shell_unit_iff hπ, b, unit_val]
  rw [unit_measure μ z, hE] at H
  exact H.symm

private lemma average_linear (hcont : Continuous ψ)
    (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (b : K) :
    (∫ z, (ψ (b * (((z : 𝒪[K]) : K))) : ℂ) ∂ν) =
      ((if valuation K b < 1 then (μ.real (ball 1) : ℂ) else 0) -
       (if valuation K b * valuation K π < 1 then (μ.real (ball (valuation K π)) : ℂ) else 0)) /
       (μ.real (ball (1 : ValueGroupWithZero K) \ ball (valuation K π)) : ℂ) := by
  let S := ball (1 : ValueGroupWithZero K) \ ball (valuation K π)
  have hS : MeasurableSet S := (ball_meas _).diff (ball_meas _)
  haveI : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono (Set.sdiff_subset : S ⊆ ball 1)).trans_lt (ball_compact _).measure_lt_top⟩
  let f : 𝒪[K]ˣ × K → ℂ := fun p => (ψ (b * (((p.1 : 𝒪[K]) : K) * p.2)) : ℂ)
  have hf : Measurable f :=
    (continuous_subtype_val.comp hcont).measurable.comp
      (measurable_const.mul ((unit_coe_cont.measurable.comp measurable_fst).mul measurable_snd))
  have hi : Integrable f (ν.prod (μ.restrict S)) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => (Circle.norm_coe _).le)
  have H := (integral_prod f hi).symm.trans (integral_prod_symm f hi)
  have H1 : (∫ z, ∫ x in S, f (z, x) ∂μ ∂ν) = ∫ x in S, (ψ (b * x) : ℂ) ∂μ := by
    calc
      _ = ∫ _ : 𝒪[K]ˣ, (∫ x in S, (ψ (b * x) : ℂ) ∂μ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact unit_shell_integral μ hπ z (fun x => (ψ (b * x) : ℂ))
      _ = _ := by simp
  have H2 : (∫ x in S, ∫ z, f (z, x) ∂ν ∂μ) =
      (μ.real S : ℂ) * ∫ z, (ψ (b * (((z : 𝒪[K]) : K))) : ℂ) ∂ν := by
    calc
      _ = ∫ _ in S, (∫ z, (ψ (b * (((z : 𝒪[K]) : K))) : ℂ) ∂ν) ∂μ := by
        apply setIntegral_congr_fun hS
        intro x hx
        obtain ⟨z, rfl⟩ := unit_of_val ((shell_unit_iff hπ x).mp hx)
        simpa [f, mul_comm] using integral_mul_left_eq_self (μ := ν)
          (fun w : 𝒪[K]ˣ => (ψ (b * (((w : 𝒪[K]) : K))) : ℂ)) z
      _ = _ := by rw [setIntegral_const, Complex.real_smul]
  rw [H1, H2] at H
  have hsubset : ball (valuation K π) ⊆ ball (1 : ValueGroupWithZero K) :=
    fun x hx => (show valuation K x ≤ valuation K π from hx).trans hπ.val_lt_one.le
  have hi' : IntegrableOn (fun x => (ψ (b * x) : ℂ)) (ball 1) μ :=
    Integrable.of_bound ((continuous_subtype_val.comp (hcont.comp (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun _ => (Circle.norm_coe _).le)
  rw [setIntegral_sdiff (ball_meas _) hi' hsubset,
    int_linear μ ψ _ hsmall hnon, int_linear μ ψ _ hsmall hnon] at H
  have hSpos : 0 < μ.real S := by
    have hopen : IsOpen S := (ball_open one_ne_zero).sdiff (ball_compact (valuation K π)).isClosed
    exact ENNReal.toReal_pos (hopen.measure_pos μ ⟨1, (shell_unit_iff hπ 1).mpr (map_one _)⟩).ne'
      ((measure_mono (Set.sdiff_subset : S ⊆ ball 1)).trans_lt (ball_compact _).measure_lt_top).ne
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hSpos.ne')).mpr
  rw [mul_comm]
  simpa using H.symm

private lemma gap_above_one {x : K} (hx : 1 < valuation K x) :
    (valuation K π)⁻¹ ≤ valuation K x := by
  have hv : 0 < valuation K x := zero_lt_one.trans hx
  have h := (val_lt_iff_le_uniformizer hπ x⁻¹).mp (by
    rw [map_inv₀, ← one_div, div_lt_iff₀ hv, one_mul]
    exact hx)
  simpa using (inv_le_inv₀ hπ.val_pos (inv_pos.mpr hv)).mpr (by simpa using h)

private lemma average_support (r : ℕ) (hr : r ≤ 1) (x : K) :
    (valuation K (π ^ r * x ^ 2) < 1 ↔
      x ∈ ball (if r = 0 then valuation K π else 1)) ∧
    (valuation K (π ^ r * x ^ 2) * valuation K π < 1 ↔ x ∈ ball (1 : ValueGroupWithZero K)) := by
  let g := valuation K π
  let u := valuation K x
  have hg : 0 < g := hπ.val_pos
  have hg' : g < 1 := hπ.val_lt_one
  have H1 : g * u ^ 2 < 1 ↔ u ≤ 1 := by
    constructor
    · intro h
      by_contra! hx
      have hu := gap_above_one hπ hx
      have hgx : 1 ≤ g * u := by
        rw [mul_comm, ← div_le_iff₀ hg, one_div]
        exact hu
      have HH : 1 ≤ (g * u) * u := by
        simpa using (show (1 : ValueGroupWithZero K) * 1 ≤ (g * u) * u by gcongr)
      rw [mul_assoc, ← pow_two] at HH
      exact (not_lt_of_ge HH) h
    · intro h
      exact (show g * u ^ 2 ≤ g * 1 by gcongr; exact pow_le_one₀ zero_le h).trans_lt (by simpa using hg')
  have H2 : (g * u) ^ 2 < 1 ↔ u ≤ 1 := by
    constructor
    · intro h
      by_contra! hx
      have hu := gap_above_one hπ hx
      have hgx : 1 ≤ g * u := by
        rw [mul_comm, ← div_le_iff₀ hg, one_div]
        exact hu
      exact (not_lt_of_ge (one_le_pow₀ hgx)) h
    · intro h
      apply pow_lt_one₀ zero_le _ (by decide)
      exact (show g * u ≤ g from by simpa using (show g * u ≤ g * 1 by gcongr)).trans_lt hg'
  interval_cases r
  · simp only [pow_zero, one_mul, map_pow, if_pos rfl]
    change (u ^ 2 < 1 ↔ u ≤ g) ∧ (u ^ 2 * g < 1 ↔ u ≤ 1)
    refine ⟨?_, by simpa [mul_comm] using H1⟩
    rw [← val_lt_iff_le_uniformizer hπ x]
    exact ⟨fun h => lt_of_not_ge fun hu => (not_lt_of_ge (one_le_pow₀ hu)) h,
      fun h => pow_lt_one₀ zero_le h (by decide)⟩
  · simp only [pow_one, map_mul, map_pow, one_ne_zero, if_false]
    change (g * u ^ 2 < 1 ↔ u ≤ 1) ∧ (g * u ^ 2 * g < 1 ↔ u ≤ 1)
    exact ⟨H1, by rw [show g * u ^ 2 * g = (g * u) ^ 2 by rw [mul_pow, pow_two g]; ac_rfl]; exact H2⟩

private lemma average_gaussian (hcont : Continuous ψ)
    (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (r : ℕ) (hr : r ≤ 1) :
    (∫ z, gaussian ψ μ π (cutoff (K := K) + r) (π ^ r * (((z : 𝒪[K]) : K))) ∂ν) =
      if r = 0 then 0 else (μ.real (ball (1 : ValueGroupWithZero K)) : ℂ) := by
  let g := valuation K π
  let R := (g ^ (cutoff (K := K) - 1 + r))⁻¹
  let T := ball (if r = 0 then g else 1)
  let O := ball (1 : ValueGroupWithZero K)
  let P := ball g
  let S := O \ P
  let U := (μ.real O : ℂ)
  let V := (μ.real P : ℂ)
  let W := (μ.real S : ℂ)
  have hR : 1 ≤ R := by
    simpa [R] using
      ((inv_le_inv₀ (a := 1) zero_lt_one (pow_pos hπ.val_pos (cutoff (K := K) - 1 + r))).mpr
        (pow_le_one₀ hπ.val_pos.le hπ.val_lt_one.le))
  have hO : O ⊆ ball R := fun x hx => (show valuation K x ≤ 1 from hx).trans hR
  have hP : P ⊆ O := fun x hx => (show valuation K x ≤ g from hx).trans hπ.val_lt_one.le
  have hT : T ⊆ ball R := by
    dsimp [T]
    split_ifs
    · exact hP.trans hO
    · exact hO
  let f : 𝒪[K]ˣ × K → ℂ := fun p => (ψ ((π ^ r * (((p.1 : 𝒪[K]) : K))) * p.2 ^ 2) : ℂ)
  have hf : Measurable f :=
    (continuous_subtype_val.comp hcont).measurable.comp
      ((measurable_const.mul (unit_coe_cont.measurable.comp measurable_fst)).mul
        (measurable_snd.pow_const 2))
  have hfi : Integrable f (ν.prod (μ.restrict (ball R))) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => (Circle.norm_coe _).le)
  have H := (integral_prod f hfi).symm.trans (integral_prod_symm f hfi)
  have H' : (∫ z, gaussian ψ μ π (cutoff (K := K) + r) (π ^ r * (((z : 𝒪[K]) : K))) ∂ν) =
      ∫ x in ball R, ∫ z, f (z, x) ∂ν ∂μ := by
    rw [← H]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
      stable_eval μ ψ hπ hcont hsmall hnon r z _ le_rfl)
  have hinner (x : K) : (∫ z, f (z, x) ∂ν) =
      W⁻¹ * (T.indicator (fun _ => U) x - O.indicator (fun _ => V) x) := by
    have ha := average_linear μ ψ hπ ν hcont hsmall hnon (π ^ r * x ^ 2)
    have he (z : 𝒪[K]ˣ) : f (z, x) =
        (ψ ((π ^ r * x ^ 2) * (((z : 𝒪[K]) : K))) : ℂ) := by
      change (ψ (π ^ r * (((z : 𝒪[K]) : K)) * x ^ 2) : ℂ) = _
      rw [show π ^ r * (((z : 𝒪[K]) : K)) * x ^ 2 = (π ^ r * x ^ 2) * (((z : 𝒪[K]) : K)) by ring]
    rw [integral_congr_ae (Filter.Eventually.of_forall he), ha]
    have hT' : valuation K (π ^ r * x ^ 2) < 1 ↔ x ∈ T := (average_support hπ r hr x).1
    have hO' : valuation K (π ^ r * x ^ 2) * valuation K π < 1 ↔ x ∈ O :=
      (average_support hπ r hr x).2
    change ((if valuation K (π ^ r * x ^ 2) < 1 then U else 0) -
      (if valuation K (π ^ r * x ^ 2) * valuation K π < 1 then V else 0)) / W = _
    by_cases hx : x ∈ T <;> by_cases hy : x ∈ O
    · simp only [if_pos (hT'.mpr hx), if_pos (hO'.mpr hy),
        Set.indicator_of_mem hx, Set.indicator_of_mem hy, div_eq_mul_inv]
      exact mul_comm _ _
    · simp only [if_pos (hT'.mpr hx), if_neg (fun hh => hy (hO'.mp hh)),
        Set.indicator_of_mem hx, Set.indicator_of_notMem hy, div_eq_mul_inv]
      exact mul_comm _ _
    · simp only [if_neg (fun hh => hx (hT'.mp hh)), if_pos (hO'.mpr hy),
        Set.indicator_of_notMem hx, Set.indicator_of_mem hy, div_eq_mul_inv]
      exact mul_comm _ _
    · simp only [if_neg (fun hh => hx (hT'.mp hh)), if_neg (fun hh => hy (hO'.mp hh)),
        Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, div_eq_mul_inv]
      exact mul_comm _ _
  have hmT : MeasurableSet T := ball_meas _
  have hmO : MeasurableSet O := ball_meas _
  have hiT : Integrable (T.indicator (fun _ => U)) (μ.restrict (ball R)) :=
    (integrable_const U).indicator hmT
  have hiO : Integrable (O.indicator (fun _ => V)) (μ.restrict (ball R)) :=
    (integrable_const V).indicator hmO
  rw [H']
  simp_rw [hinner, integral_const_mul, integral_sub hiT hiO,
    integral_indicator hmT, integral_indicator hmO, Measure.restrict_restrict hmT,
    Measure.restrict_restrict hmO, Set.inter_eq_left.mpr hT, Set.inter_eq_left.mpr hO,
    setIntegral_const, Complex.real_smul]
  by_cases h0 : r = 0
  · simp [T, h0, V, U, P, mul_comm]
  · have hW : W = U - V := by
      dsimp [W, S, U, V]
      rw [measureReal_def, measure_sdiff hP (ball_meas g).nullMeasurableSet
        (ball_compact g).measure_lt_top.ne,
        ENNReal.toReal_sub_of_le (measure_mono hP) (ball_compact (1 : ValueGroupWithZero K)).measure_lt_top.ne]
      simp [measureReal_def]
    have hW0 : W ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have hopen : IsOpen S := (ball_open one_ne_zero).sdiff (ball_compact g).isClosed
      exact (ENNReal.toReal_pos (hopen.measure_pos μ
        ⟨1, (shell_unit_iff hπ 1).mpr (map_one _)⟩).ne'
        ((measure_mono (Set.sdiff_subset : S ⊆ O)).trans_lt (ball_compact (1 : ValueGroupWithZero K)).measure_lt_top).ne).ne'
    simp only [if_neg h0, T]
    change W⁻¹ * (U * U - U * V) = U
    rw [← mul_sub, ← hW]
    field_simp

private lemma average_index_zero (hcont : Continuous ψ)
    (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) :
    (∫ z, normalizedIndex ψ μ π 0 z ∂ν) = 0 := by
  simp only [normalizedIndex, pow_zero, inv_one, one_mul, Nat.add_zero, div_eq_mul_inv]
  rw [integral_mul_const]
  have H := average_gaussian μ ψ hπ ν hcont hsmall hnon 0 (by decide)
  simpa using congrArg (fun x : ℂ => x * (gaussian ψ μ π (cutoff (K := K)) 1)⁻¹) H

private lemma average_index_one (hcont : Continuous ψ)
    (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) :
    (∫ z, normalizedIndex ψ μ π 1 z ∂ν) = oddValue ψ μ π := by
  unfold normalizedIndex oddValue
  simp only [pow_one, div_eq_mul_inv, mul_inv_rev]
  rw [integral_const_mul, integral_mul_const]
  rw [show (∫ z, gaussian ψ μ π (cutoff (K := K) + 1) (π * (((z : 𝒪[K]) : K))) ∂ν) =
      (μ.real (ball (1 : ValueGroupWithZero K)) : ℂ) by
    simpa using average_gaussian μ ψ hπ ν hcont hsmall hnon 1 (by decide)]
  change _ = (μ.real (ball (1 : ValueGroupWithZero K)) : ℂ) * _
  ring

omit hπ in
private lemma integral_character (τ : 𝓀[K]ˣ →* Circle) (hτ : τ ≠ 1) :
    (∫ z, (τ (Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom z) : ℂ) ∂ν) = 0 := by
  let ρ := Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom
  obtain ⟨u, hu⟩ : ∃ u, τ u ≠ 1 := by
    by_contra! h
    apply hτ
    ext u
    exact congrArg (fun a : Circle => (a : ℂ)) (h u)
  obtain ⟨w, hw⟩ := units_residue_surj u
  let f : 𝒪[K]ˣ → ℂ := fun z => (τ (ρ z) : ℂ)
  have hf : f w ≠ 1 := by
    intro h
    apply hu
    apply Subtype.ext
    change ρ w = u at hw
    simpa only [f, hw, Circle.coe_one] using h
  have H := integral_mul_left_eq_self (μ := ν) f w
  have he (z : 𝒪[K]ˣ) : f (w * z) = f w * f z := by simp [f, Circle.coe_mul]
  simp_rw [he, integral_const_mul] at H
  have he' : (f w - 1) * (∫ z, f z ∂ν) = 0 := by rw [sub_mul, one_mul, H, sub_self]
  exact (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hf)

private lemma index_zero_residue
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (h : (2 : 𝓀[K]) ≠ 0)
    (z w : 𝒪[K]ˣ) (he : IsLocalRing.residue 𝒪[K] z = IsLocalRing.residue 𝒪[K] w) :
    normalizedIndex ψ μ π 0 z = normalizedIndex ψ μ π 0 w := by
  simp only [normalizedIndex, pow_zero, inv_one, one_mul, Nat.add_zero]
  congr 1
  rw [gaussian_even_residue μ ψ hπ hcont hsmall hnon h,
    gaussian_even_residue μ ψ hπ hcont hsmall hnon h]
  apply setIntegral_congr_fun (ball_meas 1)
  intro x hx
  change (ψ (((z : 𝒪[K]) : K) * x ^ 2) : ℂ) = _
  have hh : valuation K ((((z : 𝒪[K]) : K) - ((w : 𝒪[K]) : K)) * x ^ 2) < 1 := by
    rw [map_mul, map_pow]
    have hv := residue_eq_iff.mp he
    exact (show _ ≤ valuation K (((z : 𝒪[K]) : K) - ((w : 𝒪[K]) : K)) * 1 by
      gcongr
      exact pow_le_one₀ zero_le hx).trans_lt (by simpa using hv)
  rw [show (((z : 𝒪[K]) : K) * x ^ 2) = (((w : 𝒪[K]) : K) * x ^ 2) +
    (((z : 𝒪[K]) : K) - ((w : 𝒪[K]) : K)) * x ^ 2 by ring,
    char_add, char_one ψ (hsmall _ hh), mul_one]

private lemma index_zero_square
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (h : (2 : 𝓀[K]) ≠ 0)
    (z w : 𝒪[K]ˣ) :
    normalizedIndex ψ μ π 0 (w ^ 2 * z) = normalizedIndex ψ μ π 0 z := by
  simp only [normalizedIndex, pow_zero, inv_one, one_mul, Nat.add_zero]
  congr 1
  rw [gaussian_even_residue μ ψ hπ hcont hsmall hnon h,
    gaussian_even_residue μ ψ hπ hcont hsmall hnon h]
  let b : K := ((w : 𝒪[K]) : K)
  let E := MeasurableEquiv.mulLeft₀ b (by intro hn; simpa [b, hn] using unit_val w)
  let f : K → ℂ := fun x => (ψ (((z : 𝒪[K]) : K) * x ^ 2) : ℂ)
  have H := E.measurableEmbedding.setIntegral_map (μ := μ) f (ball 1)
  change (∫ x in ball 1, f x ∂μ.map (fun x => b * x)) = ∫ x in E ⁻¹' ball 1, f (E x) ∂μ at H
  have hE : E ⁻¹' ball 1 = ball 1 := by
    ext x
    change valuation K (b * x) ≤ 1 ↔ valuation K x ≤ 1
    simp [b, unit_val]
  rw [unit_measure μ w, hE] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans H.symm
  change (ψ ((((w ^ 2 * z : 𝒪[K]ˣ) : 𝒪[K]) : K) * x ^ 2) : ℂ) =
    (ψ (((z : 𝒪[K]) : K) * (b * x) ^ 2) : ℂ)
  congr 2
  push_cast
  dsimp [b]
  ring

include ν in
private lemma index_zero_quadratic
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (h : (2 : 𝓀[K]) ≠ 0)
    (τ : 𝓀[K]ˣ →* Circle) (hτ : τ ≠ 1) (hsq : ∀ u, τ u ^ 2 = 1) (z : 𝒪[K]ˣ) :
    normalizedIndex ψ μ π 0 z =
      (τ (Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom z) : ℂ) := by
  let ρ : 𝒪[K]ˣ →* 𝓀[K]ˣ := Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom
  let F : 𝒪[K]ˣ → ℂ := normalizedIndex ψ μ π 0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := 𝓀[K]ˣ)
  have hgt : τ g ≠ 1 := by
    intro he
    apply hτ
    ext u
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    simp [he]
  have hs (u : 𝓀[K]ˣ) (hu : τ u = 1) : ∃ v, v ^ 2 = u := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
    · refine ⟨g ^ k, ?_⟩
      rw [hk, mul_comm (2 : ℤ), zpow_mul]
      norm_cast
    · rw [hk, zpow_add, zpow_mul, map_mul, map_zpow, map_zpow, map_zpow] at hu
      norm_cast at hu
      simp [hsq g] at hu
      exact (hgt hu).elim
  have hF1 : F 1 = 1 := by
    simpa [F, normalizedIndex] using div_self (gaussian_nonzero μ ψ hπ hcont hsmall hnon)
  have hker (v : 𝒪[K]ˣ) (hv : τ (ρ v) = 1) : F v = 1 := by
    obtain ⟨u, hu⟩ := hs _ hv
    obtain ⟨w, hw⟩ := units_residue_surj u
    change ρ w = u at hw
    have he : ρ (w ^ 2 * 1) = ρ v := by simp [hw, hu]
    exact (index_zero_residue μ ψ hπ hcont hsmall hnon h v (w ^ 2 * 1)
      (congrArg Units.val he.symm)).trans
        ((index_zero_square μ ψ hπ hcont hsmall hnon h 1 w).trans hF1)
  have hsign (u : 𝓀[K]ˣ) (hu : τ u ≠ 1) : (τ u : ℂ) = -1 := by
    have he : (τ u : ℂ) * (τ u : ℂ) = 1 := by
      simpa only [pow_two, Circle.coe_mul, Circle.coe_one] using
        congrArg (fun v : Circle => (v : ℂ)) (hsq u)
    exact (mul_self_eq_one_iff.mp he).resolve_left fun H => hu (Subtype.ext H)
  obtain ⟨w, hw⟩ := units_residue_surj g
  change ρ w = g at hw
  have hother (v : 𝒪[K]ˣ) (hv : τ (ρ v) ≠ 1) : F v = F w := by
    have ht : τ (ρ (v * w⁻¹)) = 1 := by
      apply Subtype.ext
      simp [Circle.coe_mul, Circle.coe_inv, hw, hsign _ hv, hsign _ hgt]
    obtain ⟨u, hu⟩ := hs _ ht
    obtain ⟨b, hb⟩ := units_residue_surj u
    change ρ b = u at hb
    have he : ρ (b ^ 2 * w) = ρ v := by
      rw [map_mul, map_pow, hb, hu, ← map_mul]
      congr 1
      group
    exact (index_zero_residue μ ψ hπ hcont hsmall hnon h v (b ^ 2 * w)
      (congrArg Units.val he.symm)).trans (index_zero_square μ ψ hπ hcont hsmall hnon h w b)
  have hshift (v : 𝒪[K]ˣ) : F v + F (w * v) = 1 + F w := by
    by_cases hv : τ (ρ v) = 1
    · rw [hker v hv, hother]
      simpa [hw, hv] using hgt
    · have ht : τ (ρ (w * v)) = 1 := by
        apply Subtype.ext
        simp [Circle.coe_mul, hw, hsign _ hv, hsign _ hgt]
      rw [hother v hv, hker _ ht, add_comm]
  let f : 𝒪[K]ˣ × K → ℂ := fun p => (ψ ((((p.1 : 𝒪[K]) : K)) * p.2 ^ 2) : ℂ)
  have hf : Measurable f :=
    (continuous_subtype_val.comp hcont).measurable.comp
      ((unit_coe_cont.measurable.comp measurable_fst).mul (measurable_snd.pow_const 2))
  have hfi : Integrable f (ν.prod (μ.restrict (ball (1 : ValueGroupWithZero K)))) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => (Circle.norm_coe _).le)
  have hi : Integrable F ν := by
    convert hfi.integral_prod_left.div_const (gaussian ψ μ π (cutoff (K := K)) 1) using 1
    ext v
    simp only [F, normalizedIndex, pow_zero, inv_one, one_mul, Nat.add_zero]
    rw [gaussian_even_residue μ ψ hπ hcont hsmall hnon h]
  have hiw : Integrable (fun v => F (w * v)) ν :=
    (measurePreserving_mul_left ν w).integrable_comp_of_integrable hi
  have hmean : (∫ v, F v ∂ν) = 0 := average_index_zero μ ψ hπ ν hcont hsmall hnon
  have H : 1 + F w = 0 := by
    calc
      _ = ∫ _ : 𝒪[K]ˣ, (1 + F w) ∂ν := by simp
      _ = ∫ v, (F v + F (w * v)) ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun v => (hshift v).symm)
      _ = 0 := by
        rw [integral_add hi hiw, integral_mul_left_eq_self (μ := ν) F w, hmean, add_zero]
  have hFw : F w = -1 := by linear_combination H
  change F z = (τ (ρ z) : ℂ)
  by_cases hz : τ (ρ z) = 1
  · rw [hker z hz, hz, Circle.coe_one]
  · rw [hother z hz, hFw, hsign _ hz]

private lemma index_zero_twist
    (hcont : Continuous ψ) (hsmall : ∀ x, valuation K x < 1 → ψ x = 1)
    (hnon : ∃ x, valuation K x ≤ 1 ∧ ψ x ≠ 1) (h : (2 : 𝓀[K]) ≠ 0)
    (τ : 𝓀[K]ˣ →* Circle) :
    let I : ℂ := ∫ z, normalizedIndex ψ μ π 0 z *
        (τ (Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom z) : ℂ) ∂ν
    (τ ≠ 1 → (∀ u, τ u ^ 2 = 1) → I = 1) ∧
    ((τ = 1 ∨ ∃ u, τ u ^ 2 ≠ 1) → I = 0) := by
  constructor
  · intro hτ hsq
    have he (z : 𝒪[K]ˣ) : normalizedIndex ψ μ π 0 z *
        (τ (Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom z) : ℂ) = 1 := by
      rw [index_zero_quadratic μ ψ hπ ν hcont hsmall hnon h τ hτ hsq z, ← pow_two]
      simpa only [pow_two, Circle.coe_mul, Circle.coe_one] using congrArg (fun v : Circle => (v : ℂ))
        (hsq (Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom z))
    simp_rw [he]
    simp
  · rintro (rfl | ⟨u, hu⟩)
    · simpa using average_index_zero μ ψ hπ ν hcont hsmall hnon
    · obtain ⟨w, hw⟩ := units_residue_surj u
      let ρ := Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom
      let f : 𝒪[K]ˣ → ℂ := fun z => normalizedIndex ψ μ π 0 z * (τ (ρ z) : ℂ)
      let a : ℂ := (τ u : ℂ) ^ 2
      have ha : a ≠ 1 := by
        intro hh
        apply hu
        apply Subtype.ext
        simpa [a, pow_two, Circle.coe_mul] using hh
      have H := integral_mul_left_eq_self (μ := ν) f (w ^ 2)
      have he (z : 𝒪[K]ˣ) : f (w ^ 2 * z) = a * f z := by
        unfold f a
        rw [index_zero_square μ ψ hπ hcont hsmall hnon h, map_mul, map_pow]
        change ρ w = u at hw
        rw [hw, map_mul, map_pow]
        simp [pow_two, Circle.coe_mul, mul_comm, mul_left_comm, mul_assoc]
      simp_rw [he, integral_const_mul] at H
      have hz : (a - 1) * (∫ z, f z ∂ν) = 0 := by rw [sub_mul, one_mul, H, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)

end OMA.MO187236

open OMA.MO187236

theorem OMA.solution : type_of% @OMA.S_mo_187236.main := by
  intro K _ _ _ _ _ _ _ _ _ ψ μ ν _ _ _ π hπ hcont hsmall hnon
  have hE (n : ℕ) (hn : Even n) (z : 𝒪[K]ˣ) :
      normalizedIndex ψ μ π n z = normalizedIndex ψ μ π 0 z := by
    obtain ⟨k, rfl⟩ := hn
    simpa [two_mul] using index_reduce μ ψ hπ hcont hsmall hnon 0 k z
  have hO (n : ℕ) (hn : Odd n) (z : 𝒪[K]ˣ) :
      normalizedIndex ψ μ π n z = normalizedIndex ψ μ π 1 z := by
    obtain ⟨k, rfl⟩ := hn
    simpa [Nat.add_comm] using index_reduce μ ψ hπ hcont hsmall hnon 1 k z
  refine ⟨gaussian_nonzero μ ψ hπ hcont hsmall hnon,
    gaussian_stable μ ψ hπ hcont hsmall hnon, ?_, ?_⟩
  · intro n _
    by_cases h : Even n
    · simp_rw [hE n h, if_pos h]
      exact average_index_zero μ ψ hπ ν hcont hsmall hnon
    · simp_rw [hO n (Nat.not_even_iff_odd.mp h), if_neg h]
      exact average_index_one μ ψ hπ ν hcont hsmall hnon
  · intro n τ h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hn rfl
      simp_rw [hO n hn, gaussian_odd_residue μ ψ hπ hcont hsmall hnon h]
      simp
    · intro hn hτ
      simp_rw [hO n hn, gaussian_odd_residue μ ψ hπ hcont hsmall hnon h, integral_const_mul]
      rw [integral_character ν τ hτ, mul_zero]
    · intro hn hτ hs
      simp_rw [hE n hn]
      exact (index_zero_twist μ ψ hπ ν hcont hsmall hnon h τ).1 hτ hs
    · intro hn ht
      simp_rw [hE n hn]
      exact (index_zero_twist μ ψ hπ ν hcont hsmall hnon h τ).2 ht
