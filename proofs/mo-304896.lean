import OMAStatements.S_mo_304896
import Mathlib

namespace OMA304896

open MeasureTheory Set Filter Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A three point measure with real weights. -/
noncomputable def tri (y a b : X) (u v w : ℝ) : Measure X :=
  ENNReal.ofReal u • Measure.dirac y + ENNReal.ofReal v • Measure.dirac a
    + ENNReal.ofReal w • Measure.dirac b

lemma tri_integral (y a b : X) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (g : X → ℝ) :
    ∫ x, g x ∂(tri y a b u v w) = u * g y + v * g a + w * g b := by
  have hi : ∀ (z : X) (r : ℝ), Integrable g (ENNReal.ofReal r • Measure.dirac z) := fun z r =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold tri
  rw [integral_add_measure ((hi y u).add_measure (hi a v)) (hi b w),
    integral_add_measure (hi y u) (hi a v)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal, hu, hv, hw]

lemma tri_prob (y a b : X) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : u + v + w = 1) : IsProbabilityMeasure (tri y a b u v w) := by
  constructor
  simp only [tri, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hu hv, ← ENNReal.ofReal_add (add_nonneg hu hv) hw, h,
    ENNReal.ofReal_one]

/-- The normalising constant. -/
noncomputable def Nw (P Q c : ℝ) : ℝ := P * Q + Q * max (-c) 0 + P * max c 0

lemma Nw_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (c : ℝ) : 0 < Nw P Q c := by
  have h1 : 0 ≤ max (-c) 0 := le_max_right _ _
  have h2 : 0 ≤ max c 0 := le_max_right _ _
  unfold Nw
  positivity

/-- The continuous family of three point probability measures. -/
noncomputable def Phi (a b : X) (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (p : X × ℝ) :
    ProbabilityMeasure X :=
  ⟨tri p.1 a b (P * Q / Nw P Q p.2) (Q * max (-p.2) 0 / Nw P Q p.2)
      (P * max p.2 0 / Nw P Q p.2),
    tri_prob _ _ _
      (div_nonneg (mul_nonneg hP.le hQ.le) (Nw_pos hP hQ _).le)
      (div_nonneg (mul_nonneg hQ.le (le_max_right _ _)) (Nw_pos hP hQ _).le)
      (div_nonneg (mul_nonneg hP.le (le_max_right _ _)) (Nw_pos hP hQ _).le)
      (by
        have := (Nw_pos hP hQ p.2).ne'
        rw [← add_div, ← add_div]
        exact div_self this)⟩

lemma Phi_integral (a b : X) (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (p : X × ℝ) (g : X → ℝ) :
    ∫ x, g x ∂(Phi a b P Q hP hQ p : Measure X) =
      (P * Q * g p.1 + Q * max (-p.2) 0 * g a + P * max p.2 0 * g b) / Nw P Q p.2 := by
  have := (Nw_pos hP hQ p.2).ne'
  have e : ((Phi a b P Q hP hQ p : ProbabilityMeasure X) : Measure X) =
      tri p.1 a b (P * Q / Nw P Q p.2) (Q * max (-p.2) 0 / Nw P Q p.2)
      (P * max p.2 0 / Nw P Q p.2) := rfl
  rw [e, tri_integral _ _ _
      (div_nonneg (mul_nonneg hP.le hQ.le) (Nw_pos hP hQ _).le)
      (div_nonneg (mul_nonneg hQ.le (le_max_right _ _)) (Nw_pos hP hQ _).le)
      (div_nonneg (mul_nonneg hP.le (le_max_right _ _)) (Nw_pos hP hQ _).le)]
  field_simp

lemma Phi_continuous (a b : X) (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) :
    Continuous (Phi a b P Q hP hQ) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  simp only [Phi_integral]
  refine Continuous.div ?_ ?_ (fun p => (Nw_pos hP hQ p.2).ne')
  · fun_prop
  · unfold Nw
    fun_prop

lemma continuous_of_closed_graph_bdd [CompactSpace X]
    (f : X → ℝ) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (hG : IsClosed {p : X × ℝ | f p.1 = p.2}) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hK : IsCompact ({p : X × ℝ | f p.1 = p.2} ∩ (univ ×ˢ (C ∩ Icc (-B) B))) := by
    refine IsCompact.of_isClosed_subset (isCompact_univ.prod (isCompact_Icc (a := -B) (b := B)))
      (hG.inter (isClosed_univ.prod (hC.inter isClosed_Icc))) ?_
    rintro p ⟨-, hp⟩
    exact ⟨mem_univ _, hp.2.2⟩
  have himg : f ⁻¹' C =
      Prod.fst '' ({p : X × ℝ | f p.1 = p.2} ∩ (univ ×ˢ (C ∩ Icc (-B) B))) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, mem_univ _, hx, abs_le.mp (hB x)⟩, rfl⟩
    · rintro ⟨p, ⟨hp1, -, hp2, -⟩, rfl⟩
      have hp1' : f p.1 = p.2 := hp1
      simp only [mem_preimage]
      rw [hp1']
      exact hp2
  rw [himg]
  exact (hK.image continuous_fst).isClosed

lemma closed_of_nonneg (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (h0 : ∀ x, 0 ≤ f x) (hZ : IsClosed {x | f x = 0}) :
    IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
  have hint : ∀ μ : ProbabilityMeasure X, Integrable f (μ : Measure X) := fun μ =>
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
      simpa using hB x)
  have key : ∀ μ : ProbabilityMeasure X,
      ∫ x, f x ∂(μ : Measure X) = 0 ↔ (μ : Measure X) {x | f x = 0}ᶜ = 0 := by
    intro μ
    rw [integral_eq_zero_iff_of_nonneg (fun x => h0 x) (hint μ)]
    exact ae_iff
  rw [isClosed_iff_clusterPt]
  intro μ hμ
  set S : Set (ProbabilityMeasure X) := {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0}
    with hS
  have hne : (𝓝 μ ⊓ 𝓟 S).NeBot := hμ
  have hlim : Tendsto (fun ν : ProbabilityMeasure X => ν) (𝓝 μ ⊓ 𝓟 S) (𝓝 μ) :=
    tendsto_id'.mpr inf_le_left
  have hmem : ∀ᶠ ν in 𝓝 μ ⊓ 𝓟 S, ν ∈ S := mem_inf_of_right (mem_principal_self _)
  have h1 : (μ : Measure X) {x | f x = 0}ᶜ ≤
      liminf (fun ν : ProbabilityMeasure X => (ν : Measure X) {x | f x = 0}ᶜ) (𝓝 μ ⊓ 𝓟 S) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hZ.isOpen_compl
  have h2 : ∀ᶠ ν : ProbabilityMeasure X in 𝓝 μ ⊓ 𝓟 S,
      (ν : Measure X) {x | f x = 0}ᶜ = (0 : ENNReal) := by
    filter_upwards [hmem] with ν hν using (key ν).mp hν
  rw [liminf_congr h2, liminf_const] at h1
  exact (key μ).mpr (le_antisymm h1 zero_le)

end OMA304896

open MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_304896.main := by
  intro X _ _ _ _ f hf hbd
  obtain ⟨B, hB⟩ := hbd
  constructor
  · intro hS
    have hZ : IsClosed {x | f x = 0} := by
      have e : {x | f x = 0} = (fun x => diracProba x) ⁻¹'
          {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
        ext x
        show f x = 0 ↔ ∫ y, f y ∂(Measure.dirac x) = 0
        rw [integral_dirac]
      rw [e]
      exact hS.preimage continuous_diracProba
    by_cases hpos : ∃ a, 0 < f a
    · by_cases hneg : ∃ b, f b < 0
      · left
        obtain ⟨a, ha⟩ := hpos
        obtain ⟨b, hb⟩ := hneg
        have hQ : 0 < -f b := by linarith
        refine OMA304896.continuous_of_closed_graph_bdd f B hB ?_
        have e : {p : X × ℝ | f p.1 = p.2} = (OMA304896.Phi a b (f a) (-f b) ha hQ) ⁻¹'
            {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
          ext p
          have hN := (OMA304896.Nw_pos ha hQ p.2).ne'
          have hmax : max p.2 0 - max (-p.2) 0 = p.2 := by
            rcases le_total p.2 0 with h | h
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
            · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          have hnum : f a * -f b * f p.1 + -f b * max (-p.2) 0 * f a + f a * max p.2 0 * f b
              = f a * (-f b) * (f p.1 - p.2) := by
            linear_combination (f a * f b) * hmax
          simp only [mem_setOf_eq, mem_preimage, OMA304896.Phi_integral]
          rw [hnum, div_eq_zero_iff]
          constructor
          · intro h
            left
            rw [h, sub_self, mul_zero]
          · rintro (h | h)
            · have h3 : f a * (-f b) ≠ 0 := (mul_pos ha hQ).ne'
              have := (mul_eq_zero.mp h).resolve_left h3
              linarith
            · exact absurd h hN
        rw [e]
        exact hS.preimage (OMA304896.Phi_continuous a b (f a) (-f b) ha hQ)
      · right
        exact ⟨Or.inl fun x => not_lt.mp fun h => hneg ⟨x, h⟩, hZ⟩
    · right
      exact ⟨Or.inr fun x => not_lt.mp fun h => hpos ⟨x, h⟩, hZ⟩
  · rintro (hc | ⟨hsign | hsign, hZ⟩)
    · have := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (BoundedContinuousFunction.ofNormedAddCommGroup f hc B (fun x => by simpa using hB x))
      exact isClosed_eq this continuous_const
    · exact OMA304896.closed_of_nonneg f hf B hB hsign hZ
    · have := OMA304896.closed_of_nonneg (fun x => -f x) hf.neg B (by simpa using hB)
        (by simpa using hsign) (by simpa using hZ)
      simpa [integral_neg] using this
