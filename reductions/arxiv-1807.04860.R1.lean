import OMAStatements.S_arxiv_1807_04860
import Mathlib

namespace OMA.R_arxiv_1807_04860_R1

open OMA.S_arxiv_1807_04860
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

private lemma M_continuous (T : ℝ) : Continuous (fun θ : ℕ → ℝ => M θ T) := by
  apply isCompact_Icc.continuous_sSup
  unfold X
  fun_prop

private lemma phases_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ : ℕ → Ω → ℝ} (hθ : ∀ p, pdf.IsUniform (θ p) (Set.Icc (0 : ℝ) (2 * Real.pi)) μ) :
    ∀ p, AEMeasurable (θ p) μ := by
  intro p
  apply (hθ p).aemeasurable
  · rw [Real.volume_Icc, sub_zero]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- The tail in the merged statement depends only on the stipulated joint angle law. -/
private theorem tail_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (θ : ℕ → Ω → ℝ) (θ' : ℕ → Ω' → ℝ)
    (hi : iIndepFun θ μ) (hi' : iIndepFun θ' ν)
    (hu : ∀ p, pdf.IsUniform (θ p) (Set.Icc (0 : ℝ) (2 * Real.pi)) μ)
    (hu' : ∀ p, pdf.IsUniform (θ' p) (Set.Icc (0 : ℝ) (2 * Real.pi)) ν)
    (K T : ℝ) :
    μ {ω | K < |M (fun p => θ p ω) T - m T|} =
      ν {ω | K < |M (fun p => θ' p ω) T - m T|} := by
  let S : Set (ℕ → ℝ) := {x | K < |M x T - m T|}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (((M_continuous T).measurable.sub measurable_const).abs)
  have hθ := phases_aemeasurable hu
  have hθ' := phases_aemeasurable hu'
  have heq : μ.map (fun ω p => θ p ω) = ν.map (fun ω p => θ' p ω) := by
    rw [hi.map_fun_eq_infinitePi_map₀' hθ, hi'.map_fun_eq_infinitePi_map₀' hθ']
    congr 1
    funext p
    exact (hu p).trans (hu' p).symm
  change μ ((fun ω p => θ p ω) ⁻¹' S) = ν ((fun ω p => θ' p ω) ⁻¹' S)
  rw [← Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hθ) hS,
    ← Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hθ') hS, heq]

/-- Combining an upper and a lower tail and transferring across a uniformly tight error. -/
private theorem tight_of_two_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W G : ℝ → Ω → ℝ)
    (hupper : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
       μ {ω | K < G T ω} ≤ ε)
    (hlower : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
       μ {ω | G T ω < -K} ≤ ε)
    (herr : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
       μ {ω | K < |W T ω - G T ω|} ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T → μ {ω | K < |W T ω|} ≤ ENNReal.ofReal ε := by
  intro ε hε
  let δ := ENNReal.ofReal (ε/3)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨Ku,Tu,hu⟩ := hupper δ hδ
  obtain ⟨Kl,Tl,hl⟩ := hlower δ hδ
  obtain ⟨Ke,Te,he⟩ := herr δ hδ
  refine ⟨max Ku Kl + Ke,max (max Tu Tl) Te,fun T hT => ?_⟩
  have hu' := hu T ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  have hl' := hl T ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
  have he' := he T ((le_max_right _ _).trans hT)
  let E := {ω | Ke < |W T ω - G T ω|}
  let U := {ω | Ku < G T ω}
  let L := {ω | G T ω < -Kl}
  have hsub : {ω | max Ku Kl + Ke < |W T ω|} ⊆ (U ∪ L) ∪ E := by
    intro ω hw
    by_contra hn
    have hulem : G T ω ≤ Ku := le_of_not_gt fun e => hn (Or.inl (Or.inl e))
    have hllem : -Kl ≤ G T ω := le_of_not_gt fun e => hn (Or.inl (Or.inr e))
    have herror : |W T ω-G T ω| ≤ Ke := le_of_not_gt fun e => hn (Or.inr e)
    have hg : |G T ω| ≤ max Ku Kl := abs_le.mpr
      ⟨(neg_le_neg (le_max_right _ _)).trans hllem,hulem.trans (le_max_left _ _)⟩
    have ht := abs_add_le (W T ω-G T ω) (G T ω)
    simp only [sub_add_cancel] at ht
    exact (not_lt_of_ge (by linarith : |W T ω| ≤ max Ku Kl+Ke)) hw
  calc
    _ ≤ (μ U + μ L) + μ E := ((measure_mono hsub).trans (measure_union_le _ _)).trans
      (add_le_add_left (measure_union_le _ _) _)
    _ ≤ δ + δ + δ := add_le_add (add_le_add hu' hl') he'
    _ = ENNReal.ofReal ε := by
      dsimp [δ]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring


/-- A common realization of the angle model and a normalized Gaussian prime sum
whose maxima differ by a uniformly tight error. -/
def H1 : Prop :=
  ∃ (Ω : Type) (ms : MeasureSpace Ω),
    letI : MeasureSpace Ω := ms
    IsProbabilityMeasure (volume : Measure Ω) ∧
    ∃ (θ : ℕ → Ω → ℝ) (g : Bool × ℕ → Ω → ℝ),
      iIndepFun θ (volume : Measure Ω) ∧
      (∀ p, pdf.IsUniform (θ p) (Set.Icc (0 : ℝ) (2 * Real.pi)) (volume : Measure Ω)) ∧
      iIndepFun g (volume : Measure Ω) ∧
      (∀ i, HasLaw (g i) (gaussianReal 0 1) (volume : Measure Ω)) ∧
      let G := fun (T : ℝ) (ω : Ω) => sSup ((fun h : ℝ =>
      ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
        (g (false,p) ω * Real.cos (h * Real.log p) +
          g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))) ''
      Set.Icc (0 : ℝ) 1)
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
        (volume : Measure Ω) {ω | K < |M (fun p => θ p ω) T - G T ω|} ≤ ε

/-- Uniform upper tail of the recentered maximum for the normalized Gaussian prime sum. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (g : Bool × ℕ → Ω → ℝ),
    iIndepFun g (volume : Measure Ω) →
    (∀ i, HasLaw (g i) (gaussianReal 0 1) (volume : Measure Ω)) →
    let G := fun (T : ℝ) (ω : Ω) => sSup ((fun h : ℝ =>
      ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
        (g (false,p) ω * Real.cos (h * Real.log p) +
          g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))) ''
      Set.Icc (0 : ℝ) 1)
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
      (volume : Measure Ω) {ω | K < G T ω - m T} ≤ ε

/-- Uniform lower tail of the recentered maximum for the normalized Gaussian prime sum. -/
def H3 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (g : Bool × ℕ → Ω → ℝ),
    iIndepFun g (volume : Measure Ω) →
    (∀ i, HasLaw (g i) (gaussianReal 0 1) (volume : Measure Ω)) →
    let G := fun (T : ℝ) (ω : Ω) => sSup ((fun h : ℝ =>
      ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
        (g (false,p) ω * Real.cos (h * Real.log p) +
          g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))) ''
      Set.Icc (0 : ℝ) 1)
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
      (volume : Measure Ω) {ω | G T ω - m T < -K} ≤ ε


/-- The angle law transfers the coupled-model estimate to any probability space
in the original question. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1807_04860.main := by
  intro h1 h2 h3 Ω' _ _ θ' hi' hu' ε hε
  obtain ⟨Ω, ms, hp, θ, g, hi, hu, hg, hglaw, herr⟩ := h1
  letI : MeasureSpace Ω := ms
  letI : IsProbabilityMeasure (volume : Measure Ω) := hp
  let G := fun (T : ℝ) (ω : Ω) => sSup ((fun h : ℝ =>
      ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
        (g (false,p) ω * Real.cos (h * Real.log p) +
          g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))) ''
      Set.Icc (0 : ℝ) 1)
  let W := fun T ω => M (fun p => θ p ω) T - m T
  let Y := fun T ω => G T ω - m T
  have huG : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
      (volume : Measure Ω) {ω | K < Y T ω} ≤ δ :=
    h2 Ω g hg hglaw
  have hlG : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
      (volume : Measure Ω) {ω | Y T ω < -K} ≤ δ :=
    h3 Ω g hg hglaw
  have he : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
      (volume : Measure Ω) {ω | K < |W T ω - Y T ω|} ≤ δ := by
    simpa only [W,Y,sub_sub_sub_cancel_right] using herr
  obtain ⟨K,T₀,hK⟩ := tight_of_two_tails (volume : Measure Ω) W Y huG hlG he ε hε
  refine ⟨K,T₀,fun T hT => ?_⟩
  rw [← tail_eq (volume : Measure Ω) (volume : Measure Ω') θ θ' hi hi' hu hu' K T]
  exact hK T hT

end OMA.R_arxiv_1807_04860_R1
