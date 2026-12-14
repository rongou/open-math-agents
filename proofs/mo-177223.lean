import OMAStatements.S_mo_177223
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_177223

theorem lsc_var {K 𝕜 : Type} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜] (U : Set K) :
    LowerSemicontinuous (fun L : Ball K 𝕜 => openVariation L U) := by
  unfold openVariation
  apply lowerSemicontinuous_ciSup
  · intro L
    refine ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact (RCLike.re_le_norm _).trans ((L.property g.val).trans g.property.1)
  · intro g
    have : Continuous (fun L : Ball K 𝕜 => RCLike.re (L.val g.val)) :=
      RCLike.continuous_re.comp ((WeakDual.eval_continuous g.val).comp continuous_subtype_val)
    exact this.lowerSemicontinuous

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_177223.main := by
  intro K 𝕜 _ _ _ _ F _ ε _
  letI : MeasurableSpace (OMA.S_mo_177223.Ball K 𝕜) := borel _
  haveI : BorelSpace (OMA.S_mo_177223.Ball K 𝕜) := ⟨rfl⟩
  have h1 := (OMA_Helpers.lsc_var (K := K) (𝕜 := 𝕜) Set.univ).measurable
  have h2 := (OMA_Helpers.lsc_var (K := K) (𝕜 := 𝕜) Fᶜ).measurable
  exact measurableSet_lt (h1.sub h2) measurable_const
