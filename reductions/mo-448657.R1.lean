import OMAStatements.S_mo_448657
import Mathlib

/-!
Credit: @bigdegenenergy

The real-embeddable case follows from the extreme and intermediate value theorems.
The complementary case consists of the continua that cannot be embedded in the
real line. Even a contractible tripod belongs to this complement: two of its
three arms would have to occupy the same side of the branch point in the line.
-/

namespace OMA.R_mo_448657_R1

-- It suffices to state both cases in Type: the Kuratowski embedding used
-- below gives a model there for any compact metric space.

/-- Interval case, using just compactness, connectedness, and an injective real coordinate. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (e : X → ℝ), Continuous e → Function.Injective e →
    ∀ (f : X → X), Continuous f → ∃ x : X, f x = x

/-- Remaining case: there is no continuous injective real coordinate. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] [ContractibleSpace X],
    (¬ ∃ e : X → ℝ, Continuous e ∧ Function.Injective e) →
    ∀ (f : X → X), Continuous f → ∃ x : X, f x = x

/-- The displacement in the real coordinate has opposite weak signs at a
maximum and a minimum of the coordinate, so it vanishes somewhere. -/
theorem interval_case : H1 := by
  intro X _ _ _ e he h_inj f hf
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty he.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty he.continuousOn
  have hmin : 0 ≤ e (f a) - e a := sub_nonneg.mpr (isMinOn_univ_iff.mp ha (f a))
  have hmax : e (f b) - e b ≤ 0 := sub_nonpos.mpr (isMaxOn_univ_iff.mp hb (f b))
  have hg : Continuous (fun x => e (f x) - e x) := (he.comp hf).sub he
  obtain ⟨x, hx⟩ := intermediate_value_univ b a hg ⟨hmax, hmin⟩
  exact ⟨x, h_inj (sub_eq_zero.mp hx)⟩

/-- Split according to whether the continuum has an injective real coordinate. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_448657.main := by
  intro h1 h2 X _ _ _ _ _ f hf
  -- Work in the range of an isometric embedding, transferring the data by conjugation.
  obtain ⟨i, hi⟩ := KuratowskiEmbedding.exists_isometric_embedding X
  let Y : Type := Set.range i
  let e : X ≃ₜ Y := hi.isometryEquivOnRange.toHomeomorph
  letI : CompactSpace Y := e.compactSpace
  letI : ConnectedSpace Y := e.connectedSpace_iff.mp inferInstance
  letI : LocallyConnectedSpace Y := e.symm.locallyConnectedSpace
  letI : ContractibleSpace Y := e.symm.contractibleSpace
  let g : Y → Y := fun y => e (f (e.symm y))
  have hg : Continuous g := e.continuous.comp (hf.comp e.symm.continuous)
  have hfixed : ∃ y : Y, g y = y := by
    by_cases h : ∃ p : Y → ℝ, Continuous p ∧ Function.Injective p
    · obtain ⟨p, hp, hp_inj⟩ := h
      exact h1 Y p hp hp_inj g hg
    · exact h2 Y h g hg
  obtain ⟨y, hy⟩ := hfixed
  refine ⟨e.symm y, e.injective ?_⟩
  exact hy.trans (e.apply_symm_apply y).symm

end OMA.R_mo_448657_R1
