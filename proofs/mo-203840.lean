import OMAStatements.S_mo_203840
import Mathlib

namespace H203840

open TopologicalSpace

/-- Image of closed sets under a homeomorphism, as a map of hyperspaces. -/
def imageMap {α β : Type} [MetricSpace α] [MetricSpace β] (e : α ≃ₜ β) :
    Closeds α → Closeds β :=
  fun s => ⟨e '' s, e.isClosedMap _ s.2⟩

lemma uc_imageMap {α β : Type} [MetricSpace α] [MetricSpace β] (e : α ≃ₜ β)
    (he : UniformContinuous e) : UniformContinuous (imageMap e) := by
  let _ : UniformSpace (Set α) := UniformSpace.hausdorff α
  let _ : UniformSpace (Set β) := UniformSpace.hausdorff β
  rw [Closeds.isUniformEmbedding_coe.isUniformInducing.uniformContinuous_iff]
  exact (UniformContinuous.image_hausdorff he).comp Closeds.uniformContinuous_coe

noncomputable def homeo {α β : Type} [MetricSpace α] [MetricSpace β] [CompactSpace α]
    (e : α ≃ₜ β) : Closeds α ≃ₜ Closeds β := by
  haveI : CompactSpace β := e.compactSpace
  exact
  { toFun := imageMap e
    invFun := imageMap e.symm
    left_inv := fun s => by
      apply Closeds.ext
      simp [imageMap, Set.image_image]
    right_inv := fun s => by
      apply Closeds.ext
      simp [imageMap, Set.image_image]
    continuous_toFun :=
      (uc_imageMap e (CompactSpace.uniformContinuous_of_continuous e.continuous)).continuous
    continuous_invFun :=
      (uc_imageMap e.symm
        (CompactSpace.uniformContinuous_of_continuous e.symm.continuous)).continuous }

end H203840

theorem OMA.solution : type_of% @OMA.S_mo_203840.main := by
  intro X d₁ d₂ h hc
  let e : @Homeomorph X X d₁.toUniformSpace.toTopologicalSpace
      d₂.toUniformSpace.toTopologicalSpace :=
    @Homeomorph.mk X X d₁.toUniformSpace.toTopologicalSpace
      d₂.toUniformSpace.toTopologicalSpace (Equiv.refl X)
      (by rw [h]; exact continuous_id) (by rw [h]; exact continuous_id)
  exact ⟨@H203840.homeo X X d₁ d₂ hc e⟩
