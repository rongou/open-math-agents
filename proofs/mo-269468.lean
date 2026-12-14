-- Credit: @zhibuzhibu
import OMAStatements.S_mo_269468

open AlgebraicGeometry CategoryTheory

namespace OMA.Work

private theorem pullback_identity_iso {S : Scheme} (f : S ⟶ S) :
    Nonempty ((Over.pullback f).obj (Over.mk (𝟙 S)) ≅ Over.mk (𝟙 S)) := by
  exact ⟨Over.isoMk (asIso (Limits.pullback.snd (𝟙 S) f)) (by simp)⟩

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_269468.main := by
  intro p hp h
  let S := Spec (CommRingCat.of (LaurentSeries (ZMod p)))
  obtain ⟨n, hn, hs⟩ := h (Over.mk (𝟙 S))
  obtain ⟨a, ha, hnot⟩ := hs 0
  exact hnot (OMA.Work.pullback_identity_iso _)
