import OMAStatements.S_mo_408102
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_408102

theorem sol408102 : type_of% @OMA.S_mo_408102.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro r C
    simp only [pair, hyperplane, nefBoundary, secantRay, blowupRay]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨C.d, r * C.d - C.m, by linarith, by linarith, by ring, by ring⟩
    · rintro ⟨p, q, hp, hq, hd, hm⟩
      rw [hd, hm]
      constructor
      · nlinarith
      · nlinarith
  · intro n c hc
    simp only [pair, antiCan, blowupRay]
    linarith
  · intro n c r
    simp only [pair, antiCan, secantRay]
    constructor <;> intro h <;> linarith
  · intro n c r h
    simp only [pair, antiCan, secantRay]
    linarith
  · intro r
    simp only [tripleInt, nefBoundary]
    ring
  · intro r D
    simp only [tripleInt, nefBoundary, planeTransform]
    ring
  · intro r
    simp only [tripleInt, planeTransform, hyperplane]
    ring
  · refine ⟨by decide, by decide, ?_⟩
    intro D
    simp only [tripleInt, nefBoundary]
    ring
  · rintro r (rfl | rfl) <;> exact ⟨by decide, by decide, by decide⟩
  · intro r hr
    simp only [pair, antiCan, secantRay]
    constructor
    · linarith
    · intro h
      linarith

end OMA.S_mo_408102

theorem OMA.solution : type_of% @OMA.S_mo_408102.main := OMA.S_mo_408102.sol408102
