import OMAStatements.S_mo_484119
import Mathlib

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_484119.main := by
  intro C _ D _ _ _ S T _ _ F m _ _ _
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal C
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0} C
  constructor
  intro K
  constructor
  intro c hc
  constructor
  apply isColimitOfReflects (Monad.forget T)
  exact isColimitOfPreserves F (isColimitOfPreserves (Monad.forget S) hc)
