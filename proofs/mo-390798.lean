import OMAStatements.S_mo_390798

open OMA.S_mo_390798

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_390798.main := by
  intro C _ _
  refine ⟨fun h hi => MorphismProperty.of_isPushout h hi, fun i X hi => ?_⟩
  have := isStableUnderCoproductsOfShape_trivialCofibrations C WalkingPair
  apply MorphismProperty.colimMap (W := trivialCofibrations C) (J := Discrete WalkingPair)
  rintro ⟨⟨⟩⟩
  · exact hi
  · exact MorphismProperty.id_mem _ _
