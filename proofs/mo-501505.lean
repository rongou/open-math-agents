import OMAStatements.S_mo_501505

-- 2-cells of a locally discrete bicategory are ULift PLift equalities, so .1.1 extracts them;
-- a modification is built from the equation, its naturality filled by the autoParam.
theorem OMA.solution : type_of% @OMA.S_mo_501505.main := fun _ _ η θ =>
  ⟨(η.naturality ⟨·⟩ |>.1.1.1), (θ.naturality ⟨·⟩ |>.1.1.1), ⟨fun _ _ => by ext; subsingleton⟩, (·.some.1 _ |>.1.1), (⟨.mk fun _ => ⟨⟨·⟩⟩⟩)⟩
