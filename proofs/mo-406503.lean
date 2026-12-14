import OMAStatements.S_mo_406503

open CategoryTheory OMA.S_mo_406503

-- One term: 2-cells of a discrete hom-category are equality witnesses (destructured directly),
-- hcomp and NatTrans.prod give the circuit operations, and congrArg of app gives injectivity.
theorem OMA.solution : type_of% @OMA.S_mo_406503.main :=
  ⟨fun _ => ⟨⟨inferInstance⟩, fun _ _ _ _ => ⟨⟨fun ⟨η⟩ => IsDiscrete.eq_of_hom η, (· ▸ ⟨𝟙 _⟩)⟩, inferInstance⟩⟩,
   ⟨⟨inferInstance⟩, fun _ _ _ _ => ⟨fun ⟨⟨⟨h⟩⟩⟩ => h, fun h => ⟨⟨⟨h⟩⟩⟩⟩⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨α⟩⟩⟩ ⟨⟨⟨β⟩⟩⟩ => ⟨⟨⟨by simp_all⟩⟩⟩,
   fun _ _ _ _ => ⟨fun _ _ _ _ α β => ⟨α ◫ β⟩, fun _ _ _ _ α β => ⟨α.prod β⟩⟩,
   fun _ _ _ _ j _ _ _ _ h => congrArg (·.app j) h⟩
