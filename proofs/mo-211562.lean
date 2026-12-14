import OMAStatements.S_mo_211562
import Mathlib

open FirstOrder FirstOrder.Language OMA.S_mo_211562
def gae {G : Type} [Group G] (a : G ≃* G) :
    let _ := pureGroupStructure G
    G ≃[pureGroupLanguage] G := by
  let _ := pureGroupStructure G
  refine { a.toEquiv with map_fun' := fun {n} f args => ?_, map_rel' := fun {_} r _ => Empty.elim r }
  change PureGroupSymbol n at f
  cases f
  · exact map_one a
  · exact map_inv a (args 0)
  · exact map_mul a (args 0) (args 1)
theorem OMA.solution : type_of% @OMA.S_mo_211562.main := fun G _ H ⟨φ, hφ⟩ => by
  let _ := pureGroupStructure G
  have hChar : H.Characteristic := ⟨fun a => by
    ext x
    change a x ∈ H ↔ x ∈ H
    rw [hφ (a x), hφ x]
    exact StrongHomClass.realize_formula (gae a) φ (v := fun _ => x)⟩
  exact ⟨hChar, inferInstance⟩

