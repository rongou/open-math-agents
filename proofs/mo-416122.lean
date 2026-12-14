import OMAStatements.S_mo_416122
open OMA.S_mo_416122
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416122.main) := fun h => by
  obtain ⟨L, p, e, -⟩ := h (fun I D => ⟨⟨∀ i, D i, ⟨fun i => (D i).2.some⟩⟩, fun i x => x i, fun X a => ⟨fun x i => a i x, fun _ => rfl, fun u hu => funext fun x => funext fun i => congrFun (hu i) x⟩⟩)
    (fun X e he => ⟨⟨{x // e x = x}, ⟨⟨_, congrFun he X.2.some⟩⟩⟩, (·.1), fun x => ⟨e x, congrFun he x⟩, rfl, funext fun y => Subtype.ext y.2⟩)
    (fun A B f => ⟨A, id, f, rfl, fun X a b h => ⟨a, ⟨rfl, h⟩, fun _ h => h.1⟩⟩) ⟨Bool, ⟨true⟩⟩ ⟨Bool, ⟨true⟩⟩ (fun _ => true) (fun _ => false)
  exact Bool.noConfusion (congrFun e L.2.some)
