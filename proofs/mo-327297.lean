import OMAStatements.S_mo_327297
-- Credit: @Oceanswave

/-!
Take the 6-vertex graph `K_6 \ (P_3 ⊔ P_3)` obtained from the complete graph on `Fin 6` by
removing the four edges `(0, 1)`, `(0, 2)`, `(3, 4)`, `(3, 5)`. Deleting edge `(0, 3)` leaves
a chordal graph (with simplicial elimination order `0, 3, 1, 2, 4, 5`) and contracting `(0, 3)`
produces `K_5`, so deletion-contraction terminates in depth `1`. By contrast, the graph is
not chordal and no single addition-identification step yields two chordal children.
-/

private def witnessAdj : OMA.S_mo_327297.Adj 6 := fun a b =>
  a != b && !((a == 0 && (b == 1 || b == 2)) || (b == 0 && (a == 1 || a == 2)) ||
              (a == 3 && (b == 4 || b == 5)) || (b == 3 && (a == 4 || a == 5)))

theorem OMA.solution : type_of% @OMA.S_mo_327297.main :=
  ⟨6, 1, witnessAdj, by decide, by decide, rfl, rfl⟩
