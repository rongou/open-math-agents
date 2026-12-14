import OMAStatements.S_mo_335946

open OMA.S_mo_335946

open AlgebraicGeometry CategoryTheory Opposite


namespace OMA.P_mo_335946
end OMA.P_mo_335946

theorem OMA.solution : type_of% @OMA.S_mo_335946.main := by
  intro n k G H e A hA
  have nat : ∀ {S T : Scheme} (f : T ⟶ S) (z : H.obj (op S)),
      e.inv.app (op T) (H.map f.op z) = G.map f.op (e.inv.app (op S) z) := by
    intro S T f z
    exact NatTrans.naturality_apply e.inv f.op z
  let B : {I : Finset (Fin (n+1)) // I.card = n-k} → Chart H := fun i =>
    { mem := fun S z => (A i).mem S (e.inv.app (op S) z)
      restrict := by
        intro S T f z hz
        show (A i).mem T (e.inv.app (op T) (H.map f.op z))
        rw [nat]
        exact (A i).restrict f hz }
  refine ⟨B, ?_, fun i S z => Iff.rfl, ?_⟩
  · intro S z
    obtain ⟨U, hU1, hU2⟩ := hA S (e.inv.app (op S) z)
    refine ⟨U, hU1, ?_⟩
    intro i T f
    show (A i).mem T (e.inv.app (op T) (H.map f.op z)) ↔ _
    rw [nat]
    exact hU2 i T f
  · intro i
    have h1 : ∀ S (x : G.obj S), e.inv.app S (e.hom.app S x) = x := by
      intro S x
      simp
    have h2 : ∀ S (x : H.obj S), e.hom.app S (e.inv.app S x) = x := by
      intro S x
      simp
    let a : (A i).functor ≅ (B i).functor :=
      NatIso.ofComponents
        (fun S =>
          { hom := TypeCat.ofHom fun x =>
              ⟨e.hom.app S x.1, by
                show (A i).mem S.unop (e.inv.app (op S.unop) (e.hom.app S x.1))
                rw [h1]
                exact x.2⟩
            inv := TypeCat.ofHom fun x => ⟨e.inv.app S x.1, x.2⟩
            hom_inv_id := by
              ext x
              apply Subtype.ext
              exact h1 S x.1
            inv_hom_id := by
              ext x
              apply Subtype.ext
              exact h2 S x.1 })
        (by
          intro S T f
          ext x
          apply Subtype.ext
          exact NatTrans.naturality_apply e.hom f x.1)
    exact ⟨a, fun S x => rfl⟩
