import OMAStatements.S_arxiv_2508_10969

open OMA.S_arxiv_2508_10969

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_10969.main) := by
  intro hmain
  let T : Tableau 2 := ⟨1, 1, by omega, by omega, fun _ => ⟨0, by omega⟩⟩
  let U : Tableau 2 := ⟨1, 2, by omega, by omega, fun x => x.2⟩
  have hT : T.Increasing :=
    ⟨fun _ a b h => by have ha := a.isLt; have hb := b.isLt; dsimp [T] at ha hb; omega,
     fun _ a b h => by have ha := a.isLt; have hb := b.isLt; dsimp [T] at ha hb; omega⟩
  have hU : U.Increasing :=
    ⟨fun _ a b h => h,
     fun _ a b h => by have ha := a.isLt; have hb := b.isLt; dsimp [U] at ha hb; omega⟩
  have hprom : T.promotionDigraphs = U.promotionDigraphs := rfl
  have hEq : T = U := hmain 2 T U hT hU hprom
  have hcols : T.cols = U.cols := congrArg Tableau.cols hEq
  exact absurd hcols (by decide)
