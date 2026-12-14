import OMAStatements.S_mo_304615

open OMA.S_mo_304615

private lemma adj_apply_symm {MY MX : FlatModelCat} (adj : RingedFlatAdjunction MY MX)
    (A : MY.Obj) (E : MX.Obj) (f : MY.Hom A (adj.pushObj E)) :
    (adj.adj A E) ((adj.adj A E).symm f) = f :=
  (adj.adj A E).apply_symm_apply f

private lemma adj_symm_apply {MY MX : FlatModelCat} (adj : RingedFlatAdjunction MY MX)
    (A : MY.Obj) (E : MX.Obj) (g : MX.Hom (adj.pullObj A) E) :
    (adj.adj A E).symm ((adj.adj A E) g) = g :=
  (adj.adj A E).symm_apply_apply g

private lemma adj_inj {MY MX : FlatModelCat} (adj : RingedFlatAdjunction MY MX)
    (A : MY.Obj) (E : MX.Obj) {g₁ g₂ : MX.Hom (adj.pullObj A) E}
    (h : (adj.adj A E) g₁ = (adj.adj A E) g₂) : g₁ = g₂ := by
  have h' := congrArg (adj.adj A E).symm h
  rw [adj_symm_apply, adj_symm_apply] at h'
  exact h'

private lemma llp_adj_iff {MY MX : FlatModelCat} (adj : RingedFlatAdjunction MY MX)
    {A B : MY.Obj} {E F : MX.Obj} (i : MY.Hom A B) (p : MX.Hom E F) :
    HasLLP MX (adj.pullMap i) p ↔ HasLLP MY i (adj.pushMap p) := by
  constructor
  · intro hllp u v hcomm
    let u' : MX.Hom (adj.pullObj A) E := (adj.adj A E).symm u
    let v' : MX.Hom (adj.pullObj B) F := (adj.adj B F).symm v
    have hcomm' : MX.comp p u' = MX.comp v' (adj.pullMap i) := by
      apply adj_inj adj A F
      rw [adj.adj_nat_right, adj.adj_nat_left, adj_apply_symm, adj_apply_symm]
      exact hcomm
    rcases hllp u' v' hcomm' with ⟨h', h1', h2'⟩
    refine ⟨(adj.adj B E) h', ?_, ?_⟩
    · rw [← adj.adj_nat_left, h1', adj_apply_symm]
    · rw [← adj.adj_nat_right, h2', adj_apply_symm]
  · intro hllp u' v' hcomm'
    let u : MY.Hom A (adj.pushObj E) := (adj.adj A E) u'
    let v : MY.Hom B (adj.pushObj F) := (adj.adj B F) v'
    have hcomm : MY.comp (adj.pushMap p) u = MY.comp v i := by
      dsimp only [u, v]
      rw [← adj.adj_nat_right, ← adj.adj_nat_left, hcomm']
    rcases hllp u v hcomm with ⟨h, h1, h2⟩
    let h' : MX.Hom (adj.pullObj B) E := (adj.adj B E).symm h
    refine ⟨h', ?_, ?_⟩
    · apply adj_inj adj A E
      rw [adj.adj_nat_left, adj_apply_symm]
      exact h1
    · apply adj_inj adj B F
      rw [adj.adj_nat_right, adj_apply_symm]
      exact h2

private lemma push_preserves_fib {MY MX : FlatModelCat} (adj : RingedFlatAdjunction MY MX)
    {E F : MX.Obj} (p : MX.Hom E F) (hp : MX.IsFib p) : MY.IsFib (adj.pushMap p) := by
  rw [MY.fib_iff_rlp_trivCofib]
  intro A B i hi
  have hpi : MX.IsTrivCofib (adj.pullMap i) := adj.pull_preserves_trivCofib i hi
  have hllp : HasLLP MX (adj.pullMap i) p := (MX.fib_iff_rlp_trivCofib p).mp hp (adj.pullMap i) hpi
  exact (llp_adj_iff adj i p).mp hllp

private lemma quillen_iff_criteria {MY MX : FlatModelCat} (adj : RingedFlatAdjunction MY MX) :
    (IsQuillenAdjunction adj ↔
      ∀ {A B} (i : MY.Hom A B), MY.IsCofib i → MX.IsCofib (adj.pullMap i)) ∧
    (IsQuillenAdjunction adj ↔
      ∀ {E F} (p : MX.Hom E F), MX.IsTrivFib p → MY.IsTrivFib (adj.pushMap p)) := by
  have h1 : IsQuillenAdjunction adj ↔
      ∀ {A B} (i : MY.Hom A B), MY.IsCofib i → MX.IsCofib (adj.pullMap i) :=
    ⟨fun h => h.1, fun hc => ⟨hc, adj.pull_preserves_trivCofib⟩⟩
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · intro hcof E F p hp
    rw [MY.trivFib_iff_rlp_cofib]
    intro A B i hi
    have hpi : MX.IsCofib (adj.pullMap i) := hcof i hi
    have hllp : HasLLP MX (adj.pullMap i) p :=
      (MX.trivFib_iff_rlp_cofib p).mp hp (adj.pullMap i) hpi
    exact (llp_adj_iff adj i p).mp hllp
  · intro htf A B i hi
    rw [MX.cofib_iff_llp_trivFib]
    intro E F p hp
    have hpp : MY.IsTrivFib (adj.pushMap p) := htf p hp
    have hllp : HasLLP MY i (adj.pushMap p) :=
      (MY.cofib_iff_llp_trivFib i).mp hi (adj.pushMap p) hpp
    exact (llp_adj_iff adj i p).mpr hllp

private lemma epiP1ToI1_isTrivFib : SpanSheafModel.IsTrivFib epiP1ToI1 :=
  ⟨fun y => ⟨y, rfl⟩, fun y => ⟨false, by cases y; rfl⟩, fun y => ⟨y, rfl⟩⟩

private lemma push_epiP1ToI1_not_trivFib :
    ¬ F2ModelStruct.IsTrivFib (spanSheafAdj.pushMap epiP1ToI1) := by
  intro hsurj
  let y : (globalSections injSheaf1).Carrier := ⟨(true, ()), rfl⟩
  rcases hsurj y with ⟨x, hx⟩
  have hx0 : x.1.1 = false := x.2
  have hx1 : x.1.1 = true := congrArg (fun z : (globalSections injSheaf1).Carrier => z.1.1) hx
  rw [hx0] at hx1
  cases hx1

private lemma f2ZeroToOne_isCofib :
    F2ModelStruct.IsCofib (F2Hom.zero f2Zero f2One) := by
  intro E F p hp u v _
  rcases hp (v.toFun true) with ⟨x, hx⟩
  refine ⟨f2FromOne x, ?_, ?_⟩
  · cases u with | mk uf u0 _ =>
    simp only [F2Hom.comp, F2Hom.zero, f2FromOne, F2Hom.mk.injEq]
    funext a; cases a; exact u0.symm
  · cases v with | mk vf v0 _ =>
    simp only [F2Hom.comp, f2FromOne, F2Hom.mk.injEq]
    funext b
    cases b with
    | false => exact p.map_zero.trans v0.symm
    | true => exact hx

private lemma pull_f2ZeroToOne_not_cofib :
    ¬ SpanSheafModel.IsCofib (spanSheafAdj.pullMap (F2Hom.zero f2Zero f2One)) := by
  intro hcof
  let v : SpanSheafHom (constSheaf f2One) injSheaf1 :=
    { h1 := F2Hom.id f2One
      h12 := F2Hom.zero f2One f2Zero
      h2 := F2Hom.zero f2One f2Zero
      comm1 := rfl
      comm2 := rfl }
  let u : SpanSheafHom (constSheaf f2Zero) projSheaf1 :=
    SpanSheafHom.zero (constSheaf f2Zero) projSheaf1
  have hcomm : SpanSheafHom.comp epiP1ToI1 u =
      SpanSheafHom.comp v (spanSheafAdj.pullMap (F2Hom.zero f2Zero f2One)) := rfl
  rcases hcof epiP1ToI1 epiP1ToI1_isTrivFib u v hcomm with ⟨h, _, hph⟩
  have hc1 := congrArg (fun φ : F2Hom f2One f2One => φ.toFun true) h.comm1
  have hc2 := congrArg (fun φ : F2Hom f2One f2One => φ.toFun true) h.comm2
  change h.h1.toFun true = h.h12.toFun true at hc1
  change false = h.h12.toFun true at hc2
  have hh1 : h.h1.toFun true = false := hc1.trans hc2.symm
  have hph1 := congrArg (fun φ : SpanSheafHom (constSheaf f2One) injSheaf1 => φ.h1.toFun true) hph
  change h.h1.toFun true = true at hph1
  rw [hh1] at hph1
  cases hph1

theorem OMA.solution : type_of% @OMA.S_mo_304615.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro MY MX adj
    exact ⟨adj.pull_preserves_trivCofib, fun p hp => push_preserves_fib adj p hp⟩
  · intro MY MX adj
    exact quillen_iff_criteria adj
  · exact ⟨fun _ h => h, fun _ h => h⟩
  · refine ⟨epiP1ToI1_isTrivFib, push_epiP1ToI1_not_trivFib, f2ZeroToOne_isCofib,
            pull_f2ZeroToOne_not_cofib, ?_⟩
    intro hq
    exact pull_f2ZeroToOne_not_cofib (hq.1 (F2Hom.zero f2Zero f2One) f2ZeroToOne_isCofib)
