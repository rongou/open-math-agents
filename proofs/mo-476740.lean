import OMAStatements.S_mo_476740

-- Crux: For every simplicial set A and every Kan fibration p : A ⟶ Δ[1],
-- if A has a vertex, then there exists a simplicial map s : Δ[1] ⟶ A
-- such that s ≫ p = 𝟙 Δ[1].

open CategoryTheory CategoryTheory.Limits MorphismProperty Simplicial Opposite
open OMA.S_mo_476740

universe u v

private lemma sectionOfInterval {A : SSet.{u}} (p : A ⟶ Δ[1])
    (hp : kanFibrations p) (hA : A.Nonempty) :
    ∃ s : Δ[1] ⟶ A, s ≫ p = 𝟙 _ := by
  obtain ⟨a⟩ := hA
  let i := SSet.stdSimplex.obj₀Equiv (p.app _ a)
  have hi : SSet.stdSimplex.obj₀Equiv.symm i = p.app _ a :=
    Equiv.symm_apply_apply _ _
  have hs : CommSq (SSet.const a) (SSet.horn 1 i).ι p (𝟙 Δ[1]) := by
    constructor
    apply SSet.horn.hom_ext
    intro j hj
    have he : ∀ (a b : Fin 2), b ≠ a →
        SSet.stdSimplex.δ b = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm a) :
          (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
      intro a b
      fin_cases a <;> fin_cases b <;> intro h
      · exact (h rfl).elim
      · exact SSet.stdSimplex.δ_one_eq_const
      · exact SSet.stdSimplex.δ_zero_eq_const
      · exact (h rfl).elim
    have hc : SSet.stdSimplex.δ j = (SSet.const (p.app _ a) : Δ[0] ⟶ Δ[1]) :=
      hi ▸ he i j hj
    have hh := congrArg SSet.yonedaEquiv (show
        SSet.horn.ι i j hj ≫ SSet.const a ≫ p =
          SSet.horn.ι i j hj ≫ (SSet.horn 1 i).ι ≫ 𝟙 Δ[1] by
          simp [hc])
    simpa only [← Category.assoc, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι, SSet.comp_app,
      types_comp_apply] using hh
  letI := hp _ (SSet.modelCategoryQuillen.horn_ι_mem_J 1 i)
  exact ⟨hs.lift, hs.fac_right⟩

private lemma hornNonempty (n : ℕ) (i : Fin (n + 2)) :
    (SSet.horn.{u} (n + 1) i : SSet.{u}).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  letI : (Δ[n] : SSet.{u}).Nonempty := inferInstance
  exact SSet.nonempty_of_hom (SSet.horn.ι i j hj)

private lemma emptyFib {A B : SSet.{u}} (p : A ⟶ B) (hA : ¬ A.Nonempty) :
    kanFibrations p := by
  intro U V j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro a b sq
  letI := hornNonempty n i
  exact (hA (SSet.nonempty_of_hom a)).elim

private lemma initialEmpty {A : SSet.{u}} (hA : IsInitial A) : ¬ A.Nonempty := by
  intro h
  letI : A.Nonempty := h
  let E : SSet.{u} := (Functor.const _).obj PEmpty
  obtain ⟨e⟩ := SSet.nonempty_of_hom (hA.to E)
  exact PEmpty.elim e

private lemma weakNonempty {A B : SSet.{u}} {f : A ⟶ B} (hf : kanWeakEquivalences f)
    (hB : B.Nonempty) : A.Nonempty := by
  classical
  obtain ⟨M, i, p, _, hi, hp⟩ := hf
  obtain ⟨b⟩ := hB
  have hb : IsInitial (SSet.boundary.{u} 0 : SSet.{u}) := by
    apply SSet.isInitialOfNotNonempty
    rintro ⟨⟨x, hx⟩⟩
    simpa using hx
  let sq : CommSq (hb.to M) (SSet.boundary 0).ι p (SSet.const b) :=
    ⟨hb.hom_ext _ _⟩
  letI := hp _ (SSet.modelCategoryQuillen.boundary_ι_mem_I 0)
  have hm : M.Nonempty := ⟨SSet.yonedaEquiv sq.lift⟩
  by_contra hA
  let s : CommSq (𝟙 A) i (terminal.from A) (terminal.from M) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  letI := hi _ (emptyFib (terminal.from A) hA)
  letI := hm
  exact hA (SSet.nonempty_of_hom s.lift)

private lemma weakOfAnodyne {A B : SSet.{u}} {f : A ⟶ B}
    (hf : kanFibrations.llp f) : kanWeakEquivalences f :=
  ⟨B, f, 𝟙 B, Category.comp_id _, hf, rlp_of_isIso _ _⟩

private lemma weakOfIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] : kanWeakEquivalences f :=
  weakOfAnodyne (llp_of_isIso _ _)

private abbrev Point := Discrete PUnit.{u + 1}

private abbrev point : Point.{u}ᵒᵖ := op (Discrete.mk PUnit.unit)

private abbrev interval : SimplicialPresheaf.{u} Point.{u} :=
  (Functor.const _).obj (Δ[1] : SSet.{u})

private abbrev Slice := Over (interval.{u})

private abbrev Index := (Elements interval.{u})ᵒᵖ

private abbrev Diagrams := Index.{u} ⥤ SSet.{max u v}

private abbrev sliceFib : MorphismProperty Slice.{u} :=
  (kanFibrations.functorCategory _).inverseImage (Over.forget _)

private abbrev sliceTrivialFib : MorphismProperty Slice.{u} :=
  (kanTrivialFibrations.functorCategory _).inverseImage (Over.forget _)

private abbrev sliceWeak : MorphismProperty Slice.{u} :=
  (kanWeakEquivalences.functorCategory _).inverseImage (Over.forget _)

private def pointMap {F G : SimplicialPresheaf.{u} Point.{u}}
    (f : F.obj point ⟶ G.obj point) : F ⟶ G where
  app j := (F.map (eqToHom (Subsingleton.elim j point))) ≫ f ≫
    (G.map (eqToHom (Subsingleton.elim point j)))
  naturality j k h := by
    obtain rfl : j = point := Subsingleton.elim _ _
    obtain rfl : k = point := Subsingleton.elim _ _
    obtain rfl : h = 𝟙 point := Subsingleton.elim _ _
    simp

private lemma pointMap_app {F G : SimplicialPresheaf.{u} Point.{u}}
    (f : F.obj point ⟶ G.obj point) : (pointMap f).app point = f := by
  simp [pointMap]

private lemma pointExt {F G : SimplicialPresheaf.{u} Point.{u}} {f g : F ⟶ G}
    (h : f.app point = g.app point) : f = g := by
  apply NatTrans.ext
  funext j
  obtain rfl : j = point := Subsingleton.elim _ _
  exact h

private lemma sliceInitialEmpty :
    ¬ ((⊥_ Slice.{u}).left.obj point).Nonempty :=
  initialEmpty (initialIsInitial.isInitialObj
    (Over.forget interval.{u} ⋙ (evaluation _ _).obj point) _)

private lemma cofibrantSlice (U : Slice.{u}) :
    sliceTrivialFib.llp (initial.to U) := by
  intro A B g hg
  constructor
  intro a b sq
  let ev : Slice.{u} ⥤ SSet.{u} := Over.forget interval ⋙ (evaluation _ _).obj point
  have hinit : IsInitial (ev.obj (⊥_ Slice.{u})) :=
    initialIsInitial.isInitialObj ev _
  have hmono : Mono (ev.map (initial.to U)) := hinit.mono_from _
  have ht := hg point
  change SSet.modelCategoryQuillen.I.rlp (ev.map g) at ht
  rw [← SSet.rlp_monomorphisms] at ht
  letI := ht _ hmono
  let sq' : CommSq (ev.map a) (ev.map (initial.to U)) (ev.map g) (ev.map b) :=
    ⟨by simpa only [← Functor.map_comp] using congrArg ev.map sq.w⟩
  have hright : pointMap sq'.lift ≫ g.left = b.left := by
    apply pointExt
    change (pointMap sq'.lift).app point ≫ g.left.app point = b.left.app point
    rw [pointMap_app]
    exact sq'.fac_right
  have hl : pointMap sq'.lift ≫ A.hom = U.hom := by
    have he := congrArg (fun t : U.left ⟶ B.left => t ≫ B.hom) hright
    have hg' := congrArg (fun t : A.left ⟶ interval.{u} => pointMap sq'.lift ≫ t)
      (Over.w g).symm
    exact hg'.trans ((Category.assoc (pointMap sq'.lift) g.left B.hom).symm.trans
      (he.trans (Over.w b)))
  let l : U ⟶ A := Over.homMk (pointMap sq'.lift) hl
  exact CommSq.HasLift.mk' {
    l := l
    fac_left := initialIsInitial.hom_ext _ _
    fac_right := Over.OverMorphism.ext hright }

private lemma sliceTerminalFib {U : Slice.{u}} :
    sliceFib (terminal.from U) ↔ kanFibrations (U.hom.app point) := by
  let T : Slice.{u} := Over.mk (𝟙 interval)
  let e : T ≅ ⊤_ Slice.{u} := Over.mkIdTerminal.uniqueUpToIso terminalIsTerminal
  have h : terminal.from U = Over.mkIdTerminal.from U ≫ e.hom :=
    terminalIsTerminal.hom_ext _ _
  letI : (kanFibrations : MorphismProperty SSet.{u}).RespectsIso := by
    unfold kanFibrations
    infer_instance
  constructor
  · intro hf
    have hh := hf point
    change kanFibrations ((terminal.from U).left.app point) at hh
    rw [h, Over.comp_left, NatTrans.comp_app, Over.mkIdTerminal_from_left] at hh
    let ev : Slice.{u} ⥤ SSet.{u} := Over.forget interval ⋙ (evaluation _ _).obj point
    letI : IsIso (e.hom.left.app point) := ev.map_isIso e.hom
    exact (kanFibrations.cancel_right_of_respectsIso _ _).mp hh
  · intro hf j
    obtain rfl : j = point := Subsingleton.elim _ _
    change kanFibrations ((terminal.from U).left.app point)
    rw [h, Over.comp_left, NatTrans.comp_app, Over.mkIdTerminal_from_left]
    let ev : Slice.{u} ⥤ SSet.{u} := Over.forget interval ⋙ (evaluation _ _).obj point
    letI : IsIso (e.hom.left.app point) := ev.map_isIso e.hom
    exact (kanFibrations.cancel_right_of_respectsIso _ _).mpr hf

private lemma sliceSectionOrEmpty (U : Slice.{u}) (hf : sliceFib (terminal.from U)) :
    Nonempty ((⊤_ Slice.{u}) ⟶ U) ∨ Nonempty (U ⟶ ⊥_ Slice.{u}) := by
  by_cases h : (U.left.obj point).Nonempty
  · left
    obtain ⟨s, hs⟩ := sectionOfInterval _ (sliceTerminalFib.mp hf) h
    let T : Slice.{u} := Over.mk (𝟙 interval)
    let f : T ⟶ U := Over.homMk (pointMap s) (by
      apply pointExt
      change (pointMap s).app point ≫ U.hom.app point = 𝟙 _
      rw [pointMap_app]
      exact hs)
    exact ⟨Over.mkIdTerminal.from _ ≫ f⟩
  · right
    have hi := SSet.isInitialOfNotNonempty h
    let f : U.left ⟶ (⊥_ Slice.{u}).left := pointMap (hi.to _)
    exact ⟨Over.homMk f (pointExt (hi.hom_ext _ _))⟩

private lemma sliceReplacement (U : Slice.{u}) :
    ∃ (V : Slice.{u}) (f : U ⟶ V), sliceWeak f ∧ sliceFib (terminal.from V) := by
  let d := factorizationData (W₁ := SSet.modelCategoryQuillen.J.rlp.llp)
    (W₂ := SSet.modelCategoryQuillen.J.rlp) (U.hom.app point)
  let V : Slice.{u} := Over.mk ((Functor.const _).map d.p)
  let w : U.left ⟶ V.left := pointMap d.i
  have hw : w ≫ V.hom = U.hom := by
    apply pointExt
    change (pointMap (F := U.left) (G := V.left) d.i).app point ≫ d.p = U.hom.app point
    rw [pointMap_app]
    exact d.fac
  let f : U ⟶ V := Over.homMk w hw
  refine ⟨V, f, ?_, sliceTerminalFib.mpr d.hp⟩
  intro j
  obtain rfl : j = point := Subsingleton.elim _ _
  change kanWeakEquivalences (w.app point)
  change kanWeakEquivalences ((pointMap (F := U.left) (G := V.left) d.i).app point)
  rw [pointMap_app]
  exact weakOfAnodyne d.hi

private abbrev vertex (i : Fin 2) : Index.{u} :=
  op (op ⟨op (⦋0⦌, point.unop), SSet.stdSimplex.obj₀Equiv.symm i⟩)

private lemma noEndpointArrow (f : vertex.{u} 0 ⟶ vertex 1) : False := by
  have hh : f.unop.unop.val.unop.1 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  have he := f.unop.unop.property
  change (Δ[1] : SSet.{u}).map f.unop.unop.val.unop.1.op
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = SSet.stdSimplex.obj₀Equiv.symm 1 at he
  rw [hh, op_id, CategoryTheory.Functor.map_id] at he
  exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective he)

private lemma subsingletonEndpointArrow (j : Index.{u}) :
    Subsingleton (vertex 0 ⟶ j) := by
  constructor
  intro f g
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  apply Subtype.ext
  apply Quiver.Hom.unop_inj
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

-- The endpoint diagram is supported where the first endpoint has an arrow.
private abbrev witness : Diagrams.{u,v} :=
  coyoneda.obj (op (vertex 0)) ⋙ uliftFunctor.{v,u} ⋙ Functor.const _

private lemma witnessHasVertex : (witness.{u,v}.obj (vertex 0)).Nonempty := ⟨⟨𝟙 _⟩⟩

private lemma witnessMissingVertex : ¬ (witness.{u,v}.obj (vertex 1)).Nonempty :=
  fun ⟨a⟩ => noEndpointArrow a.down

private lemma fibrantWitness :
    (kanFibrations.{max u v}.functorCategory Index.{u}) (terminal.from witness.{u,v}) := by
  intro j
  have ht : IsTerminal ((⊤_ Diagrams.{u,v}).obj j) :=
    terminalIsTerminal.isTerminalObj ((evaluation _ _).obj j) _
  intro A B f hf
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  constructor
  intro a b sq
  letI := hornNonempty n i
  obtain ⟨x⟩ := SSet.nonempty_of_hom a
  letI : Subsingleton (vertex.{u} 0 ⟶ j) := subsingletonEndpointArrow j
  letI (k : SimplexCategoryᵒᵖ) : Subsingleton ((witness.{u,v}.obj j).obj k) :=
    inferInstanceAs (Subsingleton (ULift.{v} (vertex.{u} 0 ⟶ j)))
  exact CommSq.HasLift.mk' {
    l := SSet.const x
    fac_left := by
      ext k y
      exact Subsingleton.elim _ _
    fac_right := ht.hom_ext _ _ }

private instance indexCoproducts (a b : Index.{u}) :
    HasCoproductsOfShape (a ⟶ b) SSet.{max u v} :=
  letI : Small.{max u v} (a ⟶ b) := small_lift.{u,v} (a ⟶ b)
  hasCoproductsOfShape_of_small (C := SSet.{max u v}) (a ⟶ b)

-- The free diagram on a vertex at the same endpoint supplies a cofibrant test object.
private noncomputable abbrev generator : Diagrams.{u,v} :=
  (evaluationLeftAdjoint SSet.{max u v} (vertex.{u} 0)).obj (Δ[0] : SSet.{max u v})

private lemma cofibrantGenerator :
    (kanTrivialFibrations.{max u v}.functorCategory Index.{u}).llp (initial.to generator.{u,v}) := by
  let F := evaluationLeftAdjoint SSet.{max u v} (vertex.{u} 0)
  let adj := evaluationAdjunctionRight SSet.{max u v} (vertex.{u} 0)
  letI := adj.isLeftAdjoint
  intro A B g hg
  have hi : IsInitial (F.obj (⊥_ SSet.{max u v})) :=
    initialIsInitial.isInitialObj F _
  let e := initialIsInitial.uniqueUpToIso hi
  have h : initial.to generator.{u,v} = e.hom ≫ F.map (initial.to (Δ[0] : SSet.{max u v})) :=
    initialIsInitial.hom_ext _ _
  rw [h]
  haveI : HasLiftingProperty (F.map (initial.to (Δ[0] : SSet.{max u v}))) g := by
    apply (adj.hasLiftingProperty_iff _ _).mpr
    have ht := hg (vertex 0)
    change SSet.modelCategoryQuillen.I.rlp _ at ht
    rw [← SSet.rlp_monomorphisms] at ht
    exact ht _ (show Mono (initial.to (Δ[0] : SSet.{max u v})) by infer_instance)
  infer_instance

private lemma generatorHasVertex : (generator.{u,v}.obj (vertex 0)).Nonempty := by
  letI : (Δ[0] : SSet.{max u v}).Nonempty := inferInstance
  exact SSet.nonempty_of_hom (Sigma.ι (fun _ : vertex.{u} 0 ⟶ vertex 0 => (Δ[0] : SSet.{max u v})) (𝟙 _))

private lemma generatorMissingVertex : ¬ (generator.{u,v}.obj (vertex 1)).Nonempty := by
  let adj := evaluationAdjunctionRight SSet.{max u v} (vertex.{u} 0)
  let f : generator.{u,v} ⟶ witness :=
    (adj.homEquiv _ _).symm (SSet.yonedaEquiv.symm ⟨𝟙 _⟩)
  intro h
  letI := h
  exact witnessMissingVertex (SSet.nonempty_of_hom (f.app (vertex 1)))

private lemma terminalDiagramVertex (j : Index.{u}) : ((⊤_ Diagrams.{u,v}).obj j).Nonempty := by
  have ht : IsTerminal ((⊤_ Diagrams.{u,v}).obj j) :=
    terminalIsTerminal.isTerminalObj ((evaluation _ _).obj j) _
  letI : (Δ[0] : SSet.{max u v}).Nonempty := inferInstance
  exact SSet.nonempty_of_hom (ht.from (Δ[0] : SSet.{max u v}))

private lemma initialDiagramEmpty (j : Index.{u}) : ¬ ((⊥_ Diagrams.{u,v}).obj j).Nonempty :=
  initialEmpty (initialIsInitial.isInitialObj ((evaluation _ _).obj j) _)

private lemma cofibrantInitial {D : Type*} [Category* D] [HasInitial D]
    (T : MorphismProperty D) : T.llp (initial.to (⊥_ D)) := by
  rw [initialIsInitial.hom_ext (initial.to (⊥_ D)) (𝟙 _)]
  exact llp_of_isIso _ _

private lemma sliceWeakOfIso {U V : Slice.{u}} (f : U ⟶ V) [IsIso f] : sliceWeak f := by
  intro j
  let ev : Slice.{u} ⥤ SSet.{u} := Over.forget interval ⋙ (evaluation _ _).obj j
  exact weakOfIso (ev.map f)

private lemma sliceWeakToEmpty {U : Slice.{u}} (t : U ⟶ ⊥_ Slice.{u})
    (f : ⊥_ Slice.{u} ⟶ U) : sliceWeak f := by
  have hU : ¬ (U.left.obj point).Nonempty := by
    intro h
    letI := h
    exact sliceInitialEmpty (SSet.nonempty_of_hom (t.left.app point))
  intro j
  obtain rfl : j = point := Subsingleton.elim _ _
  let e := (SSet.isInitialOfNotNonempty sliceInitialEmpty).uniqueUpToIso
    (SSet.isInitialOfNotNonempty hU)
  have h : f.left.app point = e.hom := (SSet.isInitialOfNotNonempty sliceInitialEmpty).hom_ext _ _
  change kanWeakEquivalences (f.left.app point)
  rw [h]
  exact weakOfIso e.hom

private lemma noIntervalEquivalence :
    ¬ (admitsQuillenEquivalence sliceFib.{u} sliceTrivialFib.{u} sliceWeak.{u}
          (kanFibrations.{max u v}.functorCategory Index.{u})
          (kanTrivialFibrations.{max u v}.functorCategory Index.{u})
          (kanWeakEquivalences.{max u v}.functorCategory Index.{u}) ∨
        admitsQuillenEquivalence
          (kanFibrations.{max u v}.functorCategory Index.{u})
          (kanTrivialFibrations.{max u v}.functorCategory Index.{u})
          (kanWeakEquivalences.{max u v}.functorCategory Index.{u})
          sliceFib.{u} sliceTrivialFib.{u} sliceWeak.{u}) := by
  classical
  intro h
  rcases h with h | h
  · obtain ⟨L, R, adj, hFib, _, hEq⟩ := h
    letI := adj.isLeftAdjoint
    letI := adj.isRightAdjoint
    have hT : IsTerminal (R.obj (⊤_ Diagrams.{u,v})) :=
      terminalIsTerminal.isTerminalObj R _
    let e := hT.uniqueUpToIso (terminalIsTerminal (C := Slice.{u}))
    have hRf : sliceFib (terminal.from (R.obj witness.{u,v})) := by
      have hf := hFib (terminal.from witness.{u,v}) fibrantWitness
      have he : terminal.from (R.obj witness.{u,v}) = R.map (terminal.from witness.{u,v}) ≫ e.hom :=
        terminalIsTerminal.hom_ext _ _
      rw [he]
      intro j
      let ev : Slice.{u} ⥤ SSet.{u} := Over.forget interval ⋙ (evaluation _ _).obj j
      change kanFibrations (ev.map (R.map (terminal.from witness.{u,v}) ≫ e.hom))
      rw [ev.map_comp]
      exact RespectsIso.postcomp SSet.modelCategoryQuillen.J.rlp _ _ (hf j)
    rcases sliceSectionOrEmpty (R.obj witness.{u,v}) hRf with hs | ht
    · obtain ⟨s⟩ := hs
      let f := terminal.from (L.obj (⊤_ Slice.{u}))
      have hTrans : adj.homEquiv _ _ f = e.inv := hT.hom_ext _ _
      have hft : (kanFibrations.{max u v}.functorCategory Index.{u})
          (terminal.from (⊤_ Diagrams.{u,v})) := by
        rw [terminalIsTerminal.hom_ext (terminal.from (⊤_ Diagrams.{u,v})) (𝟙 _)]
        intro j
        change SSet.modelCategoryQuillen.J.rlp (𝟙 ((⊤_ Diagrams.{u,v}).obj j))
        exact rlp_of_isIso _ _
      have hRight : sliceWeak (adj.homEquiv _ _ f) := by
        rw [hTrans]
        exact sliceWeakOfIso e.inv
      have hWeak : (kanWeakEquivalences.{max u v}.functorCategory Index.{u}) f :=
        (hEq (cofibrantSlice _) hft f).mpr hRight
      let a := (adj.homEquiv (⊤_ Slice.{u}) witness.{u,v}).symm s
      letI := weakNonempty (hWeak (vertex 1)) (terminalDiagramVertex (vertex 1))
      exact witnessMissingVertex (SSet.nonempty_of_hom (a.app (vertex 1)))
    · obtain ⟨t⟩ := ht
      let f := (initialIsInitial.isInitialObj L _).to witness.{u,v}
      have hWeak := (hEq (cofibrantInitial sliceTrivialFib.{u}) fibrantWitness f).mpr
        (sliceWeakToEmpty t (adj.homEquiv _ _ f))
      have hNonempty := weakNonempty (hWeak (vertex 0)) witnessHasVertex
      exact initialEmpty (initialIsInitial.isInitialObj
        (L ⋙ (evaluation Index.{u} SSet.{max u v}).obj (vertex 0)) _) hNonempty
  · obtain ⟨L, R, adj, _, _, hEq⟩ := h
    letI := adj.isLeftAdjoint
    letI := adj.isRightAdjoint
    obtain ⟨V, f, hf, hV⟩ := sliceReplacement (L.obj generator.{u,v})
    let g := adj.homEquiv _ _ f
    have hg := (hEq cofibrantGenerator hV f).mp hf
    rcases sliceSectionOrEmpty V hV with hs | ht
    · obtain ⟨s⟩ := hs
      have hT : IsTerminal (R.obj (⊤_ Slice.{u})) :=
        terminalIsTerminal.isTerminalObj R _
      let a := hT.from (⊤_ Diagrams.{u,v}) ≫ R.map s
      letI := terminalDiagramVertex (vertex 1)
      exact generatorMissingVertex (weakNonempty (hg (vertex 1))
        (SSet.nonempty_of_hom (a.app (vertex 1))))
    · obtain ⟨t⟩ := ht
      have hI : sliceFib (terminal.from (⊥_ Slice.{u})) :=
        sliceTerminalFib.mpr (emptyFib _ sliceInitialEmpty)
      let a := ((initialIsInitial.isInitialObj L _).uniqueUpToIso
        (initialIsInitial (C := Slice.{u}))).hom
      have ha := (hEq (cofibrantInitial (kanTrivialFibrations.{max u v}.functorCategory Index.{u})) hI a).mp
        (sliceWeakOfIso a)
      letI := generatorHasVertex
      have hh := SSet.nonempty_of_hom ((g ≫ R.map t).app (vertex 0))
      exact initialDiagramEmpty (vertex 0) (weakNonempty (ha (vertex 0)) hh)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476740.main) := by
  intro h
  exact noIntervalEquivalence (h Point interval)
