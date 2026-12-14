import OMAStatements.S_mo_149349

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet OMA.S_mo_149349
open scoped SSet.modelCategoryQuillen

namespace OMA.WeakKan

/-- A vertex of the standard simplex, regarded as a zero-simplex. -/
private def vertex {n : ℕ} (a : Fin (n + 1)) : Δ[n] _⦋0⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ a)

private lemma vertex_mem {n : ℕ} {i j a : Fin (n + 2)} (hj : j ≠ i) (ha : a ≠ j) :
    vertex a ∈ (horn (n + 1) i).obj _ := by
  apply (mem_horn_iff_notMem_range _ _).2
  exact ⟨j, hj, by rintro ⟨_, rfl⟩; exact ha rfl⟩

private lemma face_val {n : ℕ} (i j : Fin (n + 2)) (hj : j ≠ i) :
    (horn.face i j hj).val = stdSimplex.objEquiv.symm (SimplexCategory.δ j) := by
  rw [← horn.yonedaEquiv_ι, SSet.Subcomplex.yonedaEquiv_coe, horn.ι_ι]
  rfl

/-- A vertex of a face represents the corresponding vertex in the horn. -/
private lemma face_vertex {n : ℕ} (i j : Fin (n + 2)) (hj : j ≠ i)
    (a : Fin (n + 1)) :
    (horn (n + 1) i : SSet).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op
      (horn.face i j hj) =
      ⟨vertex (j.succAbove a), vertex_mem hj (Fin.succAbove_ne _ _)⟩ := by
  apply Subtype.ext
  change (Δ[n + 1] : SSet).map _ (horn.face i j hj).val = _
  rw [face_val, stdSimplex.map_objEquiv_symm]
  rfl

/-- Each included face contains the horn vertex opposite the missing face.
Its image determines the component of the filler. -/
private lemma fill_tuples {L V : Type} [Inhabited V] {n : ℕ} {i : Fin (n + 2)}
    (u : (horn (n + 1) i : SSet) ⟶ tuples L V) :
    ∃ a : Δ[n + 1] ⟶ tuples L V, (horn (n + 1) i).ι ≫ a = u := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  let xi : (horn (n + 1) i : SSet) _⦋0⦌ := ⟨vertex i, vertex_mem hj hj.symm⟩
  let w (t : Fin (n + 2)) : V :=
    if h : vertex t ∈ (horn (n + 1) i).obj _ then (u.app _ ⟨vertex t, h⟩).2 0
    else default
  let z : (tuples L V) _⦋n + 1⦌ := ((u.app _ xi).1, w)
  refine ⟨SSet.yonedaEquiv.symm z, horn.hom_ext _ _ ?_⟩
  intro j hj
  change (SSet.yonedaEquiv.symm z).app _ (horn.face i j hj).val = _
  rw [face_val, yonedaEquiv_symm_app_objEquiv_symm]
  apply Prod.ext
  · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj.symm
    have h := NatTrans.naturality_apply u (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op
      (horn.face i j hj)
    have heq : (horn (n + 1) i : SSet).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op
        (horn.face i j hj) = xi := by
      rw [face_vertex]
      exact Subtype.ext (congrArg vertex ha)
    rw [heq] at h
    exact congrArg (fun x : (tuples L V) _⦋0⦌ => x.1) h
  · funext a
    have h := NatTrans.naturality_apply u (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op
      (horn.face i j hj)
    rw [face_vertex] at h
    change w (j.succAbove a) = _
    rw [show w (j.succAbove a) =
      (u.app _ ⟨vertex (j.succAbove a), vertex_mem hj (Fin.succAbove_ne _ _)⟩).2 0
        from dif_pos (vertex_mem hj (Fin.succAbove_ne _ _))]
    exact congrArg (fun x : (tuples L V) _⦋0⦌ => x.2 0) h

private lemma kan_tuples (L V : Type) [Inhabited V] : KanComplex (tuples L V) := by
  apply KanComplex.iff.2
  intro n i g hg
  obtain ⟨a, ha⟩ := fill_tuples hg.desc
  refine ⟨a, fun j hj => ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, ha, hg.ι_desc]

/-- Switch from one map to the other at time one, vertex by vertex. -/
private noncomputable def interpolate {D : SSet} (g h : D ⟶ Y) : D ⊗ Δ[1] ⟶ Y where
  app _ := ↾fun x => ((), fun j => if (stdSimplex.objEquiv x.2).toOrderHom j = 0
    then (g.app _ x.1).2 j else (h.app _ x.1).2 j)
  naturality d e k := by
    apply TypeCat.homEquiv.injective
    funext x
    apply Prod.ext
    · rfl
    · funext j
      have hg := NatTrans.naturality_apply g k x.1
      have hh := NatTrans.naturality_apply h k x.1
      change (if (stdSimplex.objEquiv x.2).toOrderHom (k.unop.toOrderHom j) = 0
          then (g.app _ (D.map k x.1)).2 j else (h.app _ (D.map k x.1)).2 j) = _
      rw [hg, hh]
      rfl

private lemma interpolate_zero {D : SSet} (g h : D ⟶ Y) : ι₀ ≫ interpolate g h = g := by
  apply SSet.hom_ext
  intro d
  apply TypeCat.homEquiv.injective
  funext x
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · funext j
    change (if (0 : Fin 2) = 0
      then (g.app _ x).2 j else (h.app _ x).2 j) = _
    rw [if_pos rfl]
    rfl

private lemma interpolate_one {D : SSet} (g h : D ⟶ Y) : ι₁ ≫ interpolate g h = h := by
  apply SSet.hom_ext
  intro d
  apply TypeCat.homEquiv.injective
  funext x
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · funext j
    change (if (1 : Fin 2) = 0
      then (g.app _ x).2 j else (h.app _ x).2 j) = _
    rw [if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    rfl

private lemma interpolate_relative {A D : SSet} (m : A ⟶ D) (g h : D ⟶ Y)
    (hm : m ≫ g = m ≫ h) :
    (m ▷ Δ[1]) ≫ interpolate g h = fst A Δ[1] ≫ m ≫ g := by
  apply SSet.hom_ext
  intro d
  apply TypeCat.homEquiv.injective
  funext x
  apply Prod.ext
  · rfl
  · funext j
    have heq := ConcreteCategory.congr_hom (NatTrans.congr_app hm d) x.1
    change (g.app _ (m.app _ x.1)) = (h.app _ (m.app _ x.1)) at heq
    change (if (stdSimplex.objEquiv x.2).toOrderHom j = 0
      then (g.app _ (m.app _ x.1)).2 j else (h.app _ (m.app _ x.1)).2 j) = _
    rw [← heq]
    split <;> rfl

private lemma weak_filling : WeakFilling := by
  intro n i u b comm
  obtain ⟨a, ha⟩ := fill_tuples u
  refine ⟨a, interpolate (a ≫ f) b, ha, interpolate_zero _ _, interpolate_one _ _, ?_⟩
  have h : (horn (n + 1) i).ι ≫ a ≫ f = u ≫ f := by rw [← Category.assoc, ha]
  exact (interpolate_relative _ _ _ (h.trans comm)).trans
    (congrArg (fun a => fst (horn (n + 1) i : SSet) Δ[1] ≫ a) h)

private lemma project_fibration : Fibration project := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hg
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg
  refine ⟨fun {u b} sq => ?_⟩
  obtain ⟨a, ha⟩ := fill_tuples (u ≫ retract)
  refine ⟨⟨{ l := lift a b, fac_left := ?_, fac_right := by simp [project] }⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa [retract] using ha
  · simpa [project] using sq.w.symm

private lemma graph_project : graph ≫ project = f := by simp [graph, project]
private lemma graph_retract : graph ≫ retract = 𝟙 X := by simp [graph, retract]

private lemma graph_homotopy : Nonempty (Homotopy (retract ≫ graph) (𝟙 E)) := by
  refine ⟨⟨lift (fst E Δ[1] ≫ retract) (interpolate (retract ≫ f) project), ?_, ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · calc
        _ = retract := by simp [retract]
        _ = _ := by
          change retract = (retract ≫ graph) ≫ retract
          rw [Category.assoc, graph_retract, Category.comp_id]
    · calc
        _ = ι₀ ≫ interpolate (retract ≫ f) project := by simp [project]
        _ = retract ≫ f := interpolate_zero _ _
        _ = _ := by
          change retract ≫ f = (retract ≫ graph) ≫ project
          rw [Category.assoc, graph_project]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [retract]
    · simpa [project, ← Category.assoc] using interpolate_one (retract ≫ f) project
  · apply SSet.hom_ext
    intro d
    apply TypeCat.homEquiv.injective
    funext x
    exact False.elim x.1.2

/-- Edges of the source stay in one component. -/
private def component : π₀ X → Bool := π₀.lift (fun x => x.1) (by
  intro x y e
  have hs : e.edge.1 = x.1 := congrArg (fun z : X _⦋0⦌ => z.1) e.src_eq
  have ht : e.edge.1 = y.1 := congrArg (fun z : X _⦋0⦌ => z.1) e.tgt_eq
  exact hs.symm.trans ht)

private lemma not_surjective_comparison : ¬ Function.Surjective (mapπ₀ comparison) := by
  let z : E _⦋0⦌ := ((true, fun _ => false), base)
  have hz : z ∈ homotopyFiber.obj _ := Subcomplex.mem_ofSimplex_obj base
  intro hs
  obtain ⟨q, hq⟩ := hs (π₀.mk ⟨z, hz⟩)
  obtain ⟨x, rfl⟩ := π₀.mk_surjective q
  have h := congrArg (component ∘ mapπ₀ (homotopyFiber.ι ≫ retract)) hq
  have hx : x.1.1 = false := by
    obtain ⟨k, hk⟩ := (Subcomplex.mem_ofSimplex_obj_iff base (f.app _ x.1)).1 x.2
    exact (congrArg (fun b : Y _⦋0⦌ => b.2 0) hk).symm
  simp only [Function.comp_apply, mapπ₀_mk, component, π₀.lift_mk] at h
  change x.1.1 = true at h
  rw [hx] at h
  cases h

end OMA.WeakKan

open OMA.WeakKan in
theorem OMA.solution : type_of% @OMA.S_mo_149349.main :=
  ⟨kan_tuples Bool Bool, kan_tuples Unit Bool, project_fibration, graph_project,
    graph_retract, graph_homotopy, weak_filling, not_surjective_comparison⟩
