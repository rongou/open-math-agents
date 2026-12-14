import OMAStatements.S_mo_23515
import Mathlib.CategoryTheory.Category.ULift

/- Crux. For every Waldhausen category b and integer-valued function r on its
objects, suppose r vanishes at every zero object, is constant along every weak
equivalence, and satisfies r(Y) = r(X) + r(Q) for every pushout square
X → Y, X → Z, Y → Q, Z → Q with X → Y a cofibration and Z zero.
For every two objects X and Y with r(X) ≠ r(Y), the based loops in |wS b|
given by the constant vertical 1-simplices on X and Y represent distinct
classes in the first homotopy group at the vertex given by the chosen zero.
The statement also holds after applying any universe lift to wS b. -/

open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory
open scoped Topology.Homotopy Simplicial BigOperators ZeroObject

namespace OMA.Mo23515

noncomputable section

open OMA.S_mo_23515

universe u v w
variable {D : Type u} [Category.{v} D]

private structure Rank (b : Waldhausen D) where
  value : D → ℤ
  zero : ∀ {Z : D}, IsZero Z → value Z = 0
  weak : ∀ {X Y : D} {f : X ⟶ Y}, b.we f → value X = value Y
  quotient : ∀ {X Y Z Q : D} {f : X ⟶ Y} {g : X ⟶ Z} {l : Y ⟶ Q} {r : Z ⟶ Q},
    b.cof f → IsZero Z → IsPushout f g l r → value Y = value X + value Q

private def rankAt {b : Waldhausen D} (r : Rank b) {n : SimplexCategory}
    (A : DiagramIndex n ⥤ D) (i j s : Ordinal n) (h : i ≤ j) : ℤ :=
  r.value (A.obj (atInterval h s))

private lemma rankAt_add {b : Waldhausen D} (r : Rank b) {n : SimplexCategory}
    {A : DiagramIndex n ⥤ D} (hA : IsWaldhausenDiagram b A)
    {i j k s : Ordinal n} (hij : i ≤ j) (hjk : j ≤ k) :
    rankAt r A i k s (hij.trans hjk) =
      rankAt r A i j s hij + rankAt r A j k s hjk :=
  r.quotient (hA.cof hij hjk) (hA.zero j s) (hA.quotient hij hjk)

private lemma rankAt_vert {b : Waldhausen D} (r : Rank b) {n : SimplexCategory}
    {A : DiagramIndex n ⥤ D} (hA : IsWaldhausenDiagram b A)
    {i j s t : Ordinal n} (hij : i ≤ j) (hst : s ≤ t) :
    rankAt r A i j s hij = rankAt r A i j t hij :=
  r.weak (hA.vertical hij hst)

private abbrev LiftWS (b : Waldhausen D) :=
  SSet.uliftFunctor.{w, max u v}.obj (wS b)

private abbrev RankCircle : TopCat.{w} := TopCat.of (ULift.{w} (AddCircle (1 : ℝ)))

private noncomputable def rankAffine {b : Waldhausen D} (r : Rank b) {n : SimplexCategory}
    (A : DiagramIndex n ⥤ D) : C(stdSimplex ℝ (Ordinal n), ℝ) where
  toFun x := ∑ i, x i * (rankAt r A 0 i 0 (Fin.zero_le i) : ℝ)
  continuous_toFun := by
    refine continuous_finset_sum _ (fun i _ ↦ ?_)
    exact (continuous_apply i |>.comp continuous_subtype_val).mul continuous_const

private lemma rankAffine_natural {b : Waldhausen D} (r : Rank b) {m n : SimplexCategory}
    (f : m ⟶ n) {A : DiagramIndex n ⥤ D} (hA : IsWaldhausenDiagram b A)
    (x : stdSimplex ℝ (Ordinal m)) :
    rankAffine r A (stdSimplex.map f.toOrderHom x) =
      rankAffine r (diagramIndexMap f ⋙ A) x +
        (rankAt r A 0 (f.toOrderHom 0) 0 (Fin.zero_le _) : ℝ) := by
  classical
  let g : Ordinal m → Ordinal n := f.toOrderHom
  let a (i : Ordinal n) : ℝ := rankAt r A 0 i 0 (Fin.zero_le _)
  have hsum : (∑ j, (stdSimplex.map g x) j * a j) = ∑ i, x i * a (g i) := by
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ g (fun i ↦ x i * a (g i))]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  change (∑ j, (stdSimplex.map g x) j * a j) = _ + a (g 0)
  rw [hsum]
  have ha (i : Ordinal m) :
      a (g i) = a (g 0) + (rankAt r (diagramIndexMap f ⋙ A) 0 i 0 (Fin.zero_le i) : ℝ) := by
    change (rankAt r A 0 (g i) 0 (Fin.zero_le _) : ℝ) =
      (rankAt r A 0 (g 0) 0 (Fin.zero_le _) : ℝ) +
        (rankAt r A (g 0) (g i) (g 0) (f.toOrderHom.monotone (Fin.zero_le i)) : ℝ)
    rw [← rankAt_vert r hA _ (Fin.zero_le (g 0)), ← Int.cast_add]
    exact congrArg (fun z : ℤ ↦ (z : ℝ))
      (rankAt_add r hA (Fin.zero_le (g 0)) (f.toOrderHom.monotone (Fin.zero_le i)))
  calc
    (∑ i, x i * a (g i)) =
        ∑ i, x i * (a (g 0) + (rankAt r (diagramIndexMap f ⋙ A) 0 i 0 (Fin.zero_le i) : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (x i * ·) (ha i)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, rankAffine, ContinuousMap.coe_mk]
      rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul, add_comm]

private lemma coe_int_rankCircle (n : ℤ) : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [← mul_one (n : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

private noncomputable def rankChart {b : Waldhausen D} (r : Rank b)
    {n : SimplexCategory} (A : DiagramIndex n ⥤ D) :
    C(stdSimplex ℝ (Ordinal n), RankCircle.{w}) :=
  ⟨fun x ↦ ULift.up (rankAffine r A x : AddCircle (1 : ℝ)),
    continuous_uliftUp.comp (AddCircle.continuous_mk' (1 : ℝ) |>.comp
      (rankAffine r A).continuous)⟩

set_option maxHeartbeats 1200000 in
private noncomputable def rankSingular {b : Waldhausen D} (r : Rank b) :
    LiftWS.{u,v,w} b ⟶ TopCat.toSSet.obj RankCircle.{max u v w} where
  app n := ↾fun A ↦ (TopCat.toSSetObjEquiv _ _).symm (rankChart r A.down.val)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro A
    let N := RankCircle.{max u v w}
    let e := TopCat.toSSetObjEquiv N n
    let e' := TopCat.toSSetObjEquiv N m
    let a := e.symm (rankChart r A.down.val)
    apply e'.injective
    change e' (e'.symm (rankChart r (diagramIndexMap f.unop ⋙ A.down.val))) =
      e' ((TopCat.toSSet.obj N).map f a)
    apply ContinuousMap.ext
    intro x
    calc
      _ = rankChart r (diagramIndexMap f.unop ⋙ A.down.val) x :=
        congrArg (fun h : C(_, N) ↦ h x) (e'.apply_symm_apply _)
      _ = rankChart r A.down.val (stdSimplex.map f.unop.toOrderHom x) := by
        change ULift.up (rankAffine r (diagramIndexMap f.unop ⋙ A.down.val) x : AddCircle (1 : ℝ))
          = ULift.up (rankAffine r A.down.val (stdSimplex.map f.unop.toOrderHom x) : AddCircle (1 : ℝ))
        rw [rankAffine_natural r f.unop A.down.property, AddCircle.coe_add,
          coe_int_rankCircle, add_zero]
      _ = e a (stdSimplex.map f.unop.toOrderHom x) :=
        congrArg (fun h : C(_, N) ↦ h _) (e.apply_symm_apply _).symm
      _ = _ := (TopCat.toSSetObjEquiv_naturality_apply f.unop a x).symm

private noncomputable def rankRealization {b : Waldhausen D} (r : Rank b) :
    SSet.toTop.obj (LiftWS.{u,v,w} b) ⟶ RankCircle.{max u v w} :=
  (sSetTopAdj.homEquiv _ _).symm (rankSingular r)

private noncomputable def simplexMap {S : SSet.{u}} {n : SimplexCategory}
    (a : S.obj (op n)) : C(stdSimplex ℝ (Ordinal n), SSet.toTop.obj S) :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app S).app (op n) a)

private lemma simplexMap_restrict {S : SSet.{u}} {n m : SimplexCategory}
    (a : S.obj (op n)) (f : m ⟶ n) (x : stdSimplex ℝ (Ordinal m)) :
    simplexMap (S.map f.op a) x = simplexMap a (stdSimplex.map f.toOrderHom x) := by
  unfold simplexMap
  have hh := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app S).naturality f.op) a
  change (sSetTopAdj.unit.app S).app (op m) (S.map f.op a) =
    (TopCat.toSSet.obj (SSet.toTop.obj S)).map f.op ((sSetTopAdj.unit.app S).app (op n) a) at hh
  rw [hh]
  exact TopCat.toSSetObjEquiv_naturality_apply f _ x

private lemma simplexMap_map {S T : SSet.{u}} (f : S ⟶ T) {n : SimplexCategory}
    (a : S.obj (op n)) (x : stdSimplex ℝ (Ordinal n)) :
    simplexMap (f.app _ a) x = SSet.toTop.map f (simplexMap a x) := by
  unfold simplexMap
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f) (op n)) a
  change (sSetTopAdj.unit.app T).app (op n) (f.app _ a) =
    (TopCat.toSSet.map (SSet.toTop.map f)).app _ ((sSetTopAdj.unit.app S).app _ a) at h
  rw [h]
  rfl

private lemma rankRealization_simplex {b : Waldhausen D} (r : Rank b) {n : SimplexCategory}
    (A : (LiftWS.{u,v,w} b).obj (op n)) (x : stdSimplex ℝ (Ordinal n)) :
    rankRealization r (simplexMap A x) =
      ULift.up (rankAffine r A.down.val x : AddCircle (1 : ℝ)) := by
  have h := (sSetTopAdj.homEquiv _ _).apply_symm_apply (rankSingular r)
  rw [Adjunction.homEquiv_unit] at h
  have hh := ConcreteCategory.congr_hom (NatTrans.congr_app h (op n)) A
  have he := congrArg (fun z ↦ TopCat.toSSetObjEquiv _ (op n) z x) hh
  exact he.trans (by
    change (TopCat.toSSetObjEquiv _ _ ((rankSingular r).app _ A)) x = _
    unfold rankSingular
    exact congrArg (fun f : C(stdSimplex ℝ (Ordinal n), RankCircle.{max u v w}) ↦ f x)
      ((TopCat.toSSetObjEquiv _ _).apply_symm_apply _))


private noncomputable def intervalSimplex : C(unitInterval, stdSimplex ℝ (Fin 2)) :=
  ⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩

private lemma intervalSimplex_zero : intervalSimplex 0 = stdSimplex.vertex 0 :=
  stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr stdSimplexHomeomorphUnitInterval_zero.symm

private lemma intervalSimplex_one : intervalSimplex 1 = stdSimplex.vertex 1 :=
  stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr stdSimplexHomeomorphUnitInterval_one.symm

private noncomputable def vertexPoint {S : SSet.{u}} (a : S.obj (op ⦋0⦌)) :
    SSet.toTop.obj S :=
  simplexMap a (stdSimplex.vertex 0)

private def vertexHom {n : SimplexCategory} (i : Ordinal n) : ⦋0⦌ ⟶ n :=
  SimplexCategory.Hom.mk (OrderHom.const _ i)

private lemma simplexMap_vertex {S : SSet.{u}} {n : SimplexCategory}
    (a : S.obj (op n)) (i : Ordinal n) :
    simplexMap a (stdSimplex.vertex i) = vertexPoint (S.map (vertexHom i).op a) := by
  rw [vertexPoint, simplexMap_restrict, stdSimplex.map_vertex]
  rfl

private noncomputable def edgePath {S : SSet.{u}} {z : S.obj (op ⦋0⦌)}
    (a : S.obj (op ⦋1⦌)) (h₀ : S.map (vertexHom 0).op a = z)
    (h₁ : S.map (vertexHom 1).op a = z) : Path (vertexPoint z) (vertexPoint z) where
  toContinuousMap := (simplexMap a).comp intervalSimplex
  source' := by
    change simplexMap a (intervalSimplex 0) = _
    rw [intervalSimplex_zero, simplexMap_vertex, h₀]
  target' := by
    change simplexMap a (intervalSimplex 1) = _
    rw [intervalSimplex_one, simplexMap_vertex, h₁]

private lemma edgePath_eval {S : SSet.{u}} {z : S.obj (op ⦋0⦌)}
    (a : S.obj (op ⦋1⦌)) (h₀ : S.map (vertexHom 0).op a = z)
    (h₁ : S.map (vertexHom 1).op a = z) (t : unitInterval) :
    edgePath a h₀ h₁ t = simplexMap a (intervalSimplex t) := rfl

private lemma rankAffine_edge {b : Waldhausen D} (r : Rank b)
    {A : DiagramIndex ⦋1⦌ ⥤ D} (hA : IsWaldhausenDiagram b A)
    (t : unitInterval) :
    rankAffine r A (intervalSimplex t) =
      (t : ℝ) * (rankAt r A 0 1 0 (Fin.zero_le _) : ℝ) := by
  change (∑ i : Fin 2, intervalSimplex t i * (rankAt r A 0 i 0 (Fin.zero_le i) : ℝ)) = _
  rw [Fin.sum_univ_two]
  have hz : rankAt r A 0 0 0 (Fin.zero_le _) = 0 := r.zero (hA.zero 0 0)
  rw [hz, Int.cast_zero, mul_zero, zero_add]
  rfl

private lemma quotient_paths_distinct {X : Type u} [TopologicalSpace X] {x : X}
    (p q : Path x x) (f : C(X, AddCircle (1 : ℝ))) (a b : ℤ)
    (hp : ∀ t : unitInterval, f (p t) = (((t : ℝ) * (a : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (hq : ∀ t : unitInterval, f (q t) = (((t : ℝ) * (b : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (hh : Path.Homotopic p q) : a = b := by
  have hx : f x = (0 : AddCircle (1 : ℝ)) := by simpa using hp 0
  let pa : Path (0 : ℝ) (a : ℝ) :=
    ⟨⟨fun t ↦ (t : ℝ) * (a : ℝ), continuous_subtype_val.mul continuous_const⟩, by simp, by simp⟩
  let pb : Path (0 : ℝ) (b : ℝ) :=
    ⟨⟨fun t ↦ (t : ℝ) * (b : ℝ), continuous_subtype_val.mul continuous_const⟩, by simp, by simp⟩
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let e : (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) ⁻¹' {f x} := ⟨0, by simpa using hx.symm⟩
  let ea : (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) ⁻¹' {f x} :=
    ⟨a, (coe_int_rankCircle a).trans hx.symm⟩
  let eb : (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) ⁻¹' {f x} :=
    ⟨b, (coe_int_rankCircle b).trans hx.symm⟩
  have ha : cov.monodromy (Path.Homotopic.Quotient.mk (p.map f.continuous)) e = ea := by
    apply cov.monodromy_eq_of_map_eq (Γ := Path.Homotopic.Quotient.mk pa)
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact (hp t).symm
  have hb : cov.monodromy (Path.Homotopic.Quotient.mk (q.map f.continuous)) e = eb := by
    apply cov.monodromy_eq_of_map_eq (Γ := Path.Homotopic.Quotient.mk pb)
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact (hq t).symm
  have hab : Path.Homotopic.Quotient.mk (p.map f.continuous) =
      Path.Homotopic.Quotient.mk (q.map f.continuous) :=
    Quotient.sound (hh.map f)
  rw [hab, hb] at ha
  exact Int.cast_injective (congrArg Subtype.val ha.symm)

private lemma rank_distinguishes_edges {b : Waldhausen D} (r : Rank b)
    {z : (LiftWS.{u,v,w} b).obj (op ⦋0⦌)}
    (a a' : (LiftWS.{u,v,w} b).obj (op ⦋1⦌))
    (a₀ : (LiftWS b).map (vertexHom 0).op a = z)
    (a₁ : (LiftWS b).map (vertexHom 1).op a = z)
    (a'₀ : (LiftWS b).map (vertexHom 0).op a' = z)
    (a'₁ : (LiftWS b).map (vertexHom 1).op a' = z)
    (hh : Path.Homotopic (edgePath a a₀ a₁) (edgePath a' a'₀ a'₁)) :
    rankAt r a.down.val 0 1 0 (Fin.zero_le _) =
      rankAt r a'.down.val 0 1 0 (Fin.zero_le _) := by
  let f : C(SSet.toTop.obj (LiftWS.{u,v,w} b), AddCircle (1 : ℝ)) :=
    (⟨ULift.down, continuous_uliftDown⟩ : C(RankCircle.{max u v w}, AddCircle (1 : ℝ))).comp
      (rankRealization r).hom
  refine quotient_paths_distinct _ _ f _ _ (fun t ↦ ?_) (fun t ↦ ?_) hh
  · change (rankRealization r (simplexMap a (intervalSimplex t))).down = _
    rw [rankRealization_simplex, rankAffine_edge r a.down.property]
  · change (rankRealization r (simplexMap a' (intervalSimplex t))).down = _
    rw [rankRealization_simplex, rankAffine_edge r a'.down.property]



private noncomputable def mixSimplex {n : SimplexCategory} (t : unitInterval)
    (a b : stdSimplex ℝ (Ordinal n)) : stdSimplex ℝ (Ordinal n) :=
  ⟨fun i ↦ (1 - (t : ℝ)) * a i + (t : ℝ) * b i, by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (a.property.1 i))
      (mul_nonneg t.property.1 (b.property.1 i)), ?_⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
    ring⟩

private lemma mixSimplex_zero {n : SimplexCategory} (a b : stdSimplex ℝ (Ordinal n)) :
    mixSimplex 0 a b = a := by
  ext i
  change (1 - (0 : ℝ)) * a i + 0 * b i = a i
  ring

private lemma mixSimplex_one {n : SimplexCategory} (a b : stdSimplex ℝ (Ordinal n)) :
    mixSimplex 1 a b = b := by
  ext i
  change (1 - (1 : ℝ)) * a i + 1 * b i = b i
  ring

private lemma mixSimplex_self {n : SimplexCategory} (t : unitInterval)
    (a : stdSimplex ℝ (Ordinal n)) : mixSimplex t a a = a := by
  ext i
  change (1 - (t : ℝ)) * a i + (t : ℝ) * a i = a i
  ring

private lemma mixSimplex_map {m n : SimplexCategory} (f : m ⟶ n) (t : unitInterval)
    (a b : stdSimplex ℝ (Ordinal m)) :
    mixSimplex t (stdSimplex.map f.toOrderHom a) (stdSimplex.map f.toOrderHom b) =
      stdSimplex.map f.toOrderHom (mixSimplex t a b) := by
  apply Subtype.ext
  let L := FunOnFinite.linearMap ℝ ℝ f.toOrderHom
  change (1 - (t : ℝ)) • L a.val + (t : ℝ) • L b.val =
    L ((1 - (t : ℝ)) • a.val + (t : ℝ) • b.val)
  rw [map_add, map_smul, map_smul]

private lemma edgePath_homotopy_simplex {S : SSet.{u}} {z : S.obj (op ⦋0⦌)}
    {n : SimplexCategory} (A : S.obj (op n)) (f g : ⦋1⦌ ⟶ n)
    (f₀ : S.map (vertexHom 0).op (S.map f.op A) = z)
    (f₁ : S.map (vertexHom 1).op (S.map f.op A) = z)
    (g₀ : S.map (vertexHom 0).op (S.map g.op A) = z)
    (g₁ : S.map (vertexHom 1).op (S.map g.op A) = z)
    (h : ∀ (t : unitInterval) (i : Fin 2),
      simplexMap A (mixSimplex t (stdSimplex.vertex (f.toOrderHom i))
        (stdSimplex.vertex (g.toOrderHom i))) = vertexPoint z) :
    Path.Homotopic (edgePath (S.map f.op A) f₀ f₁) (edgePath (S.map g.op A) g₀ g₁) := by
  let H (t : unitInterval × unitInterval) :=
    mixSimplex t.1 (stdSimplex.map f.toOrderHom (intervalSimplex t.2))
      (stdSimplex.map g.toOrderHom (intervalSimplex t.2))
  have hH : Continuous H := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Continuous.add (Continuous.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      ((continuous_apply i).comp (continuous_subtype_val.comp
        ((stdSimplex.continuous_map f.toOrderHom).comp (intervalSimplex.continuous.comp continuous_snd)))))
      (Continuous.mul (continuous_subtype_val.comp continuous_fst)
      ((continuous_apply i).comp (continuous_subtype_val.comp
        ((stdSimplex.continuous_map g.toOrderHom).comp (intervalSimplex.continuous.comp continuous_snd)))))
  refine ⟨⟨⟨simplexMap A ∘ H, (simplexMap A).continuous.comp hH⟩, ?_, ?_⟩, ?_⟩
  · intro s
    change simplexMap A (mixSimplex 0 _ _) = edgePath _ f₀ f₁ s
    rw [mixSimplex_zero, edgePath_eval, simplexMap_restrict]
  · intro s
    change simplexMap A (mixSimplex 1 _ _) = edgePath _ g₀ g₁ s
    rw [mixSimplex_one, edgePath_eval, simplexMap_restrict]
  · rintro t s (hs | hs)
    · have he : s = 0 := hs
      subst s
      change simplexMap A (mixSimplex t (stdSimplex.map f.toOrderHom (intervalSimplex 0))
        (stdSimplex.map g.toOrderHom (intervalSimplex 0))) = edgePath _ f₀ f₁ 0
      rw [intervalSimplex_zero, stdSimplex.map_vertex, stdSimplex.map_vertex, Path.source]
      exact h t 0
    · have he : s = 1 := hs
      subst s
      change simplexMap A (mixSimplex t (stdSimplex.map f.toOrderHom (intervalSimplex 1))
        (stdSimplex.map g.toOrderHom (intervalSimplex 1))) = edgePath _ f₀ f₁ 1
      rw [intervalSimplex_one, stdSimplex.map_vertex, stdSimplex.map_vertex, Path.target]
      exact h t 1

private lemma weak_injective_paths {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : WeakHomotopyEquivalence f) {x : X} (p q : Path x x)
    (h : Path.Homotopic (p.map f.hom.continuous) (q.map f.hom.continuous)) :
    Path.Homotopic p q := by
  let E := genLoopEquivOfUnique (X := X) (x := x) (Fin 1)
  let E' := genLoopEquivOfUnique (X := Y) (x := f x) (Fin 1)
  have he (l : Path x x) : E' (mapGenLoop f (E.symm l)) = l.map f.hom.continuous := by
    ext t
    rfl
  have hh : Path.Homotopic.Quotient.mk (E' (mapGenLoop f (E.symm p))) =
      Path.Homotopic.Quotient.mk (E' (mapGenLoop f (E.symm q))) := by
    rw [he, he]
    exact Quotient.sound h
  let T := HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := f x)
  have hm : mapHomotopyGroup f x 1 (Quotient.mk _ (E.symm p)) =
      mapHomotopyGroup f x 1 (Quotient.mk _ (E.symm q)) := T.injective hh
  have hq := (hf.2 x 0).1 hm
  have hk := congrArg (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)) hq
  change Path.Homotopic.Quotient.mk (E (E.symm p)) =
      Path.Homotopic.Quotient.mk (E (E.symm q)) at hk
  rw [E.apply_symm_apply, E.apply_symm_apply] at hk
  exact Quotient.exact hk

section Elementary

variable [HasZeroMorphisms D]

private abbrev Active {n : SimplexCategory} (p : Ordinal n →o Fin 2)
    (i : DiagramIndex n) : Prop := p i.1.left < p i.1.right

private def pieceObj {n : SimplexCategory} (z : D) (E : Fin 2 → D)
    (p q : Ordinal n →o Fin 2) (i : DiagramIndex n) : D :=
  if Active p i then E (q i.2) else z

private def pieceIsoAt {n : SimplexCategory} {z X : D} {E : Fin 2 → D}
    (e : ∀ j, X ≅ E j) {p q : Ordinal n →o Fin 2} {i : DiagramIndex n}
    (hi : Active p i) : pieceObj z E p q i ≅ X :=
  eqToIso (if_pos hi) ≪≫ (e (q i.2)).symm

private def pieceMap {n : SimplexCategory} {z X : D} {E : Fin 2 → D}
    (e : ∀ j, X ≅ E j) {p q : Ordinal n →o Fin 2} (i j : DiagramIndex n) :
    pieceObj z E p q i ⟶ pieceObj z E p q j :=
  if hi : Active p i then
    if hj : Active p j then
      (pieceIsoAt e hi ≪≫ (pieceIsoAt e hj).symm).hom
    else 0
  else 0

private lemma active_middle {n : SimplexCategory} {p : Ordinal n →o Fin 2}
    {i j k : DiagramIndex n} (f : i ⟶ j) (g : j ⟶ k)
    (hi : Active p i) (hk : Active p k) : Active p j := by
  have h₁ := p.monotone (leOfHom g.1.left)
  have h₂ := p.monotone (leOfHom f.1.right)
  dsimp only [Active] at *
  omega

private def piece {n : SimplexCategory} {z X : D} (hz : IsZero z) {E : Fin 2 → D}
    (e : ∀ j, X ≅ E j) (p q : Ordinal n →o Fin 2) : DiagramIndex n ⥤ D where
  obj := pieceObj z E p q
  map {i j} _ := pieceMap e i j
  map_id i := by
    by_cases hi : Active p i
    · simp [pieceMap, hi]
    · have hz' : IsZero (pieceObj z E p q i) := by simpa [pieceObj, hi] using hz
      exact hz'.eq_of_src _ _
  map_comp {i j k} f g := by
    by_cases hi : Active p i
    · by_cases hk : Active p k
      · have hj := active_middle f g hi hk
        simp [pieceMap, hi, hj, hk, Category.assoc]
      · by_cases hj : Active p j <;> simp [pieceMap, hi, hj, hk]
    · simp [pieceMap, hi]

private lemma piece_zero {n : SimplexCategory} {z X : D} (hz : IsZero z) {E : Fin 2 → D}
    (e : ∀ j, X ≅ E j) (p q : Ordinal n →o Fin 2) (i : DiagramIndex n)
    (hi : ¬ Active p i) : IsZero ((piece hz e p q).obj i) := by
  change IsZero (pieceObj z E p q i)
  simpa [pieceObj, hi] using hz

private lemma piece_iso {n : SimplexCategory} {z X : D} (hz : IsZero z) {E : Fin 2 → D}
    (e : ∀ j, X ≅ E j) (p q : Ordinal n →o Fin 2) {i j : DiagramIndex n} (f : i ⟶ j)
    (h : Active p i ↔ Active p j) : IsIso ((piece hz e p q).map f) := by
  by_cases hi : Active p i
  · have hj := h.mp hi
    unfold piece
    dsimp only
    rw [pieceMap, dif_pos hi, dif_pos hj]
    infer_instance
  · have hj := mt h.mpr hi
    exact (piece_zero hz e p q i hi).isIso (piece_zero hz e p q j hj) _

private lemma cof_of_zero_src (b : Waldhausen D) {X Y : D} (f : X ⟶ Y)
    (hz : IsZero X) : b.cof f := by
  let e := hz.iso b.isZero
  have h : f = e.hom ≫ b.isZero.to_ Y := hz.eq_of_src _ _
  rw [h]
  exact b.cof_comp _ _ (b.cof_iso _ inferInstance) (b.cof_from_zero _)

private lemma piece_diagram {n : SimplexCategory} (b : Waldhausen D)
    {z X : D} (hz : IsZero z) {E : Fin 2 → D} (e : ∀ j, X ≅ E j)
    (p q : Ordinal n →o Fin 2) : IsWaldhausenDiagram b (piece hz e p q) where
  zero i s := piece_zero hz e p q _ (lt_irrefl _)
  cof := by
    intro i j k s hij hjk
    by_cases h : p i < p j
    · apply b.cof_iso
      exact piece_iso hz e p q _ (show p i < p j ↔ p i < p k from
        ⟨fun _ ↦ h.trans_le (p.monotone hjk), fun _ ↦ h⟩)
    · exact cof_of_zero_src b _ (piece_zero hz e p q _ h)
  quotient := by
    intro i j k s hij hjk
    let A := piece hz e p q
    have comm : CommSq
        (A.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s)))
        (A.map (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s)))
        (A.map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s)))
        (A.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) :=
      ⟨by rw [← A.map_comp, ← A.map_comp]; congr 1⟩
    by_cases h : p i = p j
    · haveI := piece_iso hz e p q
        (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s))
        (show (p i < p j ↔ p j < p j) by rw [h])
      haveI := piece_iso hz e p q
        (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s))
        (show (p i < p k ↔ p j < p k) by rw [h])
      exact IsPushout.of_vert_isIso comm
    · have hp₁ := p.monotone hij
      have hp₂ := p.monotone hjk
      have hjk' : p j = p k := by omega
      haveI := piece_iso hz e p q
        (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s))
        (show (p i < p j ↔ p i < p k) by rw [hjk'])
      haveI := piece_iso hz e p q
        (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))
        (show (p j < p j ↔ p j < p k) by rw [hjk'])
      exact IsPushout.of_horiz_isIso comm
  vertical hij hst := b.we_iso _ (piece_iso hz e p q _ Iff.rfl)

private def elementary {n : SimplexCategory} (b : Waldhausen D)
    {z X : D} (hz : IsZero z) {E : Fin 2 → D} (e : ∀ j, X ≅ E j)
    (p q : Ordinal n →o Fin 2) : (LiftWS.{u,v,w} b).obj (op n) :=
  ⟨⟨piece hz e p q, piece_diagram b hz e p q⟩⟩

private lemma elementary_restrict {m n : SimplexCategory} (b : Waldhausen D)
    {z X : D} (hz : IsZero z) {E : Fin 2 → D} (e : ∀ j, X ≅ E j)
    (p q : Ordinal n →o Fin 2) (f : m ⟶ n) :
    (LiftWS.{u,v,w} b).map f.op (elementary b hz e p q) =
      elementary b hz e (p.comp f.toOrderHom) (q.comp f.toOrderHom) := rfl

private def baseSimplex {n : SimplexCategory} (b : Waldhausen D) {z : D} (hz : IsZero z) :
    (LiftWS.{u,v,w} b).obj (op n) :=
  elementary b hz (fun _ ↦ Iso.refl z) (OrderHom.const _ 0) (OrderHom.const _ 0)

private def constantEdge (b : Waldhausen D) {z : D} (hz : IsZero z) (X : D) :
    (LiftWS.{u,v,w} b).obj (op ⦋1⦌) :=
  elementary b hz (fun _ ↦ Iso.refl X) OrderHom.id OrderHom.id

private lemma piece_eq_const {n : SimplexCategory} {z X : D} (hz : IsZero z)
    {E : Fin 2 → D} (e : ∀ j, X ≅ E j) (p q : Ordinal n →o Fin 2)
    (hp : ∀ i j, p i = p j) :
    piece hz e p q = (Functor.const _).obj z := by
  apply CategoryTheory.Functor.ext (fun i ↦ if_neg (show ¬ Active p i from by
    change ¬ p i.1.left < p i.1.right
    rw [hp i.1.left i.1.right]
    exact lt_irrefl _)) ?_
  intro i j f
  exact (piece_zero hz e p q i (by
    change ¬ p i.1.left < p i.1.right
    rw [hp i.1.left i.1.right]
    exact lt_irrefl _)).eq_of_src _ _

private lemma elementary_eq_base {n : SimplexCategory} (b : Waldhausen D)
    {z X : D} (hz : IsZero z) {E : Fin 2 → D} (e : ∀ j, X ≅ E j)
    (p q : Ordinal n →o Fin 2) (hp : ∀ i j, p i = p j) :
    elementary b hz e p q = (baseSimplex.{u,v,w} b hz : (LiftWS b).obj (op n)) := by
  apply ULift.ext
  apply Subtype.ext
  exact (piece_eq_const hz e p q hp).trans
    (piece_eq_const hz _ _ _ (fun _ _ ↦ rfl)).symm

private lemma edge_vertex (b : Waldhausen D) {z : D} (hz : IsZero z) (X : D)
    (i : Fin 2) :
    (LiftWS.{u,v,w} b).map (vertexHom i).op (constantEdge b hz X) = baseSimplex b hz := by
  rw [constantEdge, elementary_restrict]
  exact elementary_eq_base b hz _ _ _ (fun _ _ ↦ rfl)

private lemma baseSimplex_eval {n : SimplexCategory} (b : Waldhausen D)
    {z : D} (hz : IsZero z) (x : stdSimplex ℝ (Ordinal n)) :
    simplexMap (baseSimplex.{u,v,w} b hz) x =
      vertexPoint (baseSimplex.{u,v,w} b hz) := by
  let f : n ⟶ ⦋0⦌ := SimplexCategory.Hom.mk (OrderHom.const _ 0)
  have h : (LiftWS.{u,v,w} b).map f.op (baseSimplex b hz) = baseSimplex b hz := rfl
  rw [← h, simplexMap_restrict, vertexPoint]
  congr 1
  exact Subsingleton.elim _ _

private lemma elementary_const_label (b : Waldhausen D)
    {z X : D} (hz : IsZero z) {E : Fin 2 → D} (e : ∀ j, X ≅ E j)
    (j : Fin 2) :
    elementary.{u,v,w} b hz e OrderHom.id (OrderHom.const _ j) =
      constantEdge b hz (E j) := by
  apply ULift.ext
  apply Subtype.ext
  change piece hz e OrderHom.id (OrderHom.const _ j) =
    piece hz (fun _ ↦ Iso.refl (E j)) OrderHom.id OrderHom.id
  refine CategoryTheory.Functor.hext (fun i ↦ ?_) ?_
  · change (if Active OrderHom.id i then E j else z) =
      (if Active OrderHom.id i then E j else z)
    rfl
  intro i k f
  apply heq_of_eq
  change pieceMap (p := OrderHom.id) (q := OrderHom.const _ j) e i k =
    pieceMap (p := OrderHom.id) (q := OrderHom.id) (fun _ ↦ Iso.refl (E j)) i k
  by_cases hi : Active OrderHom.id i
  · by_cases hk : Active OrderHom.id k
    · simp only [pieceMap, dif_pos hi, dif_pos hk, pieceIsoAt, Iso.trans_hom, Iso.symm_hom,
        Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc,
        Iso.inv_hom_id_assoc]
      change (eqToIso _).hom ≫ (e j).inv ≫ ((e j).hom ≫ (eqToIso _).inv) = _
      simp only [Iso.inv_hom_id_assoc, Category.id_comp, Iso.trans_inv, Iso.symm_inv,
        Iso.refl_hom, Category.id_comp, eqToIso.hom, eqToIso.inv] <;> rfl
    · simp only [pieceMap, dif_pos hi, dif_neg hk]
      rfl
  · simp only [pieceMap, dif_neg hi]
    rfl

private def edge01 : ⦋1⦌ ⟶ ⦋2⦌ := mkOfLe 0 1 (by decide)
private def edge02 : ⦋1⦌ ⟶ ⦋2⦌ := mkOfLe 0 2 (by decide)
private def edge12 : ⦋1⦌ ⟶ ⦋2⦌ := mkOfLe 1 2 (by decide)

private lemma elementary_vertex {n : SimplexCategory} (b : Waldhausen D)
    {z X : D} (hz : IsZero z) {E : Fin 2 → D} (e : ∀ j, X ≅ E j)
    (p q : Ordinal n →o Fin 2) (i : Ordinal n) :
    (LiftWS.{u,v,w} b).map (vertexHom i).op (elementary b hz e p q) = baseSimplex b hz := by
  rw [elementary_restrict]
  exact elementary_eq_base b hz _ _ _ (fun _ _ ↦ rfl)

private lemma mix_base {n : SimplexCategory} (b : Waldhausen D)
    {z : D} (hz : IsZero z) (A : (LiftWS.{u,v,w} b).obj (op n))
    (f : ⦋1⦌ ⟶ n) (h : (LiftWS b).map f.op A = baseSimplex b hz)
    (t : unitInterval) (i j : Fin 2) :
    simplexMap A (mixSimplex t (stdSimplex.vertex (f.toOrderHom i))
      (stdSimplex.vertex (f.toOrderHom j))) = vertexPoint (baseSimplex b hz) := by
  rw [← stdSimplex.map_vertex (f := f.toOrderHom), ← stdSimplex.map_vertex (f := f.toOrderHom),
    mixSimplex_map f, ← simplexMap_restrict, h, baseSimplex_eval]

private lemma edgePath_congr {S : SSet.{u}} {z : S.obj (op ⦋0⦌)}
    {a a' : S.obj (op ⦋1⦌)} (h : a = a')
    (h₀ : S.map (vertexHom 0).op a = z) (h₁ : S.map (vertexHom 1).op a = z) :
    edgePath a h₀ h₁ = edgePath a' (h ▸ h₀) (h ▸ h₁) := by
  subst a'
  rfl

private lemma iso_edge_homotopic (b : Waldhausen D) {z X Y : D} (hz : IsZero z)
    (e : X ≅ Y) :
    Path.Homotopic
      (edgePath (constantEdge.{u,v,w} b hz X) (edge_vertex b hz X 0) (edge_vertex b hz X 1))
      (edgePath (constantEdge.{u,v,w} b hz Y) (edge_vertex b hz Y 0) (edge_vertex b hz Y 1)) := by
  let E : Fin 2 → D := Fin.cases X (fun _ ↦ Y)
  let e' (j : Fin 2) : X ≅ E j := Fin.cases (motive := fun i ↦ X ≅ E i) (Iso.refl X)
    (fun _ ↦ e) j
  let p := (σ (0 : Fin 2)).toOrderHom
  let q := (σ (1 : Fin 2)).toOrderHom
  let H := elementary.{u,v,w} b hz e' q p
  let L := elementary.{u,v,w} b hz e' p q
  let M := elementary.{u,v,w} b hz e' OrderHom.id OrderHom.id
  let S := LiftWS.{u,v,w} b
  have hX : S.map edge01.op H = constantEdge b hz X := by
    change S.map edge01.op (elementary b hz e' q p) = _
    rw [elementary_restrict]
    have hp : p.comp edge01.toOrderHom = OrderHom.const _ 0 := by ext i; fin_cases i <;> rfl
    have hq : q.comp edge01.toOrderHom = OrderHom.id := by ext i; fin_cases i <;> rfl
    rw [hp, hq]
    exact elementary_const_label b hz e' 0
  have hY : S.map edge12.op L = constantEdge b hz Y := by
    change S.map edge12.op (elementary b hz e' p q) = _
    rw [elementary_restrict]
    have hp : p.comp edge12.toOrderHom = OrderHom.id := by ext i; fin_cases i <;> rfl
    have hq : q.comp edge12.toOrderHom = OrderHom.const _ 1 := by ext i; fin_cases i <;> rfl
    rw [hp, hq]
    exact elementary_const_label b hz e' 1
  have hHM : S.map edge02.op H = M := by
    change S.map edge02.op (elementary b hz e' q p) = _
    rw [elementary_restrict]
    have hp : p.comp edge02.toOrderHom = OrderHom.id := by ext i; fin_cases i <;> rfl
    have hq : q.comp edge02.toOrderHom = OrderHom.id := by ext i; fin_cases i <;> rfl
    rw [hp, hq]
  have hLM : S.map edge02.op L = M := by
    change S.map edge02.op (elementary b hz e' p q) = _
    rw [elementary_restrict]
    have hp : p.comp edge02.toOrderHom = OrderHom.id := by ext i; fin_cases i <;> rfl
    have hq : q.comp edge02.toOrderHom = OrderHom.id := by ext i; fin_cases i <;> rfl
    rw [hp, hq]
  have hH0 : S.map edge12.op H = baseSimplex b hz := by
    change S.map edge12.op (elementary b hz e' q p) = _
    rw [elementary_restrict]
    apply elementary_eq_base
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hL0 : S.map edge01.op L = baseSimplex b hz := by
    change S.map edge01.op (elementary b hz e' p q) = _
    rw [elementary_restrict]
    apply elementary_eq_base
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hv (i : Fin 2) : S.map (vertexHom i).op M = baseSimplex b hz :=
    elementary_vertex b hz e' _ _ i
  have hh := edgePath_homotopy_simplex H edge01 edge02
    (hX ▸ edge_vertex b hz X 0) (hX ▸ edge_vertex b hz X 1)
    (hHM ▸ hv 0) (hHM ▸ hv 1) (by
      intro t i
      fin_cases i
      · change simplexMap H (mixSimplex t (stdSimplex.vertex 0) (stdSimplex.vertex 0)) = _
        rw [mixSimplex_self, simplexMap_vertex, elementary_vertex]
      · exact mix_base b hz H edge12 hH0 t 0 1)
  have hl := edgePath_homotopy_simplex L edge02 edge12
    (hLM ▸ hv 0) (hLM ▸ hv 1)
    (hY ▸ edge_vertex b hz Y 0) (hY ▸ edge_vertex b hz Y 1) (by
      intro t i
      fin_cases i
      · exact mix_base b hz L edge01 hL0 t 0 1
      · change simplexMap L (mixSimplex t (stdSimplex.vertex 2) (stdSimplex.vertex 2)) = _
        rw [mixSimplex_self, simplexMap_vertex, elementary_vertex])
  rw [edgePath_congr hX, edgePath_congr hHM] at hh
  rw [edgePath_congr hLM, edgePath_congr hY] at hl
  exact hh.trans hl

end Elementary

section Model

private lemma pushout_gluing {A X Y P A' X' Y' P' : D}
    {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P}
    {f' : A' ⟶ X'} {g' : A' ⟶ Y'} {l' : X' ⟶ P'} {r' : Y' ⟶ P'}
    (a : A ⟶ A') (x : X ⟶ X') (y : Y ⟶ Y') (p : P ⟶ P')
    (h : IsPushout f g l r) (h' : IsPushout f' g' l' r')
    (hf : f ≫ x = a ≫ f') (hg : g ≫ y = a ≫ g')
    (hl : l ≫ p = x ≫ l') (hr : r ≫ p = y ≫ r')
    [IsIso a] [IsIso x] [IsIso y] : IsIso p := by
  have h'' : IsPushout f' g' (inv x ≫ l) (inv y ≫ r) :=
    h.of_iso (asIso a) (asIso x) (asIso y) (Iso.refl P) hf hg (by simp) (by simp)
  let q := h'.desc (inv x ≫ l) (inv y ≫ r) h''.w
  have hq₁ : l' ≫ q = inv x ≫ l := h'.inl_desc ..
  have hq₂ : r' ≫ q = inv y ≫ r := h'.inr_desc ..
  refine ⟨⟨q, h.hom_ext ?_ ?_, h'.hom_ext ?_ ?_⟩⟩
  · rw [← Category.assoc, hl, Category.assoc, hq₁]
    simp
  · rw [← Category.assoc, hr, Category.assoc, hq₂]
    simp
  · rw [← Category.assoc, hq₁, Category.assoc, hl]
    simp
  · rw [← Category.assoc, hq₂, Category.assoc, hr]
    simp

private def monoWaldhausen (z : D) (hz : IsZero z) [HasPushouts D]
    (stable : ∀ {A X Y P : D} {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P},
      Mono f → IsPushout f g l r → Mono r) : Waldhausen D where
  zero := z
  isZero := hz
  cof _ _ f := Mono f
  we _ _ f := IsIso f
  cof_iso f h := by letI := h; infer_instance
  we_iso _ h := h
  cof_comp f g h k := by letI := h; letI := k; infer_instance
  we_comp f g h k := by letI := h; letI := k; infer_instance
  cof_from_zero _ := ⟨fun {_} _ _ _ ↦ hz.eq_of_tgt _ _⟩
  pushout_exists _ _ _ := inferInstance
  cobase_change h k := stable h k
  gluing a x y p _ _ h h' hf hg hl hr ha hx hy := by
    letI := ha
    letI := hx
    letI := hy
    exact pushout_gluing a x y p h h' hf hg hl hr

private abbrev V := FGModuleCat.{0} ℚ
private abbrev Colored := V × V

private instance : HasZeroMorphisms Colored where
  zero X Y := ⟨(0, 0)⟩
  comp_zero := by intros; exact Prod.ext (by simp) (by simp)
  zero_comp := by intros; exact Prod.ext (by simp) (by simp)

private lemma colorZero : IsZero ((0, 0) : Colored) := by
  refine ⟨fun X ↦ ⟨⟨⟨(0, 0)⟩, fun f ↦ ?_⟩⟩, fun X ↦ ⟨⟨⟨(0, 0)⟩, fun f ↦ ?_⟩⟩⟩
  · exact Prod.ext ((isZero_zero V).eq_of_src _ _) ((isZero_zero V).eq_of_src _ _)
  · exact Prod.ext ((isZero_zero V).eq_of_tgt _ _) ((isZero_zero V).eq_of_tgt _ _)

private abbrev firstColor := CategoryTheory.Prod.fst V V
private abbrev secondColor := CategoryTheory.Prod.snd V V

private def firstAdj : firstColor ⊣ (𝟭 V).prod' ((Functor.const V).obj (0 : V)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦ (f, 0)
          invFun := fun f ↦ f.1
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ Prod.ext rfl ((isZero_zero V).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := by
        intros
        apply Prod.ext
        · rfl
        · exact (isZero_zero V).eq_of_tgt _ _ }

private def secondAdj : secondColor ⊣ ((Functor.const V).obj (0 : V)).prod' (𝟭 V) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦ (0, f)
          invFun := fun f ↦ f.2
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ Prod.ext ((isZero_zero V).eq_of_tgt _ _) rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := by
        intros
        apply Prod.ext
        · exact (isZero_zero V).eq_of_tgt _ _
        · rfl }

private instance : PreservesColimitsOfShape WalkingSpan firstColor :=
  firstAdj.leftAdjoint_preservesColimits.preservesColimitsOfShape
private instance : PreservesColimitsOfShape WalkingSpan secondColor :=
  secondAdj.leftAdjoint_preservesColimits.preservesColimitsOfShape

private instance : HasPushouts Colored := by
  refine ⟨fun F ↦ ?_⟩
  let c₁ := colimit.cocone (F ⋙ firstColor)
  let c₂ := colimit.cocone (F ⋙ secondColor)
  let c : Cocone F :=
    { pt := (c₁.pt, c₂.pt)
      ι :=
        { app := fun j ↦ (c₁.ι.app j, c₂.ι.app j)
          naturality := fun i j f ↦ Prod.ext (c₁.ι.naturality f) (c₂.ι.naturality f) } }
  let fstC (s : Cocone F) : Cocone (F ⋙ firstColor) :=
    ⟨s.pt.1, ⟨fun j ↦ (s.ι.app j).1, fun i j f ↦ congrArg Prod.fst (s.ι.naturality f)⟩⟩
  let sndC (s : Cocone F) : Cocone (F ⋙ secondColor) :=
    ⟨s.pt.2, ⟨fun j ↦ (s.ι.app j).2, fun i j f ↦ congrArg Prod.snd (s.ι.naturality f)⟩⟩
  have h₁ := colimit.isColimit (F ⋙ firstColor)
  have h₂ := colimit.isColimit (F ⋙ secondColor)
  exact ⟨⟨c, {
    desc s := (h₁.desc (fstC s), h₂.desc (sndC s))
    fac s j := Prod.ext (h₁.fac (fstC s) j) (h₂.fac (sndC s) j)
    uniq s m eq := Prod.ext (h₁.uniq (fstC s) m.1 (fun j ↦ congrArg Prod.fst (eq j)))
      (h₂.uniq (sndC s) m.2 (fun j ↦ congrArg Prod.snd (eq j))) }⟩⟩

private lemma mono_colored {X Y : Colored} (f : X ⟶ Y) : Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  constructor
  · intro hf
    constructor
    · refine ⟨fun {Z} g h eq ↦ ?_⟩
      have e : ((g, 0) : (Z, (0 : V)) ⟶ X) ≫ f = (h, 0) ≫ f := by
        refine Prod.ext eq ?_
        rfl
      exact congrArg Prod.fst (hf.right_cancellation (Z := (Z, 0)) (g, 0) (h, 0) e)
    · refine ⟨fun {Z} g h eq ↦ ?_⟩
      have e : ((0, g) : ((0 : V), Z) ⟶ X) ≫ f = (0, h) ≫ f := by
        refine Prod.ext ?_ eq
        rfl
      exact congrArg Prod.snd (hf.right_cancellation (Z := (0, Z)) (0, g) (0, h) e)
  · rintro ⟨hf, hg⟩
    exact ⟨fun {_} g h e ↦ Prod.ext
      (hf.right_cancellation g.1 h.1 (congrArg Prod.fst e))
      (hg.right_cancellation g.2 h.2 (congrArg Prod.snd e))⟩

private def coloredW : Waldhausen Colored :=
  monoWaldhausen (0, 0) colorZero (by
    intro A X Y P f g l r hf h
    obtain ⟨h₁, h₂⟩ := (mono_colored f).mp hf
    letI : Mono (firstColor.map f) := h₁
    letI : Mono (secondColor.map f) := h₂
    apply (mono_colored r).mpr
    exact ⟨Abelian.mono_inr_of_isColimit _ _ (firstColor.map_isPushout h).isColimit,
      Abelian.mono_inr_of_isColimit _ _ (secondColor.map_isPushout h).isColimit⟩)

private noncomputable def colorSum : Colored ⥤ V where
  obj X := X.1 ⨿ X.2
  map f := coprod.map f.1 f.2
  map_id X := coprod.map_id_id
  map_comp f g := by
    apply coprod.hom_ext <;> simp [Category.assoc]

private noncomputable def sumAdj :
    colorSum ⊣ (𝟭 V).prod' (𝟭 V) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦ (coprod.inl ≫ f, coprod.inr ≫ f)
          invFun := fun f ↦ coprod.desc f.1 f.2
          left_inv := fun f ↦ coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)
          right_inv := fun f ↦ Prod.ext (coprod.inl_desc _ _) (coprod.inr_desc _ _) }
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        change coprod.desc (f.1 ≫ g.1) (f.2 ≫ g.2) = coprod.map f.1 f.2 ≫ coprod.desc g.1 g.2
        apply coprod.hom_ext
        · rw [coprod.inl_desc, ← Category.assoc, coprod.inl_map, Category.assoc, coprod.inl_desc]
        · rw [coprod.inr_desc, ← Category.assoc, coprod.inr_map, Category.assoc, coprod.inr_desc]
      homEquiv_naturality_right := by
        intro X Y Y' f g
        exact Prod.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm }

private instance : PreservesColimitsOfShape WalkingSpan colorSum :=
  sumAdj.leftAdjoint_preservesColimits.preservesColimitsOfShape

private abbrev Uncolored := InducedCategory V colorSum.obj
private abbrev asSpace : Uncolored ⥤ V := inducedFunctor colorSum.obj

private instance : asSpace.EssSurj :=
  ⟨fun X ↦ ⟨(X, 0), ⟨coprodZeroIso X⟩⟩⟩

private instance : asSpace.IsEquivalence where
private instance : HasPushouts Uncolored := Adjunction.hasColimitsOfShape_of_equivalence asSpace

private lemma uncoloredZero {X : Uncolored} (h : IsZero (asSpace.obj X)) : IsZero X :=
  ⟨fun Y ↦ ⟨⟨⟨InducedCategory.homMk (h.to_ _)⟩, fun f ↦ asSpace.map_injective (h.eq_of_src _ _)⟩⟩,
    fun Y ↦ ⟨⟨⟨InducedCategory.homMk (h.from_ _)⟩, fun f ↦ asSpace.map_injective (h.eq_of_tgt _ _)⟩⟩⟩

private instance : HasZeroMorphisms Uncolored where
  zero X Y := ⟨InducedCategory.homMk 0⟩
  comp_zero := by intros; apply asSpace.map_injective; exact comp_zero
  zero_comp := by intros; apply asSpace.map_injective; exact zero_comp

private noncomputable def uncoloredW : Waldhausen Uncolored :=
  monoWaldhausen (0, 0)
    (uncoloredZero ((isZero_zero V).of_iso (coprodZeroIso (0 : V)))) (by
      intro A X Y P f g l r hf h
      letI := hf
      letI : Mono (asSpace.map f) := inferInstance
      exact asSpace.mono_of_mono_map (Abelian.mono_inr_of_isColimit _ _ (asSpace.map_isPushout h).isColimit))

private noncomputable def forgetColors : Colored ⥤ Uncolored where
  obj X := X
  map f := InducedCategory.homMk (colorSum.map f)
  map_id X := asSpace.map_injective (colorSum.map_id X)
  map_comp f g := asSpace.map_injective (colorSum.map_comp f g)

private lemma forgetColorZero {X : Colored} (h : IsZero X) : IsZero (forgetColors.obj X) :=
  uncoloredW.isZero.of_iso (forgetColors.mapIso (h.iso colorZero))

private instance : forgetColors.PreservesZeroMorphisms where
  map_zero X Y := by
    have h : (0 : X ⟶ Y) = colorZero.from_ X ≫ colorZero.to_ Y := by
      apply Prod.ext
      · have hz : IsZero ((0, 0) : Colored).1 := isZero_zero V
        change _ = (colorZero.from_ X).1 ≫ (colorZero.to_ Y).1
        rw [hz.eq_of_tgt (colorZero.from_ X).1 0, zero_comp]
        rfl
      · have hz : IsZero ((0, 0) : Colored).2 := isZero_zero V
        change _ = (colorZero.from_ X).2 ≫ (colorZero.to_ Y).2
        rw [hz.eq_of_tgt (colorZero.from_ X).2 0, zero_comp]
        rfl
    rw [h, forgetColors.map_comp,
      (forgetColorZero colorZero).eq_of_tgt (forgetColors.map (colorZero.from_ X)) 0, zero_comp]

private lemma forgetFaithful : forgetColors.Faithful where
  map_injective {X Y} {f g} e := by
    have h : coprod.map f.1 f.2 = coprod.map g.1 g.2 := congrArg (fun a ↦ asSpace.map a) e
    exact Prod.ext
      ((cancel_mono (coprod.inl : Y.1 ⟶ Y.1 ⨿ Y.2)).mp (by
        simpa using congrArg ((coprod.inl : X.1 ⟶ X.1 ⨿ X.2) ≫ ·) h))
      ((cancel_mono (coprod.inr : Y.2 ⟶ Y.1 ⨿ Y.2)).mp (by
        simpa using congrArg ((coprod.inr : X.2 ⟶ X.1 ⨿ X.2) ≫ ·) h))

private lemma forgetInclusion : WaldhausenInclusion coloredW uncoloredW forgetColors where
  obj_injective := fun {_ _} h ↦ h
  faithful := forgetFaithful
  zero := forgetColorZero
  cof {X Y f} h := by
    obtain ⟨h₁, h₂⟩ := (mono_colored f).mp h
    letI := h₁
    letI := h₂
    exact asSpace.mono_of_mono_map (show Mono (coprod.map f.1 f.2) by infer_instance)
  we {X Y f} h := by letI : IsIso f := h; exact Functor.map_isIso forgetColors f
  pushout _ h := by
    apply IsPushout.of_map_of_faithful asSpace
    exact colorSum.map_isPushout h
  reflects_we {X Y f} h := by
    letI : IsIso (forgetColors.map f) := h
    letI : IsIso (coprod.map f.1 f.2) := asSpace.map_isIso (forgetColors.map f)
    have eq : biprod.map f.1 f.2 =
        (biprod.isoCoprod _ _).hom ≫ coprod.map f.1 f.2 ≫ (biprod.isoCoprod _ _).inv := by
      apply biprod.hom_ext'
      · simp [biprod_isoCoprod_hom, biprod.isoCoprod_inv, Category.assoc, coprod.inl_desc, coprod.inr_desc]
      · simp [biprod_isoCoprod_hom, biprod.isoCoprod_inv, Category.assoc, coprod.inl_desc, coprod.inr_desc]
    haveI : IsIso (biprod.map f.1 f.2) := by rw [eq]; infer_instance
    change IsIso f
    exact (isIso_prod_iff (f := f)).mpr
      ⟨isIso_left_of_isIso_biprod_map f.1 f.2, isIso_right_of_isIso_biprod_map f.1 f.2⟩
  cof_of_cofiber h _ := by
    letI := forgetFaithful
    exact forgetColors.mono_of_mono_map h

private lemma forgetExtension : ExtensionClosed uncoloredW forgetColors :=
  fun {_ _ X} _ _ _ _ ↦ ⟨X, rfl⟩

private lemma forgetCofinal : StrictlyCofinal forgetColors := by
  intro X
  let h := forgetColorZero colorZero
  refine ⟨(0, 0), X, 𝟙 X, h.to_ X, ⟨?_⟩⟩
  refine BinaryCofan.IsColimit.mk _ (fun {_} l _ ↦ l) (fun {_} l _ ↦ Category.id_comp l)
    (fun {_} _ r ↦ h.eq_of_src _ _) (fun {_} l _ m hm _ ↦ ?_)
  change 𝟙 X ≫ m = l at hm
  exact (Category.id_comp (show X ⟶ _ from m)).symm.trans hm

end Model

universe u' v'

section Comparison

variable [HasZeroMorphisms D]
variable {D' : Type u'} [Category.{v'} D'] [HasZeroMorphisms D']

private lemma piece_postcomp {n : SimplexCategory} (F : D ⥤ D') [F.PreservesZeroMorphisms]
    {z X : D} (hz : IsZero z) (hz' : IsZero (F.obj z)) {E : Fin 2 → D}
    (e : ∀ j, X ≅ E j) (p q : Ordinal n →o Fin 2) :
    piece hz e p q ⋙ F = piece hz' (fun j ↦ F.mapIso (e j)) p q := by
  have obj (i : DiagramIndex n) :
      F.obj (pieceObj z E p q i) = pieceObj (F.obj z) (F.obj ∘ E) p q i := by
    by_cases hi : Active p i <;> simp [pieceObj, hi]
  refine CategoryTheory.Functor.ext obj ?_
  intro i j f
  change F.map (pieceMap e i j) = eqToHom (obj i) ≫
    pieceMap (fun j ↦ F.mapIso (e j)) i j ≫ eqToHom (obj j).symm
  by_cases hi : Active p i <;> by_cases hj : Active p j <;>
    simp [pieceMap, hi, hj, pieceIsoAt, Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_map, eqToHom_trans, eqToHom_trans_assoc]
  have hsi : pieceObj z E p q i = E (q i.2) := if_pos hi
  have hsj : pieceObj z E p q j = E (q j.2) := if_pos hj
  have hti : pieceObj (F.obj z) (F.obj ∘ E) p q i = F.obj (E (q i.2)) := if_pos hi
  have htj : pieceObj (F.obj z) (F.obj ∘ E) p q j = F.obj (E (q j.2)) := if_pos hj
  change F.map (eqToHom hsi) ≫ F.map (e (q i.2)).inv ≫ F.map (e (q j.2)).hom ≫
      F.map (eqToHom hsj.symm) = eqToHom (obj i) ≫ eqToHom hti ≫ F.map (e (q i.2)).inv ≫
      F.map (e (q j.2)).hom ≫ eqToHom htj.symm ≫ eqToHom (obj j).symm
  rw [eqToHom_map, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]

private lemma map_elementary {b : Waldhausen D} {c : Waldhausen D'} {F : D ⥤ D'}
    (ex : Exact b c F) [F.PreservesZeroMorphisms] {n : SimplexCategory} {z X : D}
    (hz : IsZero z) {E : Fin 2 → D} (e : ∀ j, X ≅ E j) (p q : Ordinal n →o Fin 2) :
    (wSMap ex).app (op n) (elementary b hz e p q) =
      elementary c (ex.zero hz) (fun j ↦ F.mapIso (e j)) p q := by
  apply ULift.ext
  apply Subtype.ext
  exact piece_postcomp F hz (ex.zero hz) e p q

private lemma map_baseSimplex {b : Waldhausen D} {c : Waldhausen D'} {F : D ⥤ D'}
    (ex : Exact b c F) [F.PreservesZeroMorphisms] {n : SimplexCategory} {z : D}
    (hz : IsZero z) :
    (wSMap ex).app (op n) (baseSimplex b hz) = baseSimplex c (ex.zero hz) := by
  unfold baseSimplex
  rw [map_elementary]
  apply elementary_eq_base
  intro i j
  rfl

private lemma map_constantEdge {b : Waldhausen D} {c : Waldhausen D'} {F : D ⥤ D'}
    (ex : Exact b c F) [F.PreservesZeroMorphisms] {z : D} (hz : IsZero z) (X : D) :
    (wSMap ex).app (op ⦋1⦌) (constantEdge b hz X) = constantEdge c (ex.zero hz) (F.obj X) := by
  unfold constantEdge
  simp only [map_elementary, Functor.mapIso_refl]

private lemma no_weak_equiv {b : Waldhausen D} {c : Waldhausen D'} {F : D ⥤ D'}
    (ex : Exact b c F) [F.PreservesZeroMorphisms] (r : Rank b)
    (X Y : D) (e : F.obj X ≅ F.obj Y) (h : r.value X ≠ r.value Y) :
    ¬ WeakHomotopyEquivalence (SSet.toTop.map (wSMap ex)) := by
  intro hw
  let f := wSMap ex
  let p := edgePath (constantEdge b b.isZero X)
    (edge_vertex b b.isZero X 0) (edge_vertex b b.isZero X 1)
  let q := edgePath (constantEdge b b.isZero Y)
    (edge_vertex b b.isZero Y 0) (edge_vertex b b.isZero Y 1)
  let p' := edgePath (constantEdge c (ex.zero b.isZero) (F.obj X))
    (edge_vertex c (ex.zero b.isZero) (F.obj X) 0) (edge_vertex c (ex.zero b.isZero) (F.obj X) 1)
  let q' := edgePath (constantEdge c (ex.zero b.isZero) (F.obj Y))
    (edge_vertex c (ex.zero b.isZero) (F.obj Y) 0) (edge_vertex c (ex.zero b.isZero) (F.obj Y) 1)
  have hb : SSet.toTop.map f (vertexPoint (baseSimplex b b.isZero)) =
      vertexPoint (baseSimplex c (ex.zero b.isZero)) := by
    unfold vertexPoint
    rw [← simplexMap_map, map_baseSimplex]
  have he (Z : D) (t : unitInterval) :
      SSet.toTop.map f (simplexMap (constantEdge b b.isZero Z) (intervalSimplex t)) =
        simplexMap (constantEdge c (ex.zero b.isZero) (F.obj Z)) (intervalSimplex t) := by
    rw [← simplexMap_map, map_constantEdge]
  have hp : (p.map (SSet.toTop.map f).hom.continuous).cast hb.symm hb.symm = p' := by
    ext t
    exact he X t
  have hq : (q.map (SSet.toTop.map f).hom.continuous).cast hb.symm hb.symm = q' := by
    ext t
    exact he Y t
  have hh := iso_edge_homotopic c (ex.zero b.isZero) e
  change Path.Homotopic p' q' at hh
  rw [← hp, ← hq] at hh
  have hback := weak_injective_paths (SSet.toTop.map f) hw p q (by
    have hc := hh.pathCast hb hb
    have hp' : ((p.map (SSet.toTop.map f).hom.continuous).cast hb.symm hb.symm).cast hb hb =
        p.map (SSet.toTop.map f).hom.continuous := by ext t; rfl
    have hq' : ((q.map (SSet.toTop.map f).hom.continuous).cast hb.symm hb.symm).cast hb hb =
        q.map (SSet.toTop.map f).hom.continuous := by ext t; rfl
    rwa [hp', hq'] at hc)
  exact h (rank_distinguishes_edges r _ _ _ _ _ _ hback)

end Comparison

section Dimension

private abbrev toModule : V ⥤ ModuleCat.{0} ℚ := forget₂ _ _

private lemma moduleDimension_zero (Z : ModuleCat.{0} ℚ) (h : IsZero Z) :
    Module.finrank ℚ Z = 0 := by
  letI := ModuleCat.isZero_iff_subsingleton.mp h
  exact Module.finrank_zero_of_subsingleton

private lemma moduleDimension_add {X Y Z Q : ModuleCat.{0} ℚ}
    {f : X ⟶ Y} {g : X ⟶ Z} {l : Y ⟶ Q} {r : Z ⟶ Q}
    [Module.Finite ℚ Y] [Mono f] (hz : IsZero Z) (h : IsPushout f g l r) :
    Module.finrank ℚ Y = Module.finrank ℚ X + Module.finrank ℚ Q := by
  have hl : f ≫ l = 0 := by rw [h.w, hz.eq_of_tgt g 0, zero_comp]
  let t := CokernelCofork.ofπ l hl
  have hc : IsColimit t := by
    refine Cofork.IsColimit.mk t (fun s ↦ h.desc s.π (hz.to_ _) ?_) (fun s ↦ ?_)
      (fun s m hm ↦ ?_)
    · change f ≫ s.π = g ≫ hz.to_ _
      rw [hz.eq_of_tgt g 0, zero_comp]
      simpa using s.condition
    · apply h.inl_desc
    · apply h.hom_ext
      · rw [h.inl_desc]
        exact hm
      · exact hz.eq_of_src _ _
  let e := hc.coconePointUniqueUpToIso (ModuleCat.cokernelIsColimit f)
  have he : Module.finrank ℚ Q = Module.finrank ℚ (Y ⧸ LinearMap.range f.hom) :=
    e.toLinearEquiv.finrank_eq
  have hi := LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective f).mp inferInstance)
  rw [he, add_comm, ← hi]
  exact (Submodule.finrank_quotient_add_finrank (LinearMap.range f.hom)).symm

private lemma projectedZero {X : Colored} (h : IsZero X) :
    IsZero (toModule.obj X.1) := by
  have z : IsZero (toModule.obj (0 : V)) := by
    rw [IsZero.iff_id_eq_zero, ← toModule.map_id, (IsZero.iff_id_eq_zero _).mp (isZero_zero V)]
    exact toModule.map_zero _ _
  exact z.of_iso (toModule.mapIso (firstColor.mapIso (h.iso colorZero)))

private def coloredRank : Rank coloredW where
  value X := Module.finrank ℚ X.1
  zero h := by
    exact_mod_cast moduleDimension_zero _ (projectedZero h)
  weak {X Y f} h := by
    letI : IsIso f := h
    exact_mod_cast (FGModuleCat.isoToLinearEquiv (firstColor.mapIso (asIso f))).finrank_eq
  quotient {X Y Z Q f g l r} hf hz h := by
    letI : Mono (firstColor.map f) := (mono_colored f).mp hf |>.1
    letI : Mono (toModule.map (firstColor.map f)) := inferInstance
    letI : Module.Finite ℚ (toModule.obj (firstColor.obj Y)) :=
      (inferInstance : Module.Finite ℚ Y.1)
    have hh := toModule.map_isPushout (firstColor.map_isPushout h)
    exact_mod_cast moduleDimension_add (projectedZero hz) hh

private noncomputable def line : V := FGModuleCat.of ℚ ℚ
private noncomputable def red : Colored := (line, 0)
private noncomputable def blue : Colored := (0, line)

private lemma differentColors : coloredRank.value red ≠ coloredRank.value blue := by
  change (Module.finrank ℚ ℚ : ℤ) ≠ (Module.finrank ℚ (0 : V) : ℤ)
  have h := moduleDimension_zero _ (projectedZero colorZero)
  change Module.finrank ℚ (0 : V) = 0 at h
  rw [Module.finrank_self, h]
  decide

private noncomputable def identicalUncolored : forgetColors.obj red ≅ forgetColors.obj blue :=
  InducedCategory.isoMk (coprod.braiding line (0 : V))

private lemma fixedCounterexample :
    ¬ WeakHomotopyEquivalence (SSet.toTop.map (wSMap forgetInclusion.toExact)) :=
  no_weak_equiv forgetInclusion.toExact coloredRank red blue identicalUncolored differentColors

end Dimension

section UniverseLift

private noncomputable def coordinate (n : ℕ) : V :=
  if n = 0 then 0 else if n = 1 then line else FGModuleCat.of ℚ (Fin n → ℚ)

private lemma coordinate_dim (n : ℕ) :
    Module.finrank ℚ (toModule.obj (coordinate n)) = n := by
  by_cases h₀ : n = 0
  · subst n
    exact moduleDimension_zero _ (Functor.map_isZero toModule (isZero_zero V))
  by_cases h₁ : n = 1
  · subst n
    exact Module.finrank_self ℚ
  rw [coordinate, if_neg h₀, if_neg h₁]
  exact Module.finrank_fin_fun ℚ

private lemma coordinate_surj (X : V) : ∃ n, Nonempty (coordinate n ≅ X) := by
  let n := Module.finrank ℚ (toModule.obj X)
  letI : Module.Finite ℚ (toModule.obj (coordinate n)) := (coordinate n).property
  letI : Module.Finite ℚ (toModule.obj X) := X.property
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (coordinate_dim n)
  exact ⟨n, ⟨toModule.preimageIso e.toModuleIso⟩⟩

private noncomputable def coordinates (a : ℕ × ℕ) : Colored :=
  (coordinate a.1, coordinate a.2)

private lemma coordinates_surj (X : Colored) : ∃ a, Nonempty (coordinates a ≅ X) := by
  obtain ⟨m, ⟨e⟩⟩ := coordinate_surj X.1
  obtain ⟨n, ⟨f⟩⟩ := coordinate_surj X.2
  exact ⟨(m, n), ⟨Iso.prod e f⟩⟩

private abbrev LiftModel.{i,j,k} {T : Type k} (P : ℕ × ℕ → T) :=
  InducedCategory (ULiftHom.{j} T) (fun a : ULift.{i} (ℕ × ℕ) ↦ ULiftHom.objUp (P a.down))

private abbrev modelDown.{i,j,k} {T : Type k} [Category.{0} T] (P : ℕ × ℕ → T) :
    LiftModel.{i,j,k} P ⥤ T :=
  inducedFunctor _ ⋙ (ULiftHom.equiv : T ≌ ULiftHom.{j} T).inverse

private def modelDown_equivalence.{i,j,k} {T : Type k} [Category.{0} T]
    (P : ℕ × ℕ → T) (h : ∀ x, ∃ n, Nonempty (P n ≅ x)) :
    (modelDown.{i,j,k} P).IsEquivalence where
  essSurj := ⟨fun x ↦ by
    obtain ⟨n, e⟩ := h x
    exact ⟨ULift.up n, e⟩⟩

private lemma liftIsZero {A : Type*} {T : Type*} [Category A] [Category T]
    (G : A ⥤ T) [G.Full] [G.Faithful] {x : A} (h : IsZero (G.obj x)) : IsZero x :=
  ⟨fun y ↦ ⟨⟨⟨G.preimage (h.to_ _)⟩, fun f ↦ G.map_injective (h.eq_of_src _ _)⟩⟩,
   fun y ↦ ⟨⟨⟨G.preimage (h.from_ _)⟩, fun f ↦ G.map_injective (h.eq_of_tgt _ _)⟩⟩⟩

private def liftZeroMorphisms {A : Type*} {T : Type*} [Category A] [Category T]
    [HasZeroMorphisms T] (G : A ⥤ T) [G.Full] [G.Faithful] : HasZeroMorphisms A where
  zero := fun _ _ ↦ ⟨G.preimage 0⟩
  comp_zero := by
    intro X Y f Z
    apply G.map_injective
    change G.map (f ≫ G.preimage (0 : G.obj Y ⟶ G.obj Z)) =
      G.map (G.preimage (0 : G.obj X ⟶ G.obj Z))
    simp only [G.map_comp, G.map_preimage, comp_zero]
  zero_comp := by
    intro X Y Z f
    apply G.map_injective
    change G.map (G.preimage (0 : G.obj X ⟶ G.obj Y) ≫ f) =
      G.map (G.preimage (0 : G.obj X ⟶ G.obj Z))
    simp only [G.map_comp, G.map_preimage, zero_comp]

private lemma liftMapZero {A : Type*} {T : Type*} [Category A] [Category T]
    [HasZeroMorphisms T] (G : A ⥤ T) [G.Full] [G.Faithful]
    {x : A} (hz : IsZero x) : IsZero (G.obj x) := by
  letI : HasZeroMorphisms A := liftZeroMorphisms G
  letI : G.PreservesZeroMorphisms := ⟨fun _ _ ↦ G.map_preimage _⟩
  exact G.map_isZero hz

private def liftWaldhausen {A : Type*} {T : Type*} [Category A] [Category T]
    (G : A ⥤ T) [G.IsEquivalence] [HasPushouts T] (b : Waldhausen T) (z : A) (hz : IsZero (G.obj z))
    (cof : ∀ {X Y : T} (f : X ⟶ Y), b.cof f ↔ Mono f) :
    Waldhausen A := by
  letI : HasPushouts A := Adjunction.hasColimitsOfShape_of_equivalence G
  exact monoWaldhausen z (liftIsZero G hz) (fun {A X Y P f g l r} hf hp ↦ by
    letI : Mono f := hf
    have hi : b.cof (G.map f) := (cof _).mpr (by infer_instance)
    exact G.mono_of_mono_map ((cof _).mp (b.cobase_change hi (G.map_isPushout hp))))

private abbrev LiftColored.{i,j} := LiftModel.{i,j} coordinates
private abbrev LiftUncolored.{i,j} := LiftModel.{i,j} (forgetColors.obj ∘ coordinates)
private abbrev liftColorDown.{i,j} := modelDown.{i,j} coordinates
private abbrev liftUncolorDown.{i,j} := modelDown.{i,j} (forgetColors.obj ∘ coordinates)

private instance : (liftColorDown.{i,j}).IsEquivalence :=
  modelDown_equivalence coordinates coordinates_surj

private instance : (liftUncolorDown.{i,j}).IsEquivalence :=
  modelDown_equivalence _ (fun x ↦ by
    obtain ⟨n, ⟨e⟩⟩ := coordinates_surj (show Colored from x)
    exact ⟨n, ⟨forgetColors.mapIso e⟩⟩)

private instance : HasZeroMorphisms (LiftColored.{i,j}) := liftZeroMorphisms liftColorDown
private instance : HasZeroMorphisms (LiftUncolored.{i,j}) := liftZeroMorphisms liftUncolorDown

private instance : (liftColorDown.{i,j}).PreservesZeroMorphisms where
  map_zero _ _ := liftColorDown.{i,j}.map_preimage 0

private instance : (liftUncolorDown.{i,j}).PreservesZeroMorphisms where
  map_zero _ _ := liftUncolorDown.{i,j}.map_preimage 0

private def liftColoredW.{i,j} : Waldhausen (LiftColored.{i,j}) :=
  liftWaldhausen liftColorDown coloredW (ULift.up (0, 0))
    (by change IsZero (coordinate 0, coordinate 0); simpa [coordinate] using colorZero)
    (fun _ ↦ Iff.rfl)

private def liftUncoloredW.{i,j} : Waldhausen (LiftUncolored.{i,j}) :=
  liftWaldhausen liftUncolorDown uncoloredW (ULift.up (0, 0))
    (by
      change IsZero (forgetColors.obj (coordinate 0, coordinate 0))
      apply forgetColorZero
      simpa [coordinate] using colorZero)
    (fun _ ↦ Iff.rfl)

private noncomputable def liftForget.{i,j,k,l} : LiftColored.{i,j} ⥤ LiftUncolored.{k,l} where
  obj x := ULift.up x.down
  map {X Y} f := by
    refine InducedCategory.homMk ?_
    change ULift.{l} (forgetColors.obj (coordinates X.down) ⟶ forgetColors.obj (coordinates Y.down))
    let g := liftColorDown.{i,j}.map f
    exact ULift.up (forgetColors.map g)
  map_id x := by
    apply liftUncolorDown.{k,l}.map_injective
    change forgetColors.map (𝟙 (coordinates x.down)) = 𝟙 _
    exact forgetColors.map_id _
  map_comp {X Y Z} f g := by
    apply liftUncolorDown.{k,l}.map_injective
    let f' := liftColorDown.{i,j}.map f
    let g' := liftColorDown.{i,j}.map g
    change forgetColors.map (f' ≫ g') = forgetColors.map f' ≫ forgetColors.map g'
    exact forgetColors.map_comp f' g'

private instance liftForget_preservesZero : (liftForget.{i,j,k,l}).PreservesZeroMorphisms where
  map_zero X Y := by
    apply liftUncolorDown.{k,l}.map_injective
    change forgetColors.map (liftColorDown.{i,j}.map (0 : X ⟶ Y)) =
      liftUncolorDown.{k,l}.map (0 : liftForget.{i,j,k,l}.obj X ⟶ liftForget.{i,j,k,l}.obj Y)
    simp only [Functor.map_zero] <;> rfl

private lemma liftInclusion.{i,j,k,l} :
    WaldhausenInclusion (liftColoredW.{i,j}) (liftUncoloredW.{k,l}) (liftForget.{i,j,k,l}) where
  obj_injective := by
    intro x y h
    apply ULift.ext
    exact congrArg (fun a : LiftUncolored.{k,l} ↦ a.down) h
  faithful := ⟨fun h ↦ liftColorDown.{i,j}.map_injective (forgetFaithful.map_injective
    (congrArg (fun f ↦ liftUncolorDown.{k,l}.map f) h))⟩
  zero {X} hz := liftIsZero liftUncolorDown
    (show IsZero (forgetColors.obj (liftColorDown.obj X)) from
      forgetColorZero (liftMapZero liftColorDown hz))
  cof {X Y f} h := by
    letI : Mono f := h
    exact liftUncolorDown.mono_of_mono_map
      (forgetInclusion.cof (f := liftColorDown.map f) (show Mono _ by infer_instance))
  we {X Y f} h := by letI : IsIso f := h; exact Functor.map_isIso liftForget f
  pushout {A X Y P f g l' r} hf h := by
    apply IsPushout.of_map_of_faithful liftUncolorDown
    letI : Mono f := hf
    exact forgetInclusion.pushout (f := liftColorDown.map f)
      (show Mono (liftColorDown.map f) by infer_instance) (liftColorDown.map_isPushout h)
  reflects_we {X Y f} h := by
    letI : IsIso (liftForget.map f) := h
    letI : IsIso (liftColorDown.map f) := forgetInclusion.reflects_we
      (f := liftColorDown.map f) (liftUncolorDown.map_isIso (liftForget.map f))
    exact isIso_of_reflects_iso f liftColorDown
  cof_of_cofiber h _ := by
    letI : forgetColors.Faithful := forgetFaithful
    letI : Mono _ := h
    exact liftColorDown.mono_of_mono_map
      (forgetColors.mono_of_mono_map (show Mono (liftUncolorDown.map (liftForget.map _)) by infer_instance))

private lemma liftExtension : ExtensionClosed (liftUncoloredW.{k,l}) (liftForget.{i,j,k,l}) :=
  fun {_ _ X} _ _ _ _ ↦ ⟨ULift.up X.down, by cases X; rfl⟩

private lemma liftCofinal : StrictlyCofinal (liftForget.{i,j,k,l}) := by
  intro X
  cases X with
  | up n =>
    let z : LiftColored.{i,j} := ULift.up (0, 0)
    let W : LiftColored.{i,j} := ULift.up n
    let h := (liftInclusion.{i,j,k,l}).zero (liftColoredW.{i,j}).isZero
    refine ⟨z, W, 𝟙 _, h.to_ _, ⟨?_⟩⟩
    refine BinaryCofan.IsColimit.mk _ (fun {_} l _ ↦ l) (fun {_} l _ ↦ Category.id_comp l)
      (fun {_} _ r ↦ h.eq_of_src _ _) (fun {_} l _ m hm _ ↦ ?_)
    change 𝟙 (liftForget.{i,j,k,l}.obj W) ≫ m = l at hm
    exact (Category.id_comp (show liftForget.{i,j,k,l}.obj W ⟶ _ from m)).symm.trans hm

private def liftRank.{i,j} : Rank (liftColoredW.{i,j}) where
  value x := coloredRank.value (liftColorDown.obj x)
  zero h := coloredRank.zero (liftMapZero liftColorDown h)
  weak {X Y f} h := by
    letI : IsIso f := h
    exact coloredRank.weak (liftColorDown.map_isIso f)
  quotient {X Y Z Q f g l r} h hz hp := by
    letI : Mono f := h
    exact coloredRank.quotient (f := liftColorDown.map f) (show Mono _ by infer_instance)
      (liftMapZero liftColorDown hz) (liftColorDown.map_isPushout hp)

private lemma liftCounterexample.{i,j,k,l} :
    ¬ WeakHomotopyEquivalence (SSet.toTop.map (wSMap (liftInclusion.{i,j,k,l}).toExact)) := by
  refine no_weak_equiv (liftInclusion.{i,j,k,l}).toExact liftRank
    (ULift.up (1, 0)) (ULift.up (0, 1)) ?_ ?_
  · apply liftUncolorDown.{k,l}.preimageIso
    change forgetColors.obj (coordinate 1, coordinate 0) ≅
      forgetColors.obj (coordinate 0, coordinate 1)
    simpa [coordinate, red, blue] using identicalUncolored
  · change coloredRank.value (coordinate 1, coordinate 0) ≠
      coloredRank.value (coordinate 0, coordinate 1)
    simpa [coordinate, red, blue] using differentColors

end UniverseLift

end

end OMA.Mo23515

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23515.main) := by
  intro h
  open OMA.Mo23515 in
  exact liftCounterexample (h liftColoredW liftUncoloredW liftForget liftInclusion
    liftExtension liftCofinal)
