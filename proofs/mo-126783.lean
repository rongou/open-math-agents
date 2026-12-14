import OMAStatements.S_mo_126783

/- Crux. In every universe u:
  ∃ (S : Type u) (top : TopologicalSpace S) (atlas : ChartedSpace ℂ S),
    letI := top
    letI := atlas
    T2Space S ∧ SecondCountableTopology S ∧ CompactSpace S ∧ ConnectedSpace S ∧
      IsManifold 𝓘(ℂ, ℂ) ω S ∧ ∃ a : homologyTwo.obj (TopCat.of S), isFundamentalClass a
-/

open AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold Simplicial Topology
open OMA.S_mo_126783
open Filter

universe u v

namespace OMA.CurveDisproof

private noncomputable abbrev modTwo : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} (ZMod 2))

private noncomputable def coefficient (a : ZMod 2) : integralCoefficients.{u} ⟶ modTwo.{u} :=
  ModuleCat.ofHom
    { toFun := fun z => ULift.up (z.down • a)
      map_add' := by intro x y; exact congrArg ULift.up (add_smul x.down y.down a)
      map_smul' := by intro n x; exact congrArg ULift.up (mul_smul n x.down a) }

private lemma coefficient_add (a b : ZMod 2) :
    coefficient.{u} (a + b) = coefficient a + coefficient b := by
  ext z
  exact smul_add z.down a b

private abbrev face {n : ℕ} (X : SSet.{u}) (i : Fin (n + 2))
    (x : X _⦋n+1⦌) : X _⦋n⦌ :=
  X.δ i x

private lemma face_face (X : SSet.{u}) {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (x : X _⦋n+2⦌) :
    face X i (face X j.succ x) = face X j (face X i.castSucc x) :=
  congrArg (fun k : X.obj (Opposite.op ⦋n+2⦌) ⟶ X.obj (Opposite.op ⦋n⦌) => k x)
    (SimplicialObject.δ_comp_δ X h)

private structure EdgeCocycle (X : SSet.{u}) where
  eval : X _⦋1⦌ → ZMod 2
  add_face (x : X _⦋2⦌) :
    eval (face X 1 x) = eval (face X 2 x) + eval (face X 0 x)

private def cupValue {X : SSet.{u}} (a b : EdgeCocycle X) (x : X _⦋2⦌) : ZMod 2 :=
  a.eval (face X 2 x) * b.eval (face X 0 x)

private lemma cupValue_add_faces {X : SSet.{u}} (a b : EdgeCocycle X) (x : X _⦋3⦌) :
    cupValue a b (face X 0 x) + cupValue a b (face X 2 x) =
      cupValue a b (face X 1 x) + cupValue a b (face X 3 x) := by
  have h01 : face X 2 (face X 2 x) = face X 2 (face X 3 x) :=
    (face_face X (i := 2) (j := 2) (by decide) x).symm
  have h02 : face X 2 (face X 1 x) = face X 1 (face X 3 x) :=
    (face_face X (i := 1) (j := 2) (by decide) x).symm
  have h12 : face X 2 (face X 0 x) = face X 0 (face X 3 x) :=
    (face_face X (i := 0) (j := 2) (by decide) x).symm
  have h23 : face X 0 (face X 0 x) = face X 0 (face X 1 x) :=
    (face_face X (i := 0) (j := 0) (by decide) x).symm
  have h13 : face X 0 (face X 2 x) = face X 1 (face X 0 x) :=
    face_face X (i := 0) (j := 1) (by decide) x
  simp only [cupValue, h01, h02, h12, ← h23, h13]
  rw [a.add_face (face X 3 x), b.add_face (face X 0 x), h12]
  ring

private noncomputable def cupCochain {X : SSet.{u}} (a b : EdgeCocycle X) :
    (X.chainComplex integralCoefficients.{u}).X 2 ⟶ modTwo.{u} :=
  Sigma.desc (fun x => coefficient (cupValue a b x))

private lemma cupCochain_eval {X : SSet.{u}} (a b : EdgeCocycle X) (x : X _⦋2⦌) :
    X.ιChainComplex x ≫ cupCochain a b = coefficient (cupValue a b x) := by
  exact Sigma.ι_desc _ _

private lemma alternating_four {G : Type*} [AddCommGroup G] (a b c d : G)
    (h : a + c = b + d) :
    (-1 : ℤ) ^ 0 • a + (-1 : ℤ) ^ 1 • b +
        (-1 : ℤ) ^ 2 • c + (-1 : ℤ) ^ 3 • d = 0 := by
  have h2 : (-1 : ℤ) ^ 2 = 1 := by decide
  have h3 : (-1 : ℤ) ^ 3 = -1 := by decide
  rw [pow_zero, pow_one, h2, h3, one_zsmul, one_zsmul, neg_one_zsmul, neg_one_zsmul]
  calc
    a + -b + c + -d = (a + c) - (b + d) := by abel
    _ = 0 := sub_eq_zero.mpr h

set_option maxHeartbeats 1000000 in
private lemma cupCochain_closed {X : SSet.{u}} (a b : EdgeCocycle X) :
    (X.chainComplex integralCoefficients.{u}).d 3 2 ≫ cupCochain a b = 0 := by
  apply Sigma.hom_ext
  intro x
  change X.ιChainComplex x ≫
    ((X.chainComplex integralCoefficients.{u}).d 3 2 ≫ cupCochain a b) =
      X.ιChainComplex x ≫ 0
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, comp_zero]
  rw [Fin.sum_univ_four]
  simp only [Preadditive.zsmul_comp, cupCochain_eval]
  have h := congrArg (coefficient.{u}) (cupValue_add_faces a b x)
  simp only [coefficient_add] at h
  exact alternating_four _ _ _ _ h

private noncomputable def cupOnHomology {X : SSet.{u}} (a b : EdgeCocycle X) :
    (X.chainComplex integralCoefficients.{u}).homology 2 ⟶ modTwo.{u} := by
  have hz : (X.chainComplex integralCoefficients.{u}).toCycles 3 2 ≫
      ((X.chainComplex integralCoefficients.{u}).iCycles 2 ≫ cupCochain a b) = 0 := by
    rw [← Category.assoc, HomologicalComplex.toCycles_i, cupCochain_closed]
  exact (X.chainComplex integralCoefficients.{u}).homologyIsCokernel 3 2 (by simp) |>.desc
    (CokernelCofork.ofπ _ hz)

private lemma cupOnHomology_π {X : SSet.{u}} (a b : EdgeCocycle X) :
    (X.chainComplex integralCoefficients.{u}).homologyπ 2 ≫ cupOnHomology a b =
      (X.chainComplex integralCoefficients.{u}).iCycles 2 ≫ cupCochain a b :=
  (X.chainComplex integralCoefficients.{u}).homologyIsCokernel 3 2 (by simp) |>.fac _ WalkingParallelPair.one


private structure FourTriangles (X : SSet.{u}) where
  t₁ : X _⦋2⦌
  t₂ : X _⦋2⦌
  t₃ : X _⦋2⦌
  t₄ : X _⦋2⦌
  outer_top : face X 0 t₁ = face X 0 t₃
  outer_bottom : face X 2 t₂ = face X 2 t₄
  diagonal_left : face X 1 t₁ = face X 1 t₂
  diagonal_right : face X 1 t₃ = face X 1 t₄
  horizontal_left : face X 2 t₁ = face X 0 t₂
  horizontal_right : face X 2 t₃ = face X 0 t₄

private noncomputable def FourTriangles.chain {X : SSet.{u}} (t : FourTriangles X) :
    integralCoefficients.{u} ⟶ (X.chainComplex integralCoefficients.{u}).X 2 :=
  X.ιChainComplex t.t₁ - X.ιChainComplex t.t₂ - X.ιChainComplex t.t₃ + X.ιChainComplex t.t₄

private lemma triangle_boundary {X : SSet.{u}} (x : X _⦋2⦌) :
    X.ιChainComplex x ≫ (X.chainComplex integralCoefficients.{u}).d 2 1 =
      X.ιChainComplex (face X 0 x) - X.ιChainComplex (face X 1 x) +
        X.ιChainComplex (face X 2 x) := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_three]
  change (-1 : ℤ) ^ 0 • X.ιChainComplex (face X 0 x) +
      (-1 : ℤ) ^ 1 • X.ιChainComplex (face X 1 x) +
      (-1 : ℤ) ^ 2 • X.ιChainComplex (face X 2 x) = _
  rw [pow_zero, pow_one, neg_one_pow_two, one_zsmul, one_zsmul, neg_one_zsmul, sub_eq_add_neg]

private lemma FourTriangles.chain_cycle {X : SSet.{u}} (t : FourTriangles X) :
    t.chain ≫ (X.chainComplex integralCoefficients.{u}).d 2 1 = 0 := by
  simp only [FourTriangles.chain, Preadditive.add_comp, Preadditive.sub_comp,
    triangle_boundary, t.outer_top, t.outer_bottom, t.diagonal_left, t.diagonal_right,
    t.horizontal_left, t.horizontal_right]
  abel

private noncomputable def FourTriangles.cycle {X : SSet.{u}} (t : FourTriangles X) :
    integralCoefficients.{u} ⟶ (X.chainComplex integralCoefficients.{u}).cycles 2 :=
  (X.chainComplex integralCoefficients.{u}).liftCycles t.chain 1 (by simp) t.chain_cycle

private noncomputable def FourTriangles.homologyClass {X : SSet.{u}} (t : FourTriangles X) :
    (X.chainComplex integralCoefficients.{u}).homology 2 :=
  (t.cycle ≫ (X.chainComplex integralCoefficients.{u}).homologyπ 2) (ULift.up 1)

private lemma FourTriangles.pairing {X : SSet.{u}} (t : FourTriangles X) (a b : EdgeCocycle X) :
    (cupOnHomology a b (t.homologyClass)).down =
      cupValue a b t.t₁ - cupValue a b t.t₂ - cupValue a b t.t₃ + cupValue a b t.t₄ := by
  have h : (t.cycle ≫ (X.chainComplex integralCoefficients.{u}).homologyπ 2) ≫
      cupOnHomology a b =
      coefficient (cupValue a b t.t₁) - coefficient (cupValue a b t.t₂) -
        coefficient (cupValue a b t.t₃) + coefficient (cupValue a b t.t₄) := by
    rw [Category.assoc, cupOnHomology_π, ← Category.assoc]
    erw [HomologicalComplex.liftCycles_i]
    simp only [FourTriangles.chain, Preadditive.add_comp, Preadditive.sub_comp, cupCochain_eval]
  have hh := congrArg (fun f : integralCoefficients.{u} ⟶ modTwo.{u} => (f (ULift.up 1)).down) h
  simpa [FourTriangles.homologyClass, coefficient] using hh

private lemma FourTriangles.homologyClass_ne_zero {X : SSet.{u}} (t : FourTriangles X)
    (a b : EdgeCocycle X)
    (h : cupValue a b t.t₁ - cupValue a b t.t₂ - cupValue a b t.t₃ + cupValue a b t.t₄ ≠ 0) :
    t.homologyClass ≠ 0 := by
  intro he
  apply h
  rw [← t.pairing a b, he, map_zero]
  rfl

private abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private structure DoubleCover (X : TopCat.{u}) (Y : Type v) [TopologicalSpace Y] where
  project : Y → X
  covering : IsCoveringMap project
  sectionPoint : X → Y
  project_section (x : X) : project (sectionPoint x) = x
  swap : C(Y, Y)
  project_swap (y : Y) : project (swap y) = project y
  swap_swap (y : Y) : swap (swap y) = y
  swap_ne (y : Y) : swap y ≠ y
  fiber_pair {y z : Y} : project y = project z → y = z ∨ y = swap z

section Cover

variable {X : TopCat.{u}} {Y : Type v} [TopologicalSpace Y]

private noncomputable def sheet (D : DoubleCover X Y) (x : X) (y : Y) : ZMod 2 := by
  classical
  exact if y = D.sectionPoint x then 0 else 1

private lemma sheet_swap (D : DoubleCover X Y) {x : X} {y : Y} (h : D.project y = x) :
    sheet D x (D.swap y) = sheet D x y + 1 := by
  classical
  rcases D.fiber_pair (h.trans (D.project_section x).symm) with e | e
  · rw [e]
    simp [sheet, D.swap_ne]
  · rw [e, D.swap_swap]
    simp [sheet, D.swap_ne]
    decide

private lemma vertex_lifting (D : DoubleCover X Y) {n : ℕ}
    (g : C(Δ n, X)) (y : Y) (hy : D.project y = g (stdSimplex.vertex 0)) :
    ∃! l : C(Δ n, Y), l (stdSimplex.vertex 0) = y ∧ D.project ∘ l = g := by
  letI : ContractibleSpace (Δ n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  letI : LocallyPathConnectedSpace (Δ n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace _
  exact D.covering.existsUnique_continuousMap_lifts g _ y hy

private noncomputable def simplexLift (D : DoubleCover X Y) {n : ℕ}
    (g : C(Δ n, X)) : C(Δ n, Y) :=
  (vertex_lifting D g _ (D.project_section _)).exists.choose

private lemma simplexLift_project (D : DoubleCover X Y) {n : ℕ}
    (g : C(Δ n, X)) : D.project ∘ simplexLift D g = g :=
  (vertex_lifting D g _ (D.project_section _)).exists.choose_spec.2

private lemma lifts_agree_or_swap (D : DoubleCover X Y) {n : ℕ}
    (g : C(Δ n, X)) (k l : C(Δ n, Y)) (hk : D.project ∘ k = g) (hl : D.project ∘ l = g) :
    k = l ∨ k = D.swap.comp l := by
  let z : Δ n := stdSimplex.vertex 0
  have hkz : D.project (k z) = g z := congrFun hk z
  have hlz : D.project (l z) = g z := congrFun hl z
  have hu := vertex_lifting D g (l z) hlz
  rcases D.fiber_pair (hkz.trans hlz.symm) with e | e
  · exact Or.inl (hu.unique ⟨e, hk⟩ ⟨rfl, hl⟩)
  · have hs : D.project ∘ D.swap.comp l = g := by
      funext a
      exact (D.project_swap _).trans (congrFun hl a)
    exact Or.inr ((vertex_lifting D g _ hkz).unique ⟨rfl, hk⟩ ⟨e.symm, hs⟩)

private noncomputable def liftedEdgeValue (D : DoubleCover X Y) (g : C(Δ 1, X)) (l : C(Δ 1, Y)) : ZMod 2 :=
  sheet D (g (stdSimplex.vertex 0)) (l (stdSimplex.vertex 0)) +
    sheet D (g (stdSimplex.vertex 1)) (l (stdSimplex.vertex 1))

private lemma liftedEdgeValue_eq (D : DoubleCover X Y) (g : C(Δ 1, X))
    (k l : C(Δ 1, Y)) (hk : D.project ∘ k = g) (hl : D.project ∘ l = g) :
    liftedEdgeValue D g k = liftedEdgeValue D g l := by
  rcases lifts_agree_or_swap D g k l hk hl with rfl | h
  · rfl
  · subst k
    unfold liftedEdgeValue
    simp only [ContinuousMap.comp_apply]
    rw [sheet_swap D (congrFun hl (stdSimplex.vertex 0)),
      sheet_swap D (congrFun hl (stdSimplex.vertex 1))]
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    let a := sheet D (g (stdSimplex.vertex 0)) (l (stdSimplex.vertex 0))
    let b := sheet D (g (stdSimplex.vertex 1)) (l (stdSimplex.vertex 1))
    change (a + 1) + (b + 1) = a + b
    calc
      _ = (a + b) + (1 + 1) := by ac_rfl
      _ = _ := by rw [h, add_zero]

private noncomputable def coverEdge (D : DoubleCover X Y) (x : TopCat.toSSet.obj X _⦋1⦌) :
    ZMod 2 :=
  let g := X.toSSetObjEquiv _ x
  liftedEdgeValue D g (simplexLift D g)

private lemma coverEdge_eq (D : DoubleCover X Y) (x : TopCat.toSSet.obj X _⦋1⦌)
    (l : C(Δ 1, Y)) (hl : D.project ∘ l = X.toSSetObjEquiv _ x) :
    coverEdge D x = liftedEdgeValue D (X.toSSetObjEquiv _ x) l :=
  liftedEdgeValue_eq D _ _ _ (simplexLift_project D _) hl

private lemma coverEdge_face (D : DoubleCover X Y) (x : TopCat.toSSet.obj X _⦋2⦌)
    (i : Fin 3) (l : C(Δ 2, Y)) (hl : D.project ∘ l = X.toSSetObjEquiv _ x) :
    coverEdge D (face _ i x) =
      sheet D (X.toSSetObjEquiv _ x (stdSimplex.vertex (i.succAbove 0)))
        (l (stdSimplex.vertex (i.succAbove 0))) +
      sheet D (X.toSSetObjEquiv _ x (stdSimplex.vertex (i.succAbove 1)))
        (l (stdSimplex.vertex (i.succAbove 1))) := by
  let f : C(Δ 1, Δ 2) := ⟨stdSimplex.map i.succAbove, by continuity⟩
  have h : D.project ∘ l.comp f = X.toSSetObjEquiv _ (face _ i x) := by
    funext a
    exact (congrFun hl (f a)).trans (TopCat.toSSetObjEquiv_δ_apply x i a).symm
  rw [coverEdge_eq D _ _ h]
  simp only [liftedEdgeValue, face, TopCat.toSSetObjEquiv_δ_apply,
    ContinuousMap.comp_apply]
  change _ = _
  simp only [f, ContinuousMap.coe_mk, stdSimplex.map_vertex]

private noncomputable def coverCocycle (D : DoubleCover X Y) : EdgeCocycle (TopCat.toSSet.obj X) where
  eval := coverEdge D
  add_face x := by
    let g := X.toSSetObjEquiv (Opposite.op ⦋2⦌) x
    let l := simplexLift D g
    have hl := simplexLift_project D g
    rw [coverEdge_face D x 0 l hl, coverEdge_face D x 1 l hl, coverEdge_face D x 2 l hl]
    let s (i : Fin 3) := sheet D (g (stdSimplex.vertex i)) (l (stdSimplex.vertex i))
    change s 0 + s 2 = (s 0 + s 1) + (s 1 + s 2)
    have h : s 1 + s 1 = 0 := by have := CharP.cast_eq_zero (ZMod 2) 2; linear_combination s 1 * this
    calc
      _ = (s 0 + (s 1 + s 1)) + s 2 := by rw [h, add_zero]
      _ = _ := by abel

end Cover

private lemma constant_homology {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]
    (p : M) : homologyTwo.map (TopCat.ofHom (ContinuousMap.const S p)) = 0 := by
  let drop : TopCat.of S ⟶ TopCat.of (PUnit.{u+1}) :=
    TopCat.ofHom (ContinuousMap.const S PUnit.unit)
  let pick : TopCat.of (PUnit.{u+1}) ⟶ TopCat.of M :=
    TopCat.ofHom (ContinuousMap.const _ p)
  have h : TopCat.ofHom (ContinuousMap.const S p) = drop ≫ pick := by
    rfl
  have hz : IsZero (homologyTwo.obj (TopCat.of PUnit.{u+1})) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℤ) 2 integralCoefficients (TopCat.of PUnit.{u+1}) (by decide)
  rw [h, Functor.map_comp, hz.eq_zero_of_tgt (homologyTwo.map drop), zero_comp]

private lemma insertFace (i : Fin 3) (s : Δ 1) (j : Fin 3) :
    (stdSimplex.map i.succAbove s).val j =
      (if i.succAbove 0 = j then s.val 0 else 0) +
        (if i.succAbove 1 = j then s.val 1 else 0) := by
  change stdSimplex.map i.succAbove s j = _
  rw [congrFun (stdSimplex.map_coe i.succAbove s) j, FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter, Fin.sum_univ_two]
  rfl

private lemma insertFace0 (s : Δ 1) (j : Fin 3) :
    (stdSimplex.map (Fin.succAbove (0 : Fin 3)) s).val j = ![0, s.val 0, s.val 1] j := by
  fin_cases j <;> rw [insertFace] <;> norm_num [Fin.ext_iff, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (0 : Fin 3).succAbove 1 = 2 by decide]

private lemma insertFace1 (s : Δ 1) (j : Fin 3) :
    (stdSimplex.map (Fin.succAbove (1 : Fin 3)) s).val j = ![s.val 0, 0, s.val 1] j := by
  fin_cases j <;> rw [insertFace] <;> norm_num [Fin.ext_iff, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide]

private lemma insertFace2 (s : Δ 1) (j : Fin 3) :
    (stdSimplex.map (Fin.succAbove (2 : Fin 3)) s).val j = ![s.val 0, s.val 1, 0] j := by
  fin_cases j <;> rw [insertFace] <;> norm_num [Fin.ext_iff, show (2 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide]

section RiemannSource

open OnePoint Set Topology

noncomputable section

private def sphereInv (p : OnePoint ℂ) : OnePoint ℂ :=
  p.elim (OnePoint.some 0) (fun z => if z = 0 then (OnePoint.infty : OnePoint ℂ) else OnePoint.some z⁻¹)

private lemma sphereInv_infty : sphereInv (OnePoint.infty : OnePoint ℂ) = OnePoint.some 0 := rfl

private lemma sphereInv_zero : sphereInv (OnePoint.some (0 : ℂ)) = OnePoint.infty := by simp [sphereInv]

private lemma sphereInv_coe {z : ℂ} (hz : z ≠ 0) :
    sphereInv (OnePoint.some z) = OnePoint.some z⁻¹ := if_neg hz

private lemma sphereInv_involutive : Function.Involutive sphereInv := by
  intro p
  induction p using OnePoint.rec with
  | infty => rw [sphereInv_infty, sphereInv_zero]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      rw [sphereInv_zero, sphereInv_infty]
    · rw [sphereInv_coe hz, sphereInv_coe (inv_ne_zero hz), inv_inv]

private lemma sphereInv_continuous : Continuous sphereInv := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [sphereInv_infty, coclosedCompact_eq_cocompact]
    have hn : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← comap_norm_nhds_zero, tendsto_comap_iff]
      simpa only [Function.comp_def, norm_inv] using
        tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℂ))
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp hn).congr'
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
      with z hz
    have hz₀ : z ≠ (0 : ℂ) := by
      intro h
      subst z
      norm_num at hz
    exact (sphereInv_coe hz₀).symm
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      show Tendsto (fun z : ℂ => sphereInv (OnePoint.some z)) (𝓝 0)
        (𝓝 (sphereInv (OnePoint.some 0)))
      rw [sphereInv_zero, ← nhdsWithin_univ (a := (0 : ℂ)),
        ← compl_union_self ({0} : Set ℂ), nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
      refine ⟨?_, ?_⟩
      swap
      · simpa only [sphereInv_zero] using
          ((tendsto_pure_pure (fun z : ℂ => sphereInv (OnePoint.some z)) 0).mono_right (pure_le_nhds _))
      have hn : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← comap_norm_atTop, tendsto_comap_iff]
        simpa only [Function.comp_def, norm_inv] using
          tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))
      apply (OnePoint.tendsto_coe_infty.comp hn).congr'
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)] with y hy
      exact (sphereInv_coe (by simpa using hy)).symm
    · have hc : ContinuousAt (fun y : ℂ => OnePoint.some y⁻¹) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      apply hc.congr
      filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hz] with y hy
      exact (sphereInv_coe hy).symm

private def sphereInvHomeo : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  ⟨sphereInv_involutive.toPerm, sphereInv_continuous, sphereInv_continuous⟩

private abbrev RiemannSphere := ULift.{u} (OnePoint ℂ)

private def sphereInclusion (inv : Bool) (z : ℂ) : RiemannSphere.{u} :=
  ULift.up (if inv then sphereInv (OnePoint.some z) else OnePoint.some z)

private lemma sphereInclusion_embedding (i : Bool) :
    IsOpenEmbedding (sphereInclusion.{u} i) := by
  cases i
  · exact (Homeomorph.ulift.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
  · exact Homeomorph.ulift.symm.isOpenEmbedding.comp
      (sphereInvHomeo.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)

private def sphereChart (i : Bool) : OpenPartialHomeomorph RiemannSphere.{u} ℂ :=
  ((sphereInclusion_embedding i).toOpenPartialHomeomorph _).symm

private lemma sphereChart_source (i : Bool) : (sphereChart.{u} i).source =
    range (sphereInclusion.{u} i) :=
  (sphereInclusion_embedding i).toOpenPartialHomeomorph_target _

private lemma sphereChart_target (i : Bool) : (sphereChart.{u} i).target = univ :=
  (sphereInclusion_embedding.{u} i).toOpenPartialHomeomorph_source _

private lemma sphereChart_symm (i : Bool) (z : ℂ) :
    (sphereChart.{u} i).symm z = sphereInclusion i z :=
  congrFun ((sphereInclusion_embedding i).toOpenPartialHomeomorph_apply _) z

private lemma sphereChart_apply (i : Bool) (z : ℂ) :
    sphereChart.{u} i (sphereInclusion i z) = z := by
  rw [← sphereChart_symm]
  exact (sphereChart i).right_inv (by rw [sphereChart_target]; trivial)

private def sphereChartFlag (x : RiemannSphere.{u}) : Bool :=
  x.down.elim true (fun _ => false)

private lemma sphereChart_mem (x : RiemannSphere.{u}) :
    x ∈ (sphereChart.{u} (sphereChartFlag x)).source := by
  rcases x with ⟨p⟩
  induction p using OnePoint.rec with
  | infty =>
    rw [sphereChart_source]
    exact ⟨0, congrArg ULift.up sphereInv_zero⟩
  | coe z =>
    rw [sphereChart_source]
    exact ⟨z, rfl⟩

private def sphereAtlas : ChartedSpace ℂ RiemannSphere.{u} where
  atlas := range sphereChart
  chartAt x := sphereChart (sphereChartFlag x)
  mem_chart_source := sphereChart_mem
  chart_mem_atlas x := ⟨sphereChartFlag x, rfl⟩

private lemma sphere_secondCountable : SecondCountableTopology RiemannSphere.{u} := by
  let U (i : Bool) := (sphereChart.{u} i).source
  letI (i : Bool) : SecondCountableTopology (U i) :=
    ((sphereChart i).toHomeomorphSourceTarget.isEmbedding).secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := U) (fun i => (sphereChart i).open_source)
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨_, sphereChart_mem x⟩

private lemma sphereInclusion_cross (i : Bool) {z : ℂ} (hz : z ≠ 0) :
    sphereInclusion.{u} (!i) z⁻¹ = sphereInclusion i z := by
  cases i
  · simpa [sphereInclusion, sphereInv_coe (inv_ne_zero hz)]
  · simp [sphereInclusion, sphereInv_coe hz]

private lemma sphereInclusion_cross_ne (i : Bool) (z : ℂ) :
    sphereInclusion.{u} i 0 ≠ sphereInclusion (!i) z := by
  cases i
  · intro h
    have he : OnePoint.some (0 : ℂ) = sphereInv (OnePoint.some z) := congrArg ULift.down h
    rw [← sphereInv_infty, sphereInv_involutive.injective.eq_iff] at he
    exact OnePoint.infty_ne_coe _ he
  · intro h
    have he : sphereInv (OnePoint.some (0 : ℂ)) = OnePoint.some z := congrArg ULift.down h
    rw [sphereInv_zero] at he
    exact OnePoint.infty_ne_coe _ he

private lemma sphereTransition (i j : Bool) :
    ContDiffOn ℂ ω (⇑((sphereChart.{u} i).symm.trans (sphereChart j)))
      ((sphereChart.{u} i).symm.trans (sphereChart j)).source := by
  by_cases h : i = j
  · subst j
    apply contDiffOn_id.congr
    intro z hz
    rw [OpenPartialHomeomorph.trans_apply, sphereChart_symm, sphereChart_apply]
    rfl
  · have hj : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    have hn (z : ℂ) (hz : z ∈ ((sphereChart.{u} i).symm.trans (sphereChart (!i))).source) : z ≠ 0 := by
      intro he
      subst z
      rw [OpenPartialHomeomorph.trans_source] at hz
      have hz' := hz.2
      change (sphereChart i).symm 0 ∈ (sphereChart (!i)).source at hz'
      rw [sphereChart_symm, sphereChart_source] at hz'
      obtain ⟨z, hz⟩ := hz'
      exact sphereInclusion_cross_ne i z hz.symm
    have hc : ContDiffOn ℂ ω (fun z : ℂ => z⁻¹)
        ((sphereChart.{u} i).symm.trans (sphereChart (!i))).source := by
      intro z hz
      exact (contDiffAt_id.inv (hn z hz)).contDiffWithinAt
    apply hc.congr
    intro z hz
    rw [OpenPartialHomeomorph.trans_apply, sphereChart_symm,
      ← sphereInclusion_cross i (hn z hz), sphereChart_apply]

private lemma sphere_manifold : letI := sphereAtlas.{u}; IsManifold 𝓘(ℂ, ℂ) ω RiemannSphere.{u} := by
  letI := sphereAtlas.{u}
  letI : HasGroupoid RiemannSphere.{u} (contDiffGroupoid ω 𝓘(ℂ, ℂ)) := by
    constructor
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    constructor
    · simpa [contDiffPregroupoid] using sphereTransition.{u} i j
    · simpa [contDiffPregroupoid] using sphereTransition.{u} j i
  exact IsManifold.mk' _ _ _


private noncomputable def coneDen (a b : ℂ) (p : Δ 2) : ℂ :=
  (p.val 0 : ℂ) * a + (p.val 1 : ℂ) * b

private def coneSum (p : Δ 2) : ℝ := p.val 0 + p.val 1

private lemma coneDen_linear (a b : ℂ) (L : ℂ →L[ℝ] ℝ)
    (ha : L a = 1) (hb : L b = 1) (p : Δ 2) :
    L (coneDen a b p) = coneSum p := by
  rw [coneDen, map_add, ← Complex.real_smul, ← Complex.real_smul, _root_.map_smul, _root_.map_smul, ha, hb]
  simp [coneSum]

private lemma coneDen_ne (a b : ℂ) (L : ℂ →L[ℝ] ℝ) (ha : L a = 1) (hb : L b = 1)
    {p : Δ 2} (hp : coneSum p ≠ 0) : coneDen a b p ≠ 0 := by
  intro h
  apply hp
  rw [← coneDen_linear a b L ha hb p, h, map_zero]

private noncomputable def coneParam (a b : ℂ) (p : Δ 2) : ℂ :=
  (coneSum p : ℂ) ^ 2 / coneDen a b p

private lemma coneParam_norm (a b : ℂ) (L : ℂ →L[ℝ] ℝ)
    (ha : L a = 1) (hb : L b = 1) (p : Δ 2) :
    ‖coneParam a b p‖ ≤ ‖L‖ * coneSum p := by
  have hs : 0 ≤ coneSum p := add_nonneg (p.2.1 _) (p.2.1 _)
  by_cases h : coneSum p = 0
  · simp [coneParam, h]
  have hd : 0 < ‖coneDen a b p‖ := norm_pos_iff.mpr (coneDen_ne a b L ha hb h)
  have hL : coneSum p ≤ ‖L‖ * ‖coneDen a b p‖ := by
    simpa only [coneDen_linear a b L ha hb p, Real.norm_eq_abs, abs_of_nonneg hs] using
      L.le_opNorm (coneDen a b p)
  rw [coneParam, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  apply (div_le_iff₀ hd).mpr
  calc
    coneSum p ^ 2 = coneSum p * coneSum p := pow_two _
    _ ≤ coneSum p * (‖L‖ * ‖coneDen a b p‖) := mul_le_mul_of_nonneg_left hL hs
    _ = ‖L‖ * coneSum p * ‖coneDen a b p‖ := by ring

private lemma coneParam_continuous (a b : ℂ) (L : ℂ →L[ℝ] ℝ)
    (ha : L a = 1) (hb : L b = 1) : Continuous (coneParam a b) := by
  have h (i : Fin 3) : Continuous (fun p : Δ 2 => p.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hs : Continuous coneSum := (h 0).add (h 1)
  have hd : Continuous (coneDen a b) :=
    ((Complex.continuous_ofReal.comp (h 0)).mul_const a).add
      ((Complex.continuous_ofReal.comp (h 1)).mul_const b)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : coneSum p = 0
  · have hz : coneParam a b p = 0 := by simp [coneParam, hp]
    have hlim : Tendsto (fun q => ‖L‖ * coneSum q) (𝓝 p) (𝓝 0) := by
      have hlim' : Tendsto (fun q => ‖L‖ * coneSum q) (𝓝 p) (𝓝 (‖L‖ * coneSum p)) :=
        (hs.const_mul ‖L‖).continuousAt
      rwa [hp, mul_zero] at hlim'
    show Tendsto (coneParam a b) (𝓝 p) (𝓝 (coneParam a b p))
    rw [hz, ← comap_norm_nhds_zero, tendsto_comap_iff]
    exact squeeze_zero (fun _ => norm_nonneg _) (coneParam_norm a b L ha hb) hlim
  · exact ((Complex.continuous_ofReal.comp hs).pow 2).continuousAt.div hd.continuousAt
      (coneDen_ne a b L ha hb hp)

private noncomputable def sphereZero : RiemannSphere.{u} := sphereInclusion false 0

private abbrev PuncturedSphere := {x : RiemannSphere.{u} // x ≠ sphereZero}

private noncomputable def sphereCone (a b : ℂ) (L : ℂ →L[ℝ] ℝ)
    (ha : L a = 1) (hb : L b = 1) : C(Δ 2, PuncturedSphere.{u}) := by
  let f : Δ 2 → RiemannSphere.{u} := fun p => sphereInclusion true (coneParam a b p)
  have hf : Continuous f := (sphereInclusion_embedding true).continuous.comp
    (coneParam_continuous a b L ha hb)
  have hm (p : Δ 2) : f p ≠ sphereZero := by
    exact (sphereInclusion_cross_ne.{u} false _).symm
  exact ⟨fun p => ⟨f p, hm p⟩, hf.subtype_mk hm⟩

private noncomputable def puncturedIncl : C(PuncturedSphere.{u}, RiemannSphere.{u}) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private lemma cone_base (a b : ℂ) (L : ℂ →L[ℝ] ℝ) (ha : L a = 1) (hb : L b = 1) (s : Δ 1) :
    puncturedIncl.{u} (sphereCone a b L ha hb (stdSimplex.map (2 : Fin 3).succAbove s)) =
      sphereInclusion false ((s.val 0 : ℂ) * a + (s.val 1 : ℂ) * b) := by
  let p := stdSimplex.map (2 : Fin 3).succAbove s
  have hp : coneSum p = 1 := by
    simpa [p, coneSum, insertFace2, Fin.sum_univ_two] using s.2.2
  have hd : coneDen a b p ≠ 0 := coneDen_ne a b L ha hb (by simp [hp])
  have e : coneParam a b p = (coneDen a b p)⁻¹ := by
    simp [coneParam, hp, one_div]
  have ee : coneDen a b p = (s.val 0 : ℂ) * a + (s.val 1 : ℂ) * b := by
    simp [p, coneDen, insertFace2]
  change sphereInclusion true (coneParam a b p) = _
  rw [e, ← ee]
  exact sphereInclusion_cross false hd

private lemma cone_radial_left (a b : ℂ) (L : ℂ →L[ℝ] ℝ) (ha : L a = 1) (hb : L b = 1)
    (s : Δ 1) :
    puncturedIncl.{u} (sphereCone a b L ha hb (stdSimplex.map (1 : Fin 3).succAbove s)) =
      sphereInclusion true ((s.val 0 : ℂ) ^ 2 / ((s.val 0 : ℂ) * a)) := by
  change sphereInclusion true (coneParam a b (stdSimplex.map (1 : Fin 3).succAbove s)) = _
  simp [coneParam, coneSum, coneDen, insertFace1]

private lemma cone_radial_right (a b : ℂ) (L : ℂ →L[ℝ] ℝ) (ha : L a = 1) (hb : L b = 1)
    (s : Δ 1) :
    puncturedIncl.{u} (sphereCone a b L ha hb (stdSimplex.map (0 : Fin 3).succAbove s)) =
      sphereInclusion true ((s.val 0 : ℂ) ^ 2 / ((s.val 0 : ℂ) * b)) := by
  change sphereInclusion true (coneParam a b (stdSimplex.map (0 : Fin 3).succAbove s)) = _
  simp only [coneParam, coneSum, coneDen, insertFace0]
  simp

private noncomputable abbrev vertexA : ℂ := -1 - Complex.I
private noncomputable abbrev vertexB : ℂ := 2 - Complex.I
private noncomputable abbrev vertexC : ℂ := -1 + 2 * Complex.I

private noncomputable def centralParam (p : Δ 2) : ℂ :=
  (p.val 0 : ℂ) * vertexA + (p.val 1 : ℂ) * vertexB + (p.val 2 : ℂ) * vertexC

private noncomputable def centralTriangle : C(Δ 2, RiemannSphere.{u}) := by
  have h (i : Fin 3) : Continuous (fun p : Δ 2 => (p.val i : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  exact ⟨fun p => sphereInclusion false (centralParam p),
    (sphereInclusion_embedding false).continuous.comp
      ((((h 0).mul_const vertexA).add ((h 1).mul_const vertexB)).add ((h 2).mul_const vertexC))⟩

private noncomputable abbrev linearAB : ℂ →L[ℝ] ℝ := -Complex.imCLM
private noncomputable abbrev linearAC : ℂ →L[ℝ] ℝ := -Complex.reCLM
private noncomputable abbrev linearBC : ℂ →L[ℝ] ℝ := Complex.reCLM + Complex.imCLM

private noncomputable def coneAB : C(Δ 2, PuncturedSphere.{u}) :=
  sphereCone vertexA vertexB linearAB (by norm_num [Complex.sub_im])
    (by norm_num [Complex.sub_im])

private noncomputable def coneAC : C(Δ 2, PuncturedSphere.{u}) :=
  sphereCone vertexA vertexC linearAC (by norm_num [Complex.sub_re])
    (by norm_num [Complex.add_re, Complex.mul_re])

private noncomputable def coneBC : C(Δ 2, PuncturedSphere.{u}) :=
  sphereCone vertexB vertexC linearBC
    (by norm_num [Complex.sub_re, Complex.sub_im])
    (by norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im])

private lemma positive_central : letI := sphereAtlas.{u}
    positiveChartTriangle sphereZero.{u} centralTriangle.{u} := by
  letI := sphereAtlas.{u}
  refine ⟨3, by norm_num, fun p => ⟨?_, ?_⟩⟩
  · change sphereInclusion false (centralParam p) ∈ (sphereChart false).source
    rw [sphereChart_source]
    exact ⟨centralParam p, rfl⟩
  · change sphereChart false (sphereInclusion false (centralParam p)) =
      sphereChart false (sphereInclusion false 0) +
        (3 : ℂ) * (((p.val 1 - 1 / 3 : ℝ) : ℂ) +
          ((p.val 2 - 1 / 3 : ℝ) : ℂ) * Complex.I)
    rw [sphereChart_apply, sphereChart_apply, zero_add]
    have hp : (p.val 0 : ℂ) + (p.val 1 : ℂ) + (p.val 2 : ℂ) = 1 := by
      exact_mod_cast (by simpa [Fin.sum_univ_three] using p.2.2 :
        p.val 0 + p.val 1 + p.val 2 = 1)
    simp only [centralParam, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    linear_combination (-1 - Complex.I) * hp

private lemma simplex_face_eq {T : TopCat.{u}} (f g : C(Δ 2, T)) (i j : Fin 3)
    (h : ∀ s : Δ 1, f (stdSimplex.map i.succAbove s) = g (stdSimplex.map j.succAbove s)) :
    face _ i ((T.toSSetObjEquiv _).symm f) = face _ j ((T.toSSetObjEquiv _).symm g) := by
  apply (T.toSSetObjEquiv _).injective
  ext s
  simpa only [face, TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply] using h s

private lemma map_simplexChain {S T : TopCat.{u}} (f : C(S, T)) (g : C(Δ 2, S)) :
    (chains.map (TopCat.ofHom f)).f 2 (simplexChain g) = simplexChain (f.comp g) := by
  let h := TopCat.toSSet.map (TopCat.ofHom f)
  let σ := (S.toSSetObjEquiv (Opposite.op ⦋2⦌)).symm g
  have hh : (T.toSSetObjEquiv (Opposite.op ⦋2⦌)).symm (f.comp g) = h.app _ σ := rfl
  unfold simplexChain
  rw [hh]
  have hm : (TopCat.toSSet.obj S).ιChainComplex (R := integralCoefficients) σ ≫
      (SSet.chainComplexMap h integralCoefficients).f 2 =
      (TopCat.toSSet.obj T).ιChainComplex (R := integralCoefficients) (h.app _ σ) := by
    rw [SSet.ι_chainComplexMap_f]
  exact congrArg (fun m : integralCoefficients.{u} ⟶ (chains.obj T).X 2 => m (ULift.up 1)) hm

set_option maxHeartbeats 1000000 in
private lemma sphere_fundamental :
    letI := sphereAtlas.{u}
    ∃ a : homologyTwo.obj (TopCat.of RiemannSphere.{u}), isFundamentalClass a := by
  letI := sphereAtlas.{u}
  let M := TopCat.of RiemannSphere.{u}
  let X := TopCat.toSSet.obj M
  let C := chains.obj M
  let s := (M.toSSetObjEquiv (Opposite.op ⦋2⦌)).symm centralTriangle
  let ab := (M.toSSetObjEquiv (Opposite.op ⦋2⦌)).symm (puncturedIncl.comp coneAB)
  let ac := (M.toSSetObjEquiv (Opposite.op ⦋2⦌)).symm (puncturedIncl.comp coneAC)
  let bc := (M.toSSetObjEquiv (Opposite.op ⦋2⦌)).symm (puncturedIncl.comp coneBC)
  have e₀ : face X 0 s = face X 2 bc := by
    apply simplex_face_eq
    intro p
    change sphereInclusion false (centralParam (stdSimplex.map (0 : Fin 3).succAbove p)) =
      puncturedIncl (coneBC (stdSimplex.map (2 : Fin 3).succAbove p))
    unfold coneBC
    rw [cone_base]
    simp only [centralParam, insertFace0]
    simp
  have e₁ : face X 1 s = face X 2 ac := by
    apply simplex_face_eq
    intro p
    change sphereInclusion false (centralParam (stdSimplex.map (1 : Fin 3).succAbove p)) =
      puncturedIncl (coneAC (stdSimplex.map (2 : Fin 3).succAbove p))
    unfold coneAC
    rw [cone_base]
    simp [centralParam, insertFace1]
  have e₂ : face X 2 s = face X 2 ab := by
    apply simplex_face_eq
    intro p
    change sphereInclusion false (centralParam (stdSimplex.map (2 : Fin 3).succAbove p)) =
      puncturedIncl (coneAB (stdSimplex.map (2 : Fin 3).succAbove p))
    unfold coneAB
    rw [cone_base]
    simp [centralParam, insertFace2]
  have e₃ : face X 0 bc = face X 0 ac := by
    apply simplex_face_eq
    intro p
    change puncturedIncl (coneBC (stdSimplex.map (0 : Fin 3).succAbove p)) =
      puncturedIncl (coneAC (stdSimplex.map (0 : Fin 3).succAbove p))
    unfold coneBC coneAC
    rw [cone_radial_right, cone_radial_right]
  have e₄ : face X 1 bc = face X 0 ab := by
    apply simplex_face_eq
    intro p
    change puncturedIncl (coneBC (stdSimplex.map (1 : Fin 3).succAbove p)) =
      puncturedIncl (coneAB (stdSimplex.map (0 : Fin 3).succAbove p))
    unfold coneBC coneAB
    rw [cone_radial_left, cone_radial_right]
  have e₅ : face X 1 ac = face X 1 ab := by
    apply simplex_face_eq
    intro p
    change puncturedIncl (coneAC (stdSimplex.map (1 : Fin 3).succAbove p)) =
      puncturedIncl (coneAB (stdSimplex.map (1 : Fin 3).succAbove p))
    unfold coneAC coneAB
    rw [cone_radial_left, cone_radial_left]
  let F : integralCoefficients.{u} ⟶ C.X 2 :=
    X.ιChainComplex s - X.ιChainComplex bc + X.ιChainComplex ac - X.ιChainComplex ab
  have hf : F ≫ C.d 2 1 = 0 := by
    change (X.ιChainComplex s - X.ιChainComplex bc + X.ιChainComplex ac - X.ιChainComplex ab) ≫
      (X.chainComplex integralCoefficients.{u}).d 2 1 = 0
    simp only [Preadditive.sub_comp, Preadditive.add_comp, triangle_boundary, e₀, e₁, e₂, e₃, e₄, e₅]
    abel
  let c : C.cycles 2 := C.liftCycles F 1 (by simp) hf (ULift.up 1)
  let d : (chains.obj (TopCat.of PuncturedSphere.{u})).X 2 :=
    -simplexChain coneBC + simplexChain coneAC - simplexChain coneAB
  refine ⟨C.homologyπ 2 c, sphereZero, centralTriangle, positive_central, c, d, rfl, ?_⟩
  have hh := congrArg (fun m : integralCoefficients.{u} ⟶ C.X 2 => m (ULift.up 1))
    (C.liftCycles_i F 1 (by simp) hf)
  change C.iCycles 2 c = F (ULift.up 1) at hh
  change C.iCycles 2 c = simplexChain centralTriangle +
    (chains.map (TopCat.ofHom puncturedIncl)).f 2 d
  rw [hh]
  simp only [d, map_sub, map_add, map_neg]
  change simplexChain (S := M) centralTriangle - simplexChain (S := M) (puncturedIncl.comp coneBC) +
    simplexChain (S := M) (puncturedIncl.comp coneAC) - simplexChain (S := M) (puncturedIncl.comp coneAB) = _
  have hBC := map_simplexChain (S := TopCat.of PuncturedSphere.{u}) (T := M) puncturedIncl coneBC
  have hAC := map_simplexChain (S := TopCat.of PuncturedSphere.{u}) (T := M) puncturedIncl coneAC
  have hAB := map_simplexChain (S := TopCat.of PuncturedSphere.{u}) (T := M) puncturedIncl coneAB
  erw [hBC, hAC, hAB]
  simp only [sub_eq_add_neg, add_assoc]

private lemma source_exists :
    ∃ (S : Type u) (top : TopologicalSpace S) (atlas : ChartedSpace ℂ S),
      letI := top
      letI := atlas
      T2Space S ∧ SecondCountableTopology S ∧ CompactSpace S ∧ ConnectedSpace S ∧
        IsManifold 𝓘(ℂ, ℂ) ω S ∧ ∃ a : homologyTwo.obj (TopCat.of S), isFundamentalClass a := by
  letI : ConnectedSpace RiemannSphere.{u} :=
    (Homeomorph.ulift : RiemannSphere.{u} ≃ₜ OnePoint ℂ).connectedSpace_iff.mpr inferInstance
  exact ⟨RiemannSphere.{u}, inferInstance, sphereAtlas, inferInstance, sphere_secondCountable,
    inferInstance, inferInstance, sphere_manifold, sphere_fundamental⟩


end

end RiemannSource

private lemma zero_represented {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (J : AlmostComplex E M) (p : M) :
    Represents J 0 := by
  obtain ⟨S, top, atlas, ht₂, hcount, hcomp, hconn, hman, a, ha⟩ := source_exists.{u}
  letI := top
  letI := atlas
  refine ⟨S, top, atlas, ht₂, hcount, hcomp, hconn, hman, ContinuousMap.const S p, a,
    ha, mdifferentiable_const, ?_, ?_⟩
  · intro x v
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun _ : S => p) x (Complex.I * (show ℂ from v)) =
      J.J p (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun _ : S => p) x v)
    simp only [mfderiv_const, ContinuousLinearMap.zero_apply, map_zero] <;> rfl
  · rw [constant_homology]
    rfl

private noncomputable def conicValue (x : Fin 4 → ℂ) : ℂ := x 1 ^ 2 - x 2 ^ 2 / x 0

private lemma conicValue_continuousAt {x : Fin 4 → ℂ} (hx : x 0 ≠ 0) :
    ContinuousAt conicValue x := by
  have h (i : Fin 4) : ContinuousAt (fun y : Fin 4 → ℂ => y i) x :=
    (continuous_apply i).continuousAt
  exact ((h 1).pow 2).sub (((h 2).pow 2).div (h 0) hx)

private def twistedOpen : TopologicalSpace.Opens (Fin 4 → ℂ) where
  carrier := {x | x 0 ≠ 0 ∧ x 3 ≠ 0 ∧ (conicValue x).re > 0}
  is_open' := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨hx₀, hx₃, hconic⟩ := hx
    have h₀ : {y | (y : Fin 4 → ℂ) 0 ≠ 0} ∈ 𝓝 x :=
      (isOpen_ne_fun (continuous_apply 0) continuous_const).mem_nhds hx₀
    have h₃ : {y | (y : Fin 4 → ℂ) 3 ≠ 0} ∈ 𝓝 x :=
      (isOpen_ne_fun (continuous_apply 3) continuous_const).mem_nhds hx₃
    have hv := (Complex.continuous_re.continuousAt.comp
      (conicValue_continuousAt hx₀)).eventually (Ioi_mem_nhds hconic)
    filter_upwards [h₀, h₃, hv] with y hy₀ hy₃ hyv
    exact ⟨hy₀, hy₃, hyv⟩

private def twistedCoordinates (z w t : ℂ) : Fin 4 → ℂ :=
  ![z ^ 2, (w.re : ℂ), z * (w.im : ℂ) * Complex.I, t]

private lemma conicValue_twistedCoordinates {z w t : ℂ} (hz : z ≠ 0)
    (hw : ‖w‖ = 1) : conicValue (twistedCoordinates z w t) = 1 := by
  have h : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw, one_pow]
  have hw' : (w.re : ℂ) ^ 2 + (w.im : ℂ) ^ 2 = 1 := by
    rw [Complex.normSq_apply] at h
    exact_mod_cast (show w.re ^ 2 + w.im ^ 2 = 1 by simpa only [pow_two] using h)
  change (w.re : ℂ) ^ 2 - (z * (w.im : ℂ) * Complex.I) ^ 2 / z ^ 2 = 1
  rw [mul_pow, mul_pow, Complex.I_sq, mul_neg_one, neg_div, sub_neg_eq_add]
  rw [mul_comm (z ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]
  exact hw'

private noncomputable def twistedMap (z : Circle) : C(Circle × Circle, twistedOpen) where
  toFun p := ⟨twistedCoordinates z p.1 p.2, by
    have hz : (z : ℂ) ≠ 0 := by
      intro h
      have hn := Circle.norm_coe z
      simpa [h] using hn
    have ht : (p.2 : ℂ) ≠ 0 := by
      intro h
      have hn := Circle.norm_coe p.2
      simpa [h] using hn
    exact ⟨pow_ne_zero 2 hz, ht, by
      rw [conicValue_twistedCoordinates hz (Circle.norm_coe p.1)]
      simp⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        (continuous_subtype_val.comp continuous_fst))
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)))).mul continuous_const
    · exact continuous_subtype_val.comp continuous_snd

private abbrev torus := Circle × Circle

private lemma circle_exp_pi_neg : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma circle_exp_turn : Circle.exp (2 * Real.pi) = 1 := by
  apply Subtype.ext
  simpa only [Circle.coe_exp, Circle.coe_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_two_pi_mul_I

private noncomputable def triangle (a : ℝ) (vertical : Bool) : C(Δ 2, ULift.{u} torus) where
  toFun p := ULift.up
    (Circle.exp (a * (if vertical then p.val 2 else p.val 1 + p.val 2)),
     Circle.exp ((2 * Real.pi) * (if vertical then p.val 1 + p.val 2 else p.val 2)))
  continuous_toFun := by
    apply continuous_uliftUp.comp
    have h (i : Fin 3) : Continuous (fun p : Δ 2 => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    cases vertical
    · exact (Circle.exp.continuous.comp (continuous_const.mul ((h 1).add (h 2)))).prodMk
        (Circle.exp.continuous.comp (continuous_const.mul (h 2)))
    · exact (Circle.exp.continuous.comp (continuous_const.mul (h 2))).prodMk
        (Circle.exp.continuous.comp (continuous_const.mul ((h 1).add (h 2))))

private noncomputable abbrev torusCat := TopCat.of (ULift.{u} torus)

private noncomputable def torusSimplex (a : ℝ) (vertical : Bool) :
    (TopCat.toSSet.obj torusCat.{u}) _⦋2⦌ :=
  (torusCat.{u}.toSSetObjEquiv _).symm (triangle a vertical)

private lemma torusFace_apply (a : ℝ) (vertical : Bool) (i : Fin 3) (s : Δ 1) :
    torusCat.{u}.toSSetObjEquiv _ (face (TopCat.toSSet.obj torusCat.{u}) i
      (torusSimplex a vertical)) s = triangle a vertical (stdSimplex.map i.succAbove s) := by
  rw [face, TopCat.toSSetObjEquiv_δ_apply, torusSimplex, Equiv.apply_symm_apply]

private noncomputable def torusTriangles : FourTriangles (TopCat.toSSet.obj torusCat.{u}) where
  t₁ := torusSimplex Real.pi false
  t₂ := torusSimplex Real.pi true
  t₃ := torusSimplex (-Real.pi) false
  t₄ := torusSimplex (-Real.pi) true
  outer_top := by
    apply (torusCat.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro s
    rw [torusFace_apply, torusFace_apply]
    simp only [triangle, ContinuousMap.coe_mk, Bool.false_eq_true, if_false, if_true,
      insertFace0, insertFace1, insertFace2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply,
      Fin.succ_zero_eq_one, add_zero, zero_add, mul_zero, Circle.exp_zero]
    have hs : s.val 0 + s.val 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    rw [hs, mul_one, mul_one, circle_exp_pi_neg]
  outer_bottom := by
    apply (torusCat.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro s
    rw [torusFace_apply, torusFace_apply]
    simp only [triangle, ContinuousMap.coe_mk, Bool.false_eq_true, if_false, if_true,
      insertFace0, insertFace1, insertFace2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply,
      Fin.succ_zero_eq_one, add_zero, zero_add, mul_zero, Circle.exp_zero]
  diagonal_left := by
    apply (torusCat.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro s
    rw [torusFace_apply, torusFace_apply]
    simp only [triangle, ContinuousMap.coe_mk, Bool.false_eq_true, if_false, if_true,
      insertFace0, insertFace1, insertFace2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply,
      Fin.succ_zero_eq_one, add_zero, zero_add, mul_zero, Circle.exp_zero]
  diagonal_right := by
    apply (torusCat.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro s
    rw [torusFace_apply, torusFace_apply]
    simp only [triangle, ContinuousMap.coe_mk, Bool.false_eq_true, if_false, if_true,
      insertFace0, insertFace1, insertFace2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply,
      Fin.succ_zero_eq_one, add_zero, zero_add, mul_zero, Circle.exp_zero]
  horizontal_left := by
    apply (torusCat.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro s
    rw [torusFace_apply, torusFace_apply]
    simp only [triangle, ContinuousMap.coe_mk, Bool.false_eq_true, if_false, if_true,
      insertFace0, insertFace1, insertFace2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply,
      Fin.succ_zero_eq_one, add_zero, zero_add, mul_zero, Circle.exp_zero]
    have hs : s.val 0 + s.val 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    rw [hs, mul_one, circle_exp_turn]
  horizontal_right := by
    apply (torusCat.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro s
    rw [torusFace_apply, torusFace_apply]
    simp only [triangle, ContinuousMap.coe_mk, Bool.false_eq_true, if_false, if_true,
      insertFace0, insertFace1, insertFace2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply,
      Fin.succ_zero_eq_one, add_zero, zero_add, mul_zero, Circle.exp_zero]
    have hs : s.val 0 + s.val 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    rw [hs, mul_one, circle_exp_turn]

private noncomputable def FourTriangles.map {X Y : SSet.{u}} (t : FourTriangles X)
    (f : X ⟶ Y) : FourTriangles Y := by
  have commutes {i : Fin 3} (x : X _⦋2⦌) :
      face Y i (f.app _ x) = f.app _ (face X i x) := by
    exact (congrArg (fun k : X _⦋2⦌ ⟶ Y _⦋1⦌ => k x)
      (SimplicialObject.δ_naturality f i)).symm
  refine ⟨f.app _ t.t₁, f.app _ t.t₂, f.app _ t.t₃, f.app _ t.t₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [commutes, commutes]
  all_goals first | rw [t.outer_top] | rw [t.outer_bottom] | rw [t.diagonal_left] |
    rw [t.diagonal_right] | rw [t.horizontal_left] | rw [t.horizontal_right]

private lemma FourTriangles.map_chain {X Y : SSet.{u}} (t : FourTriangles X) (f : X ⟶ Y) :
    (t.map f).chain = t.chain ≫ (SSet.chainComplexMap f integralCoefficients).f 2 := by
  simp only [FourTriangles.chain, FourTriangles.map, Preadditive.add_comp, Preadditive.sub_comp,
    SSet.ι_chainComplexMap_f]

private lemma FourTriangles.map_homology {X Y : SSet.{u}} (t : FourTriangles X) (f : X ⟶ Y) :
    (t.map f).homologyClass =
      HomologicalComplex.homologyMap (SSet.chainComplexMap f integralCoefficients) 2
        t.homologyClass := by
  let Φ := SSet.chainComplexMap f integralCoefficients
  have hc : (t.map f).cycle = t.cycle ≫ HomologicalComplex.cyclesMap Φ 2 := by
    apply (cancel_mono ((Y.chainComplex integralCoefficients).iCycles 2)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc]
    unfold FourTriangles.cycle
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    exact t.map_chain f
  unfold FourTriangles.homologyClass
  rw [hc, Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← Category.assoc]
  rfl

private def FourTriangles.reverse {X : SSet.{u}} (t : FourTriangles X) : FourTriangles X :=
  ⟨t.t₃, t.t₄, t.t₁, t.t₂, t.outer_top.symm, t.outer_bottom.symm, t.diagonal_right,
    t.diagonal_left, t.horizontal_right, t.horizontal_left⟩

private lemma FourTriangles.reverse_homology {X : SSet.{u}} (t : FourTriangles X) :
    t.reverse.homologyClass = -t.homologyClass := by
  have hc : t.reverse.cycle = -t.cycle := by
    apply (cancel_mono ((X.chainComplex integralCoefficients).iCycles 2)).mp
    rw [Preadditive.neg_comp]
    unfold FourTriangles.cycle
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    unfold FourTriangles.chain FourTriangles.reverse
    dsimp
    abel
  unfold FourTriangles.homologyClass
  rw [hc, Preadditive.neg_comp]
  rfl

private noncomputable def torusReflect : torusCat.{u} ⟶ torusCat.{u} :=
  TopCat.ofHom
    ⟨fun x => ULift.up (x.down.1⁻¹, x.down.2),
      continuous_uliftUp.comp ((continuous_fst.comp continuous_uliftDown).inv.prodMk
        (continuous_snd.comp continuous_uliftDown))⟩

private lemma torusSimplex_reflect (a : ℝ) (vertical : Bool) :
    (TopCat.toSSet.map torusReflect.{u}).app _ (torusSimplex a vertical) =
      torusSimplex (-a) vertical := by
  apply (torusCat.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro p
  have h :
      (torusCat.{u}.toSSetObjEquiv _)
          ((TopCat.toSSet.map torusReflect).app _ (torusSimplex a vertical)) =
        (TopCat.Hom.hom torusReflect).comp
          ((torusCat.{u}.toSSetObjEquiv _) (torusSimplex a vertical)) := by rfl
  rw [h, torusSimplex, torusSimplex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases vertical <;> simp [triangle, torusReflect, neg_mul, Circle.exp_neg]

private lemma torusReflect_action :
    homologyTwo.map torusReflect.{u} torusTriangles.{u}.homologyClass =
      -torusTriangles.{u}.homologyClass := by
  have h : torusTriangles.{u}.map (TopCat.toSSet.map torusReflect) = torusTriangles.reverse := by
    unfold FourTriangles.map FourTriangles.reverse
    simp only [torusTriangles, torusSimplex_reflect, neg_neg]
  change HomologicalComplex.homologyMap
    (SSet.chainComplexMap (TopCat.toSSet.map torusReflect.{u}) integralCoefficients.{u}) 2
    torusTriangles.{u}.homologyClass = _
  rw [← FourTriangles.map_homology, h, FourTriangles.reverse_homology]

private noncomputable def twistedMapLift (z : Circle) :
    torusCat.{u} ⟶ TopCat.of (ULift.{u} ↥twistedOpen) :=
  TopCat.ofHom ⟨fun p => ULift.up (twistedMap z p.down),
    continuous_uliftUp.comp ((twistedMap z).continuous.comp continuous_uliftDown)⟩

private lemma circle_exp_pi_eq : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

private lemma twistedMap_neg (p : torus) :
    twistedMap (-1) p = twistedMap 1 (p.1⁻¹, p.2) := by
  apply Subtype.ext
  have hnorm : Complex.normSq (p.1 : ℂ) = 1 := by
    rw [← Complex.sq_norm, Circle.norm_coe, one_pow]
  change twistedCoordinates (-(1 : ℂ)) p.1 p.2 =
    twistedCoordinates 1 ((p.1 : ℂ)⁻¹) p.2
  rw [Complex.inv_def, hnorm, inv_one, Complex.ofReal_one, mul_one]
  funext i
  fin_cases i <;> simp [twistedCoordinates]

open scoped unitInterval in
private noncomputable def twistedMapHomotopy :
    TopCat.Homotopy (twistedMapLift.{u} 1) (torusReflect ≫ twistedMapLift 1) := by
  let H (p : ↑I × ULift.{u} torus) :=
    ULift.up (twistedMap (Circle.exp (Real.pi * (p.1 : ℝ))) p.2.down)
  have hc : Continuous H := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hz : Continuous (fun p : ↑I × ULift.{u} torus =>
        (Circle.exp (Real.pi * (p.1 : ℝ)) : ℂ)) :=
      continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
    have hw : Continuous (fun p : ↑I × ULift.{u} torus => (p.2.down.1 : ℂ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_uliftDown.comp continuous_snd))
    have ht : Continuous (fun p : ↑I × ULift.{u} torus => (p.2.down.2 : ℂ)) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_uliftDown.comp continuous_snd))
    fin_cases i
    · exact hz.pow 2
    · exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp hw)
    · exact (hz.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_im.comp hw))).mul continuous_const
    · exact ht
  refine ⟨⟨H, hc⟩, ?_, ?_⟩
  · intro p
    change ULift.up (twistedMap (Circle.exp (Real.pi * 0)) p.down) =
      ULift.up (twistedMap 1 p.down)
    rw [mul_zero, Circle.exp_zero]
  · intro p
    change ULift.up (twistedMap (Circle.exp (Real.pi * 1)) p.down) =
      ULift.up (twistedMap 1 (p.down.1⁻¹, p.down.2))
    rw [mul_one, circle_exp_pi_eq, twistedMap_neg]

private noncomputable def twistedClass :
    homologyTwo.{u}.obj (TopCat.of (ULift.{u} ↥twistedOpen)) :=
  homologyTwo.map (twistedMapLift.{u} 1) torusTriangles.homologyClass

private lemma twistedClass_two : (2 : ℕ) • twistedClass.{u} = 0 := by
  have h : homologyTwo.map (twistedMapLift.{u} 1) =
      homologyTwo.map (torusReflect ≫ twistedMapLift 1) :=
    (twistedMapHomotopy.{u}.singularChainComplexFunctorObjMap integralCoefficients.{u}).homologyMap_eq 2
  have heq : twistedClass.{u} = -twistedClass.{u} := by
    unfold twistedClass
    conv_lhs => rw [h, Functor.map_comp]
    change homologyTwo.map (twistedMapLift.{u} 1)
      (homologyTwo.map torusReflect.{u} torusTriangles.{u}.homologyClass) = _
    rw [torusReflect_action]
    let B : homologyTwo.{u}.obj torusCat.{u} := torusTriangles.{u}.homologyClass
    exact map_neg (homologyTwo.map (twistedMapLift.{u} 1)).hom B
  exact (two_nsmul _).trans (eq_neg_iff_add_eq_zero.mp heq)

open Set Topology

private lemma coveringOfLocalSections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (p : C(Y, X)) (swap : C(Y, Y))
    (hswap : ∀ y, p (swap y) = p y) (hne : ∀ y, swap y ≠ y)
    (hpair : ∀ y z, p y = p z → y = z ∨ y = swap z)
    (hloc : ∀ x, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∃ s : C(U, Y), ∀ w : U, p (s w) = w) : IsCoveringMap p := by
  classical
  intro x
  obtain ⟨U, hx, hU, s, hs⟩ := hloc x
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  let b : C(p ⁻¹' U, U) := ⟨fun y => ⟨p y, y.2⟩,
    (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let color (y : p ⁻¹' U) := if (y : Y) = s (b y) then false else true
  let pick (z : U × Bool) : Y := if z.2 then swap (s z.1) else s z.1
  have hpick (z : U × Bool) : p (pick z) = z.1 := by
    rcases z with ⟨w, i⟩
    cases i <;> simp [pick, hswap, hs]
  have hpick_cont : Continuous pick := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz : ∀ᶠ w : U × Bool in 𝓝 z, w.2 = z.2 :=
      continuous_snd.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton _))
    cases h : z.2
    · have hc : ContinuousAt (fun w : U × Bool => s w.1) z :=
        (s.continuous.comp continuous_fst).continuousAt
      apply hc.congr
      filter_upwards [hz] with w hw
      simp [pick, hw, h]
    · have hc : ContinuousAt (fun w : U × Bool => swap (s w.1)) z :=
        (swap.continuous.comp (s.continuous.comp continuous_fst)).continuousAt
      apply hc.congr
      filter_upwards [hz] with w hw
      simp [pick, hw, h]
  have hcolor_cont : Continuous color := by
    have heq : IsClosed (setOf (fun y : ↥(p ⁻¹' U) => (y : Y) = s (b y))) :=
      isClosed_eq continuous_subtype_val (s.continuous.comp b.continuous)
    have hother : IsClosed (setOf (fun y : ↥(p ⁻¹' U) => (y : Y) = swap (s (b y)))) :=
      isClosed_eq continuous_subtype_val (swap.continuous.comp (s.continuous.comp b.continuous))
    have hp (y : p ⁻¹' U) := hpair y (s (b y)) (hs (b y)).symm
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : (y : Y) = s (b y)
    · have hn : y ∈ (setOf (fun w : ↥(p ⁻¹' U) => (w : Y) = swap (s (b w))))ᶜ := by
        change (y : Y) ≠ swap (s (b y))
        rw [hy]
        exact (hne (s (b y))).symm
      apply (continuousAt_const (y := false)).congr
      filter_upwards [hother.isOpen_compl.mem_nhds hn] with w hw
      have he : (w : Y) = s (b w) := (hp w).resolve_right hw
      simp [color, he]
    · apply (continuousAt_const (y := true)).congr
      filter_upwards [heq.isOpen_compl.mem_nhds hy] with w hw
      change (w : Y) ≠ s (b w) at hw
      simp [color, hw]
  have hmem (z : U × Bool) : pick z ∈ p ⁻¹' U := by
    simpa only [mem_preimage, hpick z] using z.1.2
  let H : (p ⁻¹' U) ≃ₜ U × Bool :=
    { toFun := fun y => (b y, color y)
      invFun := fun z => ⟨pick z, hmem z⟩
      left_inv := by
        intro y
        apply Subtype.ext
        have h := hpair y (s (b y)) (hs (b y)).symm
        rcases h with h | h
        · simpa [color, pick, h]
        · have hn : (y : Y) ≠ s (b y) := h ▸ hne _
          simpa [color, pick, hn] using h.symm
      right_inv := by
        rintro ⟨z, i⟩
        have hb : b ⟨pick (z, i), hmem (z, i)⟩ = z :=
          Subtype.ext (hpick (z, i))
        apply Prod.ext hb
        change (if pick (z, i) = s (b _) then false else true) = i
        rw [hb]
        cases i <;> simp [pick, hne]
      continuous_toFun := b.continuous.prodMk hcolor_cont
      continuous_invFun := hpick_cont.subtype_mk hmem }
  have h : IsEvenlyCovered p x Bool :=
    ⟨inferInstance, U, hx, hU, hU.preimage p.continuous, H, fun _ => rfl⟩
  exact h.to_isEvenlyCovered_preimage
noncomputable section

private lemma sqrt_square (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

private lemma localSquareRoot {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (x : X)
    (hf : f x ≠ 0) : ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∃ r : C(U, ℂ), ∀ w : U, r w ≠ 0 ∧ r w ^ 2 = f w := by
  let g : C(X, ℂ) := ⟨fun y => f y / f x, f.continuous.div_const _⟩
  let U := {y | 0 < (g y).re}
  have hU : IsOpen U :=
    (Complex.continuous_re.comp g.continuous).isOpen_preimage _ isOpen_Ioi
  have hx : x ∈ U := by simpa [U, g, div_self hf]
  let r : C(U, ℂ) := ⟨fun y => Complex.sqrt (g y) * Complex.sqrt (f x), by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((Complex.continuousAt_sqrt (Or.inl y.2.le)).comp
      (g.continuous.comp continuous_subtype_val).continuousAt).mul continuousAt_const⟩
  refine ⟨U, hx, hU, r, fun y => ⟨?_, ?_⟩⟩
  · have hg : g y ≠ 0 := by
      intro h
      have h' := y.2
      change 0 < (g y).re at h'
      simp [h] at h'
    have hr (t : ℂ) (ht : t ≠ 0) : Complex.sqrt t ≠ 0 := by
      intro h
      apply ht
      rw [← sqrt_square t, h, zero_pow (by decide : 2 ≠ 0)]
    exact mul_ne_zero (hr _ hg) (hr _ hf)
  · change (Complex.sqrt (g y) * Complex.sqrt (f x)) ^ 2 = f y
    rw [mul_pow, sqrt_square, sqrt_square]
    exact div_mul_cancel₀ _ hf

private structure Radicals (X : Type*) [TopologicalSpace X] where
  b₂ : C(X, ℂ)
  c₂ : C(X, ℂ)
  d : C(X, ℂ)
  product (x : X) : b₂ x * c₂ x = d x ^ 2
  nonzero (x : X) : b₂ x ≠ 0 ∨ c₂ x ≠ 0

namespace Radicals

variable {X : Type*} [TopologicalSpace X] (R : Radicals X)

private def Total := {p : X × (ℂ × ℂ) //
  p.2.1 ^ 2 = R.b₂ p.1 ∧ p.2.2 ^ 2 = R.c₂ p.1 ∧ p.2.1 * p.2.2 = R.d p.1}

instance : TopologicalSpace R.Total := inferInstanceAs (TopologicalSpace {p : X × (ℂ × ℂ) // _})
instance [T2Space X] : T2Space R.Total := inferInstanceAs (T2Space {p : X × (ℂ × ℂ) // _})

private def project : C(R.Total, X) :=
  ⟨fun y => y.val.1, continuous_fst.comp continuous_subtype_val⟩

private def swap : C(R.Total, R.Total) := by
  let f : R.Total → X × (ℂ × ℂ) := fun y => (y.val.1, -y.val.2.1, -y.val.2.2)
  have hf : Continuous f := by
    exact (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).neg.prodMk
        (continuous_snd.comp continuous_snd).neg)).comp continuous_subtype_val
  have hm (y : R.Total) :
      (f y).2.1 ^ 2 = R.b₂ (f y).1 ∧ (f y).2.2 ^ 2 = R.c₂ (f y).1 ∧
        (f y).2.1 * (f y).2.2 = R.d (f y).1 := by
    simpa only [f, neg_sq, neg_mul_neg] using y.2
  exact ⟨fun y => ⟨f y, hm y⟩, hf.subtype_mk _⟩

private lemma swap_swap (y : R.Total) : R.swap (R.swap y) = y := by
  apply Subtype.ext
  change (y.val.1, -(-y.val.2.1), -(-y.val.2.2)) = y.val
  simp

private lemma swap_ne (y : R.Total) : R.swap y ≠ y := by
  intro h
  have hb := congrArg (fun z : R.Total => z.val.2.1) h
  have hc := congrArg (fun z : R.Total => z.val.2.2) h
  change -y.val.2.1 = y.val.2.1 at hb
  change -y.val.2.2 = y.val.2.2 at hc
  have hb' : y.val.2.1 = 0 := by linear_combination -hb / 2
  have hc' : y.val.2.2 = 0 := by linear_combination -hc / 2
  have h := R.nonzero y.val.1
  rw [← y.2.1, ← y.2.2.1, hb', hc', zero_pow (by decide : 2 ≠ 0)] at h
  exact h.elim (fun h => h rfl) (fun h => h rfl)

private lemma fiber_eq (y z : R.Total) (h : R.project y = R.project z) :
    y = z ∨ y = R.swap z := by
  have h' : y.val.1 = z.val.1 := h
  have hb := eq_or_eq_neg_of_sq_eq_sq y.val.2.1 z.val.2.1
    (by rw [y.2.1, z.2.1, h'])
  have hc := eq_or_eq_neg_of_sq_eq_sq y.val.2.2 z.val.2.2
    (by rw [y.2.2.1, z.2.2.1, h'])
  have hd : y.val.2.1 * y.val.2.2 = z.val.2.1 * z.val.2.2 :=
    by rw [y.2.2.2, z.2.2.2, h']
  have eq_of_pair (hb : y.val.2.1 = z.val.2.1) (hc : y.val.2.2 = z.val.2.2) : y = z :=
    Subtype.ext (Prod.ext h' (Prod.ext hb hc))
  have swap_of_pair (hb : y.val.2.1 = -z.val.2.1) (hc : y.val.2.2 = -z.val.2.2) :
      y = R.swap z := Subtype.ext (Prod.ext h' (Prod.ext hb hc))
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact Or.inl (eq_of_pair hb hc)
  · rw [hb, hc, mul_neg] at hd
    have hz : z.val.2.1 * z.val.2.2 = 0 := by linear_combination -hd / 2
    rcases mul_eq_zero.mp hz with hb₀ | hc₀
    · exact Or.inr (swap_of_pair (by simpa [hb₀] using hb) hc)
    · exact Or.inl (eq_of_pair hb (by simpa [hc₀] using hc))
  · rw [hb, hc, neg_mul] at hd
    have hz : z.val.2.1 * z.val.2.2 = 0 := by linear_combination -hd / 2
    rcases mul_eq_zero.mp hz with hb₀ | hc₀
    · exact Or.inl (eq_of_pair (by simpa [hb₀] using hb) hc)
    · exact Or.inr (swap_of_pair hb (by simpa [hc₀] using hc))
  · exact Or.inr (swap_of_pair hb hc)

private lemma localSection (x : X) : ∃ (U : Set X), x ∈ U ∧ IsOpen U ∧
    ∃ s : C(U, R.Total), ∀ w : U, R.project (s w) = w := by
  have otherSq (a b d r : ℂ) (hr : r ≠ 0) (ha : r ^ 2 = a)
      (had : a * b = d ^ 2) : (d / r) ^ 2 = b := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hr), ha, ← had, mul_comm]
  have otherProd (d r : ℂ) (hr : r ≠ 0) : r * (d / r) = d := by
    rw [mul_comm, div_mul_cancel₀ _ hr]
  rcases R.nonzero x with hb | hc
  · obtain ⟨U, hx, hU, r, hr⟩ := localSquareRoot R.b₂ x hb
    let c : C(U, ℂ) :=
      ⟨fun y => R.d y / r y, (R.d.continuous.comp continuous_subtype_val).div r.continuous
        (fun y => (hr y).1)⟩
    refine ⟨U, hx, hU, ⟨fun w => ⟨(w.val, r w, c w), ?_⟩, ?_⟩, fun _ => rfl⟩
    · exact ⟨(hr w).2, otherSq _ _ _ _ (hr w).1 (hr w).2 (R.product w),
        otherProd _ _ (hr w).1⟩
    · exact (continuous_subtype_val.prodMk (r.continuous.prodMk c.continuous)).subtype_mk _
  · obtain ⟨U, hx, hU, r, hr⟩ := localSquareRoot R.c₂ x hc
    let b : C(U, ℂ) :=
      ⟨fun y => R.d y / r y, (R.d.continuous.comp continuous_subtype_val).div r.continuous
        (fun y => (hr y).1)⟩
    refine ⟨U, hx, hU, ⟨fun w => ⟨(w.val, b w, r w), ?_⟩, ?_⟩, fun _ => rfl⟩
    · exact ⟨otherSq _ _ _ _ (hr w).1 (hr w).2 ((mul_comm _ _).trans (R.product w)),
        (hr w).2, (mul_comm _ _).trans (otherProd _ _ (hr w).1)⟩
    · exact (continuous_subtype_val.prodMk (b.continuous.prodMk r.continuous)).subtype_mk _

private lemma project_surjective : Function.Surjective R.project := by
  intro x
  obtain ⟨U, hx, hU, s, hs⟩ := R.localSection x
  exact ⟨s ⟨x, hx⟩, hs _⟩

private lemma covering [T2Space X] : IsCoveringMap R.project :=
  coveringOfLocalSections R.project R.swap (fun _ => rfl) R.swap_ne R.fiber_eq R.localSection

end Radicals

end

private lemma radicalSquares (x y a q : ℂ) (hx : x ≠ 0) (hq : q ≠ 0)
    (h : q ^ 2 = y ^ 2 - a ^ 2 / x) :
    let b₂ := (1 + y / q) / 2
    let c₂ := x * (y / q - 1) / 2
    let d := a / (2 * q)
    b₂ * c₂ = d ^ 2 ∧ b₂ - c₂ / x = 1 := by
  dsimp only
  constructor
  · field_simp [hx] at h
    field_simp [hq]
    linear_combination -h
  · field_simp [hx, hq]
    ring

private lemma radicalSquares_nonzero (x y q : ℂ) (hx : x ≠ 0) :
    (1 + y / q) / 2 ≠ 0 ∨ x * (y / q - 1) / 2 ≠ 0 := by
  by_contra! h
  obtain ⟨hb, hc⟩ := h
  have hb' : 1 + y / q = 0 := (div_eq_zero_iff.mp hb).resolve_right (by norm_num)
  have hc' : y / q - 1 = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hc).resolve_right (by norm_num))).resolve_left hx
  have ht : (2 : ℂ) = 0 := by linear_combination hb' - hc'
  norm_num at ht

private noncomputable abbrev twistedCat := TopCat.of (ULift.{u} ↥twistedOpen)

private noncomputable def twistedCoord (i : Fin 4) : C(twistedCat.{u}, ℂ) :=
  ⟨fun x => x.down.val i, (continuous_apply i).comp
    (continuous_subtype_val.comp continuous_uliftDown)⟩

private noncomputable def twistedQ : C(twistedCat.{u}, ℂ) :=
  ⟨fun x => Complex.sqrt (conicValue x.down.val), by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h₁ : ContinuousAt (fun y : ↥twistedOpen => conicValue y.val) x.down :=
      (conicValue_continuousAt x.down.2.1).comp continuous_subtype_val.continuousAt
    have h₂ : ContinuousAt (fun y : twistedCat.{u} => conicValue y.down.val) x :=
      h₁.comp (continuous_uliftDown.continuousAt (x := x))
    exact ContinuousAt.comp (f := fun y : twistedCat.{u} => conicValue y.down.val)
      (Complex.continuousAt_sqrt (Or.inl x.down.2.2.2.le)) h₂⟩

private lemma twistedQ_nonzero (x : twistedCat.{u}) : twistedQ x ≠ 0 := by
  intro h
  have hs := sqrt_square (conicValue x.down.val)
  change Complex.sqrt (conicValue x.down.val) = 0 at h
  rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
  have hpos := x.down.2.2.2
  rw [← hs] at hpos
  simp at hpos

private noncomputable def firstRadicals : Radicals twistedCat.{u} := by
  let q := twistedQ.{u}
  have hq (x : twistedCat.{u}) : q x ≠ 0 := twistedQ_nonzero x
  let f : C(twistedCat.{u}, ℂ) := ⟨fun x => twistedCoord 1 x / q x,
    (twistedCoord 1).continuous.div q.continuous hq⟩
  refine ⟨⟨fun x => (1 + f x) / 2, (continuous_const.add f.continuous).div_const _⟩,
    ⟨fun x => twistedCoord 0 x * (f x - 1) / 2,
      ((twistedCoord 0).continuous.mul (f.continuous.sub continuous_const)).div_const _⟩,
    ⟨fun x => twistedCoord 2 x / (2 * q x),
      (twistedCoord 2).continuous.div (continuous_const.mul q.continuous)
        (fun x => mul_ne_zero (by norm_num) (hq x))⟩, ?_, ?_⟩
  · intro x
    exact (radicalSquares (x.down.val 0) (x.down.val 1) (x.down.val 2) (q x)
      x.down.2.1 (hq x) (sqrt_square _)).1
  · intro x
    exact radicalSquares_nonzero (x.down.val 0) (x.down.val 1) (q x) x.down.2.1

private noncomputable def lastRadicals : Radicals twistedCat.{u} :=
  ⟨twistedCoord 3, ContinuousMap.const _ 0, ContinuousMap.const _ 0,
    by intro x; simp, fun x => Or.inl x.down.2.2.1⟩

private noncomputable def radicalDoubleCover (R : Radicals twistedCat.{u}) :
    DoubleCover twistedCat.{u} R.Total where
  project := R.project
  covering := R.covering
  sectionPoint x := (R.project_surjective x).choose
  project_section x := (R.project_surjective x).choose_spec
  swap := R.swap
  project_swap _ := rfl
  swap_swap := R.swap_swap
  swap_ne := R.swap_ne
  fiber_pair := R.fiber_eq _ _

private noncomputable def twistedTriangle (a : ℝ) (v : Bool) : C(Δ 2, twistedCat.{u}) :=
  (TopCat.Hom.hom (twistedMapLift 1)).comp (triangle a v)

private noncomputable def halfFirst (a : ℝ) (v : Bool) : C(Δ 2, ℝ) :=
  ⟨fun p => a * (if v then p.val 2 else p.val 1 + p.val 2) / 2, by
    have h (i : Fin 3) : Continuous (fun p : Δ 2 => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    cases v
    · exact (continuous_const.mul ((h 1).add (h 2))).div_const _
    · exact (continuous_const.mul (h 2)).div_const _⟩

private noncomputable def halfLast (v : Bool) : C(Δ 2, ℝ) :=
  ⟨fun p => (2 * Real.pi) * (if v then p.val 1 + p.val 2 else p.val 2) / 2, by
    have h (i : Fin 3) : Continuous (fun p : Δ 2 => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    cases v
    · exact (continuous_const.mul (h 2)).div_const _
    · exact (continuous_const.mul ((h 1).add (h 2))).div_const _⟩

private lemma twistedTriangle_coord (a : ℝ) (v : Bool) (p : Δ 2) :
    (twistedTriangle a v p : twistedCat.{u}).down.val =
      ![1, (Real.cos (2 * halfFirst a v p) : ℂ),
        (Real.sin (2 * halfFirst a v p) : ℂ) * Complex.I,
        (Circle.exp (2 * halfLast v p) : ℂ)] := by
  have h (t : ℝ) : (Circle.exp t : ℂ) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  have e (t : ℝ) : 2 * (t / 2) = t := by ring
  change twistedCoordinates (1 : Circle)
    (Circle.exp (a * (if v then p.val 2 else p.val 1 + p.val 2)))
    (Circle.exp ((2 * Real.pi) * (if v then p.val 1 + p.val 2 else p.val 2))) = _
  rw [show 2 * halfFirst a v p = _ from e _, show 2 * halfLast v p = _ from e _]
  simp only [twistedCoordinates, Circle.coe_one, one_pow, one_mul]
  rw [h (a * _)]
  simp

private lemma twistedTriangle_q (a : ℝ) (v : Bool) (p : Δ 2) :
    twistedQ (twistedTriangle a v p) = 1 := by
  change Complex.sqrt (conicValue (twistedCoordinates (1 : Circle) _ _)) = 1
  rw [conicValue_twistedCoordinates (by simp) (Circle.norm_coe _), Complex.sqrt_one]

private noncomputable def firstLift (a : ℝ) (v : Bool) :
    C(Δ 2, firstRadicals.{u}.Total) := by
  let g := twistedTriangle.{u} a v
  let t := halfFirst a v
  let b : C(Δ 2, ℂ) := ⟨fun p => Real.cos (t p),
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp t.continuous)⟩
  let c : C(Δ 2, ℂ) := ⟨fun p => (Real.sin (t p) : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp t.continuous)).mul_const _⟩
  have hm (p : Δ 2) : (b p) ^ 2 = firstRadicals.b₂ (g p) ∧
      (c p) ^ 2 = firstRadicals.c₂ (g p) ∧ b p * c p = firstRadicals.d (g p) := by
    have hq := twistedTriangle_q.{u} a v p
    have hg := twistedTriangle_coord.{u} a v p
    have h₀ : twistedCoord 0 (g p) = 1 := congrFun hg 0
    have h₁ : twistedCoord 1 (g p) = (Real.cos (2 * t p) : ℂ) := congrFun hg 1
    have h₂ : twistedCoord 2 (g p) = (Real.sin (2 * t p) : ℂ) * Complex.I := congrFun hg 2
    change (b p) ^ 2 = (1 + twistedCoord 1 (g p) / twistedQ (g p)) / 2 ∧
      (c p) ^ 2 = twistedCoord 0 (g p) * (twistedCoord 1 (g p) / twistedQ (g p) - 1) / 2 ∧
      b p * c p = twistedCoord 2 (g p) / (2 * twistedQ (g p))
    rw [hq, h₀, h₁, h₂, div_one, one_mul, mul_one]
    have hc (r : ℝ) : (Real.cos (2 * r) : ℂ) = 2 * (Real.cos r : ℂ) ^ 2 - 1 := by
      exact_mod_cast Real.cos_two_mul r
    have hs (r : ℝ) : (Real.sin (2 * r) : ℂ) = 2 * (Real.sin r : ℂ) * (Real.cos r : ℂ) := by
      exact_mod_cast Real.sin_two_mul r
    have hsum : (Real.sin (t p) : ℂ) ^ 2 + (Real.cos (t p) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (t p)
    rw [hc, hs]
    change (Real.cos (t p) : ℂ) ^ 2 = _ ∧ ((Real.sin (t p) : ℂ) * Complex.I) ^ 2 = _ ∧
      (Real.cos (t p) : ℂ) * ((Real.sin (t p) : ℂ) * Complex.I) = _
    refine ⟨by ring, ?_, by ring⟩
    rw [mul_pow, Complex.I_sq]
    linear_combination -hsum
  exact ⟨fun p => ⟨(g p, b p, c p), hm p⟩,
    (g.continuous.prodMk (b.continuous.prodMk c.continuous)).subtype_mk hm⟩

private noncomputable def lastLift (a : ℝ) (v : Bool) :
    C(Δ 2, lastRadicals.{u}.Total) := by
  let g := twistedTriangle.{u} a v
  let b : C(Δ 2, ℂ) := ⟨fun p => Circle.exp (halfLast v p), continuous_subtype_val.comp
    (Circle.exp.continuous.comp (halfLast v).continuous)⟩
  have hm (p : Δ 2) : (b p) ^ 2 = lastRadicals.b₂ (g p) ∧
      (0 : ℂ) ^ 2 = lastRadicals.c₂ (g p) ∧ b p * 0 = lastRadicals.d (g p) := by
    refine ⟨?_, by simp [lastRadicals], by simp [lastRadicals]⟩
    change (Circle.exp (halfLast v p) : ℂ) ^ 2 = twistedCoord 3 (g p)
    have h : twistedCoord 3 (g p) = (Circle.exp (2 * halfLast v p) : ℂ) :=
      congrFun (twistedTriangle_coord.{u} a v p) 3
    rw [h, pow_two, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, two_mul, add_mul]
  exact ⟨fun p => ⟨(g p, b p, 0), hm p⟩,
    (g.continuous.prodMk (b.continuous.prodMk continuous_const)).subtype_mk hm⟩

private abbrev vertex₂ (i : Fin 3) : Δ 2 := stdSimplex.vertex i

private lemma halfFirst_zero (a : ℝ) (v : Bool) : halfFirst a v (vertex₂ 0) = 0 := by
  cases v <;> norm_num [halfFirst, stdSimplex.vertex, Pi.single_apply, Fin.ext_iff]

private lemma halfFirst_one_horiz (a : ℝ) : halfFirst a false (vertex₂ 1) = a / 2 := by
  norm_num [halfFirst, stdSimplex.vertex, Pi.single_apply, Fin.ext_iff]

private lemma halfFirst_one_vert (a : ℝ) : halfFirst a true (vertex₂ 1) = 0 := by
  norm_num [halfFirst, stdSimplex.vertex, Pi.single_apply, Fin.ext_iff]

private lemma halfFirst_two (a : ℝ) (v : Bool) : halfFirst a v (vertex₂ 2) = a / 2 := by
  cases v <;> norm_num [halfFirst, stdSimplex.vertex, Pi.single_apply, Fin.ext_iff]

private lemma halfLast_zero (v : Bool) : halfLast v (vertex₂ 0) = 0 := by
  cases v <;> norm_num [halfLast, stdSimplex.vertex, Pi.single_apply, Fin.ext_iff]

private lemma halfLast_one_horiz : halfLast false (vertex₂ 1) = 0 := by
  norm_num [halfLast, stdSimplex.vertex, Pi.single_apply, Fin.ext_iff]

private lemma halfLast_one_vert : halfLast true (vertex₂ 1) = Real.pi := by
  norm_num [halfLast, stdSimplex.vertex, Pi.single_apply, Fin.ext_iff]
  <;> ring

private lemma halfLast_two (v : Bool) : halfLast v (vertex₂ 2) = Real.pi := by
  cases v <;> norm_num [halfLast, stdSimplex.vertex, Pi.single_apply, Fin.ext_iff] <;> ring

private noncomputable def twistedBase (w : Circle) : twistedCat.{u} :=
  ULift.up (twistedMap 1 (w, 1))

private lemma twistedTriangle_angles (a : ℝ) (v : Bool) (p : Δ 2) :
    twistedTriangle a v p = (ULift.up (twistedMap 1
      (Circle.exp (2 * halfFirst a v p), Circle.exp (2 * halfLast v p))) : twistedCat.{u}) := by
  have h (r : ℝ) : 2 * (r / 2) = r := by ring
  rw [show 2 * halfFirst a v p = _ from h _, show 2 * halfLast v p = _ from h _]
  rfl

private lemma twistedTriangle_zero (a : ℝ) (v : Bool) :
    twistedTriangle a v (vertex₂ 0) = twistedBase.{u} 1 := by
  rw [twistedTriangle_angles, halfFirst_zero, halfLast_zero]
  simp [twistedBase]

private lemma twistedTriangle_one_vert (a : ℝ) :
    twistedTriangle a true (vertex₂ 1) = twistedBase.{u} 1 := by
  rw [twistedTriangle_angles, halfFirst_one_vert, halfLast_one_vert, circle_exp_turn]
  simp [twistedBase]

private lemma twistedTriangle_one_horiz (a : ℝ) :
    twistedTriangle a false (vertex₂ 1) = twistedBase.{u} (Circle.exp a) := by
  rw [twistedTriangle_angles, halfFirst_one_horiz, halfLast_one_horiz]
  simp only [mul_zero, Circle.exp_zero, twistedBase]
  congr 4
  ring

private lemma twistedTriangle_two (a : ℝ) (v : Bool) :
    twistedTriangle a v (vertex₂ 2) = twistedBase.{u} (Circle.exp a) := by
  rw [twistedTriangle_angles, halfFirst_two, halfLast_two, circle_exp_turn]
  unfold twistedBase
  congr 4
  ring

private lemma firstLift_zero (a : ℝ) (v : Bool) :
    firstLift.{u} a v (vertex₂ 0) = firstLift Real.pi false (vertex₂ 0) := by
  apply Subtype.ext
  change (twistedTriangle a v (vertex₂ 0), (Real.cos (halfFirst a v (vertex₂ 0)) : ℂ),
      (Real.sin (halfFirst a v (vertex₂ 0)) : ℂ) * Complex.I) =
    (twistedTriangle Real.pi false (vertex₂ 0), (Real.cos (halfFirst Real.pi false (vertex₂ 0)) : ℂ),
      (Real.sin (halfFirst Real.pi false (vertex₂ 0)) : ℂ) * Complex.I)
  rw [twistedTriangle_zero, twistedTriangle_zero, halfFirst_zero, halfFirst_zero]

private lemma firstLift_one_vert (a : ℝ) :
    firstLift.{u} a true (vertex₂ 1) = firstLift Real.pi false (vertex₂ 0) := by
  apply Subtype.ext
  change (twistedTriangle a true (vertex₂ 1), (Real.cos (halfFirst a true (vertex₂ 1)) : ℂ),
      (Real.sin (halfFirst a true (vertex₂ 1)) : ℂ) * Complex.I) =
    (twistedTriangle Real.pi false (vertex₂ 0), (Real.cos (halfFirst Real.pi false (vertex₂ 0)) : ℂ),
      (Real.sin (halfFirst Real.pi false (vertex₂ 0)) : ℂ) * Complex.I)
  rw [twistedTriangle_one_vert, twistedTriangle_zero, halfFirst_one_vert, halfFirst_zero]

private lemma firstLift_one_neg :
    firstLift.{u} (-Real.pi) false (vertex₂ 1) =
      firstRadicals.swap (firstLift Real.pi false (vertex₂ 1)) := by
  apply Subtype.ext
  change (twistedTriangle (-Real.pi) false (vertex₂ 1),
      (Real.cos (halfFirst (-Real.pi) false (vertex₂ 1)) : ℂ),
      (Real.sin (halfFirst (-Real.pi) false (vertex₂ 1)) : ℂ) * Complex.I) =
    (twistedTriangle Real.pi false (vertex₂ 1),
      -(Real.cos (halfFirst Real.pi false (vertex₂ 1)) : ℂ),
      -((Real.sin (halfFirst Real.pi false (vertex₂ 1)) : ℂ) * Complex.I))
  rw [twistedTriangle_one_horiz, twistedTriangle_one_horiz, circle_exp_pi_neg,
    halfFirst_one_horiz, halfFirst_one_horiz, neg_div, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Complex.ofReal_zero, neg_zero, Complex.ofReal_neg, neg_mul]

private lemma lastLift_two (a : ℝ) :
    lastLift.{u} a false (vertex₂ 2) = lastRadicals.swap (lastLift a false (vertex₂ 1)) := by
  apply Subtype.ext
  change (twistedTriangle a false (vertex₂ 2), (Circle.exp (halfLast false (vertex₂ 2)) : ℂ), (0 : ℂ)) =
    (twistedTriangle a false (vertex₂ 1), -(Circle.exp (halfLast false (vertex₂ 1)) : ℂ), -(0 : ℂ))
  rw [twistedTriangle_two, twistedTriangle_one_horiz, halfLast_two, halfLast_one_horiz,
    circle_exp_pi_eq, Circle.exp_zero, Circle.coe_neg, Circle.coe_one, neg_zero]

private noncomputable abbrev twistedSimplex (a : ℝ) (v : Bool) :
    (TopCat.toSSet.obj twistedCat.{u}) _⦋2⦌ :=
  (TopCat.toSSet.map (twistedMapLift 1)).app _ (torusSimplex a v)

private lemma twistedSimplex_equiv (a : ℝ) (v : Bool) :
    twistedCat.{u}.toSSetObjEquiv _ (twistedSimplex a v) = twistedTriangle a v := by
  change (TopCat.Hom.hom (twistedMapLift 1)).comp
    (torusCat.toSSetObjEquiv _ (torusSimplex a v)) = _
  rw [torusSimplex, Equiv.apply_symm_apply]
  rfl

private noncomputable abbrev firstCover :=
  radicalDoubleCover firstRadicals.{u}

private noncomputable abbrev lastCover :=
  radicalDoubleCover lastRadicals.{u}

private lemma firstCover_face (a : ℝ) (v : Bool) :
    coverEdge firstCover.{u} (face _ 2 (twistedSimplex a v)) =
      sheet firstCover.{u} (twistedTriangle a v (vertex₂ 0)) (firstLift a v (vertex₂ 0)) +
      sheet firstCover.{u} (twistedTriangle a v (vertex₂ 1)) (firstLift a v (vertex₂ 1)) := by
  have h : firstCover.{u}.project ∘ firstLift a v =
      twistedCat.toSSetObjEquiv _ (twistedSimplex a v) := by
    rw [twistedSimplex_equiv]
    rfl
  rw [coverEdge_face firstCover (twistedSimplex a v) 2 (firstLift a v) h, twistedSimplex_equiv]
  rfl

private lemma lastCover_face (a : ℝ) :
    coverEdge lastCover.{u} (face _ 0 (twistedSimplex a false)) = 1 := by
  have h : lastCover.{u}.project ∘ lastLift a false =
      twistedCat.toSSetObjEquiv _ (twistedSimplex a false) := by
    rw [twistedSimplex_equiv]
    rfl
  rw [coverEdge_face lastCover (twistedSimplex a false) 0 (lastLift a false) h, twistedSimplex_equiv]
  change sheet lastCover.{u} (twistedTriangle a false (vertex₂ 1)) (lastLift a false (vertex₂ 1)) +
    sheet lastCover.{u} (twistedTriangle a false (vertex₂ 2)) (lastLift a false (vertex₂ 2)) = 1
  have he : twistedTriangle a false (vertex₂ 2) =
      (twistedTriangle a false (vertex₂ 1) : twistedCat.{u}) := by
    rw [twistedTriangle_two, twistedTriangle_one_horiz]
  rw [he, lastLift_two]
  have hp : lastCover.{u}.project (lastLift a false (vertex₂ 1)) =
      twistedTriangle a false (vertex₂ 1) := rfl
  change _ + sheet lastCover.{u} _ (lastCover.swap _) = _
  rw [sheet_swap lastCover hp, ← add_assoc, ← two_nsmul]
  have hz : ∀ s : ZMod 2, (2 : ℕ) • s = 0 := by decide
  rw [hz, zero_add]

private lemma firstCover_vert (a : ℝ) :
    coverEdge firstCover.{u} (face _ 2 (twistedSimplex a true)) = 0 := by
  rw [firstCover_face, twistedTriangle_zero, twistedTriangle_one_vert,
    firstLift_zero, firstLift_one_vert, ← two_nsmul]
  have hz : ∀ s : ZMod 2, (2 : ℕ) • s = 0 := by decide
  exact hz _

private lemma firstCover_neg :
    coverEdge firstCover.{u} (face _ 2 (twistedSimplex (-Real.pi) false)) =
      coverEdge firstCover.{u} (face _ 2 (twistedSimplex Real.pi false)) + 1 := by
  rw [firstCover_face, firstCover_face, firstLift_zero (-Real.pi), firstLift_one_neg]
  rw [twistedTriangle_zero, twistedTriangle_zero, twistedTriangle_one_horiz,
    twistedTriangle_one_horiz, circle_exp_pi_neg]
  have hp : firstCover.{u}.project (firstLift Real.pi false (vertex₂ 1)) =
      twistedBase (Circle.exp Real.pi) := twistedTriangle_one_horiz _
  change _ + sheet firstCover.{u} _ (firstCover.swap _) = _
  rw [sheet_swap firstCover hp, add_assoc]

private lemma twistedClass_ne_zero : twistedClass.{u} ≠ 0 := by
  let t := torusTriangles.{u}.map (TopCat.toSSet.map (twistedMapLift 1))
  have h : twistedClass.{u} = t.homologyClass := by
    exact (FourTriangles.map_homology torusTriangles (TopCat.toSSet.map (twistedMapLift 1))).symm
  rw [h]
  apply t.homologyClass_ne_zero (coverCocycle firstCover) (coverCocycle lastCover)
  change coverEdge firstCover.{u} (face _ 2 (twistedSimplex Real.pi false)) *
      coverEdge lastCover.{u} (face _ 0 (twistedSimplex Real.pi false)) -
    coverEdge firstCover.{u} (face _ 2 (twistedSimplex Real.pi true)) *
      coverEdge lastCover.{u} (face _ 0 (twistedSimplex Real.pi true)) -
    coverEdge firstCover.{u} (face _ 2 (twistedSimplex (-Real.pi) false)) *
      coverEdge lastCover.{u} (face _ 0 (twistedSimplex (-Real.pi) false)) +
    coverEdge firstCover.{u} (face _ 2 (twistedSimplex (-Real.pi) true)) *
      coverEdge lastCover.{u} (face _ 0 (twistedSimplex (-Real.pi) true)) ≠ 0
  rw [lastCover_face, lastCover_face, firstCover_vert, firstCover_vert, firstCover_neg]
  simp only [mul_one, zero_mul, sub_zero, add_zero, sub_add_eq_sub_sub, sub_self, zero_sub]
  decide

private lemma open_subset_torsion :
    ∃ (n : ℕ) (U : TopologicalSpace.Opens (Fin n → ℂ))
      (_ : ULift.{u} ↥U) (B : homologyTwo.{u}.obj (TopCat.of (ULift.{u} ↥U))),
      B ≠ 0 ∧ (2 : ℕ) • B = 0 := by
  exact ⟨4, twistedOpen, ULift.up (twistedMap 1 (1, 1)),
    twistedClass, twistedClass_ne_zero, twistedClass_two⟩

private lemma compact_holomorphic_constant {S : Type u} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ω S] [CompactSpace S] [ConnectedSpace S]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [StrictConvexSpace ℝ V]
    {f : S → V} (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, V) f) :
    ∃ y : V, ∀ q : S, f q = y := by
  obtain ⟨p, -, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp hf.continuous).continuousOn
  refine ⟨f p, fun q => ?_⟩
  let s := f ⁻¹' {f p}
  have hs_closed : IsClosed s := isClosed_singleton.preimage hf.continuous
  have hs_open : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    let e := chartAt ℂ x
    have hxs : x ∈ e.source := ChartedSpace.mem_chart_source x
    have hxt : e x ∈ e.target := e.map_source hxs
    have hnear := e.open_target.mem_nhds hxt
    have hd : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ (f ∘ e.symm) z := by
      filter_upwards [hnear] with z hz
      have hi : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm z :=
        mdifferentiableAt_atlas_symm (ChartedSpace.chart_mem_atlas x) hz
      exact ((hf (e.symm z)).comp z hi).differentiableAt
    have hmax : IsLocalMax (norm ∘ f ∘ e.symm) (e x) := by
      show ∀ᶠ z in 𝓝 (e x), ‖f (e.symm z)‖ ≤ ‖f (e.symm (e x))‖
      filter_upwards with z
      rw [e.left_inv hxs, show f x = f p from hx]
      exact hm (Set.mem_univ (e.symm z))
    have he := Complex.eventually_eq_of_isLocalMax_norm hd hmax
    have hpre := (e.continuousAt hxs).eventually he
    change ∀ᶠ y in 𝓝 x, f y = f p
    filter_upwards [hpre, e.open_source.mem_nhds hxs] with y hy hys
    simpa only [Function.comp_apply, e.left_inv hys, e.left_inv hxs, show f x = f p from hx]
      using hy
  have hclopen : IsClopen s := ⟨hs_closed, hs_open⟩
  have hs_all := hclopen.eq_univ ⟨p, rfl⟩
  have hq : q ∈ s := hs_all.symm ▸ Set.mem_univ q
  exact hq

private lemma complex_differentiable_of_commutes {S M : Type u}
    [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace M] [Nonempty M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e : M → V} (he : Topology.IsOpenEmbedding e)
    (f : S → M)
    (hf : letI := he.singletonChartedSpace; MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f)
    (hc : letI := he.singletonChartedSpace
      ∀ p : S, (show V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f p Complex.I) =
        Complex.I • (show V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f p (show ℂ from 1))) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, V) (e ∘ f) := by
  letI := he.singletonChartedSpace
  intro p
  let g := (e ∘ f) ∘ (chartAt ℂ p).symm
  have hre : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) p f = g := by
    unfold writtenInExtChartAt g
    have htarget : (chartAt V (f p) : M → V) = e := by
      rw [OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq]
      rfl
    change (chartAt V (f p) : M → V) ∘ f ∘ (chartAt ℂ p).symm = _
    rw [htarget]
    rfl
  have hcx : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, V) p (e ∘ f) = g := by
    unfold writtenInExtChartAt g
    rw [extChartAt_self_eq]
    rfl
  have hd := (mdifferentiableAt_iff ..).mp (hf p)
  have hderiv := (hf p).mfderiv
  have hin := hc p
  rw [hderiv, hre, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ] at hin
  rw [mdifferentiableAt_iff, hcx, modelWithCornersSelf_coe, Set.range_id,
    differentiableWithinAt_univ, differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨he.continuous.continuousAt.comp hd.1, ?_, hin⟩
  have hreal := hd.2
  rw [hre, modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at hreal
  change DifferentiableAt ℝ g (chartAt ℂ p p) at hreal ⊢
  exact hreal


private noncomputable def standardComplexStructure {M : Type u} [TopologicalSpace M] [Nonempty M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e : M → V} (he : Topology.IsOpenEmbedding e) :
    letI := he.singletonChartedSpace
    letI := he.isManifold_singleton (I := 𝓘(ℝ, V)) (n := ∞)
    AlmostComplex V M := by
  letI := he.singletonChartedSpace
  letI := he.isManifold_singleton (I := 𝓘(ℝ, V)) (n := ∞)
  let I := 𝓘(ℝ, V)
  let L : V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  refine ⟨fun _ => L, ?_, ?_⟩
  · intro p v
    change Complex.I • (Complex.I • (show V from v)) = -(show V from v)
    rw [smul_smul, ← pow_two, Complex.I_sq, neg_one_smul]
  · let F (p : TangentBundle I M) : TangentBundle I M := ⟨p.proj, L p.snd⟩
    change ContMDiff I.tangent I.tangent ∞ F
    have hbase (p : M) : chartAt V p = he.toOpenPartialHomeomorph e := by
      rw [OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq]
    have hbsource (p : M) : (chartAt V p).source = Set.univ := by rw [hbase]; simp
    have htr (p : M) (q : TangentBundle I M) :
        (trivializationAt V (TangentSpace I) p) q = (q.proj, q.snd) := by
      rw [TangentBundle.trivializationAt_apply, (hbase p).trans (hbase q.proj).symm]
      congr 1
      exact tangentCoordChange_self (I := I) (x := q.proj)
        (z := q.proj) (v := q.snd) (mem_extChartAt_source q.proj)
    have hchart (p q : TangentBundle I M) :
        chartAt (ModelProd V V) p q = (e q.proj, q.snd) := by
      rw [FiberBundle.chartedSpace_chartAt]
      change (chartAt V p.proj).prod (OpenPartialHomeomorph.refl V)
        ((trivializationAt V (TangentSpace I) p.proj) q) = _
      rw [htr, hbase]
      rfl
    have hs (p : TangentBundle I M) : (chartAt (ModelProd V V) p).source = Set.univ := by
      rw [FiberBundle.chartedSpace_chartAt, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.prod_source, hbsource]
      simp [TangentBundle.trivializationAt_source, hbsource]
    let G : V × V →L[ℝ] V × V :=
      (ContinuousLinearMap.fst ℝ V V).prod (L.comp (ContinuousLinearMap.snd ℝ V V))
    have hG (p q : TangentBundle I M) :
        extChartAt I.tangent p (F q) = G (extChartAt I.tangent p q) := by
      change chartAt (ModelProd V V) p (F q) = G (chartAt (ModelProd V V) p q)
      rw [hchart, hchart]
      rfl
    have hext (p : TangentBundle I M) : (extChartAt I.tangent p).source = Set.univ := by
      rw [extChartAt_source, hs]
    have hval (p : TangentBundle I M) :
        ((extChartAt I.tangent p).symm ∘ G ∘ extChartAt I.tangent p) = F := by
      funext q
      simp only [Function.comp_apply, ← hG]
      exact (extChartAt I.tangent p).left_inv (hext p ▸ Set.mem_univ (F q))
    intro p
    rw [← hval p]
    have ht : G (extChartAt I.tangent p p) ∈ (extChartAt I.tangent p).target := by
      rw [← hG]
      exact (extChartAt I.tangent p).map_source (hext p ▸ Set.mem_univ (F p))
    have hi : ContMDiffAt 𝓘(ℝ, V × V) I.tangent ∞ (extChartAt I.tangent p).symm
        (G (extChartAt I.tangent p p)) := by
      have h := contMDiffOn_extChartAt_symm (I := I.tangent) (n := ∞) p
      apply h.contMDiffAt
      exact (isOpen_extChartAt_target (I := I.tangent) p).mem_nhds ht
    exact hi.comp p ((G.contDiff.contMDiff.contMDiffAt).comp p
      (contMDiffAt_extChartAt (I := I.tangent) (n := ∞) (x := p)))

private lemma targetEmbedding {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℂ)) :
    Topology.IsOpenEmbedding (fun x : ULift.{u} ↥U => (x.down : Fin n → ℂ)) :=
  U.isOpen.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding

private lemma open_subset_obstruction (n : ℕ) (U : TopologicalSpace.Opens (Fin n → ℂ))
    [Nonempty (ULift.{u} ↥U)] :
    letI := (targetEmbedding.{u} U).singletonChartedSpace
    letI := (targetEmbedding.{u} U).isManifold_singleton (I := 𝓘(ℝ, Fin n → ℂ)) (n := ∞)
    ∃ J : AlmostComplex (Fin n → ℂ) (ULift.{u} ↥U),
      ∀ A : homologyTwo.{u}.obj (TopCat.of (ULift.{u} ↥U)), Represents J A → A = 0 := by
  let M := ULift.{u} ↥U
  let he := targetEmbedding.{u} U
  letI := he.singletonChartedSpace
  letI := he.isManifold_singleton (I := 𝓘(ℝ, Fin n → ℂ)) (n := ∞)
  let J := standardComplexStructure he
  refine ⟨J, fun A hA => ?_⟩
  obtain ⟨S, top, atlas, ht₂, hcount, hcomp, hconn, hman, f, a, ha, hd, hc, hmap⟩ := hA
  letI := top
  letI := atlas
  letI := hcomp
  letI := hconn
  letI := hman
  have hf := complex_differentiable_of_commutes he (f : S → M) hd (by
    intro p
    have hp := hc p (show ℂ from 1)
    rw [mul_one] at hp
    change (show Fin n → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f p Complex.I) =
      Complex.I • (show Fin n → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f p
        (show ℂ from 1)) at hp
    exact hp)
  let p : S := Classical.choice inferInstance
  have heq : f = ContinuousMap.const S (f p) := by
    apply ContinuousMap.ext
    intro q
    apply he.injective
    funext i
    let P : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hP : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) P :=
      P.differentiable.mdifferentiable
    obtain ⟨z, hz⟩ := compact_holomorphic_constant (hP.comp hf)
    exact (hz q).trans (hz p).symm
  rw [heq, constant_homology] at hmap
  exact hmap.symm

end OMA.CurveDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126783.main) := by
  intro h
  obtain ⟨n, U, p, B, hB, htwo⟩ := OMA.CurveDisproof.open_subset_torsion
  letI := Nonempty.intro p
  letI := (OMA.CurveDisproof.targetEmbedding U).singletonChartedSpace
  letI := (OMA.CurveDisproof.targetEmbedding U).isManifold_singleton
    (I := 𝓘(ℝ, Fin n → ℂ)) (n := ∞)
  obtain ⟨J, hJ⟩ := OMA.CurveDisproof.open_subset_obstruction n U
  letI : SecondCountableTopology (ULift ↥U) :=
    (OMA.CurveDisproof.targetEmbedding U).isEmbedding.secondCountableTopology
  have hz := OMA.CurveDisproof.zero_represented J p
  have hrep := h (Fin n → ℂ) (ULift ↥U) J 0 B hz ⟨2, by decide, htwo⟩
  rw [zero_add] at hrep
  exact hB (hJ B hrep)
