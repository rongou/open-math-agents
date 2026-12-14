import OMAStatements.S_mo_188063

namespace OMA.P_mo_188063

open OMA.S_mo_188063

private theorem whiskerPi_inl {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (W.inl X) (whiskerPi W X) = C.id (T.obj X) := W.desc_inl _ _ _

private theorem whiskerPi_inr {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (W.inr X) (whiskerPi W X) = C.comp (C.proj X) (T.eta X) := W.desc_inr _ _ _

private theorem whiskerMap_inl {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (W.inl X) (whiskerMap W f) = C.comp (T.map f) (W.inl Y) := W.desc_inl _ _ _

private theorem whiskerMap_inr {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (W.inr X) (whiskerMap W f) = C.comp (C.cylMap f) (W.inr Y) := W.desc_inr _ _ _

private theorem whiskerDeform_inl {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (C.cylMap (W.inl X)) (whiskerDeform W X) = C.comp (C.proj (T.obj X)) (W.inl X) :=
  W.cylDesc_inl _ _ _

private theorem whiskerDeform_inr {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (C.cylMap (W.inr X)) (whiskerDeform W X) = C.comp (C.join X) (W.inr X) :=
  W.cylDesc_inr _ _ _

private theorem whiskerMul_inl {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (W.inl (W.obj X)) (whiskerMul W X) =
      C.comp (T.map (whiskerPi W X)) (C.comp (T.mul X) (W.inl X)) := W.desc_inl _ _ _

private theorem whiskerMul_inr {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (W.inr (W.obj X)) (whiskerMul W X) = whiskerDeform W X := W.desc_inr _ _ _

private theorem whiskerLiftHom_inl {C : CylCat} {S T : MonadData C.toSmallCat}
    (WS : WhiskerPushouts C S) (WT : WhiskerPushouts C T)
    (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X))
    (hphi : IsMonadHom S T phi) (X : C.Obj) :
    C.comp (WS.inl X) (whiskerLiftHom WS WT phi hphi X) = C.comp (phi X) (WT.inl X) :=
  WS.desc_inl _ _ _

private theorem whiskerLiftHom_inr {C : CylCat} {S T : MonadData C.toSmallCat}
    (WS : WhiskerPushouts C S) (WT : WhiskerPushouts C T)
    (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X))
    (hphi : IsMonadHom S T phi) (X : C.Obj) :
    C.comp (WS.inr X) (whiskerLiftHom WS WT phi hphi X) = WT.inr X :=
  WS.desc_inr _ _ _

/-! ### Part 1 & 2: Whiskered Monad Laws, Monad Morphism, and Deformation Retraction -/

private theorem whiskerMap_id {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    whiskerMap W (C.id X) = C.id (W.obj X) := by
  apply W.desc_uniq
  · unfold whiskerMap
    rw [W.desc_inl, T.map_id, C.id_comp, C.comp_id]
  · unfold whiskerMap
    rw [W.desc_inr, C.cylMap_id, C.id_comp, C.comp_id]

private theorem whiskerMap_comp {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    whiskerMap W (C.comp f g) = C.comp (whiskerMap W f) (whiskerMap W g) := by
  apply W.desc_uniq
  · unfold whiskerMap
    rw [W.desc_inl, ← C.comp_assoc, W.desc_inl, C.comp_assoc, W.desc_inl, ← C.comp_assoc,
      T.map_comp]
  · unfold whiskerMap
    rw [W.desc_inr, ← C.comp_assoc, W.desc_inr, C.comp_assoc, W.desc_inr, ← C.comp_assoc,
      C.cylMap_comp]

private theorem whiskerEta_nat {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (whiskerEta W Y) = C.comp (whiskerEta W X) (whiskerMap W f) := by
  unfold whiskerEta whiskerMap
  rw [C.comp_assoc, W.desc_inr, ← C.comp_assoc, C.i0_nat, C.comp_assoc]

private theorem whiskerPi_nat {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (whiskerMap W f) (whiskerPi W Y) = C.comp (whiskerPi W X) (T.map f) := by
  apply W.desc_uniq
  · unfold whiskerMap whiskerPi
    rw [← C.comp_assoc, W.desc_inl, C.comp_assoc, W.desc_inl, C.comp_id,
      ← C.comp_assoc, W.desc_inl, C.id_comp]
  · unfold whiskerMap whiskerPi
    rw [← C.comp_assoc, W.desc_inr, C.comp_assoc, W.desc_inr, ← C.comp_assoc, C.proj_nat,
      C.comp_assoc, T.eta_nat, ← C.comp_assoc, ← C.comp_assoc, W.desc_inr, C.comp_assoc]

private theorem whiskerPi_unit {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (whiskerEta W X) (whiskerPi W X) = T.eta X := by
  unfold whiskerEta whiskerPi
  rw [C.comp_assoc, W.desc_inr, ← C.comp_assoc, C.i0_proj, C.id_comp]

private theorem whiskerDeform_nat {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.cylMap (whiskerMap W f)) (whiskerDeform W Y) =
      C.comp (whiskerDeform W X) (whiskerMap W f) := by
  apply W.cylDesc_uniq
  · unfold whiskerMap whiskerDeform
    rw [← C.comp_assoc, ← C.cylMap_comp, W.desc_inl, C.cylMap_comp, C.comp_assoc, W.cylDesc_inl,
      ← C.comp_assoc, C.proj_nat, C.comp_assoc, ← C.comp_assoc (C.cylMap (W.inl X)), W.cylDesc_inl,
      C.comp_assoc, W.desc_inl]
  · unfold whiskerMap whiskerDeform
    rw [← C.comp_assoc, ← C.cylMap_comp, W.desc_inr, C.cylMap_comp, C.comp_assoc, W.cylDesc_inr,
      ← C.comp_assoc, C.join_nat, C.comp_assoc, ← C.comp_assoc (C.cylMap (W.inr X)), W.cylDesc_inr,
      C.comp_assoc, W.desc_inr]

private theorem whiskerDeform_pi {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (whiskerDeform W X) (whiskerPi W X) = C.comp (C.proj (W.obj X)) (whiskerPi W X) := by
  apply W.cylDesc_uniq
  · unfold whiskerDeform whiskerPi
    rw [← C.comp_assoc, W.cylDesc_inl, C.comp_assoc, W.desc_inl, C.comp_id,
      ← C.comp_assoc, C.proj_nat, C.comp_assoc, W.desc_inl, C.comp_id]
  · unfold whiskerDeform whiskerPi
    rw [← C.comp_assoc, W.cylDesc_inr, C.comp_assoc, W.desc_inr, ← C.comp_assoc, C.join_proj,
      C.comp_assoc, ← C.comp_assoc (C.cylMap (W.inr X)), C.proj_nat, C.comp_assoc, W.desc_inr]

private theorem whiskerPi_mul {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (whiskerMul W X) (whiskerPi W X) =
      C.comp (whiskerMap W (whiskerPi W X)) (C.comp (whiskerPi W (T.obj X)) (T.mul X)) := by
  apply W.desc_uniq
  · rw [← C.comp_assoc, whiskerMul_inl, C.comp_assoc, C.comp_assoc, whiskerPi_inl, C.comp_id,
      ← C.comp_assoc (W.inl (W.obj X)), whiskerMap_inl, C.comp_assoc,
      ← C.comp_assoc (W.inl (T.obj X)), whiskerPi_inl, C.id_comp]
  · rw [← C.comp_assoc, whiskerMul_inr, whiskerDeform_pi,
      ← C.comp_assoc (W.inr (W.obj X)), whiskerMap_inr, C.comp_assoc,
      ← C.comp_assoc (W.inr (T.obj X)), whiskerPi_inr,
      C.comp_assoc (C.proj (T.obj X)), ← C.comp_assoc (C.cylMap (whiskerPi W X)), C.proj_nat,
      C.comp_assoc (C.proj (W.obj X)), T.unit_left, C.comp_id]

private theorem whiskerMul_nat {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (whiskerMap W (whiskerMap W f)) (whiskerMul W Y) =
      C.comp (whiskerMul W X) (whiskerMap W f) := by
  apply W.desc_uniq
  · rw [← C.comp_assoc, whiskerMap_inl, C.comp_assoc, whiskerMul_inl,
      ← C.comp_assoc (T.map (whiskerMap W f)), ← T.map_comp, whiskerPi_nat, T.map_comp,
      C.comp_assoc (T.map (whiskerPi W X)), ← C.comp_assoc (T.map (T.map f)), T.mul_nat,
      C.comp_assoc (T.mul X), ← C.comp_assoc (W.inl (W.obj X)), whiskerMul_inl,
      C.comp_assoc (T.map (whiskerPi W X)), C.comp_assoc (T.mul X), whiskerMap_inl]
  · rw [← C.comp_assoc, whiskerMap_inr, C.comp_assoc, whiskerMul_inr, whiskerDeform_nat,
      ← C.comp_assoc (W.inr (W.obj X)), whiskerMul_inr]

private theorem whiskerDeform_i0 {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (C.i0 (W.obj X)) (whiskerDeform W X) = C.id (W.obj X) := by
  apply W.desc_uniq
  · rw [← C.comp_assoc, C.i0_nat, C.comp_assoc, whiskerDeform, W.cylDesc_inl,
      ← C.comp_assoc, C.i0_proj, C.id_comp, C.comp_id]
  · rw [← C.comp_assoc, C.i0_nat, C.comp_assoc, whiskerDeform, W.cylDesc_inr,
      ← C.comp_assoc, C.i0_join, C.id_comp, C.comp_id]

private theorem whiskerDeform_i1 {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (C.i1 (W.obj X)) (whiskerDeform W X) = C.comp (whiskerPi W X) (W.inl X) := by
  apply W.desc_uniq
  · rw [← C.comp_assoc, C.i1_nat, C.comp_assoc, whiskerDeform, W.cylDesc_inl,
      ← C.comp_assoc, C.i1_proj, C.id_comp, ← C.comp_assoc, whiskerPi, W.desc_inl, C.id_comp]
  · rw [← C.comp_assoc, C.i1_nat, C.comp_assoc, whiskerDeform, W.cylDesc_inr,
      ← C.comp_assoc, C.i1_join, C.comp_assoc, ← W.glue, ← C.comp_assoc,
      ← C.comp_assoc (W.inr X), whiskerPi, W.desc_inr]

private theorem whisker_unit_left {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (whiskerEta W (W.obj X)) (whiskerMul W X) = C.id (W.obj X) := by
  unfold whiskerEta whiskerMul
  rw [C.comp_assoc, W.desc_inr]
  exact whiskerDeform_i0 W X

private theorem whisker_unit_right {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (whiskerMap W (whiskerEta W X)) (whiskerMul W X) = C.id (W.obj X) := by
  apply W.desc_uniq
  · unfold whiskerMap whiskerMul
    rw [← C.comp_assoc, W.desc_inl, C.comp_assoc, W.desc_inl,
      ← C.comp_assoc (T.map (whiskerEta W X)), ← T.map_comp, whiskerPi_unit,
      ← C.comp_assoc (T.map (T.eta X)), T.unit_right, C.id_comp, C.comp_id]
  · unfold whiskerMap whiskerMul
    rw [← C.comp_assoc, W.desc_inr, C.comp_assoc, W.desc_inr,
      whiskerEta, C.cylMap_comp, C.comp_assoc, whiskerDeform, W.cylDesc_inr,
      ← C.comp_assoc, C.join_i0, C.id_comp, C.comp_id]

private theorem whiskerDeform_assoc {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (C.cylMap (whiskerDeform W X)) (whiskerDeform W X) =
      C.comp (C.join (W.obj X)) (whiskerDeform W X) := by
  apply W.cyl2Desc_uniq
  · rw [← C.comp_assoc, ← C.cylMap_comp, whiskerDeform_inl, C.cylMap_comp,
      C.comp_assoc, whiskerDeform_inl, ← C.comp_assoc, C.proj_nat,
      ← C.comp_assoc (C.cylMap (C.cylMap (W.inl X))), C.join_nat,
      C.comp_assoc (C.join (T.obj X)) (C.cylMap (W.inl X)),
      whiskerDeform_inl, ← C.comp_assoc (C.join (T.obj X)), C.join_proj, C.comp_assoc]
  · rw [← C.comp_assoc, ← C.cylMap_comp, whiskerDeform_inr, C.cylMap_comp,
      C.comp_assoc, whiskerDeform_inr, ← C.comp_assoc, C.join_assoc,
      ← C.comp_assoc (C.cylMap (C.cylMap (W.inr X))), C.join_nat,
      C.comp_assoc (C.join (C.cylObj X)) (C.cylMap (W.inr X)), whiskerDeform_inr, C.comp_assoc]

private theorem whisker_assoc {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    C.comp (whiskerMap W (whiskerMul W X)) (whiskerMul W X) =
      C.comp (whiskerMul W (W.obj X)) (whiskerMul W X) := by
  apply W.desc_uniq
  · rw [← C.comp_assoc, whiskerMap_inl, C.comp_assoc, whiskerMul_inl,
      ← C.comp_assoc (T.map (whiskerMul W X)), ← T.map_comp, whiskerPi_mul,
      T.map_comp, T.map_comp, C.comp_assoc (T.map (whiskerMap W (whiskerPi W X))),
      C.comp_assoc (T.map (whiskerPi W (T.obj X))),
      ← C.comp_assoc (T.map (T.mul X)), T.assoc,
      ← C.comp_assoc (W.inl (W.obj (W.obj X))), whiskerMul_inl,
      C.comp_assoc (T.map (whiskerPi W (W.obj X))), C.comp_assoc (T.mul (W.obj X)), whiskerMul_inl,
      ← C.comp_assoc (T.mul (W.obj X)), ← T.mul_nat,
      C.comp_assoc (T.map (T.map (whiskerPi W X))),
      ← C.comp_assoc (T.map (whiskerPi W (W.obj X))),
      ← T.map_comp, ← whiskerPi_nat, T.map_comp,
      C.comp_assoc (T.map (whiskerMap W (whiskerPi W X))),
      C.comp_assoc (T.mul (T.obj X))]
  · rw [← C.comp_assoc, whiskerMap_inr, C.comp_assoc, whiskerMul_inr,
      ← C.comp_assoc (W.inr (W.obj (W.obj X))), whiskerMul_inr]
    apply W.cylDesc_uniq
    · rw [← C.comp_assoc, ← C.cylMap_comp, whiskerMul_inl, C.cylMap_comp, C.cylMap_comp,
        C.comp_assoc, C.comp_assoc, whiskerDeform_inl,
        ← C.comp_assoc (C.cylMap (T.mul X)), C.proj_nat, C.comp_assoc (C.proj _),
        ← C.comp_assoc (C.cylMap (T.map (whiskerPi W X))), C.proj_nat, C.comp_assoc,
        ← C.comp_assoc (C.cylMap (W.inl (W.obj X))), whiskerDeform_inl, C.comp_assoc, whiskerMul_inl]
    · rw [← C.comp_assoc, ← C.cylMap_comp, whiskerMul_inr,
        ← C.comp_assoc (C.cylMap (W.inr (W.obj X))), whiskerDeform_inr,
        C.comp_assoc, whiskerMul_inr]
      exact whiskerDeform_assoc W X

private theorem whisker_isMonad {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) :
    IsMonad C.toSmallCat W.obj (whiskerMap W) (whiskerEta W) (whiskerMul W) where
  map_id := whiskerMap_id W
  map_comp := whiskerMap_comp W
  eta_nat := whiskerEta_nat W
  mul_nat := whiskerMul_nat W
  unit_left := whisker_unit_left W
  unit_right := whisker_unit_right W
  assoc := whisker_assoc W

private theorem whiskerPi_isMonadHom {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) :
    IsMonadHomOps C.toSmallCat
      (mapS := whiskerMap W) (etaS := whiskerEta W) (mulS := whiskerMul W)
      (mapT := T.map) (etaT := T.eta) (mulT := T.mul) (whiskerPi W) where
  nat := whiskerPi_nat W
  unit := whiskerPi_unit W
  mul := whiskerPi_mul W

private theorem whiskerPi_strongDeformRetract {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    IsStrongDeformRetract C (whiskerPi W X) (W.inl X) := by
  refine ⟨?_, whiskerDeform W X, whiskerDeform_i0 W X, whiskerDeform_i1 W X, ?_⟩
  · unfold whiskerPi
    exact W.desc_inl _ _ _
  · unfold whiskerDeform
    exact W.cylDesc_inl _ _ _

private theorem whiskerPi_homotopyEquiv {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    IsHomotopyEquiv C (whiskerPi W X) := by
  refine ⟨W.inl X, ?_, ?_⟩
  · refine ⟨C.proj (T.obj X), ?_, ?_⟩
    · rw [C.i0_proj]; unfold whiskerPi; exact (W.desc_inl _ _ _).symm
    · exact C.i1_proj (T.obj X)
  · refine ⟨C.comp (C.rev (W.obj X)) (whiskerDeform W X), ?_, ?_⟩
    · rw [← C.comp_assoc, C.i0_rev]
      exact whiskerDeform_i1 W X
    · rw [← C.comp_assoc, C.i1_rev]
      exact whiskerDeform_i0 W X

/-! ### Part 3: Cofibration Unit (Homotopy Extension Property) -/

private theorem whiskerEta_hasHEP {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) :
    HasHEP C (whiskerEta W X) := by
  intro Z f h h0
  have h0' : C.comp (C.i0 X) (C.comp (W.inr X) f) = C.comp (C.i0 X) h := by
    rw [← C.comp_assoc]
    exact h0.symm
  obtain ⟨K, hK0, hKi0, hKi1⟩ := C.relHEP (C.comp (W.inr X) f) h h0'
  have hglue : C.comp (C.cylMap (T.eta X)) (C.comp (C.proj (T.obj X)) (C.comp (W.inl X) f)) =
      C.comp (C.cylMap (C.i1 X)) K := by
    rw [hKi1, ← C.comp_assoc, C.proj_nat, C.comp_assoc, ← C.comp_assoc (T.eta X), W.glue,
      C.comp_assoc]
  refine ⟨W.cylDesc (C.comp (C.proj (T.obj X)) (C.comp (W.inl X) f)) K hglue, ?_, ?_⟩
  · apply W.desc_uniq
    · rw [← C.comp_assoc, C.i0_nat, C.comp_assoc, W.cylDesc_inl, ← C.comp_assoc, C.i0_proj,
        C.id_comp]
    · rw [← C.comp_assoc, C.i0_nat, C.comp_assoc, W.cylDesc_inr, hK0]
  · unfold whiskerEta
    rw [C.cylMap_comp, C.comp_assoc, W.cylDesc_inr, hKi0]

/-! ### Part 4: Functoriality in Morphisms of Monads -/

private theorem whiskerLiftHom_pi {C : CylCat} {S T : MonadData C.toSmallCat}
    (WS : WhiskerPushouts C S) (WT : WhiskerPushouts C T)
    (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X))
    (hphi : IsMonadHom S T phi) (X : C.Obj) :
    C.comp (whiskerLiftHom WS WT phi hphi X) (whiskerPi WT X) =
      C.comp (whiskerPi WS X) (phi X) := by
  apply WS.desc_uniq
  · unfold whiskerLiftHom whiskerPi
    rw [← C.comp_assoc, WS.desc_inl, C.comp_assoc, WT.desc_inl, C.comp_id,
      ← C.comp_assoc, WS.desc_inl, C.id_comp]
  · unfold whiskerLiftHom whiskerPi
    rw [← C.comp_assoc, WS.desc_inr, WT.desc_inr,
      ← C.comp_assoc, WS.desc_inr, C.comp_assoc, hphi.unit]

private theorem whiskerLiftHom_deform {C : CylCat} {S T : MonadData C.toSmallCat}
    (WS : WhiskerPushouts C S) (WT : WhiskerPushouts C T)
    (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X))
    (hphi : IsMonadHom S T phi) (X : C.Obj) :
    C.comp (C.cylMap (whiskerLiftHom WS WT phi hphi X)) (whiskerDeform WT X) =
      C.comp (whiskerDeform WS X) (whiskerLiftHom WS WT phi hphi X) := by
  apply WS.cylDesc_uniq
  · unfold whiskerLiftHom whiskerDeform
    rw [← C.comp_assoc, ← C.cylMap_comp, WS.desc_inl, C.cylMap_comp, C.comp_assoc, WT.cylDesc_inl,
      ← C.comp_assoc, C.proj_nat, C.comp_assoc,
      ← C.comp_assoc (C.cylMap (WS.inl X)), WS.cylDesc_inl, C.comp_assoc, WS.desc_inl]
  · unfold whiskerLiftHom whiskerDeform
    rw [← C.comp_assoc, ← C.cylMap_comp, WS.desc_inr, WT.cylDesc_inr,
      ← C.comp_assoc (C.cylMap (WS.inr X)), WS.cylDesc_inr, C.comp_assoc, WS.desc_inr]

private theorem whiskerLiftHom_isMonadHom {C : CylCat} {S T : MonadData C.toSmallCat}
    (WS : WhiskerPushouts C S) (WT : WhiskerPushouts C T)
    (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X))
    (hphi : IsMonadHom S T phi) :
    IsMonadHomOps C.toSmallCat
      (mapS := whiskerMap WS) (etaS := whiskerEta WS) (mulS := whiskerMul WS)
      (mapT := whiskerMap WT) (etaT := whiskerEta WT) (mulT := whiskerMul WT)
      (whiskerLiftHom WS WT phi hphi) where
  nat := fun {X Y} f => by
    apply WS.desc_uniq
    · unfold whiskerMap whiskerLiftHom
      rw [← C.comp_assoc, WS.desc_inl, C.comp_assoc, WS.desc_inl,
        ← C.comp_assoc, hphi.nat, C.comp_assoc,
        ← C.comp_assoc (WS.inl X), WS.desc_inl, C.comp_assoc, WT.desc_inl]
    · unfold whiskerMap whiskerLiftHom
      rw [← C.comp_assoc, WS.desc_inr, C.comp_assoc, WS.desc_inr,
        ← C.comp_assoc (WS.inr X), WS.desc_inr, WT.desc_inr]
  unit := fun X => by
    unfold whiskerEta whiskerLiftHom
    rw [C.comp_assoc, WS.desc_inr]
  mul := fun X => by
    apply WS.desc_uniq
    · rw [← C.comp_assoc, whiskerMul_inl, C.comp_assoc, C.comp_assoc, whiskerLiftHom_inl,
        ← C.comp_assoc (S.mul X), hphi.mul,
        ← C.comp_assoc (WS.inl (WS.obj X)), whiskerMap_inl,
        C.comp_assoc (S.map (whiskerLiftHom WS WT phi hphi X)),
        ← C.comp_assoc (WS.inl (WT.obj X)), whiskerLiftHom_inl,
        C.comp_assoc (phi (WT.obj X)), whiskerMul_inl,
        ← C.comp_assoc (phi (WT.obj X)), ← hphi.nat,
        C.comp_assoc (S.map (whiskerPi WT X)),
        ← C.comp_assoc (S.map (whiskerLiftHom WS WT phi hphi X)),
        ← S.map_comp, whiskerLiftHom_pi, S.map_comp,
        C.comp_assoc (S.map (whiskerPi WS X)),
        C.comp_assoc (S.map (phi X)), C.comp_assoc (phi (T.obj X))]
    · rw [← C.comp_assoc, whiskerMul_inr,
        ← C.comp_assoc (WS.inr (WS.obj X)), whiskerMap_inr,
        C.comp_assoc, ← C.comp_assoc (WS.inr (WT.obj X)), whiskerLiftHom_inr, whiskerMul_inr]
      exact (whiskerLiftHom_deform WS WT phi hphi X).symm

/-! ### Part 5 & 6: Concrete Topological Positive and Negative Witnesses -/

private def extractFree (T : MonadData topCat) (X : TopSpace) :
    (topWhiskerSpace T X).Carrier → Option X.Carrier :=
  Quot.lift
    (fun s => match s with
      | Sum.inl _ => none
      | Sum.inr (x, false) => some x
      | Sum.inr (_, true) => none)
    (fun _ _ hr => by cases hr; rfl)

private theorem top_whiskerEta_inj (T : MonadData topCat) (X : TopSpace)
    (x1 x2 : X.Carrier)
    (h : (whiskerEta (topWhiskerPushouts T) X).toFun x1 =
         (whiskerEta (topWhiskerPushouts T) X).toFun x2) : x1 = x2 := by
  have hq := congrArg (extractFree T X) h
  injection hq

private theorem top_whiskerEta_closed (T : MonadData topCat) (X : TopSpace) :
    (topWhiskerSpace T X).IsClosed
      (fun z => ∃ x : X.Carrier, (whiskerEta (topWhiskerPushouts T) X).toFun x = z) := by
  have hInl : (fun y : (T.obj X).Carrier =>
      ∃ x : X.Carrier, (whiskerEta (topWhiskerPushouts T) X).toFun x =
        Quot.mk (TopWhiskerRel T X) (Sum.inl y)) = fun _ => False := by
    funext y
    exact propext ⟨fun ⟨x, hx⟩ => by
      have hq := congrArg (extractFree T X) hx
      contradiction, False.elim⟩
  have hFalse : (fun x' : X.Carrier =>
      ∃ x : X.Carrier, (whiskerEta (topWhiskerPushouts T) X).toFun x =
        Quot.mk (TopWhiskerRel T X) (Sum.inr (x', false))) = fun _ => True := by
    funext x'
    exact propext ⟨fun _ => trivial, fun _ => ⟨x', rfl⟩⟩
  have hTrue : (fun x' : X.Carrier =>
      ∃ x : X.Carrier, (whiskerEta (topWhiskerPushouts T) X).toFun x =
        Quot.mk (TopWhiskerRel T X) (Sum.inr (x', true))) = fun _ => False := by
    funext x'
    exact propext ⟨fun ⟨x, hx⟩ => by
      have hq := congrArg (extractFree T X) hx
      contradiction, False.elim⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hInl]; exact (T.obj X).closed_const False
  · rw [hFalse]; exact X.closed_const True
  · rw [hTrue]; exact X.closed_const False

private theorem terminal_whiskerEta_not_surj :
    ∃ z : (topWhiskerSpace terminalMonad indiscreteBool).Carrier,
      ∀ x : indiscreteBool.Carrier,
        (whiskerEta (topWhiskerPushouts terminalMonad) indiscreteBool).toFun x ≠ z := by
  refine ⟨Quot.mk _ (Sum.inl PUnit.unit), fun x hx => ?_⟩
  have hq := congrArg (extractFree terminalMonad indiscreteBool) hx
  contradiction

private theorem terminal_eta_not_hep :
    ¬ HasHEP topCylCat (terminalMonad.eta indiscreteBool) := by
  intro hHEP
  let f : ContMap punitSpace indiscreteBool :=
    ⟨fun _ => false, fun _ => trivial⟩
  let h : ContMap (topCylObj indiscreteBool) indiscreteBool :=
    ⟨fun p => if p.2 then p.1 else false,
     fun {F} hF => ⟨Iff.rfl, hF⟩⟩
  have h0 : topCylCat.comp (topCylCat.i0 indiscreteBool) h =
      topCylCat.comp (terminalMonad.eta indiscreteBool) f := rfl
  obtain ⟨H, _, hH⟩ := hHEP f h h0
  have hFalse : H.toFun (PUnit.unit, true) = false :=
    congrFun (congrArg ContMap.toFun hH) (false, true)
  have hTrue : H.toFun (PUnit.unit, true) = true :=
    congrFun (congrArg ContMap.toFun hH) (true, true)
  have hEq : false = true := hFalse.symm.trans hTrue
  contradiction

private theorem terminal_eta_not_inj :
    ¬ (∀ x1 x2 : indiscreteBool.Carrier,
      (terminalMonad.eta indiscreteBool).toFun x1 =
      (terminalMonad.eta indiscreteBool).toFun x2 → x1 = x2) := by
  intro hinj
  have hEq : false = true := hinj false true rfl
  contradiction

end OMA.P_mo_188063

theorem OMA.solution : type_of% @OMA.S_mo_188063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C T W
    exact ⟨OMA.P_mo_188063.whisker_isMonad W,
      OMA.P_mo_188063.whiskerPi_isMonadHom W,
      fun X => ⟨OMA.P_mo_188063.whiskerPi_strongDeformRetract W X,
        OMA.P_mo_188063.whiskerPi_homotopyEquiv W X⟩,
      fun X => OMA.P_mo_188063.whiskerEta_hasHEP W X⟩
  · intro C S T WS WT phi hphi
    exact ⟨OMA.P_mo_188063.whiskerLiftHom_isMonadHom WS WT phi hphi,
      OMA.P_mo_188063.whiskerLiftHom_pi WS WT phi hphi⟩
  · exact ⟨fun T X => ⟨OMA.P_mo_188063.top_whiskerEta_inj T X,
        OMA.P_mo_188063.top_whiskerEta_closed T X,
        OMA.P_mo_188063.whiskerEta_hasHEP (OMA.S_mo_188063.topWhiskerPushouts T) X⟩,
      OMA.P_mo_188063.terminal_whiskerEta_not_surj,
      OMA.P_mo_188063.whiskerPi_strongDeformRetract
        (OMA.S_mo_188063.topWhiskerPushouts OMA.S_mo_188063.terminalMonad)
        OMA.S_mo_188063.indiscreteBool⟩
  · exact ⟨OMA.P_mo_188063.terminal_eta_not_hep,
      OMA.P_mo_188063.terminal_eta_not_inj⟩
