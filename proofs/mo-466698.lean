import OMAStatements.S_mo_466698
import Mathlib

-- Problem: mo-466698
-- Upstream: https://mathoverflow.net/questions/466698
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_466698

open CategoryTheory OMA.S_mo_466698

def liftFunctor (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (F : edgeFunctor.obj D ⥤ C) : D ⟶ sqFunctor.obj C :=
  { obj := F.obj
    mapV := F.map
    mapH := fun f => F.map (D.edgeIso.symm f)
    mapCell := fun _ => PUnit.unit
    mapV_id := F.map_id
    mapV_comp := F.map_comp
    mapH_id := fun a => by
      change F.map (D.edgeIso.symm (D.hCat.id a)) = 𝟙 (F.obj a)
      rw [← D.edgeIso_id, Equiv.symm_apply_apply]
      exact F.map_id a
    mapH_comp := fun f g => by
      have h : D.edgeIso.symm (D.hCat.comp f g) =
          D.vCat.comp (D.edgeIso.symm f) (D.edgeIso.symm g) := by
        apply D.edgeIso.injective
        rw [Equiv.apply_symm_apply, D.edgeIso_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
      change F.map (D.edgeIso.symm (D.hCat.comp f g)) =
        F.map (D.edgeIso.symm f) ≫ F.map (D.edgeIso.symm g)
      rw [h]
      exact F.map_comp _ _
    mapCell_vid := fun _ => HEq.rfl
    mapCell_vcomp := fun _ _ => HEq.rfl
    mapCell_hid := fun _ => HEq.rfl
    mapCell_hcomp := fun _ _ => HEq.rfl
    map_edgeIso := fun u => by
      change F.map (D.edgeIso.symm (D.edgeIso u)) = F.map u
      rw [Equiv.symm_apply_apply] }

theorem edge_lift (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (F : edgeFunctor.obj D ⥤ C) :
    (edgeFunctor.map (liftFunctor D C F)).toFunctor = F := by
  cases F
  rfl

theorem lift_edge (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (G : D ⟶ sqFunctor.obj C) :
    liftFunctor D C (edgeFunctor.map G).toFunctor = G := by
  change ESDoubleFunctor D (sqDoubleCat C) at G
  cases G with
  | mk G h =>
    cases G with
    | mk obj mapV mapH mapCell mapV_id mapV_comp mapH_id mapH_comp
         mapCell_vid mapCell_vcomp mapCell_hid mapCell_hcomp =>
      have hh : @mapH = (fun {a b : D.Obj} f => @mapV a b (D.edgeIso.symm f)) := by
        funext a b f
        have k := h (D.edgeIso.symm f)
        change mapH (D.edgeIso (D.edgeIso.symm f)) =
          mapV (D.edgeIso.symm f) at k
        simpa only [Equiv.apply_symm_apply] using k
      subst mapH
      have hc : @mapCell = (fun {_ _ _ _ _ _ _ _} _ => PUnit.unit) := by
        funext a b c d f g u v α
        exact @Subsingleton.elim PUnit _ _ _
      subst mapCell
      rfl

def homEquiv (D : EdgeSymDoubleCat) (C : Cat.{0, 0}) :
    (edgeFunctor.obj D ⟶ C) ≃ (D ⟶ sqFunctor.obj C) where
  toFun F := liftFunctor D C F.toFunctor
  invFun G := edgeFunctor.map G
  left_inv F := Cat.Hom.ext (edge_lift D C F.toFunctor)
  right_inv G := lift_edge D C G

theorem adj : Nonempty (edgeFunctor ⊣ sqFunctor) := by
  refine ⟨Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv
    homEquiv_naturality_left_symm := ?_
    homEquiv_naturality_right := ?_ }⟩
  · intros
    apply edgeFunctor.map_comp
  · intro X Y Y' f g
    apply (homEquiv X Y').symm.injective
    change edgeFunctor.map (liftFunctor X Y' (f ≫ g).toFunctor) =
      edgeFunctor.map (liftFunctor X Y f.toFunctor ≫ sqFunctor.map g)
    rw [edgeFunctor.map_comp]
    apply Cat.Hom.ext
    rw [edge_lift]
    change (f ≫ g).toFunctor =
      (edgeFunctor.map (liftFunctor X Y f.toFunctor)).toFunctor ⋙
        (edgeFunctor.map (sqFunctor.map g)).toFunctor
    rw [edge_lift]
    rfl

theorem unique_lift (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (F : edgeFunctor.obj D ⥤ C) :
    Nonempty (Unique { Φ : D ⟶ sqFunctor.obj C // (edgeFunctor.map Φ).toFunctor = F }) := by
  refine ⟨{ default := ⟨liftFunctor D C F, edge_lift D C F⟩
            uniq := ?_ }⟩
  intro a
  apply Subtype.ext
  exact (lift_edge D C a.val).symm.trans (congrArg (liftFunctor D C) a.property)

theorem obstruction : ∃ (C : Cat.{0, 0}),
    ¬ ∃ (Φ : sqDoubleCat C ⟶ comSqDoubleCat C), Φ.toVFunctor = 𝟭 C := by
  let C := Cat.of (SingleObj ℕ)
  refine ⟨C, ?_⟩
  rintro ⟨Φ, hΦ⟩
  let x : C := SingleObj.star ℕ
  let f : x ⟶ x := (0 : ℕ)
  have hf : f ≠ 𝟙 x := by
    change (0 : ℕ) ≠ 1
    decide
  have cell : (sqDoubleCat C).Cell (𝟙 x) (𝟙 x) (𝟙 x) f := PUnit.unit
  have hcell := (Φ.mapCell cell).down
  let : Category (comSqDoubleCat C).Obj := (comSqDoubleCat C).vCat
  change Φ.mapH (𝟙 x) ≫ Φ.mapV f = Φ.mapV (𝟙 x) ≫ Φ.mapH (𝟙 x) at hcell
  have hid := Φ.mapH_id x
  change Φ.mapH (𝟙 x) = 𝟙 (Φ.obj x) at hid
  rw [hid, Category.id_comp, Category.comp_id] at hcell
  let F : C ⥤ C := Φ.toVFunctor
  have he : F.map f = F.map (𝟙 x) := hcell
  have hF : F = 𝟭 C := hΦ
  have hinj : F.Faithful := by
    rw [hF]
    infer_instance
  exact hf (F.map_injective he)

end OMA.Aux_mo_466698

theorem OMA.solution : type_of% @OMA.S_mo_466698.main := by
  exact ⟨OMA.Aux_mo_466698.adj, OMA.Aux_mo_466698.unique_lift,
    OMA.Aux_mo_466698.obstruction⟩

