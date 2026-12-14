import OMAStatements.S_mo_322942

/-!
# Counterexample to `coend (F|_{C'}) ⟶ coend F` being a monomorphism in abelian categories

We take `C` to be the walking arrow `0 → 1` (`TwoObj`), `P` the full subcategory `{0}`,
`D = AddCommGrpCat.{0}` (an abelian category), and `F : Cᵒᵖ ⥤ C ⥤ Ab` constant in the
contravariant variable with `F(_, 0) = ℤ` and `F(_, 1) = 0`. Dinaturality along `0 → 1`
forces `coend.ι F 0 = 0`, whereas `coend (F|_{{0}}) ≅ ℤ`, so `i : coend (F|_{{0}}) ⟶ coend F`
annihilates `coend.ι (F|_{{0}}) 0` and cannot be a monomorphism.
-/

open CategoryTheory CategoryTheory.Limits

inductive TwoObj : Type
  | zero
  | one
  deriving DecidableEq

inductive TwoHom : TwoObj → TwoObj → Type
  | idZero : TwoHom .zero .zero
  | idOne : TwoHom .one .one
  | u : TwoHom .zero .one

def twoId : (x : TwoObj) → TwoHom x x
  | .zero => .idZero
  | .one => .idOne

def twoComp : {x y z : TwoObj} → TwoHom x y → TwoHom y z → TwoHom x z
  | _, _, _, .idZero, g => g
  | _, _, _, .idOne, g => g
  | _, _, _, .u, .idOne => .u

instance : SmallCategory TwoObj where
  Hom := TwoHom
  id := twoId
  comp := twoComp
  id_comp f := by cases (f : TwoHom _ _) <;> rfl
  comp_id f := by cases (f : TwoHom _ _) <;> rfl
  assoc f g h := by cases (f : TwoHom _ _) <;> cases (g : TwoHom _ _) <;> cases (h : TwoHom _ _) <;> rfl

lemma hom_zero_zero (g : TwoObj.zero ⟶ TwoObj.zero) : g = TwoHom.idZero := by
  have hg : ∀ h : TwoHom .zero .zero, h = TwoHom.idZero := fun h => by cases h; rfl
  exact hg g

abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

abbrev Z0 : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit

noncomputable def gObj : TwoObj → AddCommGrpCat.{0}
  | .zero => Z
  | .one => Z0

noncomputable def gMap : {x y : TwoObj} → TwoHom x y → (gObj x ⟶ gObj y)
  | _, _, .idZero => 𝟙 Z
  | _, _, .idOne => 𝟙 Z0
  | _, _, .u => 0

lemma gMap_comp {x y z : TwoObj} (f : TwoHom x y) (g : TwoHom y z) :
    gMap (twoComp f g) = gMap f ≫ gMap g := by
  cases f <;> cases g
  · exact (Category.id_comp (𝟙 Z)).symm
  · exact (Category.id_comp (0 : Z ⟶ Z0)).symm
  · exact (Category.id_comp (𝟙 Z0)).symm
  · exact (Category.comp_id (0 : Z ⟶ Z0)).symm

noncomputable def G : TwoObj ⥤ AddCommGrpCat.{0} where
  obj := gObj
  map f := gMap f
  map_id x := by cases x <;> rfl
  map_comp f g := gMap_comp f g

noncomputable def F : TwoObjᵒᵖ ⥤ TwoObj ⥤ AddCommGrpCat.{0} :=
  (Functor.const TwoObjᵒᵖ).obj G

abbrev P : ObjectProperty TwoObj := fun x => x = .zero


theorem OMA.solution : type_of% @OMA.S_mo_322942.main := by
  classical
  open CategoryTheory CategoryTheory.Limits in
  intro h
  have hmono : Mono (coend.desc
      (F := P.ι.op ⋙ F ⋙ (Functor.whiskeringLeft P.FullSubcategory TwoObj AddCommGrpCat.{0}).obj P.ι)
      (fun j : P.FullSubcategory => coend.ι F j.obj)
      (fun _ _ g => coend.condition F (P.ι.map g))) :=
    h TwoObj P AddCommGrpCat.{0} F
  let F' : P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory ⥤ AddCommGrpCat.{0} :=
    P.ι.op ⋙ F ⋙ (Functor.whiskeringLeft P.FullSubcategory TwoObj AddCommGrpCat.{0}).obj P.ι
  let i : coend F' ⟶ coend F :=
    coend.desc (F := F')
      (fun j : P.FullSubcategory => coend.ι F j.obj)
      (fun _ _ g => coend.condition F (P.ι.map g))
  have hcond : coend.ι F TwoObj.zero = 0 := by
    have hc := coend.condition F (TwoHom.u : TwoObj.zero ⟶ TwoObj.one)
    change 𝟙 _ ≫ coend.ι F TwoObj.zero = (0 : _ ⟶ _) ≫ coend.ι F TwoObj.one at hc
    rw [Category.id_comp, Limits.zero_comp] at hc
    exact hc
  let j0 : P.FullSubcategory := ⟨.zero, rfl⟩
  have hι0_i : coend.ι F' j0 ≫ i = 0 := by
    dsimp only [i]
    rw [coend.ι_desc]
    exact hcond
  have hι0_zero : coend.ι F' j0 = 0 := by
    have := hmono
    exact Mono.right_cancellation _ _ (by simpa [zero_comp] using hι0_i)
  let p : coend F' ⟶ Z :=
    coend.desc (F := F')
      (fun j => eqToHom (congrArg G.obj j.property))
      (fun a b g => by
        rcases a with ⟨xa, hxa⟩
        rcases b with ⟨xb, hxb⟩
        have hxa' : xa = .zero := hxa
        have hxb' : xb = .zero := hxb
        subst hxa' hxb'
        have hL : (F'.map g.op).app ⟨TwoObj.zero, hxa⟩ = 𝟙 Z := rfl
        have hR : (F'.obj (Opposite.op ⟨TwoObj.zero, hxb⟩)).map g = 𝟙 Z := by
          change G.map g.hom = 𝟙 Z
          rw [hom_zero_zero g.hom]
          rfl
        rw [hL, hR])
  have hp : coend.ι F' j0 ≫ p = 𝟙 Z := by
    dsimp only [p]
    rw [coend.ι_desc]
    rfl
  have hid : (𝟙 Z : Z ⟶ Z) = 0 := by
    rw [← hp, hι0_zero, Limits.zero_comp]
    rfl
  have hval := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) hid
  simp at hval
