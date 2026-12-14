import OMAStatements.S_mo_296505

namespace OMA.P_mo_296505

open OMA.S_mo_296505

/-! ### 1. Adjunction Hom-Set Bijection Helpers -/

private def homToR {catA catB : Cat} (adj : Adjunction catA catB)
    {X : catA.Obj} {Y : catB.Obj} (f : catB.Hom (adj.L.obj X) Y) :
    catA.Hom X (adj.R.obj Y) :=
  catA.comp (adj.R.map f) (adj.unit X)

private def homToL {catA catB : Cat} (adj : Adjunction catA catB)
    {X : catA.Obj} {Y : catB.Obj} (g : catA.Hom X (adj.R.obj Y)) :
    catB.Hom (adj.L.obj X) Y :=
  catB.comp (adj.counit Y) (adj.L.map g)

private theorem homToL_homToR {catA catB : Cat} (adj : Adjunction catA catB)
    {X : catA.Obj} {Y : catB.Obj} (f : catB.Hom (adj.L.obj X) Y) :
    homToL adj (homToR adj f) = f := by
  dsimp only [homToL, homToR]
  rw [adj.L.map_comp, ← catB.comp_assoc, ← adj.counit_nat,
      catB.comp_assoc, adj.left_tri, catB.comp_id]

private theorem homToR_homToL {catA catB : Cat} (adj : Adjunction catA catB)
    {X : catA.Obj} {Y : catB.Obj} (g : catA.Hom X (adj.R.obj Y)) :
    homToR adj (homToL adj g) = g := by
  dsimp only [homToL, homToR]
  rw [adj.R.map_comp, catA.comp_assoc, adj.unit_nat,
      ← catA.comp_assoc, adj.right_tri, catA.id_comp]

private theorem homToR_inj {catA catB : Cat} (adj : Adjunction catA catB)
    {X : catA.Obj} {Y : catB.Obj} {f₁ f₂ : catB.Hom (adj.L.obj X) Y}
    (h : homToR adj f₁ = homToR adj f₂) : f₁ = f₂ := by
  rw [← homToL_homToR adj f₁, ← homToL_homToR adj f₂, h]

private theorem homToL_inj {catA catB : Cat} (adj : Adjunction catA catB)
    {X : catA.Obj} {Y : catB.Obj} {g₁ g₂ : catA.Hom X (adj.R.obj Y)}
    (h : homToL adj g₁ = homToL adj g₂) : g₁ = g₂ := by
  rw [← homToR_homToL adj g₁, ← homToR_homToL adj g₂, h]

private theorem homToR_comp_right {catA catB : Cat} (adj : Adjunction catA catB)
    {X : catA.Obj} {Y Z : catB.Obj}
    (k : catB.Hom Y Z) (f : catB.Hom (adj.L.obj X) Y) :
    homToR adj (catB.comp k f) = catA.comp (adj.R.map k) (homToR adj f) := by
  dsimp only [homToR]
  rw [adj.R.map_comp, catA.comp_assoc]

private theorem homToR_comp_left {catA catB : Cat} (adj : Adjunction catA catB)
    {X X' : catA.Obj} {Y : catB.Obj}
    (f : catB.Hom (adj.L.obj X') Y) (h : catA.Hom X X') :
    homToR adj (catB.comp f (adj.L.map h)) = catA.comp (homToR adj f) h := by
  dsimp only [homToR]
  rw [adj.R.map_comp, catA.comp_assoc, adj.unit_nat, ← catA.comp_assoc]

private theorem homToL_comp_right {catA catB : Cat} (adj : Adjunction catA catB)
    {X : catA.Obj} {Y Z : catB.Obj}
    (k : catB.Hom Y Z) (g : catA.Hom X (adj.R.obj Y)) :
    homToL adj (catA.comp (adj.R.map k) g) = catB.comp k (homToL adj g) := by
  dsimp only [homToL]
  rw [adj.L.map_comp, ← catB.comp_assoc, ← adj.counit_nat, catB.comp_assoc]

private theorem homToL_comp_left {catA catB : Cat} (adj : Adjunction catA catB)
    {X X' : catA.Obj} {Y : catB.Obj}
    (g : catA.Hom X' (adj.R.obj Y)) (h : catA.Hom X X') :
    homToL adj (catA.comp g h) = catB.comp (homToL adj g) (adj.L.map h) := by
  dsimp only [homToL]
  rw [adj.L.map_comp, catB.comp_assoc]

/-! ### 2. Part (1): Kelly's Doctrinal Adjunction -/

private theorem laxSymMon_ext {catA catB : Cat} {A : SymMonCat catA} {B : SymMonCat catB}
    {R : Functor catB catA} {M₁ M₂ : LaxSymMon A B R}
    (hmu : ∀ X Y, M₁.mu X Y = M₂.mu X Y) (heta : M₁.eta0 = M₂.eta0) : M₁ = M₂ := by
  cases M₁; cases M₂
  have h1 : _ = _ := funext (fun X => funext (fun Y => hmu X Y))
  cases h1; cases heta
  rfl

private theorem opmonSymMon_ext {catA catB : Cat} {A : SymMonCat catA} {B : SymMonCat catB}
    {L : Functor catA catB} {D₁ D₂ : OpmonSymMon A B L}
    (hdelta : ∀ X Y, D₁.delta X Y = D₂.delta X Y) (heps : D₁.eps0 = D₂.eps0) : D₁ = D₂ := by
  cases D₁; cases D₂
  have h1 : _ = _ := funext (fun X => funext (fun Y => hdelta X Y))
  cases h1; cases heps
  rfl

private def laxToOpmon {catA catB : Cat} (A : SymMonCat catA) (B : SymMonCat catB)
    (adj : Adjunction catA catB) (M : LaxSymMon A B adj.R) :
    OpmonSymMon A B adj.L where
  delta := fun X Y =>
    homToL adj (catA.comp (M.mu (adj.L.obj X) (adj.L.obj Y)) (A.tHom (adj.unit X) (adj.unit Y)))
  eps0 := homToL adj M.eta0
  delta_nat := by
    intro X X' Y Y' f g
    apply homToR_inj adj
    rw [homToR_comp_right, homToR_comp_left, homToR_homToL, homToR_homToL,
        ← catA.comp_assoc, M.mu_nat, catA.comp_assoc, catA.comp_assoc,
        ← A.tHom_comp, ← A.tHom_comp, adj.unit_nat, adj.unit_nat]
  delta_assoc := by
    intro X Y Z
    apply homToR_inj adj
    rw [homToR_comp_right, homToR_comp_right, homToR_homToL,
        homToR_comp_right, homToR_comp_left, homToR_homToL]
    have hL :
        catA.comp (adj.R.map (B.tHom
          (homToL adj (catA.comp (M.mu (adj.L.obj X) (adj.L.obj Y)) (A.tHom (adj.unit X) (adj.unit Y))))
          (catB.id (adj.L.obj Z))))
          (catA.comp (M.mu (adj.L.obj (A.tObj X Y)) (adj.L.obj Z))
            (A.tHom (adj.unit (A.tObj X Y)) (adj.unit Z))) =
        catA.comp (M.mu (B.tObj (adj.L.obj X) (adj.L.obj Y)) (adj.L.obj Z))
          (catA.comp (A.tHom (M.mu (adj.L.obj X) (adj.L.obj Y)) (catA.id (adj.R.obj (adj.L.obj Z))))
            (A.tHom (A.tHom (adj.unit X) (adj.unit Y)) (adj.unit Z))) := by
      rw [← catA.comp_assoc, M.mu_nat, catA.comp_assoc, ← A.tHom_comp, adj.R.map_id, catA.id_comp]
      change catA.comp (M.mu _ _) (A.tHom (homToR adj (homToL adj _)) _) = _
      rw [homToR_homToL, ← A.tHom_comp, catA.id_comp]
    have hR :
        catA.comp (adj.R.map (B.tHom (catB.id (adj.L.obj X))
          (homToL adj (catA.comp (M.mu (adj.L.obj Y) (adj.L.obj Z)) (A.tHom (adj.unit Y) (adj.unit Z))))))
          (catA.comp (M.mu (adj.L.obj X) (adj.L.obj (A.tObj Y Z)))
            (A.tHom (adj.unit X) (adj.unit (A.tObj Y Z)))) =
        catA.comp (M.mu (adj.L.obj X) (B.tObj (adj.L.obj Y) (adj.L.obj Z)))
          (catA.comp (A.tHom (catA.id (adj.R.obj (adj.L.obj X))) (M.mu (adj.L.obj Y) (adj.L.obj Z)))
            (A.tHom (adj.unit X) (A.tHom (adj.unit Y) (adj.unit Z)))) := by
      rw [← catA.comp_assoc, M.mu_nat, catA.comp_assoc, ← A.tHom_comp, adj.R.map_id, catA.id_comp]
      change catA.comp (M.mu _ _) (A.tHom _ (homToR adj (homToL adj _))) = _
      rw [homToR_homToL, ← A.tHom_comp, catA.id_comp]
    calc
      catA.comp (adj.R.map (B.assoc (adj.L.obj X) (adj.L.obj Y) (adj.L.obj Z)))
          (catA.comp (adj.R.map (B.tHom
            (homToL adj (catA.comp (M.mu (adj.L.obj X) (adj.L.obj Y)) (A.tHom (adj.unit X) (adj.unit Y))))
            (catB.id (adj.L.obj Z))))
            (catA.comp (M.mu (adj.L.obj (A.tObj X Y)) (adj.L.obj Z))
              (A.tHom (adj.unit (A.tObj X Y)) (adj.unit Z))))
          = catA.comp
              (catA.comp (adj.R.map (B.assoc (adj.L.obj X) (adj.L.obj Y) (adj.L.obj Z)))
                (catA.comp (M.mu (B.tObj (adj.L.obj X) (adj.L.obj Y)) (adj.L.obj Z))
                  (A.tHom (M.mu (adj.L.obj X) (adj.L.obj Y)) (catA.id (adj.R.obj (adj.L.obj Z))))))
              (A.tHom (A.tHom (adj.unit X) (adj.unit Y)) (adj.unit Z)) := by
            rw [hL, ← catA.comp_assoc (M.mu _ _), ← catA.comp_assoc (adj.R.map (B.assoc _ _ _))]
      _ = catA.comp
              (catA.comp (M.mu (adj.L.obj X) (B.tObj (adj.L.obj Y) (adj.L.obj Z)))
                (A.tHom (catA.id (adj.R.obj (adj.L.obj X))) (M.mu (adj.L.obj Y) (adj.L.obj Z))))
              (catA.comp (A.assoc (adj.R.obj (adj.L.obj X)) (adj.R.obj (adj.L.obj Y)) (adj.R.obj (adj.L.obj Z)))
                (A.tHom (A.tHom (adj.unit X) (adj.unit Y)) (adj.unit Z))) := by
            rw [M.mu_assoc, catA.comp_assoc (M.mu _ _), catA.comp_assoc (A.tHom _ _), ← catA.comp_assoc (M.mu _ _)]
      _ = catA.comp
              (catA.comp (M.mu (adj.L.obj X) (B.tObj (adj.L.obj Y) (adj.L.obj Z)))
                (catA.comp (A.tHom (catA.id (adj.R.obj (adj.L.obj X))) (M.mu (adj.L.obj Y) (adj.L.obj Z)))
                  (A.tHom (adj.unit X) (A.tHom (adj.unit Y) (adj.unit Z)))))
              (A.assoc X Y Z) := by
            rw [A.assoc_nat, ← catA.comp_assoc (catA.comp _ _), catA.comp_assoc (M.mu _ _)]
      _ = _ := by rw [← hR, catA.comp_assoc]
  delta_lunit := by
    intro X
    apply homToR_inj adj
    rw [homToR_comp_right, homToR_comp_right, homToR_homToL]
    have h1 :
        catA.comp (adj.R.map (B.tHom (homToL adj M.eta0) (catB.id (adj.L.obj X))))
          (catA.comp (M.mu (adj.L.obj A.unit) (adj.L.obj X))
            (A.tHom (adj.unit A.unit) (adj.unit X))) =
        catA.comp (catA.comp (M.mu B.unit (adj.L.obj X))
            (A.tHom M.eta0 (catA.id (adj.R.obj (adj.L.obj X)))))
          (A.tHom (catA.id A.unit) (adj.unit X)) := by
      rw [← catA.comp_assoc, M.mu_nat, catA.comp_assoc, ← A.tHom_comp, adj.R.map_id, catA.id_comp]
      change catA.comp (M.mu _ _) (A.tHom (homToR adj (homToL adj M.eta0)) _) = _
      rw [homToR_homToL, catA.comp_assoc, ← A.tHom_comp, catA.comp_id, catA.id_comp]
    rw [h1, ← catA.comp_assoc, M.mu_lunit, A.lunit_nat]
    dsimp only [homToR]
    rw [adj.unit_nat]
  delta_runit := by
    intro X
    apply homToR_inj adj
    rw [homToR_comp_right, homToR_comp_right, homToR_homToL]
    have h1 :
        catA.comp (adj.R.map (B.tHom (catB.id (adj.L.obj X)) (homToL adj M.eta0)))
          (catA.comp (M.mu (adj.L.obj X) (adj.L.obj A.unit))
            (A.tHom (adj.unit X) (adj.unit A.unit))) =
        catA.comp (catA.comp (M.mu (adj.L.obj X) B.unit)
            (A.tHom (catA.id (adj.R.obj (adj.L.obj X))) M.eta0))
          (A.tHom (adj.unit X) (catA.id A.unit)) := by
      rw [← catA.comp_assoc, M.mu_nat, catA.comp_assoc, ← A.tHom_comp, adj.R.map_id, catA.id_comp]
      change catA.comp (M.mu _ _) (A.tHom _ (homToR adj (homToL adj M.eta0))) = _
      rw [homToR_homToL, catA.comp_assoc, ← A.tHom_comp, catA.comp_id, catA.id_comp]
    rw [h1, ← catA.comp_assoc, M.mu_runit, A.runit_nat]
    dsimp only [homToR]
    rw [adj.unit_nat]
  delta_braid := by
    intro X Y
    apply homToR_inj adj
    rw [homToR_comp_right, homToR_comp_left, homToR_homToL, homToR_homToL,
        ← catA.comp_assoc, M.mu_braid, catA.comp_assoc, A.braid_nat, ← catA.comp_assoc]

private def opmonToLax {catA catB : Cat} (A : SymMonCat catA) (B : SymMonCat catB)
    (adj : Adjunction catA catB) (D : OpmonSymMon A B adj.L) :
    LaxSymMon A B adj.R where
  mu := fun X Y =>
    homToR adj (catB.comp (B.tHom (adj.counit X) (adj.counit Y)) (D.delta (adj.R.obj X) (adj.R.obj Y)))
  eta0 := homToR adj D.eps0
  mu_nat := by
    intro X X' Y Y' f g
    apply homToL_inj adj
    rw [homToL_comp_right, homToL_comp_left, homToL_homToR, homToL_homToR,
        catB.comp_assoc, ← D.delta_nat, ← catB.comp_assoc, ← catB.comp_assoc,
        ← B.tHom_comp, ← B.tHom_comp, adj.counit_nat, adj.counit_nat]
  mu_assoc := by
    intro X Y Z
    apply homToL_inj adj
    rw [homToL_comp_right, homToL_comp_left, homToL_homToR,
        homToL_comp_left, homToL_homToR, adj.L.map_comp, ← catB.comp_assoc]
    have hL :
        catB.comp
          (catB.comp (B.tHom (adj.counit (B.tObj X Y)) (adj.counit Z))
            (D.delta (adj.R.obj (B.tObj X Y)) (adj.R.obj Z)))
          (adj.L.map (A.tHom
            (homToR adj (catB.comp (B.tHom (adj.counit X) (adj.counit Y))
              (D.delta (adj.R.obj X) (adj.R.obj Y))))
            (catA.id (adj.R.obj Z)))) =
        catB.comp (B.tHom (B.tHom (adj.counit X) (adj.counit Y)) (adj.counit Z))
          (catB.comp (B.tHom (D.delta (adj.R.obj X) (adj.R.obj Y)) (catB.id (adj.L.obj (adj.R.obj Z))))
            (D.delta (A.tObj (adj.R.obj X) (adj.R.obj Y)) (adj.R.obj Z))) := by
      rw [catB.comp_assoc, ← D.delta_nat, ← catB.comp_assoc, ← B.tHom_comp, adj.L.map_id, catB.comp_id]
      change catB.comp (B.tHom (homToL adj (homToR adj _)) _) _ = _
      rw [homToL_homToR, ← catB.comp_id (adj.counit Z), B.tHom_comp, catB.comp_assoc, catB.comp_id]
    have hR :
        catB.comp
          (catB.comp (B.tHom (adj.counit X) (adj.counit (B.tObj Y Z)))
            (D.delta (adj.R.obj X) (adj.R.obj (B.tObj Y Z))))
          (adj.L.map (A.tHom (catA.id (adj.R.obj X))
            (homToR adj (catB.comp (B.tHom (adj.counit Y) (adj.counit Z))
              (D.delta (adj.R.obj Y) (adj.R.obj Z)))))) =
        catB.comp (B.tHom (adj.counit X) (B.tHom (adj.counit Y) (adj.counit Z)))
          (catB.comp (B.tHom (catB.id (adj.L.obj (adj.R.obj X))) (D.delta (adj.R.obj Y) (adj.R.obj Z)))
            (D.delta (adj.R.obj X) (A.tObj (adj.R.obj Y) (adj.R.obj Z)))) := by
      rw [catB.comp_assoc, ← D.delta_nat, ← catB.comp_assoc, ← B.tHom_comp, adj.L.map_id, catB.comp_id]
      change catB.comp (B.tHom _ (homToL adj (homToR adj _))) _ = _
      rw [homToL_homToR, ← catB.comp_id (adj.counit X), B.tHom_comp, catB.comp_assoc, catB.comp_id]
    rw [catB.comp_assoc (B.assoc X Y Z), hL, ← catB.comp_assoc (catB.comp _ _), hR,
        ← catB.comp_assoc (B.assoc X Y Z), B.assoc_nat, catB.comp_assoc, D.delta_assoc,
        ← catB.comp_assoc (B.tHom _ (D.delta _ _)), ← catB.comp_assoc (B.tHom (adj.counit X) _)]
  mu_lunit := by
    intro X
    apply homToL_inj adj
    rw [homToL_comp_right, homToL_comp_left, homToL_homToR]
    have h1 :
        catB.comp
          (catB.comp (B.tHom (adj.counit B.unit) (adj.counit X))
            (D.delta (adj.R.obj B.unit) (adj.R.obj X)))
          (adj.L.map (A.tHom (homToR adj D.eps0) (catA.id (adj.R.obj X)))) =
        catB.comp (B.tHom (catB.id B.unit) (adj.counit X))
          (catB.comp (B.tHom D.eps0 (catB.id (adj.L.obj (adj.R.obj X))))
            (D.delta A.unit (adj.R.obj X))) := by
      rw [catB.comp_assoc, ← D.delta_nat, ← catB.comp_assoc, ← B.tHom_comp, adj.L.map_id, catB.comp_id]
      change catB.comp (B.tHom (homToL adj (homToR adj D.eps0)) _) _ = _
      rw [homToL_homToR, ← catB.id_comp D.eps0, ← catB.comp_id (adj.counit X), B.tHom_comp,
          catB.comp_assoc, catB.id_comp, catB.comp_id]
    rw [h1, ← catB.comp_assoc, B.lunit_nat, catB.comp_assoc, D.delta_lunit]
    rfl
  mu_runit := by
    intro X
    apply homToL_inj adj
    rw [homToL_comp_right, homToL_comp_left, homToL_homToR]
    have h1 :
        catB.comp
          (catB.comp (B.tHom (adj.counit X) (adj.counit B.unit))
            (D.delta (adj.R.obj X) (adj.R.obj B.unit)))
          (adj.L.map (A.tHom (catA.id (adj.R.obj X)) (homToR adj D.eps0))) =
        catB.comp (B.tHom (adj.counit X) (catB.id B.unit))
          (catB.comp (B.tHom (catB.id (adj.L.obj (adj.R.obj X))) D.eps0)
            (D.delta (adj.R.obj X) A.unit)) := by
      rw [catB.comp_assoc, ← D.delta_nat, ← catB.comp_assoc, ← B.tHom_comp, adj.L.map_id, catB.comp_id]
      change catB.comp (B.tHom _ (homToL adj (homToR adj D.eps0))) _ = _
      rw [homToL_homToR, ← catB.id_comp D.eps0, ← catB.comp_id (adj.counit X), B.tHom_comp,
          catB.comp_assoc, catB.id_comp, catB.comp_id]
    rw [h1, ← catB.comp_assoc, B.runit_nat, catB.comp_assoc, D.delta_runit]
    rfl
  mu_braid := by
    intro X Y
    apply homToL_inj adj
    rw [homToL_comp_right, homToL_comp_left, homToL_homToR, homToL_homToR,
        ← catB.comp_assoc, B.braid_nat, catB.comp_assoc, D.delta_braid, ← catB.comp_assoc]

private def doctrinalEquiv {catA catB : Cat} (A : SymMonCat catA) (B : SymMonCat catB)
    (adj : Adjunction catA catB) :
    LaxSymMon A B adj.R ≃ OpmonSymMon A B adj.L where
  toFun := laxToOpmon A B adj
  invFun := opmonToLax A B adj
  left_inv := by
    intro M
    apply laxSymMon_ext
    · intro X Y
      dsimp only [opmonToLax, laxToOpmon]
      rw [homToR_comp_right, homToR_homToL, ← catA.comp_assoc, M.mu_nat,
          catA.comp_assoc, ← A.tHom_comp, adj.right_tri, adj.right_tri,
          A.tHom_id, catA.comp_id]
    · dsimp only [opmonToLax, laxToOpmon]
      exact homToR_homToL adj M.eta0
  right_inv := by
    intro D
    apply opmonSymMon_ext
    · intro X Y
      dsimp only [opmonToLax, laxToOpmon]
      rw [homToL_comp_left, homToL_homToR, catB.comp_assoc, ← D.delta_nat,
          ← catB.comp_assoc, ← B.tHom_comp, adj.left_tri, adj.left_tri,
          B.tHom_id, catB.id_comp]
    · dsimp only [opmonToLax, laxToOpmon]
      exact homToL_homToR adj D.eps0

/-! ### 3. Part (2): Universal Bialgebra Lift from Cartesian Source -/

private def cocomonLiftOfOpmon {catA catB : Cat} (A : CartSymMonCat catA)
    (B : SymMonCat catB) (L : Functor catA catB) (D : OpmonSymMon A.sm B L) :
    CocomonLift B L where
  str := fun X =>
    { comul := catB.comp (D.delta X X) (L.map (A.diag X))
      counit := catB.comp D.eps0 (L.map (A.term X))
      coassoc := by
        have hid : B.tHom (L.map (A.diag X)) (catB.id (L.obj X)) =
            B.tHom (L.map (A.diag X)) (L.map (catA.id X)) := by rw [L.map_id]
        have hid' : B.tHom (catB.id (L.obj X)) (L.map (A.diag X)) =
            B.tHom (L.map (catA.id X)) (L.map (A.diag X)) := by rw [L.map_id]
        have h1 :
            catB.comp (B.tHom (catB.comp (D.delta X X) (L.map (A.diag X))) (catB.id (L.obj X)))
              (catB.comp (D.delta X X) (L.map (A.diag X))) =
            catB.comp (catB.comp (B.tHom (D.delta X X) (catB.id (L.obj X))) (D.delta (A.sm.tObj X X) X))
              (L.map (catA.comp (A.sm.tHom (A.diag X) (catA.id X)) (A.diag X))) := by
          rw [← catB.id_comp (catB.id (L.obj X)), B.tHom_comp,
              catB.comp_assoc, ← catB.comp_assoc (B.tHom (L.map (A.diag X)) _),
              hid, D.delta_nat, catB.comp_assoc, ← L.map_comp, ← catB.comp_assoc, catB.id_comp]
        have h2 :
            catB.comp (B.tHom (catB.id (L.obj X)) (catB.comp (D.delta X X) (L.map (A.diag X))))
              (catB.comp (D.delta X X) (L.map (A.diag X))) =
            catB.comp (catB.comp (B.tHom (catB.id (L.obj X)) (D.delta X X)) (D.delta X (A.sm.tObj X X)))
              (L.map (catA.comp (A.sm.tHom (catA.id X) (A.diag X)) (A.diag X))) := by
          rw [← catB.id_comp (catB.id (L.obj X)), B.tHom_comp,
              catB.comp_assoc, ← catB.comp_assoc (B.tHom _ (L.map (A.diag X))),
              hid', D.delta_nat, catB.comp_assoc, ← L.map_comp, ← catB.comp_assoc, catB.id_comp]
        rw [h1, h2, ← catB.comp_assoc, D.delta_assoc,
            catB.comp_assoc (B.tHom (catB.id (L.obj X)) (D.delta X X)),
            catB.comp_assoc (D.delta X (A.sm.tObj X X)),
            ← L.map_comp, A.diag_coassoc, ← catB.comp_assoc]
      counit_left := by
        have hid : B.tHom (L.map (A.term X)) (catB.id (L.obj X)) =
            B.tHom (L.map (A.term X)) (L.map (catA.id X)) := by rw [L.map_id]
        calc
          catB.comp (B.lunit (L.obj X))
              (catB.comp (B.tHom (catB.comp D.eps0 (L.map (A.term X))) (catB.id (L.obj X)))
                (catB.comp (D.delta X X) (L.map (A.diag X))))
              = catB.comp (B.lunit (L.obj X))
                  (catB.comp (B.tHom D.eps0 (catB.id (L.obj X)))
                    (catB.comp (B.tHom (L.map (A.term X)) (L.map (catA.id X)))
                      (catB.comp (D.delta X X) (L.map (A.diag X))))) := by
                rw [← catB.id_comp (catB.id (L.obj X)), B.tHom_comp, catB.comp_assoc, hid, catB.id_comp]
          _ = catB.comp (catB.comp (B.lunit (L.obj X))
                  (catB.comp (B.tHom D.eps0 (catB.id (L.obj X))) (D.delta A.sm.unit X)))
                (L.map (catA.comp (A.sm.tHom (A.term X) (catA.id X)) (A.diag X))) := by
                rw [← catB.comp_assoc (B.tHom (L.map (A.term X)) _), D.delta_nat,
                    catB.comp_assoc (D.delta A.sm.unit X), ← L.map_comp,
                    ← catB.comp_assoc (B.tHom D.eps0 _), ← catB.comp_assoc (B.lunit _)]
          _ = L.map (catA.id X) := by
                rw [D.delta_lunit, ← L.map_comp, A.diag_counit_left]
          _ = catB.id (L.obj X) := L.map_id X
      counit_right := by
        have hid : B.tHom (catB.id (L.obj X)) (L.map (A.term X)) =
            B.tHom (L.map (catA.id X)) (L.map (A.term X)) := by rw [L.map_id]
        calc
          catB.comp (B.runit (L.obj X))
              (catB.comp (B.tHom (catB.id (L.obj X)) (catB.comp D.eps0 (L.map (A.term X))))
                (catB.comp (D.delta X X) (L.map (A.diag X))))
              = catB.comp (B.runit (L.obj X))
                  (catB.comp (B.tHom (catB.id (L.obj X)) D.eps0)
                    (catB.comp (B.tHom (L.map (catA.id X)) (L.map (A.term X)))
                      (catB.comp (D.delta X X) (L.map (A.diag X))))) := by
                rw [← catB.id_comp (catB.id (L.obj X)), B.tHom_comp, catB.comp_assoc, hid, catB.id_comp]
          _ = catB.comp (catB.comp (B.runit (L.obj X))
                  (catB.comp (B.tHom (catB.id (L.obj X)) D.eps0) (D.delta X A.sm.unit)))
                (L.map (catA.comp (A.sm.tHom (catA.id X) (A.term X)) (A.diag X))) := by
                rw [← catB.comp_assoc (B.tHom (L.map (catA.id X)) _), D.delta_nat,
                    catB.comp_assoc (D.delta X A.sm.unit), ← L.map_comp,
                    ← catB.comp_assoc (B.tHom _ D.eps0), ← catB.comp_assoc (B.runit _)]
          _ = L.map (catA.id X) := by
                rw [D.delta_runit, ← L.map_comp, A.diag_counit_right]
          _ = catB.id (L.obj X) := L.map_id X
      cocomm := by
        rw [← catB.comp_assoc, D.delta_braid, catB.comp_assoc, ← L.map_comp, A.diag_cocomm] }
  comul_nat := by
    intro X X' f
    rw [← catB.comp_assoc, D.delta_nat, catB.comp_assoc, ← L.map_comp,
        A.diag_nat, L.map_comp, ← catB.comp_assoc]
  counit_nat := by
    intro X X' f
    rw [catB.comp_assoc, ← L.map_comp, A.term_nat]

/-! ### 4. Part (3a): Lie Bracket and Multiplicative Preservation under Commuting Homomorphisms -/

private theorem ring_add_zero (A : AssocRing) (a : A.R) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ring_neg_add_cancel_left (A : AssocRing) (a : A.R) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ring_neg_uniq (A : AssocRing) {a b : A.R} (h : A.add a b = A.zero) :
    b = A.neg a := by
  calc
    b = A.add A.zero b := (A.zero_add b).symm
    _ = A.add (A.add (A.neg a) a) b := by rw [ring_neg_add_cancel_left]
    _ = A.add (A.neg a) (A.add a b) := A.add_assoc _ _ _
    _ = A.add (A.neg a) A.zero := by rw [h]
    _ = A.neg a := ring_add_zero A _

private theorem ring_neg_add (A : AssocRing) (a b : A.R) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ring_neg_uniq
  calc
    A.add (A.add a b) (A.add (A.neg a) (A.neg b))
        = A.add a (A.add b (A.add (A.neg a) (A.neg b))) := A.add_assoc _ _ _
    _ = A.add a (A.add (A.neg a) (A.add b (A.neg b))) := by
          rw [← A.add_assoc b (A.neg a), A.add_comm b (A.neg a), A.add_assoc]
    _ = A.add a (A.add (A.neg a) A.zero) := by rw [A.add_neg]
    _ = A.add a (A.neg a) := by rw [ring_add_zero]
    _ = A.zero := A.add_neg a

private theorem ring_map_neg {A B : AssocRing} (f : AssocRingHom A B) (a : A.R) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ring_neg_uniq
  rw [← f.map_add, A.add_neg, f.map_zero]

private theorem ring_cancel_add (A : AssocRing) (x y k : A.R) :
    A.add (A.add x k) (A.neg (A.add y k)) = A.add x (A.neg y) := by
  rw [ring_neg_add, A.add_assoc, ← A.add_assoc k (A.neg y) (A.neg k),
      A.add_comm k (A.neg y), A.add_assoc (A.neg y) k (A.neg k),
      A.add_neg, ring_add_zero]

private theorem commuting_homs_lie_and_mon
    (B C E : AssocRing) (i₁ : AssocRingHom B E) (i₂ : AssocRingHom C E)
    (hcomm : ∀ (b : B.R) (c : C.R),
      E.mul (i₁.toFun b) (i₂.toFun c) = E.mul (i₂.toFun c) (i₁.toFun b)) :
    (∀ (b₁ b₂ : B.R) (c₁ c₂ : C.R),
      lieBracket E (E.add (i₁.toFun b₁) (i₂.toFun c₁)) (E.add (i₁.toFun b₂) (i₂.toFun c₂)) =
        E.add (i₁.toFun (lieBracket B b₁ b₂)) (i₂.toFun (lieBracket C c₁ c₂))) ∧
    (∀ (b₁ b₂ : B.R) (c₁ c₂ : C.R),
      E.mul (E.mul (i₁.toFun b₁) (i₂.toFun c₁)) (E.mul (i₁.toFun b₂) (i₂.toFun c₂)) =
        E.mul (i₁.toFun (B.mul b₁ b₂)) (i₂.toFun (C.mul c₁ c₂))) := by
  constructor
  · intro b₁ b₂ c₁ c₂
    dsimp only [lieBracket]
    have hmul1 :
        E.mul (E.add (i₁.toFun b₁) (i₂.toFun c₁)) (E.add (i₁.toFun b₂) (i₂.toFun c₂)) =
        E.add (E.add (E.mul (i₁.toFun b₁) (i₁.toFun b₂)) (E.mul (i₂.toFun c₁) (i₂.toFun c₂)))
              (E.add (E.mul (i₁.toFun b₁) (i₂.toFun c₂)) (E.mul (i₂.toFun c₁) (i₁.toFun b₂))) := by
      rw [E.right_distrib, E.left_distrib, E.left_distrib]
      calc
        E.add (E.add (E.mul (i₁.toFun b₁) (i₁.toFun b₂)) (E.mul (i₁.toFun b₁) (i₂.toFun c₂)))
              (E.add (E.mul (i₂.toFun c₁) (i₁.toFun b₂)) (E.mul (i₂.toFun c₁) (i₂.toFun c₂)))
            = E.add (E.mul (i₁.toFun b₁) (i₁.toFun b₂))
                (E.add (E.mul (i₁.toFun b₁) (i₂.toFun c₂))
                  (E.add (E.mul (i₂.toFun c₁) (i₁.toFun b₂)) (E.mul (i₂.toFun c₁) (i₂.toFun c₂)))) :=
                E.add_assoc _ _ _
        _ = E.add (E.mul (i₁.toFun b₁) (i₁.toFun b₂))
                (E.add (E.mul (i₂.toFun c₁) (i₂.toFun c₂))
                  (E.add (E.mul (i₁.toFun b₁) (i₂.toFun c₂)) (E.mul (i₂.toFun c₁) (i₁.toFun b₂)))) := by
              rw [E.add_comm (E.mul (i₂.toFun c₁) (i₁.toFun b₂)) (E.mul (i₂.toFun c₁) (i₂.toFun c₂)),
                  ← E.add_assoc (E.mul (i₁.toFun b₁) (i₂.toFun c₂)),
                  E.add_comm (E.mul (i₁.toFun b₁) (i₂.toFun c₂)) (E.mul (i₂.toFun c₁) (i₂.toFun c₂)),
                  E.add_assoc]
        _ = _ := (E.add_assoc _ _ _).symm
    have hmul2 :
        E.mul (E.add (i₁.toFun b₂) (i₂.toFun c₂)) (E.add (i₁.toFun b₁) (i₂.toFun c₁)) =
        E.add (E.add (E.mul (i₁.toFun b₂) (i₁.toFun b₁)) (E.mul (i₂.toFun c₂) (i₂.toFun c₁)))
              (E.add (E.mul (i₁.toFun b₁) (i₂.toFun c₂)) (E.mul (i₂.toFun c₁) (i₁.toFun b₂))) := by
      rw [E.right_distrib, E.left_distrib, E.left_distrib,
          ← hcomm b₁ c₂, hcomm b₂ c₁]
      calc
        E.add (E.add (E.mul (i₁.toFun b₂) (i₁.toFun b₁)) (E.mul (i₂.toFun c₁) (i₁.toFun b₂)))
              (E.add (E.mul (i₁.toFun b₁) (i₂.toFun c₂)) (E.mul (i₂.toFun c₂) (i₂.toFun c₁)))
            = E.add (E.mul (i₁.toFun b₂) (i₁.toFun b₁))
                (E.add (E.mul (i₂.toFun c₁) (i₁.toFun b₂))
                  (E.add (E.mul (i₁.toFun b₁) (i₂.toFun c₂)) (E.mul (i₂.toFun c₂) (i₂.toFun c₁)))) :=
                E.add_assoc _ _ _
        _ = E.add (E.mul (i₁.toFun b₂) (i₁.toFun b₁))
                (E.add (E.mul (i₂.toFun c₂) (i₂.toFun c₁))
                  (E.add (E.mul (i₁.toFun b₁) (i₂.toFun c₂)) (E.mul (i₂.toFun c₁) (i₁.toFun b₂)))) := by
              rw [E.add_comm (E.mul (i₁.toFun b₁) (i₂.toFun c₂)) (E.mul (i₂.toFun c₂) (i₂.toFun c₁)),
                  ← E.add_assoc (E.mul (i₂.toFun c₁) (i₁.toFun b₂)),
                  E.add_comm (E.mul (i₂.toFun c₁) (i₁.toFun b₂)) (E.mul (i₂.toFun c₂) (i₂.toFun c₁)),
                  E.add_assoc,
                  E.add_comm (E.mul (i₂.toFun c₁) (i₁.toFun b₂)) (E.mul (i₁.toFun b₁) (i₂.toFun c₂))]
        _ = _ := (E.add_assoc _ _ _).symm
    rw [hmul1, hmul2, ring_cancel_add, ring_neg_add,
        i₁.map_add, i₂.map_add, ring_map_neg i₁, ring_map_neg i₂,
        i₁.map_mul, i₁.map_mul, i₂.map_mul, i₂.map_mul]
    calc
      E.add (E.add (E.mul (i₁.toFun b₁) (i₁.toFun b₂)) (E.mul (i₂.toFun c₁) (i₂.toFun c₂)))
            (E.add (E.neg (E.mul (i₁.toFun b₂) (i₁.toFun b₁))) (E.neg (E.mul (i₂.toFun c₂) (i₂.toFun c₁))))
          = E.add (E.mul (i₁.toFun b₁) (i₁.toFun b₂))
              (E.add (E.mul (i₂.toFun c₁) (i₂.toFun c₂))
                (E.add (E.neg (E.mul (i₁.toFun b₂) (i₁.toFun b₁))) (E.neg (E.mul (i₂.toFun c₂) (i₂.toFun c₁))))) :=
              E.add_assoc _ _ _
      _ = E.add (E.mul (i₁.toFun b₁) (i₁.toFun b₂))
              (E.add (E.neg (E.mul (i₁.toFun b₂) (i₁.toFun b₁)))
                (E.add (E.mul (i₂.toFun c₁) (i₂.toFun c₂)) (E.neg (E.mul (i₂.toFun c₂) (i₂.toFun c₁))))) := by
            rw [← E.add_assoc (E.mul (i₂.toFun c₁) (i₂.toFun c₂)),
                E.add_comm (E.mul (i₂.toFun c₁) (i₂.toFun c₂)) (E.neg (E.mul (i₁.toFun b₂) (i₁.toFun b₁))),
                E.add_assoc]
      _ = _ := (E.add_assoc _ _ _).symm
  · intro b₁ b₂ c₁ c₂
    rw [i₁.map_mul, i₂.map_mul, E.mul_assoc, ← E.mul_assoc (i₂.toFun c₁),
        ← hcomm b₂ c₁, E.mul_assoc (i₁.toFun b₂), ← E.mul_assoc]

/-! ### 5. Part (3b): Concrete End-to-End Doctrinal Lift `List : Set ⇄ Mon : U` -/

private theorem monHom_ext {M N : MonObj} {f g : MonHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

private def setCartSM : CartSymMonCat setCat where
  sm :=
    { tObj := Prod
      tHom := fun f g p => (f p.1, g p.2)
      tHom_id := fun _ _ => rfl
      tHom_comp := fun _ _ _ _ => rfl
      unit := Unit
      assoc := fun _ _ _ p => (p.1.1, (p.1.2, p.2))
      assoc_nat := fun _ _ _ => rfl
      lunit := fun _ p => p.2
      lunit_nat := fun _ => rfl
      runit := fun _ p => p.1
      runit_nat := fun _ => rfl
      braid := fun _ _ p => (p.2, p.1)
      braid_nat := fun _ _ => rfl }
  diag := fun _ x => (x, x)
  term := fun _ _ => ()
  diag_nat := fun _ => rfl
  term_nat := fun _ => rfl
  diag_coassoc := fun _ => rfl
  diag_counit_left := fun _ => rfl
  diag_counit_right := fun _ => rfl
  diag_cocomm := fun _ => rfl

private def monProd (M N : MonObj) : MonObj where
  X := M.X × N.X
  one := (M.one, N.one)
  mul := fun p q => (M.mul p.1 q.1, N.mul p.2 q.2)
  mul_assoc := fun _ _ _ => Prod.ext (M.mul_assoc _ _ _) (N.mul_assoc _ _ _)
  one_mul := fun _ => Prod.ext (M.one_mul _) (N.one_mul _)
  mul_one := fun _ => Prod.ext (M.mul_one _) (N.mul_one _)

private def monUnit : MonObj where
  X := Unit
  one := ()
  mul := fun _ _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun ⟨⟩ => rfl
  mul_one := fun ⟨⟩ => rfl

private def monSM : SymMonCat monCat where
  tObj := monProd
  tHom := fun f g =>
    ⟨fun p => (f.toFun p.1, g.toFun p.2),
     Prod.ext f.map_one g.map_one,
     fun p q => Prod.ext (f.map_mul p.1 q.1) (g.map_mul p.2 q.2)⟩
  tHom_id := fun _ _ => monHom_ext (fun _ => rfl)
  tHom_comp := fun _ _ _ _ => monHom_ext (fun _ => rfl)
  unit := monUnit
  assoc := fun _ _ _ => ⟨fun p => (p.1.1, (p.1.2, p.2)), rfl, fun _ _ => rfl⟩
  assoc_nat := fun _ _ _ => monHom_ext (fun _ => rfl)
  lunit := fun _ => ⟨fun p => p.2, rfl, fun _ _ => rfl⟩
  lunit_nat := fun _ => monHom_ext (fun _ => rfl)
  runit := fun _ => ⟨fun p => p.1, rfl, fun _ _ => rfl⟩
  runit_nat := fun _ => monHom_ext (fun _ => rfl)
  braid := fun _ _ => ⟨fun p => (p.2, p.1), rfl, fun _ _ => rfl⟩
  braid_nat := fun _ _ => monHom_ext (fun _ => rfl)

private def freeMonObj (X : Type) : MonObj where
  X := List X
  one := []
  mul := List.append
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

private theorem list_map_id_aux {X : Type} (l : List X) : List.map id l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem list_map_comp_aux {A B C : Type} (g : B → C) (f : A → B) (l : List A) :
    List.map (fun x => g (f x)) l = List.map g (List.map f l) := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (g (f x))) ih

private def freeMonFunctor : Functor setCat monCat where
  obj := freeMonObj
  map := fun f => ⟨List.map f, rfl, fun _ _ => List.map_append⟩
  map_id := fun _ => monHom_ext list_map_id_aux
  map_comp := fun g f => monHom_ext (list_map_comp_aux g f)

private def forgetMonFunctor : Functor monCat setCat where
  obj := fun M => M.X
  map := fun f => f.toFun
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def listEval (M : MonObj) : List M.X → M.X
  | [] => M.one
  | x :: xs => M.mul x (listEval M xs)

private theorem listEval_append (M : MonObj) (l₁ l₂ : List M.X) :
    listEval M (l₁ ++ l₂) = M.mul (listEval M l₁) (listEval M l₂) := by
  induction l₁ with
  | nil => exact (M.one_mul (listEval M l₂)).symm
  | cons x xs ih =>
    change M.mul x (listEval M (xs ++ l₂)) = M.mul (M.mul x (listEval M xs)) (listEval M l₂)
    rw [ih, M.mul_assoc]

private theorem listEval_map {M N : MonObj} (f : MonHom M N) (l : List M.X) :
    f.toFun (listEval M l) = listEval N (List.map f.toFun l) := by
  induction l with
  | nil => exact f.map_one
  | cons x xs ih =>
    change f.toFun (M.mul x (listEval M xs)) = N.mul (f.toFun x) (listEval N (List.map f.toFun xs))
    rw [f.map_mul, ih]

private theorem listEval_single_map {X : Type} (l : List X) :
    listEval (freeMonObj X) (List.map (fun x => [x]) l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change List.append [x] (listEval (freeMonObj X) (List.map (fun x => [x]) xs)) = x :: xs
    rw [ih]
    rfl

private def freeMonAdj : Adjunction setCat monCat where
  L := freeMonFunctor
  R := forgetMonFunctor
  unit := fun _ x => [x]
  counit := fun M => ⟨listEval M, rfl, listEval_append M⟩
  unit_nat := fun _ => rfl
  counit_nat := fun g => monHom_ext (listEval_map g)
  left_tri := fun _ => monHom_ext listEval_single_map
  right_tri := fun M => funext (fun x => M.mul_one x)

private def forgetLax : LaxSymMon setCartSM.sm monSM freeMonAdj.R where
  mu := fun _ _ => id
  eta0 := id
  mu_nat := fun _ _ => rfl
  mu_assoc := fun _ _ _ => rfl
  mu_lunit := fun _ => rfl
  mu_runit := fun _ => rfl
  mu_braid := fun _ _ => rfl

/-! ### 6. Part (4): Sharp Negative Obstruction for `M₂(𝔽₂)` -/

private theorem mat2F2_no_aug : IsEmpty (AssocRingHom ringMat2F2 ringF2) := by
  refine ⟨fun f => ?_⟩
  let e12 : ringMat2F2.R := ⟨false, true, false, false⟩
  let e21 : ringMat2F2.R := ⟨false, false, true, false⟩
  have hId : ringMat2F2.add (ringMat2F2.mul e12 e21) (ringMat2F2.mul e21 e12) = ringMat2F2.one := rfl
  have hf := congrArg f.toFun hId
  rw [f.map_add, f.map_mul, f.map_mul, f.map_one] at hf
  change xor (and (f.toFun e12) (f.toFun e21)) (and (f.toFun e21) (f.toFun e12)) = true at hf
  cases h1 : f.toFun e12 <;> cases h2 : f.toFun e21 <;> rw [h1, h2] at hf <;> exact Bool.noConfusion hf

end OMA.P_mo_296505

/-! ### Final Solution Binding -/

theorem OMA.solution : type_of% @OMA.S_mo_296505.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro catA catB A B adj
    exact ⟨OMA.P_mo_296505.doctrinalEquiv A B adj⟩
  · intro catA catB A B adj
    refine ⟨?_, ?_⟩
    · intro M
      exact ⟨OMA.P_mo_296505.cocomonLiftOfOpmon A B adj.L (OMA.P_mo_296505.laxToOpmon A.sm B adj M)⟩
    · intro lift X
      exact ⟨⟨(lift.str X).counit⟩, ⟨OMA.P_mo_296505.homToR adj (lift.str X).counit⟩⟩
  · intro B C E i₁ i₂ hcomm
    exact OMA.P_mo_296505.commuting_homs_lie_and_mon B C E i₁ i₂ hcomm
  · exact ⟨OMA.P_mo_296505.setCartSM, OMA.P_mo_296505.monSM, OMA.P_mo_296505.freeMonAdj,
      fun _ => rfl,
      ⟨OMA.P_mo_296505.forgetLax⟩,
      ⟨OMA.P_mo_296505.cocomonLiftOfOpmon OMA.P_mo_296505.setCartSM OMA.P_mo_296505.monSM
        OMA.P_mo_296505.freeMonAdj.L
        (OMA.P_mo_296505.laxToOpmon OMA.P_mo_296505.setCartSM.sm OMA.P_mo_296505.monSM
          OMA.P_mo_296505.freeMonAdj OMA.P_mo_296505.forgetLax)⟩⟩
  · exact ⟨fun h => Bool.noConfusion (congrArg OMA.S_mo_296505.Mat2F2.a11 h),
      OMA.P_mo_296505.mat2F2_no_aug⟩
