import OMAStatements.S_mo_504502

namespace OMA.P_mo_504502

open OMA.S_mo_504502

universe u

/-! ### Part 1: Doctrinal lax monoidal structure, self-enrichment, transfer, and equivalence -/

private theorem iso_hom_cancel_left {C : Cat.{u}} {X Y Z : C.Obj}
    (i : Iso C X Y) {f g : C.Hom Y Z} (h : C.comp i.hom f = C.comp i.hom g) : f = g := by
  have h1 := congrArg (C.comp i.inv) h
  rw [← C.comp_assoc, ← C.comp_assoc, i.inv_hom_id, C.id_comp, C.id_comp] at h1
  exact h1

private theorem iso_hom_cancel_right {C : Cat.{u}} {X Y Z : C.Obj}
    (i : Iso C Y Z) {f g : C.Hom X Y} (h : C.comp f i.hom = C.comp g i.hom) : f = g := by
  have h1 := congrArg (fun k => C.comp k i.inv) h
  rw [C.comp_assoc, C.comp_assoc, i.hom_inv_id, C.comp_id, C.comp_id] at h1
  exact h1

private theorem tensor_comp_id {W : MonoidalCat.{u}} {X₁ X₂ X₃ Y : W.Obj}
    (f : W.Hom X₁ X₂) (g : W.Hom X₂ X₃) :
    W.tensorHom (W.comp f g) (W.id Y) = W.comp (W.tensorHom f (W.id Y)) (W.tensorHom g (W.id Y)) := by
  rw [← W.tensor_comp, W.id_comp]

private theorem tensor_id_comp {W : MonoidalCat.{u}} {X Y₁ Y₂ Y₃ : W.Obj}
    (f : W.Hom Y₁ Y₂) (g : W.Hom Y₂ Y₃) :
    W.tensorHom (W.id X) (W.comp f g) = W.comp (W.tensorHom (W.id X) f) (W.tensorHom (W.id X) g) := by
  rw [← W.tensor_comp, W.id_comp]

private theorem tensor_left_cancel_iso {W : MonoidalCat.{u}} {X₁ X₂ Y Z : W.Obj}
    (i : Iso W.toCat X₁ X₂) {f g : W.Hom (W.tensorObj X₂ Y) Z}
    (h : W.comp (W.tensorHom i.hom (W.id Y)) f = W.comp (W.tensorHom i.hom (W.id Y)) g) : f = g := by
  have h1 := congrArg (W.comp (W.tensorHom i.inv (W.id Y))) h
  rw [← W.comp_assoc, ← W.comp_assoc, ← W.tensor_comp, i.inv_hom_id, W.id_comp, W.tensor_id,
    W.id_comp, W.id_comp] at h1
  exact h1

private theorem leftUnitor_tensor {W : MonoidalCat.{u}} (X Y : W.Obj) :
    W.comp (W.assoc W.unitObj X Y).hom (W.leftUnitor (W.tensorObj X Y)).hom =
      W.tensorHom (W.leftUnitor X).hom (W.id Y) := by
  have h0 :
      W.comp (W.tensorHom (W.assoc W.unitObj W.unitObj X).hom (W.id Y))
        (W.comp (W.assoc W.unitObj (W.tensorObj W.unitObj X) Y).hom
          (W.tensorHom (W.id W.unitObj)
            (W.comp (W.assoc W.unitObj X Y).hom (W.leftUnitor (W.tensorObj X Y)).hom))) =
      W.comp (W.tensorHom (W.assoc W.unitObj W.unitObj X).hom (W.id Y))
        (W.comp (W.assoc W.unitObj (W.tensorObj W.unitObj X) Y).hom
          (W.tensorHom (W.id W.unitObj) (W.tensorHom (W.leftUnitor X).hom (W.id Y)))) := by
    rw [tensor_id_comp, ← W.comp_assoc (W.assoc W.unitObj (W.tensorObj W.unitObj X) Y).hom,
      ← W.comp_assoc (W.tensorHom (W.assoc W.unitObj W.unitObj X).hom (W.id Y)),
      W.pentagon W.unitObj W.unitObj X Y,
      W.comp_assoc, W.triangle W.unitObj (W.tensorObj X Y),
      ← W.tensor_id X Y, ← W.assoc_nat (W.rightUnitor W.unitObj).hom (W.id X) (W.id Y)]
    rw [← W.assoc_nat (W.id W.unitObj) (W.leftUnitor X).hom (W.id Y),
      ← W.comp_assoc, ← tensor_comp_id, W.triangle W.unitObj X]
  have h1 := iso_hom_cancel_left (W.assoc W.unitObj (W.tensorObj W.unitObj X) Y)
    (tensor_left_cancel_iso (W.assoc W.unitObj W.unitObj X) h0)
  have h2 := congrArg (fun k => W.comp k (W.leftUnitor (W.tensorObj X Y)).hom) h1
  rw [W.leftUnitor_nat, W.leftUnitor_nat] at h2
  exact iso_hom_cancel_left (W.leftUnitor (W.tensorObj (W.tensorObj W.unitObj X) Y)) h2

private theorem adj_hom_unique {V W : Cat.{u}} {α : Func V W} {β : Func W V}
    (adj : Adjunction α β) {X : V.Obj} {A : W.Obj} {f₁ f₂ : V.Hom X (β.obj A)}
    (h : W.comp (α.map f₁) (adj.counit A) = W.comp (α.map f₂) (adj.counit A)) : f₁ = f₂ := by
  have eq1 : ∀ f : V.Hom X (β.obj A),
      f = V.comp (adj.unit X) (β.map (W.comp (α.map f) (adj.counit A))) := fun f => by
    rw [β.map_comp, ← V.comp_assoc, ← adj.unit_nat f, V.comp_assoc, adj.right_triangle A, V.comp_id]
  rw [eq1 f₁, eq1 f₂, h]

private theorem adj_mate_unit_map {V W : Cat.{u}} {α : Func V W} {β : Func W V}
    (adj : Adjunction α β) {X : V.Obj} {A : W.Obj} (g : W.Hom (α.obj X) A) :
    W.comp (α.map (V.comp (adj.unit X) (β.map g))) (adj.counit A) = g := by
  rw [α.map_comp, W.comp_assoc, adj.counit_nat g, ← W.comp_assoc, adj.left_triangle X, W.id_comp]

private theorem sα_mu_inv_nat {V W : MonoidalCat.{u}} {α : Func V.toCat W.toCat}
    (sα : StrongMonoidalStructure V W α) {X₁ X₂ Y₁ Y₂ : V.Obj}
    (f : V.Hom X₁ X₂) (g : V.Hom Y₁ Y₂) :
    W.comp (α.map (V.tensorHom f g)) (sα.mu X₂ Y₂).inv =
      W.comp (sα.mu X₁ Y₁).inv (W.tensorHom (α.map f) (α.map g)) := by
  apply iso_hom_cancel_left (sα.mu X₁ Y₁)
  apply iso_hom_cancel_right (sα.mu X₂ Y₂)
  rw [W.comp_assoc, W.comp_assoc, (sα.mu X₂ Y₂).inv_hom_id, W.comp_id]
  rw [← W.comp_assoc (sα.mu X₁ Y₁).hom (sα.mu X₁ Y₁).inv, (sα.mu X₁ Y₁).hom_inv_id, W.id_comp]
  exact (sα.mu_nat f g).symm

private theorem sα_mu_inv_assoc {V W : MonoidalCat.{u}} {α : Func V.toCat W.toCat}
    (sα : StrongMonoidalStructure V W α) (X Y Z : V.Obj) :
    W.comp (α.map (V.assoc X Y Z).hom)
      (W.comp (sα.mu X (V.tensorObj Y Z)).inv
        (W.tensorHom (W.id (α.obj X)) (sα.mu Y Z).inv)) =
    W.comp (sα.mu (V.tensorObj X Y) Z).inv
      (W.comp (W.tensorHom (sα.mu X Y).inv (W.id (α.obj Z)))
        (W.assoc (α.obj X) (α.obj Y) (α.obj Z)).hom) := by
  apply iso_hom_cancel_left (sα.mu (V.tensorObj X Y) Z)
  apply tensor_left_cancel_iso (sα.mu X Y)
  rw [← W.comp_assoc (sα.mu (V.tensorObj X Y) Z).hom (sα.mu (V.tensorObj X Y) Z).inv,
    (sα.mu (V.tensorObj X Y) Z).hom_inv_id, W.id_comp,
    ← W.comp_assoc (W.tensorHom (sα.mu X Y).hom (W.id (α.obj Z)))
      (W.tensorHom (sα.mu X Y).inv (W.id (α.obj Z))),
    ← tensor_comp_id, (sα.mu X Y).hom_inv_id, W.tensor_id, W.id_comp]
  rw [← W.comp_assoc (sα.mu (V.tensorObj X Y) Z).hom (α.map (V.assoc X Y Z).hom),
    ← W.comp_assoc (W.tensorHom (sα.mu X Y).hom (W.id (α.obj Z))),
    sα.mu_assoc X Y Z,
    W.comp_assoc, W.comp_assoc,
    ← W.comp_assoc (sα.mu X (V.tensorObj Y Z)).hom (sα.mu X (V.tensorObj Y Z)).inv,
    (sα.mu X (V.tensorObj Y Z)).hom_inv_id, W.id_comp,
    ← tensor_id_comp, (sα.mu Y Z).hom_inv_id, W.tensor_id, W.comp_id]

private theorem sα_mu_inv_left_unit {V W : MonoidalCat.{u}} {α : Func V.toCat W.toCat}
    (sα : StrongMonoidalStructure V W α) (X : V.Obj) :
    W.comp (sα.mu V.unitObj X).inv
      (W.comp (W.tensorHom sα.eps.inv (W.id (α.obj X))) (W.leftUnitor (α.obj X)).hom) =
    α.map (V.leftUnitor X).hom := by
  apply iso_hom_cancel_left (sα.mu V.unitObj X)
  rw [← W.comp_assoc, (sα.mu V.unitObj X).hom_inv_id, W.id_comp]
  have h := congrArg (W.comp (W.tensorHom sα.eps.inv (W.id (α.obj X)))) (sα.mu_left_unit X)
  rw [← W.comp_assoc, ← tensor_comp_id, sα.eps.inv_hom_id, W.tensor_id, W.id_comp] at h
  exact h.symm

private theorem sα_mu_inv_right_unit {V W : MonoidalCat.{u}} {α : Func V.toCat W.toCat}
    (sα : StrongMonoidalStructure V W α) (X : V.Obj) :
    W.comp (sα.mu X V.unitObj).inv
      (W.comp (W.tensorHom (W.id (α.obj X)) sα.eps.inv) (W.rightUnitor (α.obj X)).hom) =
    α.map (V.rightUnitor X).hom := by
  apply iso_hom_cancel_left (sα.mu X V.unitObj)
  rw [← W.comp_assoc, (sα.mu X V.unitObj).hom_inv_id, W.id_comp]
  have h := congrArg (W.comp (W.tensorHom (W.id (α.obj X)) sα.eps.inv)) (sα.mu_right_unit X)
  rw [← W.comp_assoc, ← tensor_id_comp, sα.eps.inv_hom_id, W.tensor_id, W.id_comp] at h
  exact h.symm

/-- The canonical doctrinal lax monoidal structure on the right adjoint `β`. -/
private def doctrinalLax {V W : MonoidalCat.{u}} {α : Func V.toCat W.toCat}
    (sα : StrongMonoidalStructure V W α) {β : Func W.toCat V.toCat}
    (adj : Adjunction α β) : LaxMonoidalStructure W V β where
  eps := V.comp (adj.unit V.unitObj) (β.map sα.eps.inv)
  mu := fun A B =>
    V.comp (adj.unit (V.tensorObj (β.obj A) (β.obj B)))
      (β.map (W.comp (sα.mu (β.obj A) (β.obj B)).inv (W.tensorHom (adj.counit A) (adj.counit B))))
  mu_nat := fun {A₁ A₂ B₁ B₂} f g => by
    apply adj_hom_unique adj
    rw [α.map_comp, W.comp_assoc, adj_mate_unit_map adj, ← W.comp_assoc,
      sα_mu_inv_nat sα (β.map f) (β.map g), W.comp_assoc, ← W.tensor_comp,
      adj.counit_nat f, adj.counit_nat g, W.tensor_comp]
    rw [α.map_comp, W.comp_assoc, adj.counit_nat (W.tensorHom f g),
      ← W.comp_assoc (α.map _), adj_mate_unit_map adj, W.comp_assoc]
  mu_assoc := fun A B C => by
    apply adj_hom_unique adj
    have hlhs :
        W.comp (α.map (V.comp (V.tensorHom
            (V.comp (adj.unit (V.tensorObj (β.obj A) (β.obj B)))
              (β.map (W.comp (sα.mu (β.obj A) (β.obj B)).inv (W.tensorHom (adj.counit A) (adj.counit B)))))
            (V.id (β.obj C)))
          (V.comp (V.comp (adj.unit (V.tensorObj (β.obj (W.tensorObj A B)) (β.obj C)))
              (β.map (W.comp (sα.mu (β.obj (W.tensorObj A B)) (β.obj C)).inv
                (W.tensorHom (adj.counit (W.tensorObj A B)) (adj.counit C)))))
            (β.map (W.assoc A B C).hom))))
          (adj.counit (W.tensorObj A (W.tensorObj B C))) =
        W.comp (W.comp (sα.mu (V.tensorObj (β.obj A) (β.obj B)) (β.obj C)).inv
            (W.comp (W.tensorHom (sα.mu (β.obj A) (β.obj B)).inv (W.id (α.obj (β.obj C))))
              (W.assoc (α.obj (β.obj A)) (α.obj (β.obj B)) (α.obj (β.obj C))).hom))
          (W.tensorHom (adj.counit A) (W.tensorHom (adj.counit B) (adj.counit C))) := by
      rw [α.map_comp, α.map_comp, W.comp_assoc, W.comp_assoc, adj.counit_nat (W.assoc A B C).hom,
        ← W.comp_assoc (α.map (V.comp (adj.unit _) _)), adj_mate_unit_map adj,
        ← W.comp_assoc (α.map (V.tensorHom _ _)), ← W.comp_assoc (α.map (V.tensorHom _ _)),
        sα_mu_inv_nat sα, W.comp_assoc, W.comp_assoc,
        ← W.comp_assoc (W.tensorHom _ _) (W.tensorHom (adj.counit (W.tensorObj A B)) (adj.counit C)),
        ← W.tensor_comp, adj_mate_unit_map adj, α.map_id, W.id_comp,
        ← W.id_comp (adj.counit C), W.tensor_comp,
        W.comp_assoc (W.tensorHom (sα.mu (β.obj A) (β.obj B)).inv (W.id (α.obj (β.obj C)))),
        W.assoc_nat (adj.counit A) (adj.counit B) (adj.counit C),
        W.id_comp (adj.counit C), ← W.comp_assoc, ← W.comp_assoc, ← W.comp_assoc,
        W.comp_assoc (sα.mu (V.tensorObj (β.obj A) (β.obj B)) (β.obj C)).inv]
    have hrhs :
        W.comp (α.map (V.comp (V.assoc (β.obj A) (β.obj B) (β.obj C)).hom
          (V.comp (V.tensorHom (V.id (β.obj A))
              (V.comp (adj.unit (V.tensorObj (β.obj B) (β.obj C)))
                (β.map (W.comp (sα.mu (β.obj B) (β.obj C)).inv (W.tensorHom (adj.counit B) (adj.counit C))))))
            (V.comp (adj.unit (V.tensorObj (β.obj A) (β.obj (W.tensorObj B C))))
              (β.map (W.comp (sα.mu (β.obj A) (β.obj (W.tensorObj B C))).inv
                (W.tensorHom (adj.counit A) (adj.counit (W.tensorObj B C)))))))))
          (adj.counit (W.tensorObj A (W.tensorObj B C))) =
        W.comp (W.comp (α.map (V.assoc (β.obj A) (β.obj B) (β.obj C)).hom)
            (W.comp (sα.mu (β.obj A) (V.tensorObj (β.obj B) (β.obj C))).inv
              (W.tensorHom (W.id (α.obj (β.obj A))) (sα.mu (β.obj B) (β.obj C)).inv)))
          (W.tensorHom (adj.counit A) (W.tensorHom (adj.counit B) (adj.counit C))) := by
      rw [α.map_comp, α.map_comp, W.comp_assoc, W.comp_assoc, adj_mate_unit_map adj,
        ← W.comp_assoc (α.map (V.tensorHom _ _)), sα_mu_inv_nat sα,
        W.comp_assoc, ← W.tensor_comp, α.map_id, W.id_comp, adj_mate_unit_map adj,
        ← W.id_comp (adj.counit A), W.tensor_comp, W.id_comp,
        ← W.comp_assoc, ← W.comp_assoc, ← W.comp_assoc,
        W.comp_assoc (α.map (V.assoc (β.obj A) (β.obj B) (β.obj C)).hom)]
    rw [hlhs, hrhs, sα_mu_inv_assoc sα (β.obj A) (β.obj B) (β.obj C)]
  mu_left_unit := fun A => by
    apply adj_hom_unique adj
    rw [α.map_comp, α.map_comp, W.comp_assoc, W.comp_assoc, adj.counit_nat (W.leftUnitor A).hom,
      ← W.comp_assoc (α.map (V.comp (adj.unit _) _)), adj_mate_unit_map adj,
      ← W.comp_assoc (α.map (V.tensorHom _ _)), ← W.comp_assoc (α.map (V.tensorHom _ _)),
      sα_mu_inv_nat sα, W.comp_assoc, W.comp_assoc,
      ← W.comp_assoc (W.tensorHom _ _) (W.tensorHom (adj.counit W.unitObj) (adj.counit A)),
      ← W.tensor_comp, adj_mate_unit_map adj, α.map_id, W.id_comp]
    have hlu : W.comp (W.tensorHom sα.eps.inv (adj.counit A)) (W.leftUnitor A).hom =
        W.comp (W.tensorHom sα.eps.inv (W.id (α.obj (β.obj A))))
          (W.comp (W.leftUnitor (α.obj (β.obj A))).hom (adj.counit A)) := by
      rw [← W.leftUnitor_nat (adj.counit A), ← W.comp_assoc, ← W.tensor_comp,
        W.comp_id, W.id_comp]
    rw [hlu, ← W.comp_assoc (W.tensorHom sα.eps.inv (W.id (α.obj (β.obj A)))),
      ← W.comp_assoc (sα.mu V.unitObj (β.obj A)).inv,
      sα_mu_inv_left_unit sα (β.obj A)]
  mu_right_unit := fun A => by
    apply adj_hom_unique adj
    rw [α.map_comp, α.map_comp, W.comp_assoc, W.comp_assoc, adj.counit_nat (W.rightUnitor A).hom,
      ← W.comp_assoc (α.map (V.comp (adj.unit _) _)), adj_mate_unit_map adj,
      ← W.comp_assoc (α.map (V.tensorHom _ _)), ← W.comp_assoc (α.map (V.tensorHom _ _)),
      sα_mu_inv_nat sα, W.comp_assoc, W.comp_assoc,
      ← W.comp_assoc (W.tensorHom _ _) (W.tensorHom (adj.counit A) (adj.counit W.unitObj)),
      ← W.tensor_comp, adj_mate_unit_map adj, α.map_id, W.id_comp]
    have hru : W.comp (W.tensorHom (adj.counit A) sα.eps.inv) (W.rightUnitor A).hom =
        W.comp (W.tensorHom (W.id (α.obj (β.obj A))) sα.eps.inv)
          (W.comp (W.rightUnitor (α.obj (β.obj A))).hom (adj.counit A)) := by
      rw [← W.rightUnitor_nat (adj.counit A), ← W.comp_assoc, ← W.tensor_comp,
        W.comp_id, W.id_comp]
    rw [hru, ← W.comp_assoc (W.tensorHom (W.id (α.obj (β.obj A))) sα.eps.inv),
      ← W.comp_assoc (sα.mu (β.obj A) V.unitObj).inv,
      sα_mu_inv_right_unit sα (β.obj A)]

/-- Canonical self-enrichment of a closed monoidal category `(W, C)`. -/
private def selfEnrich {W : MonoidalCat.{u}} (C : ClosedStructure W) :
    EnrichedStructure W W.Obj C.ihom where
  id := fun X => C.curry (W.leftUnitor X).hom
  comp := fun X Y Z =>
    C.curry (W.comp (W.assoc (C.ihom Y Z) (C.ihom X Y) X).hom
      (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (C.ev X Y)) (C.ev Y Z)))
  comp_assoc := fun U X Y Z => by
    have h1 := C.curry_unique
      (W.comp (W.assoc (W.tensorObj (C.ihom Y Z) (C.ihom X Y)) (C.ihom U X) U).hom
        (W.comp (W.assoc (C.ihom Y Z) (C.ihom X Y) (W.tensorObj (C.ihom U X) U)).hom
          (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (W.tensorHom (W.id (C.ihom X Y)) (C.ev U X)))
            (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (C.ev X Y)) (C.ev Y Z)))))
    have hlhs :
        W.comp (W.tensorHom (W.comp (W.tensorHom
            (C.curry (W.comp (W.assoc (C.ihom Y Z) (C.ihom X Y) X).hom
              (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (C.ev X Y)) (C.ev Y Z))))
            (W.id (C.ihom U X)))
          (C.curry (W.comp (W.assoc (C.ihom X Z) (C.ihom U X) U).hom
            (W.comp (W.tensorHom (W.id (C.ihom X Z)) (C.ev U X)) (C.ev X Z))))) (W.id U)) (C.ev U Z) =
        W.comp (W.assoc (W.tensorObj (C.ihom Y Z) (C.ihom X Y)) (C.ihom U X) U).hom
          (W.comp (W.assoc (C.ihom Y Z) (C.ihom X Y) (W.tensorObj (C.ihom U X) U)).hom
            (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (W.tensorHom (W.id (C.ihom X Y)) (C.ev U X)))
              (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (C.ev X Y)) (C.ev Y Z)))) := by
      rw [tensor_comp_id, W.comp_assoc, C.curry_ev,
        ← W.comp_assoc, W.assoc_nat, W.comp_assoc,
        ← W.comp_assoc (W.tensorHom _ (W.tensorHom (W.id (C.ihom U X)) (W.id U))),
        ← W.tensor_comp, W.comp_id, W.tensor_id, W.id_comp,
        ← W.id_comp (C.curry _), ← W.comp_id (C.ev U X), W.tensor_comp,
        W.comp_assoc, C.curry_ev, W.comp_id,
        ← W.comp_assoc (W.tensorHom (W.id (W.tensorObj (C.ihom Y Z) (C.ihom X Y))) (C.ev U X)),
        ← W.tensor_id (C.ihom Y Z) (C.ihom X Y),
        W.assoc_nat (W.id (C.ihom Y Z)) (W.id (C.ihom X Y)) (C.ev U X),
        W.comp_assoc]
    have hrhs :
        W.comp (W.tensorHom (W.comp (W.assoc (C.ihom Y Z) (C.ihom X Y) (C.ihom U X)).hom
          (W.comp (W.tensorHom (W.id (C.ihom Y Z))
              (C.curry (W.comp (W.assoc (C.ihom X Y) (C.ihom U X) U).hom
                (W.comp (W.tensorHom (W.id (C.ihom X Y)) (C.ev U X)) (C.ev X Y)))))
            (C.curry (W.comp (W.assoc (C.ihom Y Z) (C.ihom U Y) U).hom
              (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (C.ev U Y)) (C.ev Y Z)))))) (W.id U)) (C.ev U Z) =
        W.comp (W.assoc (W.tensorObj (C.ihom Y Z) (C.ihom X Y)) (C.ihom U X) U).hom
          (W.comp (W.assoc (C.ihom Y Z) (C.ihom X Y) (W.tensorObj (C.ihom U X) U)).hom
            (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (W.tensorHom (W.id (C.ihom X Y)) (C.ev U X)))
              (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (C.ev X Y)) (C.ev Y Z)))) := by
      rw [tensor_comp_id, tensor_comp_id, W.comp_assoc, W.comp_assoc, C.curry_ev,
        ← W.comp_assoc (W.tensorHom (W.tensorHom _ _) (W.id U)), W.assoc_nat,
        W.comp_assoc,
        ← W.comp_assoc (W.tensorHom (W.id (C.ihom Y Z)) (W.tensorHom _ (W.id U))),
        ← tensor_id_comp, C.curry_ev,
        tensor_id_comp, tensor_id_comp,
        W.comp_assoc (W.tensorHom (W.id (C.ihom Y Z)) (W.assoc (C.ihom X Y) (C.ihom U X) U).hom),
        W.comp_assoc (W.tensorHom (W.id (C.ihom Y Z)) (W.tensorHom (W.id (C.ihom X Y)) (C.ev U X))),
        ← W.comp_assoc (W.tensorHom (W.id (C.ihom Y Z)) (W.assoc (C.ihom X Y) (C.ihom U X) U).hom),
        ← W.comp_assoc (W.assoc (C.ihom Y Z) (W.tensorObj (C.ihom X Y) (C.ihom U X)) U).hom,
        ← W.comp_assoc (W.tensorHom (W.assoc (C.ihom Y Z) (C.ihom X Y) (C.ihom U X)).hom (W.id U)),
        ← W.comp_assoc (W.assoc (C.ihom Y Z) (W.tensorObj (C.ihom X Y) (C.ihom U X)) U).hom
          (W.tensorHom (W.id (C.ihom Y Z)) (W.assoc (C.ihom X Y) (C.ihom U X) U).hom),
        ← W.comp_assoc (W.tensorHom (W.assoc (C.ihom Y Z) (C.ihom X Y) (C.ihom U X)).hom (W.id U)),
        W.pentagon (C.ihom Y Z) (C.ihom X Y) (C.ihom U X) U,
        W.comp_assoc, W.comp_assoc]
    exact (h1 _ hlhs).trans (h1 _ hrhs).symm
  left_unit := fun X Y => by
    have h1 := C.curry_unique (W.comp (W.tensorHom (W.leftUnitor (C.ihom X Y)).hom (W.id X)) (C.ev X Y))
    have hlhs :
        W.comp (W.tensorHom (W.comp (W.tensorHom (C.curry (W.leftUnitor Y).hom) (W.id (C.ihom X Y)))
          (C.curry (W.comp (W.assoc (C.ihom Y Y) (C.ihom X Y) X).hom
            (W.comp (W.tensorHom (W.id (C.ihom Y Y)) (C.ev X Y)) (C.ev Y Y))))) (W.id X)) (C.ev X Y) =
        W.comp (W.tensorHom (W.leftUnitor (C.ihom X Y)).hom (W.id X)) (C.ev X Y) := by
      rw [tensor_comp_id, W.comp_assoc, C.curry_ev,
        ← W.comp_assoc, W.assoc_nat, W.comp_assoc,
        ← W.comp_assoc (W.tensorHom _ (W.tensorHom (W.id (C.ihom X Y)) (W.id X))),
        ← W.tensor_comp, W.comp_id, W.tensor_id, W.id_comp,
        ← W.id_comp (C.curry (W.leftUnitor Y).hom), ← W.comp_id (C.ev X Y), W.tensor_comp,
        W.comp_assoc, C.curry_ev, W.comp_id,
        W.leftUnitor_nat (C.ev X Y), ← W.comp_assoc, leftUnitor_tensor (C.ihom X Y) X]
    exact (h1 _ hlhs).trans (h1 _ rfl).symm
  right_unit := fun X Y => by
    have h1 := C.curry_unique (W.comp (W.tensorHom (W.rightUnitor (C.ihom X Y)).hom (W.id X)) (C.ev X Y))
    have hlhs :
        W.comp (W.tensorHom (W.comp (W.tensorHom (W.id (C.ihom X Y)) (C.curry (W.leftUnitor X).hom))
          (C.curry (W.comp (W.assoc (C.ihom X Y) (C.ihom X X) X).hom
            (W.comp (W.tensorHom (W.id (C.ihom X Y)) (C.ev X X)) (C.ev X Y))))) (W.id X)) (C.ev X Y) =
        W.comp (W.tensorHom (W.rightUnitor (C.ihom X Y)).hom (W.id X)) (C.ev X Y) := by
      rw [tensor_comp_id, W.comp_assoc, C.curry_ev,
        ← W.comp_assoc, W.assoc_nat, W.comp_assoc,
        ← W.comp_assoc (W.tensorHom (W.id (C.ihom X Y)) (W.tensorHom _ (W.id X))),
        ← tensor_id_comp, C.curry_ev,
        ← W.comp_assoc, W.triangle (C.ihom X Y) X]
    exact (h1 _ hlhs).trans (h1 _ rfl).symm

/-- Transfer of enrichment along a lax monoidal functor. -/
private def transferEnrich {W V : MonoidalCat.{u}} {β : Func W.toCat V.toCat}
    (L : LaxMonoidalStructure W V β) {Obj : Type (u + 1)} {Hom : Obj → Obj → W.Obj}
    (E : EnrichedStructure W Obj Hom) :
    EnrichedStructure V Obj (fun X Y => β.obj (Hom X Y)) where
  id := fun X => V.comp L.eps (β.map (E.id X))
  comp := fun X Y Z => V.comp (L.mu (Hom Y Z) (Hom X Y)) (β.map (E.comp X Y Z))
  comp_assoc := fun U X Y Z => by
    rw [tensor_comp_id, V.comp_assoc,
      ← V.comp_assoc (V.tensorHom (β.map (E.comp X Y Z)) (V.id (β.obj (Hom U X)))),
      ← β.map_id (Hom U X), L.mu_nat, V.comp_assoc, ← β.map_comp,
      E.comp_assoc U X Y Z, β.map_comp, β.map_comp,
      ← V.comp_assoc (L.mu _ _) (β.map (W.assoc _ _ _).hom),
      β.map_id (Hom U X),
      ← V.comp_assoc (V.tensorHom (L.mu _ _) (V.id _)),
      L.mu_assoc, V.comp_assoc, V.comp_assoc,
      ← V.comp_assoc (L.mu _ _) (β.map (W.tensorHom _ _)),
      ← L.mu_nat, β.map_id,
      V.comp_assoc (V.tensorHom (V.id (β.obj (Hom Y Z))) (β.map (E.comp U X Y))),
      ← V.comp_assoc (V.tensorHom (V.id (β.obj (Hom Y Z))) (L.mu (Hom X Y) (Hom U X))),
      ← tensor_id_comp]
  left_unit := fun X Y => by
    rw [tensor_comp_id, V.comp_assoc,
      ← V.comp_assoc (V.tensorHom (β.map (E.id Y)) (V.id (β.obj (Hom X Y)))),
      ← β.map_id (Hom X Y), L.mu_nat, V.comp_assoc, ← β.map_comp,
      E.left_unit X Y, β.map_id (Hom X Y), L.mu_left_unit]
  right_unit := fun X Y => by
    rw [tensor_id_comp, V.comp_assoc,
      ← V.comp_assoc (V.tensorHom (V.id (β.obj (Hom X Y))) (β.map (E.id X))),
      ← β.map_id (Hom X Y), L.mu_nat, V.comp_assoc, ← β.map_comp,
      E.right_unit X Y, β.map_id (Hom X Y), L.mu_right_unit]

private theorem transfer_is_linear {V W : MonoidalCat.{u}} (C : ClosedStructure W)
    {α : Func V.toCat W.toCat} (sα : StrongMonoidalStructure V W α)
    {β : Func W.toCat V.toCat} (adj : Adjunction α β) :
    IsLinearEnrichment C sα adj (transferEnrich (doctrinalLax sα adj) (selfEnrich C)) := by
  constructor
  · intro X
    dsimp only [transferEnrich, doctrinalLax, selfEnrich, linearEv]
    rw [α.map_comp, tensor_comp_id, W.comp_assoc,
      ← W.comp_assoc (W.tensorHom (α.map (β.map (C.curry (W.leftUnitor X).hom))) (W.id X)),
      ← tensor_comp_id, adj.counit_nat,
      ← W.comp_assoc (W.tensorHom (α.map _) (W.id X)),
      ← tensor_comp_id, ← W.comp_assoc (α.map _), adj_mate_unit_map adj,
      tensor_comp_id, W.comp_assoc, C.curry_ev]
  · intro X Y Z
    dsimp only [transferEnrich, doctrinalLax, selfEnrich, linearEv]
    rw [α.map_comp, tensor_comp_id, W.comp_assoc,
      ← W.comp_assoc (W.tensorHom (α.map (β.map _)) (W.id X)),
      ← tensor_comp_id, adj.counit_nat,
      ← W.comp_assoc (W.tensorHom (α.map _) (W.id X)),
      ← tensor_comp_id, ← W.comp_assoc (α.map _), adj_mate_unit_map adj,
      tensor_comp_id, W.comp_assoc, C.curry_ev,
      tensor_comp_id, W.comp_assoc,
      ← W.comp_assoc (W.tensorHom (W.tensorHom (adj.counit (C.ihom Y Z)) (adj.counit (C.ihom X Y))) (W.id X)),
      W.assoc_nat (adj.counit (C.ihom Y Z)) (adj.counit (C.ihom X Y)) (W.id X),
      W.comp_assoc,
      ← W.comp_assoc (W.tensorHom (adj.counit (C.ihom Y Z)) (W.tensorHom (adj.counit (C.ihom X Y)) (W.id X))),
      ← W.tensor_comp, W.comp_id,
      ← W.id_comp (adj.counit (C.ihom Y Z)), ← W.comp_id (W.comp (W.tensorHom (adj.counit (C.ihom X Y)) (W.id X)) (C.ev X Y)),
      W.tensor_comp, W.comp_assoc, W.comp_id, W.id_comp]


/-! ### Part 2: Closed structure on `Fun(K, Cat)`, `const_K ⊣ lim_K`, and `τ_{lim_K} ≅ usualFun2Cat K` -/

private theorem heq_id {C : SmallCat.{u}} {a b : C.Obj} (h : a = b) :
    HEq (C.id a) (C.id b) := by
  cases h; exact HEq.rfl

private theorem heq_comp {C : SmallCat.{u}} {a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj}
    {f₁ : C.Hom a₁ b₁} {f₂ : C.Hom a₂ b₂} {g₁ : C.Hom b₁ c₁} {g₂ : C.Hom b₂ c₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (C.comp f₁ g₁) (C.comp f₂ g₂) := by
  cases ha; cases hb; cases hc; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl

private theorem heq_func_map {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} (h : Φ = Ψ)
    {a b : C.Obj} (f : C.Hom a b) :
    HEq (Φ.map f) (Ψ.map f) := by
  cases h; exact HEq.rfl

private theorem smallFunc_ext {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D}
    (hobj : ∀ x, Φ.obj x = Ψ.obj x)
    (hmap : ∀ {x y : C.Obj} (f : C.Hom x y), HEq (Φ.map f) (Ψ.map f)) : Φ = Ψ := by
  cases Φ with | mk fo fm _ _ =>
  cases Ψ with | mk go gm _ _ =>
  have ho : fo = go := funext hobj
  cases ho
  have hm : @fm = @gm := funext fun x => funext fun y => funext fun f => eq_of_heq (hmap f)
  cases hm
  rfl

private theorem smallNatTrans_ext {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D}
    {s t : SmallNatTrans Φ Ψ} (h : ∀ x, s.app x = t.app x) : s = t := by
  cases s; cases t; have h' : _ = _ := funext h; cases h'; rfl

private theorem catDiagramHom_ext {K : SmallCat.{u}} {F G : CatDiagram K}
    {η θ : CatDiagramHom F G} (h : ∀ k, η.app k = θ.app k) : η = θ := by
  cases η; cases θ; have h' : _ = _ := funext h; cases h'; rfl

private theorem limObj_ext {K : SmallCat.{u}} {F : CatDiagram K}
    {x y : LimObj F} (h : ∀ k, x.val k = y.val k) : x = y := by
  cases x; cases y; have h' : _ = _ := funext h; cases h'; rfl

private theorem limHom_ext {K : SmallCat.{u}} {F : CatDiagram K} {x y : LimObj F}
    {f g : LimHom x y} (h : ∀ k, f.val k = g.val k) : f = g := by
  cases f; cases g; have h' : _ = _ := funext h; cases h'; rfl

private theorem mod_ext {K : SmallCat.{u}} {F G : CatDiagram K} {η θ : CatDiagramHom F G}
    {μ ν : Modification η θ} (h : ∀ k x, (μ.app k).app x = (ν.app k).app x) : μ = ν := by
  cases μ; cases ν
  have h' : _ = _ := funext fun k => smallNatTrans_ext (h k)
  cases h'; rfl

/-- Object of the internal hom `[F, G](k)` in `Fun(K, Cat)`: natural family
`Hom_K(k, l) → Fun(F(l), G(l))`. -/
private structure IHomObj (K : SmallCat.{u}) (F G : CatDiagram K) (k : K.Obj) where
  app : ∀ {l : K.Obj}, K.Hom k l → SmallFunc (F.obj l) (G.obj l)
  nat : ∀ {l m : K.Obj} (u : K.Hom k l) (v : K.Hom l m),
    SmallFunc.comp (F.map v) (app (K.comp u v)) = SmallFunc.comp (app u) (G.map v)

private theorem ihomObj_ext {K : SmallCat.{u}} {F G : CatDiagram K} {k : K.Obj}
    {φ ψ : IHomObj K F G k} (h : ∀ {l : K.Obj} (u : K.Hom k l), φ.app u = ψ.app u) :
    φ = ψ := by
  cases φ with | mk fa _ =>
  cases ψ with | mk ga _ =>
  have h' : @fa = @ga := funext fun l => funext fun u => h u
  cases h'; rfl

/-- Morphism in `[F, G](k)`: modification between two families in `IHomObj K F G k`. -/
private structure IHomHom {K : SmallCat.{u}} {F G : CatDiagram K} {k : K.Obj}
    (φ ψ : IHomObj K F G k) where
  app : ∀ {l : K.Obj} (u : K.Hom k l), SmallNatTrans (φ.app u) (ψ.app u)
  nat : ∀ {l m : K.Obj} (u : K.Hom k l) (v : K.Hom l m) (x : (F.obj l).Obj),
    HEq ((G.map v).map ((app u).app x)) ((app (K.comp u v)).app ((F.map v).obj x))

private theorem ihomHom_ext {K : SmallCat.{u}} {F G : CatDiagram K} {k : K.Obj}
    {φ ψ : IHomObj K F G k} {μ ν : IHomHom φ ψ}
    (h : ∀ {l : K.Obj} (u : K.Hom k l) (x : (F.obj l).Obj), (μ.app u).app x = (ν.app u).app x) :
    μ = ν := by
  cases μ with | mk ma _ =>
  cases ν with | mk na _ =>
  have h' : @ma = @na := funext fun l => funext fun u => smallNatTrans_ext (h u)
  cases h'; rfl

private theorem ihomObj_app_eq {K : SmallCat.{u}} {F G : CatDiagram K} {k l : K.Obj}
    (φ : IHomObj K F G k) {u v : K.Hom k l} (h : u = v) : φ.app u = φ.app v := by
  cases h; rfl

private theorem ihomHom_app_heq {K : SmallCat.{u}} {F G : CatDiagram K} {k l : K.Obj}
    {φ ψ : IHomObj K F G k} (μ : IHomHom φ ψ) {u v : K.Hom k l} (h : u = v) (x : (F.obj l).Obj) :
    HEq ((μ.app u).app x) ((μ.app v).app x) := by
  cases h; exact HEq.rfl

/-- Fiber category `[F, G](k)` of the internal hom in `Fun(K, Cat)`. -/
private def ihomSmallCat (K : SmallCat.{u}) (F G : CatDiagram K) (k : K.Obj) : SmallCat.{u} where
  Obj := IHomObj K F G k
  Hom := IHomHom
  id := fun φ =>
    { app := fun u =>
        { app := fun x => (G.obj _).id ((φ.app u).obj x)
          naturality := fun f => by rw [(G.obj _).id_comp, (G.obj _).comp_id] }
      nat := fun {l m} u v x => by
        rw [(G.map v).map_id]
        exact heq_id (congrArg (fun Φ : SmallFunc (F.obj l) (G.obj m) => Φ.obj x) (φ.nat u v).symm) }
  comp := fun {φ ψ χ} μ ν =>
    { app := fun u =>
        { app := fun x => (G.obj _).comp ((μ.app u).app x) ((ν.app u).app x)
          naturality := fun f => by
            rw [← (G.obj _).comp_assoc, (μ.app u).naturality f,
              (G.obj _).comp_assoc, (ν.app u).naturality f, ← (G.obj _).comp_assoc] }
      nat := fun {l m} u v x => by
        rw [(G.map v).map_comp]
        exact heq_comp
          (congrArg (fun Φ : SmallFunc (F.obj l) (G.obj m) => Φ.obj x) (φ.nat u v).symm)
          (congrArg (fun Φ : SmallFunc (F.obj l) (G.obj m) => Φ.obj x) (ψ.nat u v).symm)
          (congrArg (fun Φ : SmallFunc (F.obj l) (G.obj m) => Φ.obj x) (χ.nat u v).symm)
          (μ.nat u v x) (ν.nat u v x) }
  id_comp := fun μ => ihomHom_ext fun u x => (G.obj _).id_comp ((μ.app u).app x)
  comp_id := fun μ => ihomHom_ext fun u x => (G.obj _).comp_id ((μ.app u).app x)
  comp_assoc := fun μ ν ρ => ihomHom_ext fun u x =>
    (G.obj _).comp_assoc ((μ.app u).app x) ((ν.app u).app x) ((ρ.app u).app x)

private theorem ihomHom_heq_of_eq {K : SmallCat.{u}} {F G : CatDiagram K} {k : K.Obj}
    {φ₁ φ₂ ψ₁ ψ₂ : IHomObj K F G k} (hφ : φ₁ = φ₂) (hψ : ψ₁ = ψ₂)
    (μ₁ : IHomHom φ₁ ψ₁) (μ₂ : IHomHom φ₂ ψ₂)
    (hh : ∀ {l : K.Obj} (u : K.Hom k l) (x : (F.obj l).Obj), HEq ((μ₁.app u).app x) ((μ₂.app u).app x)) :
    HEq μ₁ μ₂ := by
  cases hφ; cases hψ
  exact heq_of_eq (ihomHom_ext fun u x => eq_of_heq (hh u x))

/-- Internal hom diagram `[F, G] : K → Cat` in `Fun(K, Cat)`. -/
private def ihomDiagram (K : SmallCat.{u}) (F G : CatDiagram K) : CatDiagram K where
  obj := ihomSmallCat K F G
  map := fun {k₁ k₂} w =>
    { obj := fun φ =>
        { app := fun u => φ.app (K.comp w u)
          nat := fun u v => by rw [← K.comp_assoc]; exact φ.nat (K.comp w u) v }
      map := fun μ =>
        { app := fun u => μ.app (K.comp w u)
          nat := fun u v x =>
            (μ.nat (K.comp w u) v x).trans (ihomHom_app_heq μ (K.comp_assoc w u v) ((F.map v).obj x)) }
      map_id := fun _ => ihomHom_ext fun _ _ => rfl
      map_comp := fun _ _ => ihomHom_ext fun _ _ => rfl }
  map_id := fun k => smallFunc_ext
    (fun φ => ihomObj_ext fun u => ihomObj_app_eq φ (K.id_comp u))
    (fun {φ ψ} μ => by
      apply ihomHom_heq_of_eq
      · exact ihomObj_ext fun u => ihomObj_app_eq φ (K.id_comp u)
      · exact ihomObj_ext fun u => ihomObj_app_eq ψ (K.id_comp u)
      · intro l u x; exact ihomHom_app_heq μ (K.id_comp u) x)
  map_comp := fun {k₁ k₂ k₃} w₁ w₂ => smallFunc_ext
    (fun φ => ihomObj_ext fun u => ihomObj_app_eq φ (K.comp_assoc w₁ w₂ u))
    (fun {φ ψ} μ => by
      apply ihomHom_heq_of_eq
      · exact ihomObj_ext fun u => ihomObj_app_eq φ (K.comp_assoc w₁ w₂ u)
      · exact ihomObj_ext fun u => ihomObj_app_eq ψ (K.comp_assoc w₁ w₂ u)
      · intro l u x; exact ihomHom_app_heq μ (K.comp_assoc w₁ w₂ u) x)

/-- Evaluation morphism `[F, G] × F → G` in `Fun(K, Cat)`. -/
private def funCatEv (K : SmallCat.{u}) (F G : CatDiagram K) :
    CatDiagramHom ((funCatMonoidal K).tensorObj (ihomDiagram K F G) F) G where
  app := fun k =>
    { obj := fun p => (p.1.app (K.id k)).obj p.2
      map := fun {p q} m =>
        (G.obj k).comp ((p.1.app (K.id k)).map m.2) ((m.1.app (K.id k)).app q.2)
      map_id := fun p => by
        change (G.obj k).comp ((p.1.app (K.id k)).map ((F.obj k).id p.2))
            ((G.obj k).id ((p.1.app (K.id k)).obj p.2)) = _
        rw [(p.1.app (K.id k)).map_id, (G.obj k).id_comp]
      map_comp := fun {p q r} m n => by
        change (G.obj k).comp ((p.1.app (K.id k)).map ((F.obj k).comp m.2 n.2))
            ((G.obj k).comp ((m.1.app (K.id k)).app r.2) ((n.1.app (K.id k)).app r.2)) = _
        rw [(p.1.app (K.id k)).map_comp, (G.obj k).comp_assoc,
          ← (G.obj k).comp_assoc ((p.1.app (K.id k)).map n.2),
          (m.1.app (K.id k)).naturality n.2,
          (G.obj k).comp_assoc, ← (G.obj k).comp_assoc] }
  naturality := fun {k l} u => smallFunc_ext
    (fun p => by
      change (p.1.app (K.comp u (K.id l))).obj ((F.map u).obj p.2) =
        (G.map u).obj ((p.1.app (K.id k)).obj p.2)
      have hnat := congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj p.2) (p.1.nat (K.id k) u)
      dsimp only [SmallFunc.comp] at hnat
      rw [K.comp_id u]
      rw [K.id_comp u] at hnat
      exact hnat)
    (fun {p q} m => by
      change HEq
        ((G.obj l).comp ((p.1.app (K.comp u (K.id l))).map ((F.map u).map m.2))
          ((m.1.app (K.comp u (K.id l))).app ((F.map u).obj q.2)))
        ((G.map u).map ((G.obj k).comp ((p.1.app (K.id k)).map m.2) ((m.1.app (K.id k)).app q.2)))
      rw [(G.map u).map_comp]
      have hp := p.1.nat (K.id k) u
      rw [K.id_comp u] at hp
      have hq := q.1.nat (K.id k) u
      rw [K.id_comp u] at hq
      have ha : (p.1.app (K.comp u (K.id l))).obj ((F.map u).obj p.2) =
          (G.map u).obj ((p.1.app (K.id k)).obj p.2) := by
        rw [K.comp_id u]
        exact congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj p.2) hp
      have hb : (p.1.app (K.comp u (K.id l))).obj ((F.map u).obj q.2) =
          (G.map u).obj ((p.1.app (K.id k)).obj q.2) := by
        rw [K.comp_id u]
        exact congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj q.2) hp
      have hc : (q.1.app (K.comp u (K.id l))).obj ((F.map u).obj q.2) =
          (G.map u).obj ((q.1.app (K.id k)).obj q.2) := by
        rw [K.comp_id u]
        exact congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj q.2) hq
      have h1 : HEq ((p.1.app (K.comp u (K.id l))).map ((F.map u).map m.2))
          ((G.map u).map ((p.1.app (K.id k)).map m.2)) := by
        have h1a : HEq ((p.1.app (K.comp u (K.id l))).map ((F.map u).map m.2))
            ((p.1.app u).map ((F.map u).map m.2)) :=
          heq_func_map (ihomObj_app_eq p.1 (K.comp_id u)) ((F.map u).map m.2)
        have h1b : HEq ((p.1.app u).map ((F.map u).map m.2))
            ((G.map u).map ((p.1.app (K.id k)).map m.2)) := by
          change HEq ((SmallFunc.comp (F.map u) (p.1.app u)).map m.2)
            ((SmallFunc.comp (p.1.app (K.id k)) (G.map u)).map m.2)
          exact heq_func_map hp m.2
        exact h1a.trans h1b
      have h2 : HEq ((m.1.app (K.comp u (K.id l))).app ((F.map u).obj q.2))
          ((G.map u).map ((m.1.app (K.id k)).app q.2)) := by
        have h2a := ihomHom_app_heq m.1 (K.comp_id u) ((F.map u).obj q.2)
        have h2b := ihomHom_app_heq m.1 (K.id_comp u).symm ((F.map u).obj q.2)
        exact (h2a.trans h2b).trans (m.1.nat (K.id k) u q.2).symm
      exact heq_comp ha hb hc h1 h2)

/-- Object-level component of currying `η : H × F → G` to `H → [F, G]`. -/
private def funCatCurryApp (K : SmallCat.{u}) {H F G : CatDiagram K}
    (η : CatDiagramHom ((funCatMonoidal K).tensorObj H F) G) (k : K.Obj) :
    SmallFunc (H.obj k) (ihomSmallCat K F G k) :=
    { obj := fun z =>
        { app := fun {l} u =>
            { obj := fun x => (η.app l).obj ((H.map u).obj z, x)
              map := fun {x y} f =>
                let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
                ηl.map (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, y))
                  ((H.obj l).id ((H.map u).obj z), f)
              map_id := fun x =>
                let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
                ηl.map_id ((H.map u).obj z, x)
              map_comp := fun {x y w} f g => by
                let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
                have hmc := ηl.map_comp
                  (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, y)) (Z := ((H.map u).obj z, w))
                  ((H.obj l).id ((H.map u).obj z), f) ((H.obj l).id ((H.map u).obj z), g)
                change ηl.map (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, w))
                    ((H.obj l).id ((H.map u).obj z), (F.obj l).comp f g) =
                  (G.obj l).comp
                    (ηl.map (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, y)) ((H.obj l).id ((H.map u).obj z), f))
                    (ηl.map (X := ((H.map u).obj z, y)) (Y := ((H.map u).obj z, w)) ((H.obj l).id ((H.map u).obj z), g))
                rw [← hmc]
                change ηl.map (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, w))
                    ((H.obj l).id ((H.map u).obj z), (F.obj l).comp f g) =
                  ηl.map (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, w))
                    ((H.obj l).comp ((H.obj l).id ((H.map u).obj z)) ((H.obj l).id ((H.map u).obj z)), (F.obj l).comp f g)
                rw [(H.obj l).id_comp] }
          nat := fun {l m} u v => smallFunc_ext
            (fun x => by
              change (η.app m).obj ((H.map (K.comp u v)).obj z, (F.map v).obj x) =
                (G.map v).obj ((η.app l).obj ((H.map u).obj z, x))
              have hnat := congrArg (fun Φ : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj m) =>
                Φ.obj ((H.map u).obj z, x)) (η.naturality v)
              dsimp only [prodFunc, SmallFunc.comp] at hnat
              rw [H.map_comp u v]
              exact hnat)
            (fun {x y} f => by
              let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
              let ηm : SmallFunc (prodSmallCat (H.obj m) (F.obj m)) (G.obj m) := η.app m
              have hnat := heq_func_map (η.naturality v)
                (a := ((H.map u).obj z, x)) (b := ((H.map u).obj z, y))
                ((H.obj l).id ((H.map u).obj z), f)
              change HEq (ηm.map (X := ((H.map v).obj ((H.map u).obj z), (F.map v).obj x))
                  (Y := ((H.map v).obj ((H.map u).obj z), (F.map v).obj y))
                  ((H.map v).map ((H.obj l).id ((H.map u).obj z)), (F.map v).map f))
                ((G.map v).map (ηl.map (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, y))
                  ((H.obj l).id ((H.map u).obj z), f))) at hnat
              rw [(H.map v).map_id] at hnat
              have hz : (H.map (K.comp u v)).obj z = (H.map v).obj ((H.map u).obj z) := by
                rw [H.map_comp u v]; rfl
              have hpair : ∀ {a b : (H.obj m).Obj} (hab : a = b),
                  HEq (ηm.map (X := (a, (F.map v).obj x)) (Y := (a, (F.map v).obj y)) ((H.obj m).id a, (F.map v).map f))
                      (ηm.map (X := (b, (F.map v).obj x)) (Y := (b, (F.map v).obj y)) ((H.obj m).id b, (F.map v).map f)) := by
                intro a b hab; cases hab; exact HEq.rfl
              exact (hpair hz).trans hnat) }
      map := fun {z₁ z₂} g =>
        { app := fun {l} u =>
            { app := fun x =>
                let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
                ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, x))
                  ((H.map u).map g, (F.obj l).id x)
              naturality := fun {x y} f => by
                let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
                have h1 := ηl.map_comp
                  (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₁, y)) (Z := ((H.map u).obj z₂, y))
                  ((H.obj l).id ((H.map u).obj z₁), f) ((H.map u).map g, (F.obj l).id y)
                have h2 := ηl.map_comp
                  (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, x)) (Z := ((H.map u).obj z₂, y))
                  ((H.map u).map g, (F.obj l).id x) ((H.obj l).id ((H.map u).obj z₂), f)
                change (G.obj l).comp
                    (ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₁, y)) ((H.obj l).id ((H.map u).obj z₁), f))
                    (ηl.map (X := ((H.map u).obj z₁, y)) (Y := ((H.map u).obj z₂, y)) ((H.map u).map g, (F.obj l).id y)) =
                  (G.obj l).comp
                    (ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, x)) ((H.map u).map g, (F.obj l).id x))
                    (ηl.map (X := ((H.map u).obj z₂, x)) (Y := ((H.map u).obj z₂, y)) ((H.obj l).id ((H.map u).obj z₂), f))
                rw [← h1, ← h2]
                change ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, y))
                    ((H.obj l).comp ((H.obj l).id ((H.map u).obj z₁)) ((H.map u).map g), (F.obj l).comp f ((F.obj l).id y)) =
                  ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, y))
                    ((H.obj l).comp ((H.map u).map g) ((H.obj l).id ((H.map u).obj z₂)), (F.obj l).comp ((F.obj l).id x) f)
                rw [(H.obj l).id_comp, (H.obj l).comp_id, (F.obj l).comp_id, (F.obj l).id_comp] }
          nat := fun {l m} u v x => by
            let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
            let ηm : SmallFunc (prodSmallCat (H.obj m) (F.obj m)) (G.obj m) := η.app m
            have hnat := heq_func_map (η.naturality v).symm
              (a := ((H.map u).obj z₁, x)) (b := ((H.map u).obj z₂, x))
              ((H.map u).map g, (F.obj l).id x)
            change HEq ((G.map v).map (ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, x))
                ((H.map u).map g, (F.obj l).id x)))
              (ηm.map (X := ((H.map v).obj ((H.map u).obj z₁), (F.map v).obj x))
                (Y := ((H.map v).obj ((H.map u).obj z₂), (F.map v).obj x))
                ((H.map v).map ((H.map u).map g), (F.map v).map ((F.obj l).id x))) at hnat
            rw [(F.map v).map_id] at hnat
            have hH : SmallFunc.comp (H.map u) (H.map v) = H.map (K.comp u v) := (H.map_comp u v).symm
            have hpair : ∀ {Φ Ψ : SmallFunc (H.obj k) (H.obj m)} (hΦ : Φ = Ψ),
                HEq (ηm.map (X := (Φ.obj z₁, (F.map v).obj x)) (Y := (Φ.obj z₂, (F.map v).obj x))
                      (Φ.map g, (F.obj m).id ((F.map v).obj x)))
                    (ηm.map (X := (Ψ.obj z₁, (F.map v).obj x)) (Y := (Ψ.obj z₂, (F.map v).obj x))
                      (Ψ.map g, (F.obj m).id ((F.map v).obj x))) := by
              intro Φ Ψ hΦ; cases hΦ; exact HEq.rfl
            exact hnat.trans (hpair hH) }
      map_id := fun z => ihomHom_ext fun {l} u x => by
        let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
        change ηl.map (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, x))
            ((H.map u).map ((H.obj k).id z), (F.obj l).id x) =
          (G.obj l).id (ηl.obj ((H.map u).obj z, x))
        rw [(H.map u).map_id]
        exact ηl.map_id ((H.map u).obj z, x)
      map_comp := fun {z₁ z₂ z₃} g₁ g₂ => ihomHom_ext fun {l} u x => by
        let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
        have hmc := ηl.map_comp
          (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, x)) (Z := ((H.map u).obj z₃, x))
          ((H.map u).map g₁, (F.obj l).id x) ((H.map u).map g₂, (F.obj l).id x)
        change ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₃, x))
            ((H.map u).map ((H.obj k).comp g₁ g₂), (F.obj l).id x) =
          (G.obj l).comp
            (ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, x)) ((H.map u).map g₁, (F.obj l).id x))
            (ηl.map (X := ((H.map u).obj z₂, x)) (Y := ((H.map u).obj z₃, x)) ((H.map u).map g₂, (F.obj l).id x))
        rw [(H.map u).map_comp, ← hmc]
        change ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₃, x))
            ((H.obj l).comp ((H.map u).map g₁) ((H.map u).map g₂), (F.obj l).id x) =
          ηl.map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₃, x))
            ((H.obj l).comp ((H.map u).map g₁) ((H.map u).map g₂), (F.obj l).comp ((F.obj l).id x) ((F.obj l).id x))
        rw [(F.obj l).id_comp] }
/-- Currying `η : H × F → G` to `H → [F, G]` in `Fun(K, Cat)`. -/
private def funCatCurry (K : SmallCat.{u}) {H F G : CatDiagram K}
    (η : CatDiagramHom ((funCatMonoidal K).tensorObj H F) G) :
    CatDiagramHom H (ihomDiagram K F G) where
  app := funCatCurryApp K η
  naturality := fun {k₁ k₂} w => by
    have hobj : ∀ z : (H.obj k₁).Obj,
        (funCatCurryApp K η k₂).obj ((H.map w).obj z) =
          ((ihomDiagram K F G).map w).obj ((funCatCurryApp K η k₁).obj z) := fun z =>
      ihomObj_ext fun {l} u => smallFunc_ext
        (fun x => by
          change (η.app l).obj ((H.map u).obj ((H.map w).obj z), x) =
            (η.app l).obj ((H.map (K.comp w u)).obj z, x)
          rw [H.map_comp w u]; rfl)
        (fun {x y} f => by
          let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
          have hz : (H.map u).obj ((H.map w).obj z) = (H.map (K.comp w u)).obj z := by
            rw [H.map_comp w u]; rfl
          have hpair : ∀ {a b : (H.obj l).Obj} (hab : a = b),
              HEq (ηl.map (X := (a, x)) (Y := (a, y)) ((H.obj l).id a, f))
                  (ηl.map (X := (b, x)) (Y := (b, y)) ((H.obj l).id b, f)) := by
            intro a b hab; cases hab; exact HEq.rfl
          exact hpair hz)
    refine smallFunc_ext hobj fun {z₁ z₂} g => ?_
    refine ihomHom_heq_of_eq (hobj z₁) (hobj z₂) _ _ fun {l} u x => ?_
    let ηl : SmallFunc (prodSmallCat (H.obj l) (F.obj l)) (G.obj l) := η.app l
    have hH : SmallFunc.comp (H.map w) (H.map u) = H.map (K.comp w u) := (H.map_comp w u).symm
    have hpair : ∀ {Φ Ψ : SmallFunc (H.obj k₁) (H.obj l)} (hΦ : Φ = Ψ),
        HEq (ηl.map (X := (Φ.obj z₁, x)) (Y := (Φ.obj z₂, x)) (Φ.map g, (F.obj l).id x))
            (ηl.map (X := (Ψ.obj z₁, x)) (Y := (Ψ.obj z₂, x)) (Ψ.map g, (F.obj l).id x)) := by
      intro Φ Ψ hΦ; cases hΦ; exact HEq.rfl
    exact hpair hH

private theorem funCat_curry_ev (K : SmallCat.{u}) {H F G : CatDiagram K}
    (η : CatDiagramHom ((funCatMonoidal K).tensorObj H F) G) :
    (funCatMonoidal K).comp ((funCatMonoidal K).tensorHom (funCatCurry K η) ((funCatMonoidal K).id F))
      (funCatEv K F G) = η :=
  catDiagramHom_ext fun k => smallFunc_ext
    (fun p => by
      change (η.app k).obj ((H.map (K.id k)).obj p.1, p.2) = (η.app k).obj p
      rw [H.map_id k]; rfl)
    (fun {p q} m => by
      let ηk : SmallFunc (prodSmallCat (H.obj k) (F.obj k)) (G.obj k) := η.app k
      change HEq
        ((G.obj k).comp
          (ηk.map (X := ((H.map (K.id k)).obj p.1, p.2)) (Y := ((H.map (K.id k)).obj p.1, q.2))
            ((H.obj k).id ((H.map (K.id k)).obj p.1), m.2))
          (ηk.map (X := ((H.map (K.id k)).obj p.1, q.2)) (Y := ((H.map (K.id k)).obj q.1, q.2))
            ((H.map (K.id k)).map m.1, (F.obj k).id q.2)))
        (ηk.map m)
      have hmc := ηk.map_comp
        (X := ((H.map (K.id k)).obj p.1, p.2))
        (Y := ((H.map (K.id k)).obj p.1, q.2))
        (Z := ((H.map (K.id k)).obj q.1, q.2))
        ((H.obj k).id ((H.map (K.id k)).obj p.1), m.2)
        ((H.map (K.id k)).map m.1, (F.obj k).id q.2)
      rw [← hmc]
      have hH := H.map_id k
      have hpair : ∀ {Φ : SmallFunc (H.obj k) (H.obj k)} (hΦ : Φ = SmallFunc.id (H.obj k)),
          HEq (ηk.map (X := (Φ.obj p.1, p.2)) (Y := (Φ.obj q.1, q.2))
                ((H.obj k).comp ((H.obj k).id (Φ.obj p.1)) (Φ.map m.1),
                 (F.obj k).comp m.2 ((F.obj k).id q.2)))
              (ηk.map m) := by
        intro Φ hΦ; cases hΦ
        dsimp only [SmallFunc.id]
        rw [(H.obj k).id_comp, (F.obj k).comp_id]
        exact HEq.rfl
      exact hpair hH)

private theorem funCat_curry_unique (K : SmallCat.{u}) {H F G : CatDiagram K}
    (η : CatDiagramHom ((funCatMonoidal K).tensorObj H F) G)
    (θ : CatDiagramHom H (ihomDiagram K F G))
    (hθ : (funCatMonoidal K).comp ((funCatMonoidal K).tensorHom θ ((funCatMonoidal K).id F))
      (funCatEv K F G) = η) :
    θ = funCatCurry K η := by
  have hobj_eq : ∀ (k : K.Obj) (z : (H.obj k).Obj),
      (θ.app k).obj z = ((funCatCurry K η).app k).obj z := fun k z =>
    ihomObj_ext fun {l} u => smallFunc_ext
      (fun x => by
        have hnat := congrArg (fun Φ : SmallFunc (H.obj k) (ihomSmallCat K F G l) =>
          ((Φ.obj z).app (K.id l)).obj x) (θ.naturality u)
        dsimp only [ihomDiagram, SmallFunc.comp] at hnat
        rw [K.comp_id u] at hnat
        have hev := congrArg (fun γ : CatDiagramHom ((funCatMonoidal K).tensorObj H F) G =>
          (γ.app l).obj ((H.map u).obj z, x)) hθ
        change (((θ.app l).obj ((H.map u).obj z)).app (K.id l)).obj x =
          (η.app l).obj ((H.map u).obj z, x) at hev
        exact hnat.symm.trans hev)
      (fun {x y} f => by
        have hnat := heq_func_map (congrArg (fun φ : IHomObj K F G l => φ.app (K.id l))
          (congrArg (fun Φ : SmallFunc (H.obj k) (ihomSmallCat K F G l) => Φ.obj z) (θ.naturality u))) f
        dsimp only [ihomDiagram, SmallFunc.comp] at hnat
        have h1 : HEq (((θ.app k).obj z).app u |>.map f)
            (((θ.app k).obj z).app (K.comp u (K.id l)) |>.map f) :=
          heq_func_map (ihomObj_app_eq ((θ.app k).obj z) (K.comp_id u).symm) f
        have hev := heq_func_map (congrArg (fun γ : CatDiagramHom ((funCatMonoidal K).tensorObj H F) G =>
          γ.app l) hθ) (a := ((H.map u).obj z, x)) (b := ((H.map u).obj z, y))
          ((H.obj l).id ((H.map u).obj z), f)
        change HEq ((G.obj l).comp
            ((((θ.app l).obj ((H.map u).obj z)).app (K.id l)).map f)
            ((((θ.app l).map ((H.obj l).id ((H.map u).obj z))).app (K.id l)).app y))
          ((η.app l).map (X := ((H.map u).obj z, x)) (Y := ((H.map u).obj z, y))
            ((H.obj l).id ((H.map u).obj z), f)) at hev
        rw [(θ.app l).map_id] at hev
        change HEq ((G.obj l).comp
            ((((θ.app l).obj ((H.map u).obj z)).app (K.id l)).map f)
            ((G.obj l).id ((((θ.app l).obj ((H.map u).obj z)).app (K.id l)).obj y))) _ at hev
        rw [(G.obj l).comp_id] at hev
        exact (h1.trans hnat.symm).trans hev)
  exact catDiagramHom_ext fun k => smallFunc_ext (hobj_eq k) fun {z₁ z₂} g =>
    ihomHom_heq_of_eq (hobj_eq k z₁) (hobj_eq k z₂) _ _ fun {l} u x => by
      have hnat_m := heq_func_map (θ.naturality u) g
      dsimp only [ihomDiagram, SmallFunc.comp] at hnat_m
      have h1 : HEq ((((θ.app k).map g).app u).app x)
          ((((θ.app k).map g).app (K.comp u (K.id l))).app x) :=
        ihomHom_app_heq ((θ.app k).map g) (K.comp_id u).symm x
      have h2 : HEq ((((θ.app k).map g).app (K.comp u (K.id l))).app x)
          ((((θ.app l).map ((H.map u).map g)).app (K.id l)).app x) := by
        have hstep : ∀ {φ₁ φ₂ ψ₁ ψ₂ : IHomObj K F G l} (hφ : φ₁ = φ₂) (hψ : ψ₁ = ψ₂)
            {μ₁ : IHomHom φ₁ ψ₁} {μ₂ : IHomHom φ₂ ψ₂}, HEq μ₁ μ₂ →
            HEq ((μ₁.app (K.id l)).app x) ((μ₂.app (K.id l)).app x) := by
          intro φ₁ φ₂ ψ₁ ψ₂ hφ hψ μ₁ μ₂ hm
          cases hφ; cases hψ; cases eq_of_heq hm; exact HEq.rfl
        exact hstep
          (congrArg (fun Φ : SmallFunc (H.obj k) (ihomSmallCat K F G l) => Φ.obj z₁) (θ.naturality u).symm)
          (congrArg (fun Φ : SmallFunc (H.obj k) (ihomSmallCat K F G l) => Φ.obj z₂) (θ.naturality u).symm)
          hnat_m.symm
      have hev := heq_func_map (congrArg (fun γ : CatDiagramHom ((funCatMonoidal K).tensorObj H F) G =>
        γ.app l) hθ) (a := ((H.map u).obj z₁, x)) (b := ((H.map u).obj z₂, x))
        ((H.map u).map g, (F.obj l).id x)
      change HEq ((G.obj l).comp
          ((((θ.app l).obj ((H.map u).obj z₁)).app (K.id l)).map ((F.obj l).id x))
          ((((θ.app l).map ((H.map u).map g)).app (K.id l)).app x))
        ((η.app l).map (X := ((H.map u).obj z₁, x)) (Y := ((H.map u).obj z₂, x))
          ((H.map u).map g, (F.obj l).id x)) at hev
      rw [(((θ.app l).obj ((H.map u).obj z₁)).app (K.id l)).map_id, (G.obj l).id_comp] at hev
      exact (h1.trans h2).trans hev

/-- Cartesian closed structure on `Fun(K, Cat)`. -/
private def funCatClosed (K : SmallCat.{u}) : ClosedStructure (funCatMonoidal K) where
  ihom := ihomDiagram K
  ev := funCatEv K
  curry := funCatCurry K
  curry_ev := funCat_curry_ev K
  curry_unique := funCat_curry_unique K

/-- `const_K : Cat → Fun(K, Cat)` is strictly strong monoidal (with identity coherence isos). -/
private def sConst (K : SmallCat.{u}) :
    StrongMonoidalStructure catMonoidal.{u} (funCatMonoidal K) (constFunc K) where
  eps := Iso.refl (funCatMonoidal K).toCat (funCatMonoidal K).unitObj
  mu := fun C D => Iso.refl (funCatMonoidal K).toCat ((constFunc K).obj (prodSmallCat C D))
  mu_nat := fun _ _ => catDiagramHom_ext fun _ => rfl
  mu_assoc := fun _ _ _ => catDiagramHom_ext fun _ => rfl
  mu_left_unit := fun _ => catDiagramHom_ext fun _ => rfl
  mu_right_unit := fun _ => catDiagramHom_ext fun _ => rfl

/-- The adjunction `const_K ⊣ lim_K`. -/
private def adjLim (K : SmallCat.{u}) : Adjunction (constFunc K) (limFunc K) where
  unit := fun _ =>
    { obj := fun x => { val := fun _ => x, compat := fun _ => rfl }
      map := fun f => { val := fun _ => f, compat := fun _ => HEq.rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unit_nat := fun _ => smallFunc_ext (fun _ => limObj_ext fun _ => rfl) (fun _ => HEq.rfl)
  counit := fun F =>
    { app := fun k => limProj F k
      naturality := fun u => smallFunc_ext (fun x => (x.compat u).symm) (fun f => (f.compat u).symm) }
  counit_nat := fun _ => catDiagramHom_ext fun _ => rfl
  left_triangle := fun _ => catDiagramHom_ext fun _ => rfl
  right_triangle := fun _ => smallFunc_ext (fun _ => limObj_ext fun _ => rfl) (fun _ => HEq.rfl)

/-- Canonical isomorphism `lim_K [F, G] ≅ Nat(F, G)` of hom-categories. -/
private def limIhomIso (K : SmallCat.{u}) (F G : CatDiagram K) :
    Iso catMonoidal.{u}.toCat ((limFunc K).obj ((funCatClosed K).ihom F G)) (natSmallCat F G) where
  hom :=
    { obj := fun c =>
        { app := fun k => (c.val k).app (K.id k)
          naturality := fun {k l} u => by
            have hc := congrArg (fun φ : IHomObj K F G l => φ.app (K.id l)) (c.compat u)
            dsimp only [funCatClosed, ihomDiagram] at hc
            rw [K.comp_id u] at hc
            rw [← hc]
            have hnat := (c.val k).nat (K.id k) u
            rw [K.id_comp u] at hnat
            exact hnat }
      map := fun {c₁ c₂} m =>
        { app := fun k => (m.val k).app (K.id k)
          naturality := fun {k l} u x => by
            have h1 := (m.val k).nat (K.id k) u x
            have h2 := ihomHom_app_heq (m.val k) (K.id_comp u) ((F.map u).obj x)
            have h3 := ihomHom_app_heq (m.val k) (K.comp_id u).symm ((F.map u).obj x)
            have h4 : HEq (((m.val k).app (K.comp u (K.id l))).app ((F.map u).obj x))
                (((m.val l).app (K.id l)).app ((F.map u).obj x)) := by
              have hstep : ∀ {φ₁ φ₂ ψ₁ ψ₂ : IHomObj K F G l} (hφ : φ₁ = φ₂) (hψ : ψ₁ = ψ₂)
                  {μ₁ : IHomHom φ₁ ψ₁} {μ₂ : IHomHom φ₂ ψ₂}, HEq μ₁ μ₂ →
                  HEq ((μ₁.app (K.id l)).app ((F.map u).obj x)) ((μ₂.app (K.id l)).app ((F.map u).obj x)) := by
                intro φ₁ φ₂ ψ₁ ψ₂ hφ hψ μ₁ μ₂ hm
                cases hφ; cases hψ; cases eq_of_heq hm; exact HEq.rfl
              exact hstep (c₁.compat u) (c₂.compat u) (m.compat u)
            exact ((h1.trans h2).trans h3).trans h4 }
      map_id := fun _ => mod_ext fun _ _ => rfl
      map_comp := fun _ _ => mod_ext fun _ _ => rfl }
  inv :=
    { obj := fun η =>
        { val := fun _ =>
            { app := fun {l} _ => η.app l
              nat := fun _ v => η.naturality v }
          compat := fun _ => ihomObj_ext fun _ => rfl }
      map := fun μ =>
        { val := fun _ =>
            { app := fun {l} _ => μ.app l
              nat := fun _ v x => μ.naturality v x }
          compat := fun _ => HEq.rfl }
      map_id := fun _ => limHom_ext fun _ => ihomHom_ext fun _ _ => rfl
      map_comp := fun _ _ => limHom_ext fun _ => ihomHom_ext fun _ _ => rfl }
  hom_inv_id := smallFunc_ext
    (fun c => limObj_ext fun k => ihomObj_ext fun {l} u => by
      dsimp only [SmallFunc.comp, SmallFunc.id]
      have hc := congrArg (fun φ : IHomObj K F G l => φ.app (K.id l)) (c.compat u)
      dsimp only [funCatClosed, ihomDiagram] at hc
      rw [K.comp_id u] at hc
      exact hc.symm)
    (fun {c₁ c₂} m => by
      have hlim : ∀ {x₁ x₂ y₁ y₂ : LimObj (ihomDiagram K F G)} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (f₁ : LimHom x₁ y₁) (f₂ : LimHom x₂ y₂),
          (∀ k {l} (u : K.Hom k l) x, HEq (((f₁.val k).app u).app x) (((f₂.val k).app u).app x)) →
          HEq f₁ f₂ := by
        intro x₁ x₂ y₁ y₂ hx hy f₁ f₂ hh
        cases hx; cases hy
        exact heq_of_eq (limHom_ext fun k => ihomHom_ext fun u x => eq_of_heq (hh k u x))
      refine hlim
        (limObj_ext fun k => ihomObj_ext fun {l} u => by
          dsimp only [SmallFunc.comp, SmallFunc.id]
          have hc := congrArg (fun φ : IHomObj K F G l => φ.app (K.id l)) (c₁.compat u)
          dsimp only [funCatClosed, ihomDiagram] at hc; rw [K.comp_id u] at hc; exact hc.symm)
        (limObj_ext fun k => ihomObj_ext fun {l} u => by
          dsimp only [SmallFunc.comp, SmallFunc.id]
          have hc := congrArg (fun φ : IHomObj K F G l => φ.app (K.id l)) (c₂.compat u)
          dsimp only [funCatClosed, ihomDiagram] at hc; rw [K.comp_id u] at hc; exact hc.symm)
        _ _ fun k {l} u x => ?_
      dsimp only [SmallFunc.comp, SmallFunc.id]
      have hstep : ∀ {φ₁ φ₂ ψ₁ ψ₂ : IHomObj K F G l} (hφ : φ₁ = φ₂) (hψ : ψ₁ = ψ₂)
          {μ₁ : IHomHom φ₁ ψ₁} {μ₂ : IHomHom φ₂ ψ₂}, HEq μ₁ μ₂ →
          HEq ((μ₁.app (K.id l)).app x) ((μ₂.app (K.id l)).app x) := by
        intro φ₁ φ₂ ψ₁ ψ₂ hφ hψ μ₁ μ₂ hm
        cases hφ; cases hψ; cases eq_of_heq hm; exact HEq.rfl
      exact (hstep (c₁.compat u) (c₂.compat u) (m.compat u)).symm.trans
        (ihomHom_app_heq (m.val k) (K.comp_id u) x))
  inv_hom_id := smallFunc_ext (fun _ => catDiagramHom_ext fun _ => rfl) (fun _ => HEq.rfl)

private theorem mod_heq_of_eq {K : SmallCat.{u}} {F G : CatDiagram K}
    {η₁ η₂ θ₁ θ₂ : CatDiagramHom F G} (hη : η₁ = η₂) (hθ : θ₁ = θ₂)
    (m₁ : Modification η₁ θ₁) (m₂ : Modification η₂ θ₂)
    (hh : ∀ (k : K.Obj) (x : (F.obj k).Obj), HEq ((m₁.app k).app x) ((m₂.app k).app x)) :
    HEq m₁ m₂ := by
  cases hη; cases hθ
  exact heq_of_eq (mod_ext fun k x => eq_of_heq (hh k x))

/-- Enriched isomorphism `τ_{lim_K} (Fun(K, Cat)_self) ≅ usualFun2Cat K`. -/
private def limEnrichedIso (K : SmallCat.{u}) :
    EnrichedIso
      (transferEnrich (doctrinalLax (sConst K) (adjLim K)) (selfEnrich (funCatClosed K)))
      (usualFun2Cat K) where
  objEquiv := Bijection.refl (CatDiagram K)
  homIso := limIhomIso K
  map_id := fun F => smallFunc_ext
    (fun _ => catDiagramHom_ext fun k => smallFunc_ext (fun _ => rfl) (fun _ => HEq.rfl))
    (fun _ => heq_of_eq (mod_ext fun k x => rfl))
  map_comp := fun (F G H : CatDiagram K) => by
    have hobj : ∀ p : (catMonoidal.{u}.tensorObj ((limFunc K).obj ((funCatClosed K).ihom G H))
        ((limFunc K).obj ((funCatClosed K).ihom F G))).Obj,
        (catMonoidal.{u}.comp
          ((transferEnrich (doctrinalLax (sConst K) (adjLim K)) (selfEnrich (funCatClosed K))).comp F G H)
          (limIhomIso K F H).hom).obj p =
        (catMonoidal.{u}.comp
          (catMonoidal.{u}.tensorHom (limIhomIso K G H).hom (limIhomIso K F G).hom)
          ((usualFun2Cat K).comp ((Bijection.refl (CatDiagram K)).toFun F)
            ((Bijection.refl (CatDiagram K)).toFun G)
            ((Bijection.refl (CatDiagram K)).toFun H))).obj p := fun p =>
      catDiagramHom_ext fun k => smallFunc_ext
        (fun x => by
          change ((p.1.val k).app (K.comp (K.id k) (K.id k))).obj
              (((p.2.val k).app (K.comp (K.id k) (K.id k))).obj x) =
            ((p.1.val k).app (K.id k)).obj (((p.2.val k).app (K.id k)).obj x)
          rw [K.id_comp (K.id k)])
        (fun {x y} f => by
          change HEq
            ((H.obj k).comp
              (((p.1.val k).app (K.comp (K.id k) (K.id k))).map
                ((G.obj k).comp
                  (((p.2.val k).app (K.comp (K.id k) (K.id k))).map f)
                  ((G.obj k).id (((p.2.val k).app (K.comp (K.id k) (K.id k))).obj y))))
              ((H.obj k).id (((p.1.val k).app (K.comp (K.id k) (K.id k))).obj
                (((p.2.val k).app (K.comp (K.id k) (K.id k))).obj y))))
            (((p.1.val k).app (K.id k)).map (((p.2.val k).app (K.id k)).map f))
          rw [K.id_comp (K.id k), (G.obj k).comp_id, (H.obj k).comp_id])
    refine smallFunc_ext hobj fun {p q} m => ?_
    refine mod_heq_of_eq (hobj p) (hobj q) _ _ fun k x => ?_
    change HEq
      ((H.obj k).comp
        (((p.1.val k).app (K.comp (K.id k) (K.id k))).map
          ((G.obj k).comp
            (((p.2.val k).app (K.comp (K.id k) (K.id k))).map ((F.obj k).id x))
            (((m.2.val k).app (K.comp (K.id k) (K.id k))).app x)))
        (((m.1.val k).app (K.comp (K.id k) (K.id k))).app
          (((q.2.val k).app (K.comp (K.id k) (K.id k))).obj x)))
      ((H.obj k).comp
        (((p.1.val k).app (K.id k)).map (((m.2.val k).app (K.id k)).app x))
        (((m.1.val k).app (K.id k)).app (((q.2.val k).app (K.id k)).obj x)))
    rw [K.id_comp (K.id k), ((p.2.val k).app (K.id k)).map_id, (G.obj k).id_comp]

private theorem limEnrichedIso_linearEv (K : SmallCat.{u}) (F G : CatDiagram K)
    (c : ((limFunc K).obj ((funCatClosed K).ihom F G)).Obj) :
    HEq (((limEnrichedIso K).homIso F G).hom.obj c)
      ((funCatMonoidal K).comp ((funCatMonoidal K).leftUnitor F).inv
        ((funCatMonoidal K).comp
          ((funCatMonoidal K).tensorHom ((constFunc K).map (pointFunc c))
            ((funCatMonoidal K).id F))
          (linearEv (funCatClosed K) (adjLim K) F G))) := by
  refine @heq_of_eq (CatDiagramHom F G) _ _ (catDiagramHom_ext fun k => smallFunc_ext
    (fun _ => rfl)
    (fun {x y} f => by
      change HEq (((c.val k).app (K.id k)).map f)
        ((G.obj k).comp (((c.val k).app (K.id k)).map f)
          ((G.obj k).id (((c.val k).app (K.id k)).obj y)))
      rw [(G.obj k).comp_id]))

/-! ### Part 3: Walking arrow specialization `K = Δ¹` and `d₁` -/

private def delta1Init (k : delta1.{u}.Obj) : delta1.{u}.Hom (ULift.up false) k :=
  ULift.up (PLift.up (Or.inl rfl))

/-- The adjunction `const_{Δ¹} ⊣ d₁`. -/
private def adjD1 : Adjunction (constFunc delta1.{u}) d1Func.{u} where
  unit := fun C => SmallFunc.id C
  unit_nat := fun _ => rfl
  counit := fun (F : CatDiagram delta1.{u}) =>
    { app := fun k =>
        match k with
        | ULift.up false => SmallFunc.id (F.obj (ULift.up false))
        | ULift.up true => F.map (delta1Init (ULift.up true))
      naturality := fun {k l} u => by
        cases k with | up bk =>
        cases l with | up bl =>
        cases bk <;> cases bl
        · exact congrArg (SmallFunc.comp (SmallFunc.id _)) (F.map_id (ULift.up false)).symm
        · rfl
        · cases u with | up pu => cases pu with | up h =>
          cases h with
          | inl h => exact False.elim (Bool.noConfusion h)
          | inr h => exact False.elim (Bool.noConfusion h)
        · exact (congrArg (SmallFunc.comp (F.map (delta1Init (ULift.up true)))) (F.map_id (ULift.up true))).symm }
  counit_nat := fun {F G} η => catDiagramHom_ext fun k => by
    cases k with | up b =>
    cases b
    · rfl
    · exact (η.naturality (delta1Init (ULift.up true))).symm
  left_triangle := fun C => catDiagramHom_ext fun k => by
    cases k with | up b =>
    cases b <;> rfl
  right_triangle := fun _ => rfl

/-- Canonical isomorphism `[F, G](0) ≅ Nat(F, G)` for `K = Δ¹`. -/
private def d1IhomIso (F G : CatDiagram delta1.{u}) :
    Iso catMonoidal.{u}.toCat (d1Func.obj ((funCatClosed delta1.{u}).ihom F G)) (natSmallCat F G) where
  hom :=
    { obj := fun φ =>
        { app := fun k => φ.app (delta1Init k)
          naturality := fun {k l} u => by
            have hcomp : delta1.comp (delta1Init k) u = delta1Init l := rfl
            rw [← hcomp]
            exact φ.nat (delta1Init k) u }
      map := fun μ =>
        { app := fun k => μ.app (delta1Init k)
          naturality := fun {k l} u x => by
            have hcomp : delta1.comp (delta1Init k) u = delta1Init l := rfl
            exact (μ.nat (delta1Init k) u x).trans (ihomHom_app_heq μ hcomp ((F.map u).obj x)) }
      map_id := fun _ => mod_ext fun _ _ => rfl
      map_comp := fun _ _ => mod_ext fun _ _ => rfl }
  inv :=
    { obj := fun η =>
        { app := fun {l} _ => η.app l
          nat := fun _ v => η.naturality v }
      map := fun μ =>
        { app := fun {l} _ => μ.app l
          nat := fun _ v x => μ.naturality v x }
      map_id := fun _ => ihomHom_ext fun _ _ => rfl
      map_comp := fun _ _ => ihomHom_ext fun _ _ => rfl }
  hom_inv_id := smallFunc_ext
    (fun φ => ihomObj_ext fun {l} u => by
      have hu : u = delta1Init l := rfl
      rw [hu]; rfl)
    (fun {φ ψ} μ => by
      have hhom : ∀ {φ₁ φ₂ ψ₁ ψ₂ : IHomObj delta1.{u} F G (ULift.up false)} (hφ : φ₁ = φ₂) (hψ : ψ₁ = ψ₂)
          (μ₁ : IHomHom φ₁ ψ₁) (μ₂ : IHomHom φ₂ ψ₂),
          (∀ {l} (u : delta1.{u}.Hom (ULift.up false) l) x, HEq ((μ₁.app u).app x) ((μ₂.app u).app x)) →
          HEq μ₁ μ₂ := by
        intro φ₁ φ₂ ψ₁ ψ₂ hφ hψ μ₁ μ₂ hh
        cases hφ; cases hψ
        exact heq_of_eq (ihomHom_ext fun u x => eq_of_heq (hh u x))
      exact hhom
        (ihomObj_ext fun {l} u => by have hu : u = delta1Init l := rfl; rw [hu]; rfl)
        (ihomObj_ext fun {l} u => by have hu : u = delta1Init l := rfl; rw [hu]; rfl)
        _ _ fun {l} u x => by
        have hu : delta1Init l = u := rfl
        exact ihomHom_app_heq μ hu x)
  inv_hom_id := smallFunc_ext (fun _ => catDiagramHom_ext fun _ => rfl) (fun _ => HEq.rfl)

/-- Enriched isomorphism `τ_{d₁} (Fun(Δ¹, Cat)_self) ≅ usualFun2Cat Δ¹`. -/
private def d1EnrichedIso :
    EnrichedIso
      (transferEnrich (doctrinalLax (sConst delta1.{u}) adjD1) (selfEnrich (funCatClosed delta1.{u})))
      (usualFun2Cat delta1.{u}) where
  objEquiv := Bijection.refl (CatDiagram delta1.{u})
  homIso := d1IhomIso
  map_id := fun F => smallFunc_ext
    (fun _ => catDiagramHom_ext fun k => smallFunc_ext (fun _ => rfl) (fun _ => HEq.rfl))
    (fun _ => heq_of_eq (mod_ext fun _ _ => rfl))
  map_comp := fun (F G H : CatDiagram delta1.{u}) => by
    have hobj : ∀ p : (catMonoidal.{u}.tensorObj (d1Func.obj ((funCatClosed delta1.{u}).ihom G H))
        (d1Func.obj ((funCatClosed delta1.{u}).ihom F G))).Obj,
        (catMonoidal.{u}.comp
          ((transferEnrich (doctrinalLax (sConst delta1.{u}) adjD1) (selfEnrich (funCatClosed delta1.{u}))).comp F G H)
          (d1IhomIso F H).hom).obj p =
        (catMonoidal.{u}.comp
          (catMonoidal.{u}.tensorHom (d1IhomIso G H).hom (d1IhomIso F G).hom)
          ((usualFun2Cat delta1.{u}).comp ((Bijection.refl (CatDiagram delta1.{u})).toFun F)
            ((Bijection.refl (CatDiagram delta1.{u})).toFun G)
            ((Bijection.refl (CatDiagram delta1.{u})).toFun H))).obj p := fun p =>
      catDiagramHom_ext fun k => smallFunc_ext
        (fun x => by
          cases k with | up b =>
          cases b <;> rfl)
        (fun {x y} f => by
          cases k with | up b =>
          cases b
          · change HEq
              ((H.obj (ULift.up false)).comp
                ((p.1.app (delta1Init (ULift.up false))).map
                  ((G.obj (ULift.up false)).comp
                    ((p.2.app (delta1Init (ULift.up false))).map f)
                    ((G.obj (ULift.up false)).id ((p.2.app (delta1Init (ULift.up false))).obj y))))
                ((H.obj (ULift.up false)).id ((p.1.app (delta1Init (ULift.up false))).obj
                  ((p.2.app (delta1Init (ULift.up false))).obj y))))
              ((p.1.app (delta1Init (ULift.up false))).map ((p.2.app (delta1Init (ULift.up false))).map f))
            rw [(G.obj (ULift.up false)).comp_id, (H.obj (ULift.up false)).comp_id]
          · change HEq
              ((H.obj (ULift.up true)).comp
                ((p.1.app (delta1Init (ULift.up true))).map
                  ((G.obj (ULift.up true)).comp
                    ((p.2.app (delta1Init (ULift.up true))).map f)
                    ((G.obj (ULift.up true)).id ((p.2.app (delta1Init (ULift.up true))).obj y))))
                ((H.obj (ULift.up true)).id ((p.1.app (delta1Init (ULift.up true))).obj
                  ((p.2.app (delta1Init (ULift.up true))).obj y))))
              ((p.1.app (delta1Init (ULift.up true))).map ((p.2.app (delta1Init (ULift.up true))).map f))
            rw [(G.obj (ULift.up true)).comp_id, (H.obj (ULift.up true)).comp_id])
    refine smallFunc_ext hobj fun {p q} m => ?_
    refine mod_heq_of_eq (hobj p) (hobj q) _ _ fun k x => ?_
    cases k with | up b =>
    cases b
    · change HEq
        ((H.obj (ULift.up false)).comp
          ((p.1.app (delta1Init (ULift.up false))).map
            ((G.obj (ULift.up false)).comp
              ((p.2.app (delta1Init (ULift.up false))).map ((F.obj (ULift.up false)).id x))
              ((m.2.app (delta1Init (ULift.up false))).app x)))
          ((m.1.app (delta1Init (ULift.up false))).app ((q.2.app (delta1Init (ULift.up false))).obj x)))
        ((H.obj (ULift.up false)).comp
          ((p.1.app (delta1Init (ULift.up false))).map ((m.2.app (delta1Init (ULift.up false))).app x))
          ((m.1.app (delta1Init (ULift.up false))).app ((q.2.app (delta1Init (ULift.up false))).obj x)))
      rw [(p.2.app (delta1Init (ULift.up false))).map_id, (G.obj (ULift.up false)).id_comp]
    · change HEq
        ((H.obj (ULift.up true)).comp
          ((p.1.app (delta1Init (ULift.up true))).map
            ((G.obj (ULift.up true)).comp
              ((p.2.app (delta1Init (ULift.up true))).map ((F.obj (ULift.up true)).id x))
              ((m.2.app (delta1Init (ULift.up true))).app x)))
          ((m.1.app (delta1Init (ULift.up true))).app ((q.2.app (delta1Init (ULift.up true))).obj x)))
        ((H.obj (ULift.up true)).comp
          ((p.1.app (delta1Init (ULift.up true))).map ((m.2.app (delta1Init (ULift.up true))).app x))
          ((m.1.app (delta1Init (ULift.up true))).app ((q.2.app (delta1Init (ULift.up true))).obj x)))
      rw [(p.2.app (delta1Init (ULift.up true))).map_id, (G.obj (ULift.up true)).id_comp]

private theorem d1EnrichedIso_linearEv (F G : CatDiagram delta1.{u})
    (c : (d1Func.obj ((funCatClosed delta1.{u}).ihom F G)).Obj) :
    HEq ((d1EnrichedIso.homIso F G).hom.obj c)
      ((funCatMonoidal delta1.{u}).comp ((funCatMonoidal delta1.{u}).leftUnitor F).inv
        ((funCatMonoidal delta1.{u}).comp
          ((funCatMonoidal delta1.{u}).tensorHom ((constFunc delta1.{u}).map (pointFunc c))
            ((funCatMonoidal delta1.{u}).id F))
          (linearEv (funCatClosed delta1.{u}) adjD1 F G))) := by
  refine @heq_of_eq (CatDiagramHom F G) _ _ (catDiagramHom_ext fun k => by
    cases k with | up b =>
    cases b
    · exact smallFunc_ext (fun _ => rfl) fun {x y} f => by
        change HEq ((c.app (delta1Init (ULift.up false))).map f)
          ((G.obj (ULift.up false)).comp ((c.app (delta1Init (ULift.up false))).map f)
            ((G.obj (ULift.up false)).id ((c.app (delta1Init (ULift.up false))).obj y)))
        rw [(G.obj (ULift.up false)).comp_id]
    · exact smallFunc_ext (fun _ => rfl) fun {x y} f => by
        change HEq ((c.app (delta1Init (ULift.up true))).map f)
          ((G.obj (ULift.up true)).comp ((c.app (delta1Init (ULift.up true))).map f)
            ((G.obj (ULift.up true)).id ((c.app (delta1Init (ULift.up true))).obj y)))
        rw [(G.obj (ULift.up true)).comp_id])

end OMA.P_mo_504502

theorem OMA.solution : type_of% @OMA.S_mo_504502.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W C α sα β adj
    refine ⟨OMA.P_mo_504502.doctrinalLax sα adj,
      OMA.P_mo_504502.selfEnrich C,
      OMA.P_mo_504502.transferEnrich (OMA.P_mo_504502.doctrinalLax sα adj) (OMA.P_mo_504502.selfEnrich C),
      OMA.P_mo_504502.transferEnrich (OMA.P_mo_504502.doctrinalLax sα adj) (OMA.P_mo_504502.selfEnrich C),
      { objEquiv := OMA.S_mo_504502.Bijection.refl W.Obj
        homIso := fun X Y => OMA.S_mo_504502.Iso.refl V.toCat (β.obj (C.ihom X Y))
        map_id := fun X => V.comp_id _
        map_comp := fun X Y Z => by dsimp only [OMA.S_mo_504502.Iso.refl, OMA.S_mo_504502.Bijection.refl]; rw [V.comp_id, V.tensor_id, V.id_comp] },
      ⟨rfl, fun _ _ => rfl⟩,
      ⟨fun X => C.curry_ev _, fun X Y Z => C.curry_ev _⟩,
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩,
      OMA.P_mo_504502.transfer_is_linear C sα adj,
      rfl,
      fun _ _ => HEq.rfl⟩
  · intro K
    refine ⟨OMA.P_mo_504502.funCatClosed K,
      OMA.P_mo_504502.sConst K,
      OMA.P_mo_504502.adjLim K,
      OMA.P_mo_504502.doctrinalLax (OMA.P_mo_504502.sConst K) (OMA.P_mo_504502.adjLim K),
      OMA.P_mo_504502.selfEnrich (OMA.P_mo_504502.funCatClosed K),
      OMA.P_mo_504502.transferEnrich
        (OMA.P_mo_504502.doctrinalLax (OMA.P_mo_504502.sConst K) (OMA.P_mo_504502.adjLim K))
        (OMA.P_mo_504502.selfEnrich (OMA.P_mo_504502.funCatClosed K)),
      OMA.P_mo_504502.limEnrichedIso K,
      fun _ _ _ => rfl,
      fun _ _ => rfl,
      ⟨rfl, fun _ _ => rfl⟩,
      ⟨fun F => (OMA.P_mo_504502.funCatClosed K).curry_ev _,
       fun F G H => (OMA.P_mo_504502.funCatClosed K).curry_ev _⟩,
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩,
      rfl,
      OMA.P_mo_504502.limEnrichedIso_linearEv K⟩
  · refine ⟨OMA.P_mo_504502.funCatClosed OMA.S_mo_504502.delta1,
      OMA.P_mo_504502.sConst OMA.S_mo_504502.delta1,
      OMA.P_mo_504502.adjD1,
      OMA.P_mo_504502.doctrinalLax (OMA.P_mo_504502.sConst OMA.S_mo_504502.delta1) OMA.P_mo_504502.adjD1,
      OMA.P_mo_504502.selfEnrich (OMA.P_mo_504502.funCatClosed OMA.S_mo_504502.delta1),
      OMA.P_mo_504502.transferEnrich
        (OMA.P_mo_504502.doctrinalLax (OMA.P_mo_504502.sConst OMA.S_mo_504502.delta1) OMA.P_mo_504502.adjD1)
        (OMA.P_mo_504502.selfEnrich (OMA.P_mo_504502.funCatClosed OMA.S_mo_504502.delta1)),
      OMA.P_mo_504502.d1EnrichedIso,
      fun _ => rfl,
      fun _ => rfl,
      ⟨rfl, fun _ _ => rfl⟩,
      ⟨fun F => (OMA.P_mo_504502.funCatClosed OMA.S_mo_504502.delta1).curry_ev _,
       fun F G H => (OMA.P_mo_504502.funCatClosed OMA.S_mo_504502.delta1).curry_ev _⟩,
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩,
      rfl,
      OMA.P_mo_504502.d1EnrichedIso_linearEv⟩
