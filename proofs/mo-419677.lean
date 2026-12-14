import OMAStatements.S_mo_419677
import Mathlib

namespace LabO
open OMA.S_mo_419677

theorem eq_inv_of_hom_comp {C : Cat} {X Y : C.Obj} (i : Iso C X Y) (m : C.Hom Y X)
    (h : C.comp i.hom m = C.id Y) : m = i.inv := by
  rw [← C.id_comp m, ← i.inv_hom, C.comp_assoc, h, C.comp_id]

theorem transport {C : Cat} {G : GroupData} (act : GAction C G) {A : C.Obj}
    (s : ∀ k : G.Carrier, C.Hom A ((act.act k).obj A)) {k k' : G.Carrier} (e : k = k') :
    C.comp (eqHom C (congrArg (fun k => (act.act k).obj A) e)) (s k) = s k' := by
  subst e
  exact C.id_comp _

theorem key {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.comp ((act.act g).map (C.comp X.coact (adj.counit X.obj)))
        (C.comp (gd.deckIso g (adj.R.obj X.obj)).hom X.coact) =
      C.comp (gd.deckIso g (adj.R.obj X.obj)).hom X.coact := by
  rw [← adj.counit_nat X.coact, (act.act g).map_comp, C.comp_assoc,
    ← C.comp_assoc ((act.act g).map (adj.L.map (adj.R.map X.coact))), gd.deckIso_nat,
    C.comp_assoc, X.coassoc_law,
    ← C.comp_assoc (gd.deckIso g (adj.R.obj (adj.L.obj (adj.R.obj X.obj)))).hom,
    ← gd.deckIso_nat, C.comp_assoc, ← C.comp_assoc, ← (act.act g).map_comp,
    adj.left_triangle, (act.act g).map_id, C.id_comp]

theorem one :
    ∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G} (gd : GaloisDeckData adj act) (X : Coalg adj),
      C.comp (act.actOne X.obj).hom (coalgToCocycle gd X G.one) = C.id X.obj := by
  intro C D G adj act gd X
  unfold coalgToCocycle compProj
  rw [← C.comp_assoc, ← C.comp_assoc, act.actOne_nat, C.comp_assoc (adj.counit X.obj),
    gd.deck_one, C.comp_id, X.counit_law]

theorem mul_lhs {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g h : G.Carrier) :
    C.comp (act.actMul g h X.obj).hom
        (C.comp (C.comp ((act.act (G.mul g h)).map (adj.counit X.obj))
          (gd.deckIso (G.mul g h) (adj.R.obj X.obj)).hom) X.coact) =
      C.comp ((act.act h).map ((act.act g).map (adj.counit X.obj)))
        (C.comp ((act.act h).map (gd.deckIso g (adj.R.obj X.obj)).hom)
          (C.comp (gd.deckIso h (adj.R.obj X.obj)).hom X.coact)) := by
  rw [← C.comp_assoc, ← C.comp_assoc, act.actMul_nat,
    C.comp_assoc ((act.act h).map ((act.act g).map (adj.counit X.obj))), gd.deck_mul,
    C.comp_assoc, C.comp_assoc]

theorem mul_rhs {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g h : G.Carrier) :
    C.comp ((act.act h).map (C.comp (C.comp ((act.act g).map (adj.counit X.obj))
          (gd.deckIso g (adj.R.obj X.obj)).hom) X.coact))
        (C.comp (C.comp ((act.act h).map (adj.counit X.obj))
          (gd.deckIso h (adj.R.obj X.obj)).hom) X.coact) =
      C.comp ((act.act h).map ((act.act g).map (adj.counit X.obj)))
        (C.comp ((act.act h).map (gd.deckIso g (adj.R.obj X.obj)).hom)
          (C.comp (gd.deckIso h (adj.R.obj X.obj)).hom X.coact)) := by
  rw [(act.act h).map_comp, (act.act h).map_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc,
    ← C.comp_assoc ((act.act h).map X.coact), ← (act.act h).map_comp, key gd X h]

theorem mul :
    ∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G} (gd : GaloisDeckData adj act) (X : Coalg adj) (g h : G.Carrier),
      C.comp (act.actMul g h X.obj).hom (coalgToCocycle gd X (G.mul g h)) =
        C.comp ((act.act h).map (coalgToCocycle gd X g)) (coalgToCocycle gd X h) := by
  intro C D G adj act gd X g h
  exact (mul_lhs gd X g h).trans (mul_rhs gd X g h).symm

theorem inv_left {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.comp (nikioInv gd X g) (coalgToCocycle gd X g) = C.id X.obj := by
  unfold nikioInv
  rw [C.comp_assoc, ← LabO.mul gd X (G.inv g) g, ← C.comp_assoc, act.actCancelL_eq,
    C.comp_assoc, transport act (coalgToCocycle gd X) (G.inv_mul g), LabO.one gd X]

theorem mul_inv_eq {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.comp (act.actMul g (G.inv g) X.obj).hom (coalgToCocycle gd X (G.mul g (G.inv g))) =
      (act.actCancelR g X.obj).inv := by
  apply eq_inv_of_hom_comp
  rw [← C.comp_assoc, act.actCancelR_eq, C.comp_assoc,
    transport act (coalgToCocycle gd X) (G.mul_inv g), LabO.one gd X]

theorem inv_right {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.comp (coalgToCocycle gd X g) (nikioInv gd X g) = C.id ((act.act g).obj X.obj) := by
  unfold nikioInv
  rw [← C.comp_assoc, ← act.actCancelL_nat g (coalgToCocycle gd X g), C.comp_assoc,
    ← (act.act g).map_comp, ← LabO.mul gd X g (G.inv g), mul_inv_eq gd X g,
    act.actCancel_triangle]

theorem inv :
    ∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G} (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier),
      C.comp (nikioInv gd X g) (coalgToCocycle gd X g) = C.id X.obj ∧
        C.comp (coalgToCocycle gd X g) (nikioInv gd X g) = C.id ((act.act g).obj X.obj) := by
  intro C D G adj act gd X g
  exact ⟨inv_left gd X g, inv_right gd X g⟩
end LabO

namespace LabJ
open OMA.S_mo_419677

theorem counit :
    ∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G} (bc : GaloisBaseChangeData adj act) (Y : HFP act),
      C.comp (adj.counit Y.obj) (bc.tuple Y.cocycle) = C.id Y.obj := by
  intro C D G adj act bc Y
  have h1 : C.comp (compProj bc.deck Y.obj G.one) (bc.tuple Y.cocycle) = Y.cocycle G.one :=
    bc.compProj_tuple Y.cocycle G.one
  have h2 := bc.deck.deck_one (adj.R.obj Y.obj)
  have h3 := act.actOne_nat (adj.counit Y.obj)
  calc C.comp (adj.counit Y.obj) (bc.tuple Y.cocycle)
      = C.comp (adj.counit Y.obj)
          (C.comp (C.id (adj.L.obj (adj.R.obj Y.obj))) (bc.tuple Y.cocycle)) := by
        rw [C.id_comp]
    _ = C.comp (adj.counit Y.obj)
          (C.comp (C.comp (act.actOne (adj.L.obj (adj.R.obj Y.obj))).hom
              (bc.deck.deckIso G.one (adj.R.obj Y.obj)).hom) (bc.tuple Y.cocycle)) := by
        rw [h2]
    _ = C.comp (C.comp (adj.counit Y.obj) (act.actOne (adj.L.obj (adj.R.obj Y.obj))).hom)
          (C.comp (bc.deck.deckIso G.one (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle)) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.comp (act.actOne Y.obj).hom ((act.act G.one).map (adj.counit Y.obj)))
          (C.comp (bc.deck.deckIso G.one (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle)) := by
        rw [h3]
    _ = C.comp (act.actOne Y.obj).hom
          (C.comp (compProj bc.deck Y.obj G.one) (bc.tuple Y.cocycle)) := by
        simp only [compProj, C.comp_assoc]
    _ = C.comp (act.actOne Y.obj).hom (Y.cocycle G.one) := by rw [h1]
    _ = C.id Y.obj := Y.cocycle_one

theorem proj_mul {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (A : C.Obj) (h g : G.Carrier) :
    C.comp (act.actMul h g A).hom (compProj gd A (G.mul h g)) =
      C.comp ((act.act g).map (compProj gd A h)) (gd.deckIso g (adj.R.obj A)).hom := by
  have e1 := act.actMul_nat h g (adj.counit A)
  have e2 := gd.deck_mul h g (adj.R.obj A)
  calc C.comp (act.actMul h g A).hom (compProj gd A (G.mul h g))
      = C.comp (C.comp (act.actMul h g A).hom ((act.act (G.mul h g)).map (adj.counit A)))
          (gd.deckIso (G.mul h g) (adj.R.obj A)).hom := by
        simp only [compProj, C.comp_assoc]
    _ = C.comp (C.comp ((act.act g).map ((act.act h).map (adj.counit A)))
            (act.actMul h g (adj.L.obj (adj.R.obj A))).hom)
          (gd.deckIso (G.mul h g) (adj.R.obj A)).hom := by
        rw [e1]
    _ = C.comp ((act.act g).map ((act.act h).map (adj.counit A)))
          (C.comp (act.actMul h g (adj.L.obj (adj.R.obj A))).hom
            (gd.deckIso (G.mul h g) (adj.R.obj A)).hom) := by
        simp only [C.comp_assoc]
    _ = C.comp ((act.act g).map ((act.act h).map (adj.counit A)))
          (C.comp ((act.act g).map (gd.deckIso h (adj.R.obj A)).hom)
            (gd.deckIso g (adj.R.obj A)).hom) := by
        rw [e2]
    _ = C.comp ((act.act g).map (compProj gd A h)) (gd.deckIso g (adj.R.obj A)).hom := by
        simp only [compProj, (act.act g).map_comp, C.comp_assoc]

theorem proj_mul_inv {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (A : C.Obj) (h g : G.Carrier) :
    C.comp (compProj gd A (G.mul h g)) (gd.deckIso g (adj.R.obj A)).inv =
      C.comp (act.actMul h g A).inv ((act.act g).map (compProj gd A h)) := by
  have p := proj_mul gd A h g
  have q1 := (act.actMul h g A).inv_hom
  have q2 := (gd.deckIso g (adj.R.obj A)).hom_inv
  calc C.comp (compProj gd A (G.mul h g)) (gd.deckIso g (adj.R.obj A)).inv
      = C.comp (C.comp (C.id ((act.act (G.mul h g)).obj A)) (compProj gd A (G.mul h g)))
          (gd.deckIso g (adj.R.obj A)).inv := by
        rw [C.id_comp]
    _ = C.comp (C.comp (C.comp (act.actMul h g A).inv (act.actMul h g A).hom)
            (compProj gd A (G.mul h g))) (gd.deckIso g (adj.R.obj A)).inv := by
        rw [q1]
    _ = C.comp (act.actMul h g A).inv
          (C.comp (C.comp (act.actMul h g A).hom (compProj gd A (G.mul h g)))
            (gd.deckIso g (adj.R.obj A)).inv) := by
        simp only [C.comp_assoc]
    _ = C.comp (act.actMul h g A).inv
          (C.comp (C.comp ((act.act g).map (compProj gd A h)) (gd.deckIso g (adj.R.obj A)).hom)
            (gd.deckIso g (adj.R.obj A)).inv) := by
        rw [p]
    _ = C.comp (act.actMul h g A).inv
          (C.comp ((act.act g).map (compProj gd A h))
            (C.comp (gd.deckIso g (adj.R.obj A)).hom (gd.deckIso g (adj.R.obj A)).inv)) := by
        simp only [C.comp_assoc]
    _ = C.comp (act.actMul h g A).inv ((act.act g).map (compProj gd A h)) := by
        rw [q2, C.comp_id]

theorem key_h {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) (g h : G.Carrier) :
    C.comp (compProj bc.deck Y.obj (G.mul h g))
        (C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).inv
          (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g))) =
      C.comp (compProj bc.deck Y.obj (G.mul h g)) (bc.tuple Y.cocycle) := by
  have p1 := proj_mul_inv bc.deck Y.obj h g
  have p2 : C.comp (compProj bc.deck Y.obj h) (bc.tuple Y.cocycle) = Y.cocycle h :=
    bc.compProj_tuple Y.cocycle h
  have p3 : C.comp (compProj bc.deck Y.obj (G.mul h g)) (bc.tuple Y.cocycle) =
      Y.cocycle (G.mul h g) := bc.compProj_tuple Y.cocycle (G.mul h g)
  have p4 := Y.cocycle_mul h g
  have p5 := (act.actMul h g Y.obj).inv_hom
  calc C.comp (compProj bc.deck Y.obj (G.mul h g))
        (C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).inv
          (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g)))
      = C.comp (C.comp (compProj bc.deck Y.obj (G.mul h g))
            (bc.deck.deckIso g (adj.R.obj Y.obj)).inv)
          (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g)) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.comp (act.actMul h g Y.obj).inv ((act.act g).map (compProj bc.deck Y.obj h)))
          (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g)) := by
        rw [p1]
    _ = C.comp (act.actMul h g Y.obj).inv
          (C.comp ((act.act g).map (C.comp (compProj bc.deck Y.obj h) (bc.tuple Y.cocycle)))
            (Y.cocycle g)) := by
        simp only [(act.act g).map_comp, C.comp_assoc]
    _ = C.comp (act.actMul h g Y.obj).inv
          (C.comp ((act.act g).map (Y.cocycle h)) (Y.cocycle g)) := by
        rw [p2]
    _ = C.comp (act.actMul h g Y.obj).inv
          (C.comp (act.actMul h g Y.obj).hom (Y.cocycle (G.mul h g))) := by
        rw [p4]
    _ = C.comp (C.comp (act.actMul h g Y.obj).inv (act.actMul h g Y.obj).hom)
          (Y.cocycle (G.mul h g)) := by
        simp only [C.comp_assoc]
    _ = Y.cocycle (G.mul h g) := by rw [p5, C.id_comp]
    _ = C.comp (compProj bc.deck Y.obj (G.mul h g)) (bc.tuple Y.cocycle) := p3.symm

theorem key_all {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) (g k : G.Carrier) :
    C.comp (compProj bc.deck Y.obj k)
        (C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).inv
          (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g))) =
      C.comp (compProj bc.deck Y.obj k) (bc.tuple Y.cocycle) := by
  have e : G.mul (G.mul k (G.inv g)) g = k := by
    rw [G.mul_assoc, G.inv_mul, G.mul_one]
  have hk := key_h bc Y g (G.mul k (G.inv g))
  rw [e] at hk
  exact hk

theorem tw_inv {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) (g : G.Carrier) :
    C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).inv
        (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g)) = bc.tuple Y.cocycle :=
  bc.tuple_uniq _ _ (fun k => key_all bc Y g k)

theorem tw {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) (g : G.Carrier) :
    C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g) =
      C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle) := by
  have s1 := tw_inv bc Y g
  have q := (bc.deck.deckIso g (adj.R.obj Y.obj)).hom_inv
  calc C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g)
      = C.comp (C.id ((act.act g).obj (adj.L.obj (adj.R.obj Y.obj))))
          (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g)) := by
        rw [C.id_comp]
    _ = C.comp (C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom
            (bc.deck.deckIso g (adj.R.obj Y.obj)).inv)
          (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g)) := by
        rw [q]
    _ = C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom
          (C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).inv
            (C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g))) := by
        simp only [C.comp_assoc]
    _ = C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle) := by
        rw [s1]

theorem side_left {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) (g : G.Carrier) :
    C.comp (compProj bc.deck (adj.L.obj (adj.R.obj Y.obj)) g)
        (C.comp (adj.L.map (adj.R.map (bc.tuple Y.cocycle))) (bc.tuple Y.cocycle)) =
      C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle) := by
  have n1 := bc.deck.deckIso_nat g (adj.R.map (bc.tuple Y.cocycle))
  have n2 := adj.counit_nat (bc.tuple Y.cocycle)
  have n3 : C.comp (compProj bc.deck Y.obj g) (bc.tuple Y.cocycle) = Y.cocycle g :=
    bc.compProj_tuple Y.cocycle g
  calc C.comp (compProj bc.deck (adj.L.obj (adj.R.obj Y.obj)) g)
        (C.comp (adj.L.map (adj.R.map (bc.tuple Y.cocycle))) (bc.tuple Y.cocycle))
      = C.comp ((act.act g).map (adj.counit (adj.L.obj (adj.R.obj Y.obj))))
          (C.comp (C.comp (bc.deck.deckIso g (adj.R.obj (adj.L.obj (adj.R.obj Y.obj)))).hom
              (adj.L.map (adj.R.map (bc.tuple Y.cocycle)))) (bc.tuple Y.cocycle)) := by
        simp only [compProj, C.comp_assoc]
    _ = C.comp ((act.act g).map (adj.counit (adj.L.obj (adj.R.obj Y.obj))))
          (C.comp (C.comp ((act.act g).map (adj.L.map (adj.R.map (bc.tuple Y.cocycle))))
              (bc.deck.deckIso g (adj.R.obj Y.obj)).hom) (bc.tuple Y.cocycle)) := by
        rw [n1]
    _ = C.comp ((act.act g).map (C.comp (adj.counit (adj.L.obj (adj.R.obj Y.obj)))
            (adj.L.map (adj.R.map (bc.tuple Y.cocycle)))))
          (C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle)) := by
        simp only [(act.act g).map_comp, C.comp_assoc]
    _ = C.comp ((act.act g).map (C.comp (bc.tuple Y.cocycle) (adj.counit Y.obj)))
          (C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle)) := by
        rw [n2]
    _ = C.comp ((act.act g).map (bc.tuple Y.cocycle))
          (C.comp (compProj bc.deck Y.obj g) (bc.tuple Y.cocycle)) := by
        simp only [compProj, (act.act g).map_comp, C.comp_assoc]
    _ = C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g) := by rw [n3]
    _ = C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle) := tw bc Y g

theorem side_right {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) (g : G.Carrier) :
    C.comp (compProj bc.deck (adj.L.obj (adj.R.obj Y.obj)) g)
        (C.comp (adj.L.map (adj.unit (adj.R.obj Y.obj))) (bc.tuple Y.cocycle)) =
      C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle) := by
  have n1 := bc.deck.deckIso_nat g (adj.unit (adj.R.obj Y.obj))
  have n2 := adj.left_triangle (adj.R.obj Y.obj)
  calc C.comp (compProj bc.deck (adj.L.obj (adj.R.obj Y.obj)) g)
        (C.comp (adj.L.map (adj.unit (adj.R.obj Y.obj))) (bc.tuple Y.cocycle))
      = C.comp ((act.act g).map (adj.counit (adj.L.obj (adj.R.obj Y.obj))))
          (C.comp (C.comp (bc.deck.deckIso g (adj.R.obj (adj.L.obj (adj.R.obj Y.obj)))).hom
              (adj.L.map (adj.unit (adj.R.obj Y.obj)))) (bc.tuple Y.cocycle)) := by
        simp only [compProj, C.comp_assoc]
    _ = C.comp ((act.act g).map (adj.counit (adj.L.obj (adj.R.obj Y.obj))))
          (C.comp (C.comp ((act.act g).map (adj.L.map (adj.unit (adj.R.obj Y.obj))))
              (bc.deck.deckIso g (adj.R.obj Y.obj)).hom) (bc.tuple Y.cocycle)) := by
        rw [n1]
    _ = C.comp ((act.act g).map (C.comp (adj.counit (adj.L.obj (adj.R.obj Y.obj)))
            (adj.L.map (adj.unit (adj.R.obj Y.obj)))))
          (C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle)) := by
        simp only [(act.act g).map_comp, C.comp_assoc]
    _ = C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle) := by
        rw [n2, (act.act g).map_id, C.id_comp]

theorem coassoc :
    ∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G} (bc : GaloisBaseChangeData adj act) (Y : HFP act),
      C.comp (adj.L.map (adj.R.map (bc.tuple Y.cocycle))) (bc.tuple Y.cocycle) =
        C.comp (adj.L.map (adj.unit (adj.R.obj Y.obj))) (bc.tuple Y.cocycle) := by
  intro C D G adj act bc Y
  exact bc.tuple_uniq _ _ (fun g => (side_left bc Y g).trans (side_right bc Y g).symm)
end LabJ

namespace LabM
open OMA.S_mo_419677

theorem proj_nat {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) {A₁ A₂ : C.Obj} (u : C.Hom A₁ A₂) (g : G.Carrier) :
    C.comp ((act.act g).map u) (compProj gd A₁ g) =
      C.comp (compProj gd A₂ g) (adj.L.map (adj.R.map u)) := by
  calc C.comp ((act.act g).map u)
          (C.comp ((act.act g).map (adj.counit A₁)) (gd.deckIso g (adj.R.obj A₁)).hom)
      = C.comp (C.comp ((act.act g).map u) ((act.act g).map (adj.counit A₁)))
          (gd.deckIso g (adj.R.obj A₁)).hom := (C.comp_assoc _ _ _).symm
    _ = C.comp ((act.act g).map (C.comp u (adj.counit A₁)))
          (gd.deckIso g (adj.R.obj A₁)).hom := by rw [(act.act g).map_comp]
    _ = C.comp ((act.act g).map (C.comp (adj.counit A₂) (adj.L.map (adj.R.map u))))
          (gd.deckIso g (adj.R.obj A₁)).hom := by rw [adj.counit_nat]
    _ = C.comp (C.comp ((act.act g).map (adj.counit A₂)) ((act.act g).map (adj.L.map (adj.R.map u))))
          (gd.deckIso g (adj.R.obj A₁)).hom := by rw [(act.act g).map_comp]
    _ = C.comp ((act.act g).map (adj.counit A₂))
          (C.comp ((act.act g).map (adj.L.map (adj.R.map u))) (gd.deckIso g (adj.R.obj A₁)).hom) :=
        C.comp_assoc _ _ _
    _ = C.comp ((act.act g).map (adj.counit A₂))
          (C.comp (gd.deckIso g (adj.R.obj A₂)).hom (adj.L.map (adj.R.map u))) := by
        rw [gd.deckIso_nat]
    _ = C.comp (C.comp ((act.act g).map (adj.counit A₂)) (gd.deckIso g (adj.R.obj A₂)).hom)
          (adj.L.map (adj.R.map u)) := (C.comp_assoc _ _ _).symm

theorem fwd :
    ∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G} (gd : GaloisDeckData adj act) (X₁ X₂ : Coalg adj)
      (u : C.Hom X₁.obj X₂.obj),
      C.comp (adj.L.map (adj.R.map u)) X₁.coact = C.comp X₂.coact u →
      ∀ g : G.Carrier,
        C.comp ((act.act g).map u) (coalgToCocycle gd X₁ g) = C.comp (coalgToCocycle gd X₂ g) u := by
  intro C D G adj act gd X₁ X₂ u hu g
  calc C.comp ((act.act g).map u) (C.comp (compProj gd X₁.obj g) X₁.coact)
      = C.comp (C.comp ((act.act g).map u) (compProj gd X₁.obj g)) X₁.coact :=
        (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp (compProj gd X₂.obj g) (adj.L.map (adj.R.map u))) X₁.coact := by
        rw [proj_nat gd u g]
    _ = C.comp (compProj gd X₂.obj g) (C.comp (adj.L.map (adj.R.map u)) X₁.coact) :=
        C.comp_assoc _ _ _
    _ = C.comp (compProj gd X₂.obj g) (C.comp X₂.coact u) := by rw [hu]
    _ = C.comp (C.comp (compProj gd X₂.obj g) X₂.coact) u := (C.comp_assoc _ _ _).symm

theorem bwd :
    ∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G} (bc : GaloisBaseChangeData adj act) (X₁ X₂ : Coalg adj)
      (u : C.Hom X₁.obj X₂.obj),
      (∀ g : G.Carrier,
        C.comp ((act.act g).map u) (coalgToCocycle bc.deck X₁ g) = C.comp (coalgToCocycle bc.deck X₂ g) u) →
      C.comp (adj.L.map (adj.R.map u)) X₁.coact = C.comp X₂.coact u := by
  intro C D G adj act bc X₁ X₂ u hu
  apply bc.tuple_uniq
  intro g
  calc C.comp (compProj bc.deck X₂.obj g) (C.comp (adj.L.map (adj.R.map u)) X₁.coact)
      = C.comp (C.comp (compProj bc.deck X₂.obj g) (adj.L.map (adj.R.map u))) X₁.coact :=
        (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp ((act.act g).map u) (compProj bc.deck X₁.obj g)) X₁.coact := by
        rw [proj_nat bc.deck u g]
    _ = C.comp ((act.act g).map u) (C.comp (compProj bc.deck X₁.obj g) X₁.coact) :=
        C.comp_assoc _ _ _
    _ = C.comp (C.comp (compProj bc.deck X₂.obj g) X₂.coact) u := hu g
    _ = C.comp (compProj bc.deck X₂.obj g) (C.comp X₂.coact u) := C.comp_assoc _ _ _

end LabM

namespace LabE
open OMA.S_mo_419677

/-- Two coalgebras with the same object and the same coaction are equal. -/
theorem coalg_ext {C D : Cat} {adj : Adjunction C D} (X Y : Coalg adj)
    (h : X.obj = Y.obj) (h2 : HEq X.coact Y.coact) : X = Y := by
  cases X with
  | mk o1 c1 p1 q1 =>
    cases Y with
    | mk o2 c2 p2 q2 =>
      cases h
      cases h2
      rfl

/-- Two homotopy fixed points with the same object and the same cocycle family are equal. -/
theorem hfp_ext {C : Cat} {G : GroupData} {act : GAction C G} (X Y : HFP act)
    (h : X.obj = Y.obj) (h2 : HEq X.cocycle Y.cocycle) : X = Y := by
  cases X with
  | mk o1 c1 i1 p1 q1 =>
    cases Y with
    | mk o2 c2 i2 p2 q2 =>
      cases h
      cases h2
      rfl

/-- Coalgebra to homotopy fixed point: the cocycle is the explicit composite. -/
def toHFP {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (X : Coalg adj) : HFP act where
  obj := X.obj
  cocycle := fun g => coalgToCocycle bc.deck X g
  cocycle_iso := fun g => ⟨nikioInv bc.deck X g, LabO.inv bc.deck X g⟩
  cocycle_one := LabO.one bc.deck X
  cocycle_mul := fun g h => LabO.mul bc.deck X g h

/-- Homotopy fixed point to coalgebra: the coaction is the tuple of the cocycle. -/
def toCoalg {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) : Coalg adj where
  obj := Y.obj
  coact := bc.tuple Y.cocycle
  counit_law := LabJ.counit bc Y
  coassoc_law := LabJ.coassoc bc Y

theorem toCoalg_toHFP {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (X : Coalg adj) : toCoalg bc (toHFP bc X) = X := by
  apply coalg_ext (toCoalg bc (toHFP bc X)) X rfl
  apply heq_of_eq
  show bc.tuple (fun g => coalgToCocycle bc.deck X g) = X.coact
  apply bc.tuple_uniq
  intro g
  rw [bc.compProj_tuple]
  rfl

theorem toHFP_toCoalg {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) : toHFP bc (toCoalg bc Y) = Y := by
  apply hfp_ext (toHFP bc (toCoalg bc Y)) Y rfl
  apply heq_of_eq
  show (fun g => coalgToCocycle bc.deck (toCoalg bc Y) g) = Y.cocycle
  funext g
  show C.comp (compProj bc.deck Y.obj g) (bc.tuple Y.cocycle) = Y.cocycle g
  exact bc.compProj_tuple Y.cocycle g

/-- The bijection on objects. -/
def objEquiv {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) : Coalg adj ≃ HFP act where
  toFun := toHFP bc
  invFun := toCoalg bc
  left_inv := toCoalg_toHFP bc
  right_inv := toHFP_toCoalg bc

/-- The bijection on morphisms; the underlying morphism is unchanged. -/
def homEquiv {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (X₁ X₂ : Coalg adj) :
    CoalgHom X₁ X₂ ≃ HFPHom (objEquiv bc X₁) (objEquiv bc X₂) where
  toFun := fun f => ⟨f.hom, LabM.fwd bc.deck X₁ X₂ f.hom f.comm⟩
  invFun := fun k => ⟨k.hom, LabM.bwd bc X₁ X₂ k.hom k.equivar⟩
  left_inv := fun f => by cases f; rfl
  right_inv := fun k => by cases k; rfl

theorem equiv :
    ∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
        (bc : GaloisBaseChangeData adj act),
      ∃ eObj : Coalg adj ≃ HFP act,
        (∀ X : Coalg adj, (eObj X).obj = X.obj ∧
          ∀ g : G.Carrier, HEq ((eObj X).cocycle g) (coalgToCocycle bc.deck X g)) ∧
        (∀ Y : HFP act, (eObj.symm Y).obj = Y.obj ∧
          HEq (eObj.symm Y).coact (bc.tuple Y.cocycle)) ∧
        (∀ X₁ X₂ : Coalg adj,
          ∃ eHom : CoalgHom X₁ X₂ ≃ HFPHom (eObj X₁) (eObj X₂),
            ∀ f : CoalgHom X₁ X₂, HEq (eHom f).hom f.hom) := by
  intro C D G adj act bc
  exact ⟨objEquiv bc, fun X => ⟨rfl, fun g => HEq.rfl⟩, fun Y => ⟨rfl, HEq.rfl⟩,
    fun X₁ X₂ => ⟨homEquiv bc X₁ X₂, fun f => HEq.rfl⟩⟩
end LabE

namespace LabV
open OMA.S_mo_419677

def pick {Z A : Bool → Type} (u : ∀ g : Bool, ∀ x : Bool, Z x → A (z2Mul g x)) :
    ∀ x : Bool, Z x → ∀ x' : Bool, A x'
  | false, z, false => u false false z
  | false, z, true => u true false z
  | true, z, false => u true true z
  | true, z, true => u false true z

def covTuple {Z A : (discSh Bool).Obj}
    (u : ∀ g : z2Group.Carrier, (discSh Bool).Hom Z ((covGAction.act g).obj A)) :
    (discSh Bool).Hom Z (covAdj.L.obj (covAdj.R.obj A)) :=
  fun x z p => pick (Z := Z) (A := A) u x z p.1

theorem compProj_apply (A : (discSh Bool).Obj) (g x : Bool)
    (s : (covAdj.L.obj (covAdj.R.obj A)) x) :
    compProj covDeckData A g x s = s ⟨z2Mul g x, rfl⟩ := rfl

def covBCData : GaloisBaseChangeData covAdj covGAction where
  deck := covDeckData
  tuple := fun {Z A} u => covTuple u
  compProj_tuple := by
    intro Z A u g
    funext x z
    cases g <;> cases x <;> rfl
  tuple_uniq := by
    intro Z A f₁ f₂ H
    funext x z p
    obtain ⟨x', hx'⟩ := p
    cases x <;> cases x'
    · exact congrFun (congrFun (H false) false) z
    · exact congrFun (congrFun (H true) false) z
    · exact congrFun (congrFun (H true) true) z
    · exact congrFun (congrFun (H false) true) z

theorem covBC :
    ∃ bc : GaloisBaseChangeData covAdj covGAction, bc.deck = covDeckData :=
  ⟨covBCData, rfl⟩

def twC : Bool → Bool → Bool → Bool
  | false, b, false => b
  | false, b, true => !b
  | true, b, false => !b
  | true, b, true => b

def twCoalg : Coalg covAdj where
  obj := fun _ => Bool
  coact := fun x b p => twC x b p.1
  counit_law := by
    funext x b
    cases x <;> cases b <;> rfl
  coassoc_law := by
    funext x b p q
    obtain ⟨x', hx'⟩ := p
    obtain ⟨x'', hx''⟩ := q
    cases x <;> cases x' <;> cases x'' <;> cases b <;> rfl

theorem twisted :
    (¬ HEq (covTwistedHFP.cocycle true) ((discSh Bool).id covTwistedHFP.obj)) ∧
      ∃ X : Coalg covAdj, X.obj = covTwistedHFP.obj ∧
        ∀ g : Bool, HEq (coalgToCocycle covDeckData X g) (covTwistedHFP.cocycle g) := by
  refine ⟨?_, twCoalg, rfl, ?_⟩
  · intro h
    have h2 : (fun (_ : Bool) (b : Bool) => z2Mul true b) = (fun (_ : Bool) (b : Bool) => b) :=
      eq_of_heq h
    have h3 : z2Mul true false = false := congrFun (congrFun h2 false) false
    exact Bool.noConfusion h3
  · intro g
    apply heq_of_eq
    funext x b
    cases g <;> cases x <;> cases b <;> rfl

end LabV

namespace LabD
open OMA.S_mo_419677

/-- The component at y of the coaction of a coalgebra of covAdj, applied to s over x. -/
def cov (X : Coalg covAdj) (x : Bool) (s : X.obj x) (y : Bool) : X.obj y :=
  (X.coact x s : ∀ p : { x' : Bool // covMap x' = covMap x }, X.obj p.1) ⟨y, rfl⟩

/-- Pointwise form of the counit law. -/
theorem counit_cov (X : Coalg covAdj) (x : Bool) (s : X.obj x) : cov X x s x = s :=
  congrFun (congrFun X.counit_law x) s

/-- Pointwise form of the coassociativity law. -/
theorem coassoc_cov (X : Coalg covAdj) (x : Bool) (s : X.obj x) (y z : Bool) :
    cov X y (cov X x s y) z = cov X x s z :=
  congrFun (congrFun (congrFun (congrFun X.coassoc_law x) s) ⟨y, rfl⟩) ⟨z, rfl⟩

/-- The comparison map from the descended object. -/
def descHom (X : Coalg covAdj) :
    CoalgHom (comparisonCoalg covAdj (fun _ => X.obj false)) X where
  hom := fun x s => cov X false s x
  comm := by
    funext x s p
    exact (coassoc_cov X false s x p.1).symm

/-- The inverse comparison map. -/
def descInv (X : Coalg covAdj) :
    CoalgHom X (comparisonCoalg covAdj (fun _ => X.obj false)) where
  hom := fun x s => cov X x s false
  comm := by
    funext x s p
    exact coassoc_cov X x s p.1 false

/-- The comparison isomorphism. -/
def descIso (X : Coalg covAdj) :
    CoalgIso (comparisonCoalg covAdj (fun _ => X.obj false)) X where
  hom := descHom X
  inv := descInv X
  inv_hom := by
    funext x s
    exact (coassoc_cov X false s x false).trans (counit_cov X false s)
  hom_inv := by
    funext x s
    exact (coassoc_cov X x s false x).trans (counit_cov X x s)

theorem descent :
    ∃ D : Coalg covAdj → (Unit → Type),
      (∀ B : Unit → Type, Nonempty (Iso (discSh Unit) (D (comparisonCoalg covAdj B)) B)) ∧
      (∀ X : Coalg covAdj, Nonempty (CoalgIso (comparisonCoalg covAdj (D X)) X)) := by
  refine ⟨fun X _ => X.obj false, ?_, ?_⟩
  · intro B
    exact ⟨⟨fun _ b => b, fun _ b => b, rfl, rfl⟩⟩
  · intro X
    exact ⟨descIso X⟩

end LabD

namespace LabR
open OMA.S_mo_419677

theorem bool_ne_not (b : Bool) : b ≠ !b := by
  cases b <;> decide

theorem noBC :
    ¬ ∃ bc : GaloisBaseChangeData ramAdj ramGAction, bc.deck = ramDeckData := by
  rintro ⟨⟨deck, tuple, ct, tu⟩, hbc⟩
  dsimp only at hbc
  subst hbc
  have h := @ct (fun _ => Unit) (fun _ => Bool) (fun g _ _ => g)
  have h0 : _ = false := congrFun (congrFun (h false) ThreePt.p2) ()
  have h1 : _ = true := congrFun (congrFun (h true) ThreePt.p2) ()
  exact Bool.false_ne_true (h0.symm.trans h1)

theorem sigma_p2 (X : Coalg ramAdj) (s : X.obj ThreePt.p2) :
    coalgToCocycle ramDeckData X true ThreePt.p2 s = s :=
  congrFun (congrFun X.counit_law ThreePt.p2) s

theorem noIso :
    ∀ (X : Coalg ramAdj) (H : HFP ramGAction),
      H.obj = X.obj →
      (∀ g : Bool, HEq (H.cocycle g) (coalgToCocycle ramDeckData X g)) →
      ¬ Nonempty (HFPIso H ramTwistedHFP) := by
  intro X H hobj hcoc
  obtain ⟨Hobj, Hcoc, Hiso, Hone, Hmul⟩ := H
  dsimp only at hobj
  subst hobj
  rintro ⟨iso⟩
  have hc : Hcoc true = coalgToCocycle ramDeckData X true := eq_of_heq (hcoc true)
  have e := iso.hom.equivar true
  have e2 := congrFun (congrFun e ThreePt.p2) (iso.inv.hom ThreePt.p2 true)
  have key : Hcoc true ThreePt.p2 (iso.inv.hom ThreePt.p2 true) = iso.inv.hom ThreePt.p2 true := by
    rw [hc]
    exact sigma_p2 X (iso.inv.hom ThreePt.p2 true)
  have e3 : iso.hom.hom ThreePt.p2 (Hcoc true ThreePt.p2 (iso.inv.hom ThreePt.p2 true)) =
      !(iso.hom.hom ThreePt.p2 (iso.inv.hom ThreePt.p2 true)) := e2
  rw [key] at e3
  exact bool_ne_not _ e3

end LabR

namespace LabA
open OMA.S_mo_419677
theorem result : type_of% @OMA.S_mo_419677.main :=
  ⟨fun gd X => ⟨LabO.one gd X, LabO.mul gd X, LabO.inv gd X⟩, fun bc => LabE.equiv bc,
    ⟨LabV.covBC, LabD.descent, LabV.twisted⟩, ⟨LabR.noBC, LabR.noIso⟩⟩
end LabA

theorem OMA.solution : type_of% @OMA.S_mo_419677.main := LabA.result
