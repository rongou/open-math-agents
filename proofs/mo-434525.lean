import OMAStatements.S_mo_434525

namespace OMA.P_mo_434525

open OMA.S_mo_434525

/-!
# Proof for MO-434525: Reconstructing an Affine Scheme from Its Category of Locally Free Sheaves
-/

-- ============================================================================
-- Section 1: Basic algebraic helpers for CommRingS, RModS, RModHomS
-- ============================================================================

private lemma ring_zero_add (R : CommRingS) (a : R.R) : R.add R.zero a = a :=
  Eq.trans (R.add_comm R.zero a) (R.add_zero a)

private lemma ring_one_mul (R : CommRingS) (a : R.R) : R.mul R.one a = a :=
  Eq.trans (R.mul_comm R.one a) (R.mul_one a)

private lemma ring_add_cancel_right (R : CommRingS) {a b c : R.R}
    (h : R.add a c = R.add b c) : a = b := by
  have h1 := congrArg (fun u => R.add u (R.neg c)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_zero, R.add_zero] at h1
  exact h1

private lemma ring_mul_zero (R : CommRingS) (a : R.R) : R.mul a R.zero = R.zero := by
  apply ring_add_cancel_right R (c := R.mul a R.zero)
  rw [← R.left_distrib, R.add_zero, ring_zero_add]

private lemma ring_zero_mul (R : CommRingS) (a : R.R) : R.mul R.zero a = R.zero :=
  Eq.trans (R.mul_comm R.zero a) (ring_mul_zero R a)

private lemma mod_zero_add {R : CommRingS} (M : RModS R) (x : M.M) : M.add M.zero x = x :=
  Eq.trans (M.add_comm M.zero x) (M.add_zero x)

private lemma mod_add_cancel_right {R : CommRingS} (M : RModS R) {x y z : M.M}
    (h : M.add x z = M.add y z) : x = y := by
  have h1 := congrArg (fun u => M.add u (M.neg z)) h
  rw [M.add_assoc, M.add_assoc, M.add_neg, M.add_zero, M.add_zero] at h1
  exact h1

private lemma mod_zero_smul {R : CommRingS} (M : RModS R) (x : M.M) :
    M.smul R.zero x = M.zero := by
  apply mod_add_cancel_right M (z := M.smul R.zero x)
  rw [← M.add_smul, R.add_zero, mod_zero_add]

private lemma rmodHom_ext {R : CommRingS} {M N : RModS R} {f g : RModHomS M N}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  congr 1
  funext x
  exact h x

private lemma rmodHom_comp_assoc {R : CommRingS} {K L M N : RModS R}
    (h : RModHomS M N) (g : RModHomS L M) (f : RModHomS K L) :
    RModHomS.comp (RModHomS.comp h g) f = RModHomS.comp h (RModHomS.comp g f) :=
  rmodHom_ext fun _ => rfl

private lemma rmodHom_id_comp {R : CommRingS} {M N : RModS R} (f : RModHomS M N) :
    RModHomS.comp (RModHomS.id N) f = f :=
  rmodHom_ext fun _ => rfl

private lemma rmodHom_comp_id {R : CommRingS} {M N : RModS R} (f : RModHomS M N) :
    RModHomS.comp f (RModHomS.id M) = f :=
  rmodHom_ext fun _ => rfl

private lemma rmodHom_comp_homAdd {R : CommRingS} {L M N : RModS R}
    (g : RModHomS M N) (f1 f2 : RModHomS L M) :
    RModHomS.comp g (homAdd f1 f2) = homAdd (RModHomS.comp g f1) (RModHomS.comp g f2) :=
  rmodHom_ext fun x => g.map_add (f1.fn x) (f2.fn x)

private lemma rmodHom_homAdd_comp {R : CommRingS} {L M N : RModS R}
    (g1 g2 : RModHomS M N) (f : RModHomS L M) :
    RModHomS.comp (homAdd g1 g2) f = homAdd (RModHomS.comp g1 f) (RModHomS.comp g2 f) :=
  rmodHom_ext fun _ => rfl

private lemma rmodHom_comp_homKSmul {k : CommRingS} {R : CommAlgS k}
    {L M N : RModS R.toCommRingS} (c : k.R) (g : RModHomS M N) (f : RModHomS L M) :
    RModHomS.comp g (homKSmul c f) = homKSmul c (RModHomS.comp g f) :=
  rmodHom_ext fun x => g.map_smul (R.algMap.fn c) (f.fn x)

private lemma rmodHom_homKSmul_comp {k : CommRingS} {R : CommAlgS k}
    {L M N : RModS R.toCommRingS} (c : k.R) (g : RModHomS M N) (f : RModHomS L M) :
    RModHomS.comp (homKSmul c g) f = homKSmul c (RModHomS.comp g f) :=
  rmodHom_ext fun _ => rfl

private lemma natEndo_ext {R : CommRingS} {e1 e2 : NatEndo R}
    (h : ∀ P, e1.app P = e2.app P) : e1 = e2 := by
  cases e1
  cases e2
  congr 1
  funext P
  exact h P

-- ============================================================================
-- Section 2: Center Reconstruction (Part 1a)
-- ============================================================================

private def evalCenter (R : CommRingS) (eta : NatEndo R) : R.R :=
  (eta.app (freeFgProj R 1)).fn (fun _ => R.one) ⟨0, Nat.zero_lt_one⟩

private def evalAtHom {R : CommRingS} (P : FgProjMod R) (x : P.mod.M) :
    RModHomS (freeFgProj R 1).mod P.mod where
  fn := fun v => P.mod.smul (v ⟨0, Nat.zero_lt_one⟩) x
  map_zero := mod_zero_smul P.mod x
  map_add := fun v w => P.mod.add_smul (v ⟨0, Nat.zero_lt_one⟩) (w ⟨0, Nat.zero_lt_one⟩) x
  map_smul := fun a v => P.mod.mul_smul a (v ⟨0, Nat.zero_lt_one⟩) x

private lemma evalCenter_centerCanonFn (R : CommRingS) (a : R.R) :
    evalCenter R (centerCanonFn R a) = a :=
  R.mul_one a

private lemma centerCanonFn_evalCenter (R : CommRingS) (eta : NatEndo R) :
    centerCanonFn R (evalCenter R eta) = eta := by
  apply natEndo_ext
  intro P
  apply rmodHom_ext
  intro x
  have hnat := eta.nat (evalAtHom P x)
  have hval := congrArg (fun f => f.fn (fun _ => R.one)) hnat
  dsimp only [RModHomS.comp, evalAtHom] at hval
  rw [P.mod.one_smul] at hval
  exact hval

private theorem part1_center_bijective (k : CommRingS) (R : CommAlgS k) :
    Function.Bijective (centerCanonFn R.toCommRingS) := by
  constructor
  · intro a b hab
    have h := congrArg (evalCenter R.toCommRingS) hab
    rw [evalCenter_centerCanonFn, evalCenter_centerCanonFn] at h
    exact h
  · intro eta
    exact ⟨evalCenter R.toCommRingS eta, centerCanonFn_evalCenter R.toCommRingS eta⟩

-- ============================================================================
-- Section 3: Center Transport across CatEquiv / KLinEquiv / KLinTensorEquiv
-- ============================================================================

private lemma counit_nat_inv {A B : CommRingS} (E : CatEquiv A B)
    {Q1 Q2 : FgProjMod B} (f : RModHomS Q1.mod Q2.mod) :
    RModHomS.comp (E.F_map (E.G_map f)) (E.counit Q1).invHom =
      RModHomS.comp (E.counit Q2).invHom f := by
  calc
    RModHomS.comp (E.F_map (E.G_map f)) (E.counit Q1).invHom
        = RModHomS.comp (RModHomS.id _)
            (RModHomS.comp (E.F_map (E.G_map f)) (E.counit Q1).invHom) :=
          (rmodHom_id_comp _).symm
    _ = RModHomS.comp (RModHomS.comp (E.counit Q2).invHom (E.counit Q2).toHom)
            (RModHomS.comp (E.F_map (E.G_map f)) (E.counit Q1).invHom) := by
          rw [(E.counit Q2).left_inv]
    _ = RModHomS.comp (E.counit Q2).invHom
            (RModHomS.comp (RModHomS.comp (E.counit Q2).toHom (E.F_map (E.G_map f)))
              (E.counit Q1).invHom) := by
          simp only [rmodHom_comp_assoc]
    _ = RModHomS.comp (E.counit Q2).invHom
            (RModHomS.comp (RModHomS.comp f (E.counit Q1).toHom) (E.counit Q1).invHom) := by
          rw [E.counit_nat f]
    _ = RModHomS.comp (E.counit Q2).invHom
            (RModHomS.comp f (RModHomS.comp (E.counit Q1).toHom (E.counit Q1).invHom)) := by
          simp only [rmodHom_comp_assoc]
    _ = RModHomS.comp (E.counit Q2).invHom f := by
          rw [(E.counit Q1).right_inv, rmodHom_comp_id]

private lemma unit_nat_inv {A B : CommRingS} (E : CatEquiv A B)
    {P1 P2 : FgProjMod A} (f : RModHomS P1.mod P2.mod) :
    RModHomS.comp (E.unit P2).invHom (E.G_map (E.F_map f)) =
      RModHomS.comp f (E.unit P1).invHom := by
  calc
    RModHomS.comp (E.unit P2).invHom (E.G_map (E.F_map f))
        = RModHomS.comp (RModHomS.comp (E.unit P2).invHom (E.G_map (E.F_map f)))
            (RModHomS.id _) :=
          (rmodHom_comp_id _).symm
    _ = RModHomS.comp (RModHomS.comp (E.unit P2).invHom (E.G_map (E.F_map f)))
            (RModHomS.comp (E.unit P1).toHom (E.unit P1).invHom) := by
          rw [(E.unit P1).right_inv]
    _ = RModHomS.comp (E.unit P2).invHom
            (RModHomS.comp (RModHomS.comp (E.G_map (E.F_map f)) (E.unit P1).toHom)
              (E.unit P1).invHom) := by
          simp only [rmodHom_comp_assoc]
    _ = RModHomS.comp (E.unit P2).invHom
            (RModHomS.comp (RModHomS.comp (E.unit P2).toHom f) (E.unit P1).invHom) := by
          rw [E.unit_nat f]
    _ = RModHomS.comp (RModHomS.comp (E.unit P2).invHom (E.unit P2).toHom)
            (RModHomS.comp f (E.unit P1).invHom) := by
          simp only [rmodHom_comp_assoc]
    _ = RModHomS.comp f (E.unit P1).invHom := by
          rw [(E.unit P2).left_inv, rmodHom_id_comp]

private def transportCenter {A B : CommRingS} (E : CatEquiv A B) (eta : NatEndo A) :
    NatEndo B where
  app := fun Q =>
    RModHomS.comp (E.counit Q).toHom
      (RModHomS.comp (E.F_map (eta.app (E.G_obj Q))) (E.counit Q).invHom)
  nat := fun {Q1 Q2} f => by
    calc
      RModHomS.comp f
          (RModHomS.comp (E.counit Q1).toHom
            (RModHomS.comp (E.F_map (eta.app (E.G_obj Q1))) (E.counit Q1).invHom))
          = RModHomS.comp (RModHomS.comp f (E.counit Q1).toHom)
              (RModHomS.comp (E.F_map (eta.app (E.G_obj Q1))) (E.counit Q1).invHom) := by
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp (RModHomS.comp (E.counit Q2).toHom (E.F_map (E.G_map f)))
              (RModHomS.comp (E.F_map (eta.app (E.G_obj Q1))) (E.counit Q1).invHom) := by
            rw [E.counit_nat f]
      _ = RModHomS.comp (E.counit Q2).toHom
              (RModHomS.comp
                (RModHomS.comp (E.F_map (E.G_map f)) (E.F_map (eta.app (E.G_obj Q1))))
                (E.counit Q1).invHom) := by
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp (E.counit Q2).toHom
              (RModHomS.comp
                (E.F_map (RModHomS.comp (E.G_map f) (eta.app (E.G_obj Q1))))
                (E.counit Q1).invHom) := by
            rw [← E.F_comp]
      _ = RModHomS.comp (E.counit Q2).toHom
              (RModHomS.comp
                (E.F_map (RModHomS.comp (eta.app (E.G_obj Q2)) (E.G_map f)))
                (E.counit Q1).invHom) := by
            rw [eta.nat (E.G_map f)]
      _ = RModHomS.comp (E.counit Q2).toHom
              (RModHomS.comp (E.F_map (eta.app (E.G_obj Q2)))
                (RModHomS.comp (E.F_map (E.G_map f)) (E.counit Q1).invHom)) := by
            rw [E.F_comp]
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp (E.counit Q2).toHom
              (RModHomS.comp (E.F_map (eta.app (E.G_obj Q2)))
                (RModHomS.comp (E.counit Q2).invHom f)) := by
            rw [counit_nat_inv E f]
      _ = RModHomS.comp
              (RModHomS.comp (E.counit Q2).toHom
                (RModHomS.comp (E.F_map (eta.app (E.G_obj Q2))) (E.counit Q2).invHom)) f := by
            simp only [rmodHom_comp_assoc]

private def transportCenterInv {A B : CommRingS} (E : CatEquiv A B) (theta : NatEndo B) :
    NatEndo A where
  app := fun P =>
    RModHomS.comp (E.unit P).invHom
      (RModHomS.comp (E.G_map (theta.app (E.F_obj P))) (E.unit P).toHom)
  nat := fun {P1 P2} f => by
    calc
      RModHomS.comp f
          (RModHomS.comp (E.unit P1).invHom
            (RModHomS.comp (E.G_map (theta.app (E.F_obj P1))) (E.unit P1).toHom))
          = RModHomS.comp (RModHomS.comp f (E.unit P1).invHom)
              (RModHomS.comp (E.G_map (theta.app (E.F_obj P1))) (E.unit P1).toHom) := by
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp (RModHomS.comp (E.unit P2).invHom (E.G_map (E.F_map f)))
              (RModHomS.comp (E.G_map (theta.app (E.F_obj P1))) (E.unit P1).toHom) := by
            rw [← unit_nat_inv E f]
      _ = RModHomS.comp (E.unit P2).invHom
              (RModHomS.comp
                (RModHomS.comp (E.G_map (E.F_map f)) (E.G_map (theta.app (E.F_obj P1))))
                (E.unit P1).toHom) := by
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp (E.unit P2).invHom
              (RModHomS.comp
                (E.G_map (RModHomS.comp (E.F_map f) (theta.app (E.F_obj P1))))
                (E.unit P1).toHom) := by
            rw [← E.G_comp]
      _ = RModHomS.comp (E.unit P2).invHom
              (RModHomS.comp
                (E.G_map (RModHomS.comp (theta.app (E.F_obj P2)) (E.F_map f)))
                (E.unit P1).toHom) := by
            rw [theta.nat (E.F_map f)]
      _ = RModHomS.comp (E.unit P2).invHom
              (RModHomS.comp (E.G_map (theta.app (E.F_obj P2)))
                (RModHomS.comp (E.G_map (E.F_map f)) (E.unit P1).toHom)) := by
            rw [E.G_comp]
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp (E.unit P2).invHom
              (RModHomS.comp (E.G_map (theta.app (E.F_obj P2)))
                (RModHomS.comp (E.unit P2).toHom f)) := by
            rw [E.unit_nat f]
      _ = RModHomS.comp
              (RModHomS.comp (E.unit P2).invHom
                (RModHomS.comp (E.G_map (theta.app (E.F_obj P2))) (E.unit P2).toHom)) f := by
            simp only [rmodHom_comp_assoc]

private lemma fg_theta_eq {A B : CommRingS} (E : CatEquiv A B)
    (theta : NatEndo B) (X : FgProjMod B) :
    E.F_map (E.G_map (theta.app X)) = theta.app (E.F_obj (E.G_obj X)) := by
  have h1 : RModHomS.comp (E.counit X).toHom (E.F_map (E.G_map (theta.app X))) =
      RModHomS.comp (E.counit X).toHom (theta.app (E.F_obj (E.G_obj X))) := by
    rw [← E.counit_nat (theta.app X), theta.nat (E.counit X).toHom]
  have h2 := congrArg (RModHomS.comp (E.counit X).invHom) h1
  simp only [← rmodHom_comp_assoc, (E.counit X).left_inv, rmodHom_id_comp] at h2
  exact h2

private lemma gf_eta_eq {A B : CommRingS} (E : CatEquiv A B)
    (eta : NatEndo A) (Y : FgProjMod A) :
    E.G_map (E.F_map (eta.app Y)) = eta.app (E.G_obj (E.F_obj Y)) := by
  have h1 : RModHomS.comp (E.G_map (E.F_map (eta.app Y))) (E.unit Y).toHom =
      RModHomS.comp (eta.app (E.G_obj (E.F_obj Y))) (E.unit Y).toHom := by
    rw [E.unit_nat (eta.app Y), eta.nat (E.unit Y).toHom]
  have h2 := congrArg (fun u => RModHomS.comp u (E.unit Y).invHom) h1
  simp only [rmodHom_comp_assoc, (E.unit Y).right_inv, rmodHom_comp_id] at h2
  exact h2

private lemma transportCenter_right_inv {A B : CommRingS} (E : CatEquiv A B) (theta : NatEndo B) :
    transportCenter E (transportCenterInv E theta) = theta := by
  apply natEndo_ext
  intro Q
  dsimp only [transportCenter, transportCenterInv]
  rw [E.F_comp, E.F_comp, fg_theta_eq E theta (E.F_obj (E.G_obj Q))]
  let h : RModHomS (E.F_obj (E.G_obj (E.F_obj (E.G_obj Q)))).mod Q.mod :=
    RModHomS.comp (E.counit Q).toHom (E.F_map (E.unit (E.G_obj Q)).invHom)
  let hinv : RModHomS Q.mod (E.F_obj (E.G_obj (E.F_obj (E.G_obj Q)))).mod :=
    RModHomS.comp (E.F_map (E.unit (E.G_obj Q)).toHom) (E.counit Q).invHom
  have hh : RModHomS.comp h hinv = RModHomS.id Q.mod := by
    dsimp only [h, hinv]
    calc
      RModHomS.comp (RModHomS.comp (E.counit Q).toHom (E.F_map (E.unit (E.G_obj Q)).invHom))
          (RModHomS.comp (E.F_map (E.unit (E.G_obj Q)).toHom) (E.counit Q).invHom)
          = RModHomS.comp (E.counit Q).toHom
              (RModHomS.comp
                (RModHomS.comp (E.F_map (E.unit (E.G_obj Q)).invHom)
                  (E.F_map (E.unit (E.G_obj Q)).toHom))
                (E.counit Q).invHom) := by
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp (E.counit Q).toHom
              (RModHomS.comp (E.F_map (RModHomS.id _)) (E.counit Q).invHom) := by
            rw [← E.F_comp, (E.unit (E.G_obj Q)).left_inv]
      _ = RModHomS.id Q.mod := by
            rw [E.F_id, rmodHom_id_comp, (E.counit Q).right_inv]
  calc
    RModHomS.comp (E.counit Q).toHom
        (RModHomS.comp
          (RModHomS.comp (E.F_map (E.unit (E.G_obj Q)).invHom)
            (RModHomS.comp (theta.app (E.F_obj (E.G_obj (E.F_obj (E.G_obj Q)))))
              (E.F_map (E.unit (E.G_obj Q)).toHom)))
          (E.counit Q).invHom)
        = RModHomS.comp
            (RModHomS.comp h (theta.app (E.F_obj (E.G_obj (E.F_obj (E.G_obj Q)))))) hinv := by
          dsimp only [h, hinv]
          simp only [rmodHom_comp_assoc]
    _ = RModHomS.comp (RModHomS.comp (theta.app Q) h) hinv := by
          rw [theta.nat h]
    _ = theta.app Q := by
          rw [rmodHom_comp_assoc, hh, rmodHom_comp_id]

private lemma transportCenter_left_inv {A B : CommRingS} (E : CatEquiv A B) (eta : NatEndo A) :
    transportCenterInv E (transportCenter E eta) = eta := by
  apply natEndo_ext
  intro P
  dsimp only [transportCenter, transportCenterInv]
  rw [E.G_comp, E.G_comp, gf_eta_eq E eta (E.G_obj (E.F_obj P))]
  let k : RModHomS (E.G_obj (E.F_obj (E.G_obj (E.F_obj P)))).mod P.mod :=
    RModHomS.comp (E.unit P).invHom (E.G_map (E.counit (E.F_obj P)).toHom)
  let kinv : RModHomS P.mod (E.G_obj (E.F_obj (E.G_obj (E.F_obj P)))).mod :=
    RModHomS.comp (E.G_map (E.counit (E.F_obj P)).invHom) (E.unit P).toHom
  have kk : RModHomS.comp k kinv = RModHomS.id P.mod := by
    dsimp only [k, kinv]
    calc
      RModHomS.comp (RModHomS.comp (E.unit P).invHom (E.G_map (E.counit (E.F_obj P)).toHom))
          (RModHomS.comp (E.G_map (E.counit (E.F_obj P)).invHom) (E.unit P).toHom)
          = RModHomS.comp (E.unit P).invHom
              (RModHomS.comp
                (RModHomS.comp (E.G_map (E.counit (E.F_obj P)).toHom)
                  (E.G_map (E.counit (E.F_obj P)).invHom))
                (E.unit P).toHom) := by
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp (E.unit P).invHom
              (RModHomS.comp (E.G_map (RModHomS.id _)) (E.unit P).toHom) := by
            rw [← E.G_comp, (E.counit (E.F_obj P)).right_inv]
      _ = RModHomS.id P.mod := by
            rw [E.G_id, rmodHom_id_comp, (E.unit P).left_inv]
  calc
    RModHomS.comp (E.unit P).invHom
        (RModHomS.comp
          (RModHomS.comp (E.G_map (E.counit (E.F_obj P)).toHom)
            (RModHomS.comp (eta.app (E.G_obj (E.F_obj (E.G_obj (E.F_obj P)))))
              (E.G_map (E.counit (E.F_obj P)).invHom)))
          (E.unit P).toHom)
        = RModHomS.comp
            (RModHomS.comp k (eta.app (E.G_obj (E.F_obj (E.G_obj (E.F_obj P)))))) kinv := by
          dsimp only [k, kinv]
          simp only [rmodHom_comp_assoc]
    _ = RModHomS.comp (RModHomS.comp (eta.app P) k) kinv := by
          rw [eta.nat k]
    _ = eta.app P := by
          rw [rmodHom_comp_assoc, kk, rmodHom_comp_id]

private def centerMap {A B : CommRingS} (E : CatEquiv A B) (a : A.R) : B.R :=
  evalCenter B (transportCenter E (centerCanonFn A a))

private def centerMapInv {A B : CommRingS} (E : CatEquiv A B) (b : B.R) : A.R :=
  evalCenter A (transportCenterInv E (centerCanonFn B b))

private lemma centerMap_left_inv {A B : CommRingS} (E : CatEquiv A B) (a : A.R) :
    centerMapInv E (centerMap E a) = a := by
  dsimp only [centerMapInv, centerMap]
  rw [centerCanonFn_evalCenter, transportCenter_left_inv, evalCenter_centerCanonFn]

private lemma centerMap_right_inv {A B : CommRingS} (E : CatEquiv A B) (b : B.R) :
    centerMap E (centerMapInv E b) = b := by
  dsimp only [centerMapInv, centerMap]
  rw [centerCanonFn_evalCenter, transportCenter_right_inv, evalCenter_centerCanonFn]

private lemma centerCanonFn_one (R : CommRingS) (P : FgProjMod R) :
    (centerCanonFn R R.one).app P = RModHomS.id P.mod :=
  rmodHom_ext fun x => P.mod.one_smul x

private lemma centerCanonFn_mul (R : CommRingS) (a b : R.R) (P : FgProjMod R) :
    (centerCanonFn R (R.mul a b)).app P =
      RModHomS.comp ((centerCanonFn R a).app P) ((centerCanonFn R b).app P) :=
  rmodHom_ext fun x => P.mod.mul_smul a b x

private lemma centerCanonFn_add (R : CommRingS) (a b : R.R) (P : FgProjMod R) :
    (centerCanonFn R (R.add a b)).app P =
      homAdd ((centerCanonFn R a).app P) ((centerCanonFn R b).app P) :=
  rmodHom_ext fun x => P.mod.add_smul a b x

private lemma centerMap_one {A B : CommRingS} (E : CatEquiv A B) :
    centerMap E A.one = B.one := by
  dsimp only [centerMap]
  have h : transportCenter E (centerCanonFn A A.one) = centerCanonFn B B.one := by
    apply natEndo_ext
    intro Q
    dsimp only [transportCenter]
    rw [centerCanonFn_one A, E.F_id, rmodHom_id_comp, (E.counit Q).right_inv, centerCanonFn_one B]
  rw [h, evalCenter_centerCanonFn]

private lemma centerMap_mul {A B : CommRingS} (E : CatEquiv A B) (a1 a2 : A.R) :
    centerMap E (A.mul a1 a2) = B.mul (centerMap E a1) (centerMap E a2) := by
  dsimp only [centerMap]
  have h : transportCenter E (centerCanonFn A (A.mul a1 a2)) =
      centerCanonFn B (B.mul (evalCenter B (transportCenter E (centerCanonFn A a1)))
        (evalCenter B (transportCenter E (centerCanonFn A a2)))) := by
    apply natEndo_ext
    intro Q
    rw [centerCanonFn_mul B, centerCanonFn_evalCenter, centerCanonFn_evalCenter]
    dsimp only [transportCenter]
    rw [centerCanonFn_mul A, E.F_comp]
    calc
      RModHomS.comp (E.counit Q).toHom
          (RModHomS.comp
            (RModHomS.comp (E.F_map ((centerCanonFn A a1).app (E.G_obj Q)))
              (E.F_map ((centerCanonFn A a2).app (E.G_obj Q))))
            (E.counit Q).invHom)
          = RModHomS.comp (E.counit Q).toHom
              (RModHomS.comp (E.F_map ((centerCanonFn A a1).app (E.G_obj Q)))
                (RModHomS.comp (RModHomS.id _)
                  (RModHomS.comp (E.F_map ((centerCanonFn A a2).app (E.G_obj Q)))
                    (E.counit Q).invHom))) := by
            rw [rmodHom_id_comp]
            simp only [rmodHom_comp_assoc]
      _ = RModHomS.comp
              (RModHomS.comp (E.counit Q).toHom
                (RModHomS.comp (E.F_map ((centerCanonFn A a1).app (E.G_obj Q)))
                  (E.counit Q).invHom))
              (RModHomS.comp (E.counit Q).toHom
                (RModHomS.comp (E.F_map ((centerCanonFn A a2).app (E.G_obj Q)))
                  (E.counit Q).invHom)) := by
            rw [← (E.counit Q).left_inv]
            simp only [rmodHom_comp_assoc]
  rw [h, evalCenter_centerCanonFn]

private lemma centerMap_add {A B : CommRingS} (E : AddCatEquiv A B) (a1 a2 : A.R) :
    centerMap E.toCatEquiv (A.add a1 a2) =
      B.add (centerMap E.toCatEquiv a1) (centerMap E.toCatEquiv a2) := by
  dsimp only [centerMap]
  have h : transportCenter E.toCatEquiv (centerCanonFn A (A.add a1 a2)) =
      centerCanonFn B
        (B.add (evalCenter B (transportCenter E.toCatEquiv (centerCanonFn A a1)))
          (evalCenter B (transportCenter E.toCatEquiv (centerCanonFn A a2)))) := by
    apply natEndo_ext
    intro Q
    rw [centerCanonFn_add B, centerCanonFn_evalCenter, centerCanonFn_evalCenter]
    dsimp only [transportCenter]
    rw [centerCanonFn_add A, E.F_add, rmodHom_homAdd_comp, rmodHom_comp_homAdd]
  rw [h, evalCenter_centerCanonFn]

private lemma centerMap_zero {A B : CommRingS} (E : AddCatEquiv A B) :
    centerMap E.toCatEquiv A.zero = B.zero := by
  apply ring_add_cancel_right B (c := centerMap E.toCatEquiv A.zero)
  rw [← centerMap_add E, A.add_zero, ring_zero_add]

private lemma centerCanonFn_algMap {k : CommRingS} (R : CommAlgS k) (c : k.R)
    (P : FgProjMod R.toCommRingS) :
    (centerCanonFn R.toCommRingS (R.algMap.fn c)).app P =
      homKSmul (R := R) c (RModHomS.id P.mod) :=
  rmodHom_ext fun _ => rfl

private lemma centerMap_commutes {k : CommRingS} {A B : CommAlgS k} (E : KLinEquiv A B) (c : k.R) :
    centerMap E.toCatEquiv (A.algMap.fn c) = B.algMap.fn c := by
  dsimp only [centerMap]
  have h : transportCenter E.toCatEquiv (centerCanonFn A.toCommRingS (A.algMap.fn c)) =
      centerCanonFn B.toCommRingS (B.algMap.fn c) := by
    apply natEndo_ext
    intro Q
    dsimp only [transportCenter]
    rw [centerCanonFn_algMap A c, E.F_smul, E.F_id,
      rmodHom_homKSmul_comp, rmodHom_comp_homKSmul, rmodHom_id_comp,
      (E.counit Q).right_inv, centerCanonFn_algMap B c]
  rw [h, evalCenter_centerCanonFn]

private def swapKLinEquiv {k : CommRingS} {A B : CommAlgS k} (E : KLinEquiv A B) :
    KLinEquiv B A where
  F_obj := E.G_obj
  F_map := E.G_map
  F_id := E.G_id
  F_comp := E.G_comp
  G_obj := E.F_obj
  G_map := E.F_map
  G_id := E.F_id
  G_comp := E.F_comp
  unit := fun P =>
    { toHom := (E.counit P).invHom
      invHom := (E.counit P).toHom
      left_inv := (E.counit P).right_inv
      right_inv := (E.counit P).left_inv }
  unit_nat := fun f => counit_nat_inv E.toCatEquiv f
  counit := fun P =>
    { toHom := (E.unit P).invHom
      invHom := (E.unit P).toHom
      left_inv := (E.unit P).right_inv
      right_inv := (E.unit P).left_inv }
  counit_nat := fun f => (unit_nat_inv E.toCatEquiv f).symm
  F_add := E.G_add
  G_add := E.F_add
  F_smul := E.G_smul
  G_smul := E.F_smul

private theorem part1b_klin_equiv_iso (k : CommRingS) (A B : CommAlgS k)
    (h : Nonempty (KLinEquiv A B)) : Nonempty (AlgIsoS A B) := by
  rcases h with ⟨E⟩
  let Einv := swapKLinEquiv E
  refine ⟨{
    toHom := {
      fn := centerMap E.toCatEquiv
      map_zero := centerMap_zero E.toAddCatEquiv
      map_one := centerMap_one E.toCatEquiv
      map_add := centerMap_add E.toAddCatEquiv
      map_mul := centerMap_mul E.toCatEquiv
      commutes := centerMap_commutes E
    }
    invHom := {
      fn := centerMapInv E.toCatEquiv
      map_zero := centerMap_zero Einv.toAddCatEquiv
      map_one := centerMap_one Einv.toCatEquiv
      map_add := centerMap_add Einv.toAddCatEquiv
      map_mul := centerMap_mul Einv.toCatEquiv
      commutes := centerMap_commutes Einv
    }
    left_inv := centerMap_left_inv E.toCatEquiv
    right_inv := centerMap_right_inv E.toCatEquiv
  }⟩

private theorem part1c_klin_tensor_iso (k : CommRingS) (A B : CommAlgS k)
    (h : Nonempty (KLinTensorEquiv A B)) : Nonempty (AlgIsoS A B) := by
  rcases h with ⟨E⟩
  exact part1b_klin_equiv_iso k A B ⟨E.toKLinEquiv⟩

private theorem part2a_cat_equiv_monoid_iso (A B : CommRingS)
    (h : Nonempty (CatEquiv A B)) : Nonempty (MulMonoidIsoS A B) := by
  rcases h with ⟨E⟩
  exact ⟨{
    toFun := centerMap E
    invFun := centerMapInv E
    left_inv := centerMap_left_inv E
    right_inv := centerMap_right_inv E
    map_one := centerMap_one E
    map_mul := centerMap_mul E
  }⟩

-- ============================================================================
-- Section 4: Counterexample for Additive Equivalence Without k-Linearity
-- k = Z[sqrt(2)], A = k[x]/(x^2 - sqrt(2)), B = k[y]/(y^2 + sqrt(2))
-- ============================================================================

private lemma nat_sq_eq_two_sq_aux : ∀ k m n : Nat, m ≤ k → m * m = 2 * (n * n) → m = 0 ∧ n = 0 := by
  intro k
  induction k with
  | zero =>
    intro m n hle h
    have hm0 : m = 0 := by omega
    rw [hm0] at h
    have hn : n * n = 0 := by omega
    have hn0 : n = 0 := (Nat.mul_eq_zero.mp hn).elim id id
    exact ⟨hm0, hn0⟩
  | succ k ih =>
    intro m n hle h
    cases m with
    | zero =>
      have hn : n * n = 0 := by omega
      have hn0 : n = 0 := (Nat.mul_eq_zero.mp hn).elim id id
      exact ⟨rfl, hn0⟩
    | succ m' =>
      have hm_even : (m' + 1) % 2 = 0 := by
        have hmod : (m' + 1) % 2 = 0 ∨ (m' + 1) % 2 = 1 := by omega
        rcases hmod with hev | hodd
        · exact hev
        · exfalso
          have hsq : ((m' + 1) * (m' + 1)) % 2 = 1 := by
            rw [Nat.mul_mod, hodd]
          have h2 : (2 * (n * n)) % 2 = 0 := Nat.mul_mod_right 2 (n * n)
          omega
      let q := (m' + 1) / 2
      have hmq : m' + 1 = 2 * q := by omega
      have h4 : (m' + 1) * (m' + 1) = 4 * (q * q) := by
        rw [hmq]
        calc
          2 * q * (2 * q) = 2 * (q * (2 * q)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (q * q)) := congrArg (2 * ·) (Nat.mul_left_comm q 2 q)
          _ = (2 * 2) * (q * q) := (Nat.mul_assoc _ _ _).symm
          _ = 4 * (q * q) := rfl
      have hnq : n * n = 2 * (q * q) := by omega
      have hq_pos : 0 < q := by omega
      have hlt : n ≤ k := by
        cases Nat.lt_or_ge n (m' + 1) with
        | inl hlt => omega
        | inr hge =>
          exfalso
          have hmul : (m' + 1) * (m' + 1) ≤ n * n := Nat.mul_le_mul hge hge
          have hqq : 0 < q * q := Nat.mul_pos hq_pos hq_pos
          omega
      have ⟨hn0, hq0⟩ := ih n q hlt hnq
      omega

private lemma nat_sq_eq_two_sq (m n : Nat) (h : m * m = 2 * (n * n)) : m = 0 ∧ n = 0 :=
  nat_sq_eq_two_sq_aux m m n (Nat.le_refl m) h

private lemma int_sq_eq_two_sq (a b : Int) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    have ha : (a * a).natAbs = a.natAbs * a.natAbs := Int.natAbs_mul a a
    have hb : (2 * (b * b)).natAbs = 2 * (b.natAbs * b.natAbs) := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      rfl
    rw [← ha, ← hb, h]
  have ⟨ha0, hb0⟩ := nat_sq_eq_two_sq a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp ha0, Int.natAbs_eq_zero.mp hb0⟩

private def zSqrt2 : CommRingS where
  R := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  mul := fun x y => (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_zero := fun _ => Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_neg := fun _ => Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)
  mul_assoc := fun x y z => by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    cases z with | mk z1 z2 =>
    apply Prod.ext <;> dsimp only
    · rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : x1 * y1 * z1 = x1 * (y1 * z1) := Int.mul_assoc _ _ _
      have h2 : 2 * x2 * y2 * z1 = 2 * x2 * (y2 * z1) := Int.mul_assoc _ _ _
      have h3 : 2 * (x1 * y2) * z2 = x1 * (2 * y2 * z2) := by
        calc
          2 * (x1 * y2) * z2 = 2 * (x1 * (y2 * z2)) := by rw [Int.mul_assoc, Int.mul_assoc]
          _ = x1 * (2 * (y2 * z2)) := Int.mul_left_comm 2 x1 (y2 * z2)
          _ = x1 * (2 * y2 * z2) := by rw [Int.mul_assoc]
      have h4 : 2 * (x2 * y1) * z2 = 2 * x2 * (y1 * z2) := by
        rw [← Int.mul_assoc 2 x2 y1, Int.mul_assoc (2 * x2) y1 z2]
      rw [h1, h2, h3, h4]
      omega
    · rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add]
      have h1 : x1 * y1 * z2 = x1 * (y1 * z2) := Int.mul_assoc _ _ _
      have h2 : 2 * x2 * y2 * z2 = x2 * (2 * y2 * z2) := by
        calc
          2 * x2 * y2 * z2 = 2 * (x2 * (y2 * z2)) := by rw [Int.mul_assoc, Int.mul_assoc]
          _ = x2 * (2 * (y2 * z2)) := Int.mul_left_comm 2 x2 (y2 * z2)
          _ = x2 * (2 * y2 * z2) := by rw [Int.mul_assoc]
      have h3 : x1 * y2 * z1 = x1 * (y2 * z1) := Int.mul_assoc _ _ _
      have h4 : x2 * y1 * z1 = x2 * (y1 * z1) := Int.mul_assoc _ _ _
      rw [h1, h2, h3, h4]
      omega
  mul_comm := fun x y => by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    apply Prod.ext <;> dsimp only
    · rw [Int.mul_comm x1 y1, Int.mul_assoc 2 x2 y2, Int.mul_comm x2 y2, ← Int.mul_assoc 2 y2 x2]
    · rw [Int.mul_comm x1 y2, Int.mul_comm x2 y1, Int.add_comm]
  mul_one := fun x => by
    cases x with | mk x1 x2 =>
    apply Prod.ext <;> dsimp only <;> omega
  left_distrib := fun x y z => by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    cases z with | mk z1 z2 =>
    apply Prod.ext <;> dsimp only
    · rw [Int.mul_add, Int.mul_add]
      omega
    · rw [Int.mul_add, Int.mul_add]
      omega

private lemma zSqrt2_domain (a b : zSqrt2.R) (h : zSqrt2.mul a b = zSqrt2.zero) :
    a = zSqrt2.zero ∨ b = zSqrt2.zero := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  dsimp only [zSqrt2] at h
  have h1 : a1 * b1 + 2 * a2 * b2 = 0 := congrArg Prod.fst h
  have h2 : a1 * b2 + a2 * b1 = 0 := congrArg Prod.snd h
  have hnorm : (a1 * a1 - 2 * (a2 * a2)) * (b1 * b1 - 2 * (b2 * b2)) = 0 := by
    have hid :
        (a1 * b1 + 2 * a2 * b2) * (a1 * b1 + 2 * a2 * b2) -
          2 * ((a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1)) =
        (a1 * a1 - 2 * (a2 * a2)) * (b1 * b1 - 2 * (b2 * b2)) := by
      have e1 : (a1 * b1) * (a1 * b1) = (a1 * a1) * (b1 * b1) := by
        calc
          (a1 * b1) * (a1 * b1) = a1 * (b1 * (a1 * b1)) := Int.mul_assoc _ _ _
          _ = a1 * (a1 * (b1 * b1)) := by rw [Int.mul_left_comm b1 a1 b1]
          _ = (a1 * a1) * (b1 * b1) := (Int.mul_assoc _ _ _).symm
      have e2 : (a1 * b2) * (a1 * b2) = (a1 * a1) * (b2 * b2) := by
        calc
          (a1 * b2) * (a1 * b2) = a1 * (b2 * (a1 * b2)) := Int.mul_assoc _ _ _
          _ = a1 * (a1 * (b2 * b2)) := by rw [Int.mul_left_comm b2 a1 b2]
          _ = (a1 * a1) * (b2 * b2) := (Int.mul_assoc _ _ _).symm
      have e3 : (a2 * b1) * (a2 * b1) = (a2 * a2) * (b1 * b1) := by
        calc
          (a2 * b1) * (a2 * b1) = a2 * (b1 * (a2 * b1)) := Int.mul_assoc _ _ _
          _ = a2 * (a2 * (b1 * b1)) := by rw [Int.mul_left_comm b1 a2 b1]
          _ = (a2 * a2) * (b1 * b1) := (Int.mul_assoc _ _ _).symm
      have e4 : (2 * a2 * b2) * (2 * a2 * b2) = 4 * ((a2 * a2) * (b2 * b2)) := by
        have s1 : (a2 * b2) * (a2 * b2) = (a2 * a2) * (b2 * b2) := by
          calc
            (a2 * b2) * (a2 * b2) = a2 * (b2 * (a2 * b2)) := Int.mul_assoc _ _ _
            _ = a2 * (a2 * (b2 * b2)) := by rw [Int.mul_left_comm b2 a2 b2]
            _ = (a2 * a2) * (b2 * b2) := (Int.mul_assoc _ _ _).symm
        calc
          (2 * a2 * b2) * (2 * a2 * b2)
              = (2 * (a2 * b2)) * (2 * (a2 * b2)) := by rw [Int.mul_assoc 2 a2 b2]
          _ = 2 * ((a2 * b2) * (2 * (a2 * b2))) := Int.mul_assoc _ _ _
          _ = 2 * (2 * ((a2 * b2) * (a2 * b2))) :=
                congrArg (2 * ·) (Int.mul_left_comm (a2 * b2) 2 (a2 * b2))
          _ = (2 * 2) * ((a2 * b2) * (a2 * b2)) := (Int.mul_assoc _ _ _).symm
          _ = 4 * ((a2 * a2) * (b2 * b2)) := by rw [s1]; rfl
      have e5 : (a1 * b1) * (2 * a2 * b2) = 2 * ((a1 * b2) * (a2 * b1)) := by
        calc
          (a1 * b1) * (2 * a2 * b2)
              = (a1 * b1) * (2 * (a2 * b2)) := by rw [Int.mul_assoc 2 a2 b2]
          _ = 2 * ((a1 * b1) * (a2 * b2)) := Int.mul_left_comm _ _ _
          _ = 2 * (a1 * (b1 * (a2 * b2))) := by rw [Int.mul_assoc]
          _ = 2 * (a1 * (b2 * (a2 * b1))) := by
                rw [Int.mul_comm a2 b2, Int.mul_left_comm b1 b2 a2, Int.mul_comm b1 a2]
          _ = 2 * ((a1 * b2) * (a2 * b1)) :=
                congrArg (2 * ·) (Int.mul_assoc a1 b2 (a2 * b1)).symm
      have e6 : (2 * a2 * b2) * (a1 * b1) = 2 * ((a1 * b2) * (a2 * b1)) := by
        rw [Int.mul_comm, e5]
      have e7 : (a2 * b1) * (a1 * b2) = (a1 * b2) * (a2 * b1) := Int.mul_comm _ _
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_add (a2 * b1), Int.mul_add 2, Int.mul_add 2,
        Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [e1, e2, e3, e4, e5, e6, e7]
      have e8 : 2 * (a2 * a2) * (b1 * b1) = 2 * ((a2 * a2) * (b1 * b1)) := Int.mul_assoc _ _ _
      have e9 : (a1 * a1) * (2 * (b2 * b2)) = 2 * ((a1 * a1) * (b2 * b2)) := Int.mul_left_comm _ _ _
      have e10 : 2 * (a2 * a2) * (2 * (b2 * b2)) = 4 * ((a2 * a2) * (b2 * b2)) := by
        calc
          2 * (a2 * a2) * (2 * (b2 * b2))
              = 2 * ((a2 * a2) * (2 * (b2 * b2))) := Int.mul_assoc _ _ _
          _ = 2 * (2 * ((a2 * a2) * (b2 * b2))) :=
                congrArg (2 * ·) (Int.mul_left_comm (a2 * a2) 2 (b2 * b2))
          _ = (2 * 2) * ((a2 * a2) * (b2 * b2)) := (Int.mul_assoc _ _ _).symm
          _ = 4 * ((a2 * a2) * (b2 * b2)) := rfl
      rw [e8, e9, e10]
      omega
    rw [← hid, h1, h2]
    rfl
  cases Int.mul_eq_zero.mp hnorm with
  | inl ha =>
    have ⟨ha1, ha2⟩ := int_sq_eq_two_sq a1 a2 (by omega)
    exact Or.inl (Prod.ext ha1 ha2)
  | inr hb =>
    have ⟨hb1, hb2⟩ := int_sq_eq_two_sq b1 b2 (by omega)
    exact Or.inr (Prod.ext hb1 hb2)

/-- Quadratic extension `k[t]/(t^2 - d)` over a commutative ring `k`. -/
private def quadAlg (k : CommRingS) (d : k.R) : CommAlgS k where
  R := k.R × k.R
  zero := (k.zero, k.zero)
  one := (k.one, k.zero)
  add := fun x y => (k.add x.1 y.1, k.add x.2 y.2)
  neg := fun x => (k.neg x.1, k.neg x.2)
  mul := fun x y =>
    (k.add (k.mul x.1 y.1) (k.mul d (k.mul x.2 y.2)),
     k.add (k.mul x.1 y.2) (k.mul x.2 y.1))
  add_assoc := fun _ _ _ => Prod.ext (k.add_assoc _ _ _) (k.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (k.add_comm _ _) (k.add_comm _ _)
  add_zero := fun _ => Prod.ext (k.add_zero _) (k.add_zero _)
  add_neg := fun _ => Prod.ext (k.add_neg _) (k.add_neg _)
  mul_assoc := fun x y z => by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    cases z with | mk z1 z2 =>
    have rdist : ∀ a b c : k.R, k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
      intro a b c
      rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]
    have swap4 : ∀ a b c e : k.R,
        k.add (k.add a b) (k.add c e) = k.add (k.add a c) (k.add b e) := by
      intro a b c e
      rw [k.add_assoc, ← k.add_assoc b c e, k.add_comm b c, k.add_assoc c b e, ← k.add_assoc]
    apply Prod.ext <;> dsimp only
    · rw [rdist, k.left_distrib, rdist, k.left_distrib, k.left_distrib, k.left_distrib]
      have h1 : k.mul (k.mul x1 y1) z1 = k.mul x1 (k.mul y1 z1) := k.mul_assoc _ _ _
      have h2 : k.mul (k.mul d (k.mul x2 y2)) z1 = k.mul d (k.mul x2 (k.mul y2 z1)) := by
        rw [k.mul_assoc, k.mul_assoc]
      have h3 : k.mul d (k.mul (k.mul x1 y2) z2) = k.mul x1 (k.mul d (k.mul y2 z2)) := by
        rw [k.mul_assoc x1 y2 z2, ← k.mul_assoc d x1, k.mul_comm d x1, k.mul_assoc x1 d]
      have h4 : k.mul d (k.mul (k.mul x2 y1) z2) = k.mul d (k.mul x2 (k.mul y1 z2)) := by
        rw [k.mul_assoc x2 y1 z2]
      rw [h1, h2, h3, h4, swap4, k.add_comm (k.mul d (k.mul x2 (k.mul y2 z1)))]
    · rw [rdist, k.left_distrib, rdist, k.left_distrib]
      have h1 : k.mul (k.mul x1 y1) z2 = k.mul x1 (k.mul y1 z2) := k.mul_assoc _ _ _
      have h2 : k.mul (k.mul d (k.mul x2 y2)) z2 = k.mul x2 (k.mul d (k.mul y2 z2)) := by
        rw [k.mul_assoc, k.mul_assoc, ← k.mul_assoc d x2, k.mul_comm d x2, k.mul_assoc x2 d]
      have h3 : k.mul (k.mul x1 y2) z1 = k.mul x1 (k.mul y2 z1) := k.mul_assoc _ _ _
      have h4 : k.mul (k.mul x2 y1) z1 = k.mul x2 (k.mul y1 z1) := k.mul_assoc _ _ _
      rw [h1, h2, h3, h4, k.add_comm (k.mul x2 (k.mul y1 z1)), swap4]
  mul_comm := fun x y => by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    apply Prod.ext <;> dsimp only
    · rw [k.mul_comm x1 y1, k.mul_comm x2 y2]
    · rw [k.mul_comm x1 y2, k.mul_comm x2 y1, k.add_comm]
  mul_one := fun x => by
    cases x with | mk x1 x2 =>
    apply Prod.ext <;> dsimp only
    · rw [k.mul_one, ring_mul_zero, ring_mul_zero, k.add_zero]
    · rw [ring_mul_zero, k.mul_one, ring_zero_add]
  left_distrib := fun x y z => by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    cases z with | mk z1 z2 =>
    have swap4 : ∀ a b c e : k.R,
        k.add (k.add a b) (k.add c e) = k.add (k.add a c) (k.add b e) := by
      intro a b c e
      rw [k.add_assoc, ← k.add_assoc b c e, k.add_comm b c, k.add_assoc c b e, ← k.add_assoc]
    apply Prod.ext <;> dsimp only
    · rw [k.left_distrib, k.left_distrib, k.left_distrib, swap4]
    · rw [k.left_distrib, k.left_distrib, swap4]
  algMap := {
    fn := fun c => (c, k.zero)
    map_zero := rfl
    map_one := rfl
    map_add := fun _ _ => Prod.ext rfl (k.add_zero k.zero).symm
    map_mul := fun _ _ => by
      apply Prod.ext <;> dsimp only
      · rw [ring_mul_zero, ring_mul_zero, k.add_zero]
      · rw [ring_mul_zero, ring_zero_mul, k.add_zero]
  }

/-- Induced additive equivalence `Vect(Spec A) ~ Vect(Spec B)` from a ring isomorphism `A ~ B`. -/
private structure RingIsoS (A B : CommRingS) where
  toHom : RingHomS A B
  invHom : RingHomS B A
  left_inv : ∀ x, invHom.fn (toHom.fn x) = x
  right_inv : ∀ y, toHom.fn (invHom.fn y) = y

private def restrictMod {A B : CommRingS} (phi : RingIsoS A B) (M : RModS A) : RModS B where
  M := M.M
  zero := M.zero
  add := M.add
  neg := M.neg
  smul := fun b x => M.smul (phi.invHom.fn b) x
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  add_zero := M.add_zero
  add_neg := M.add_neg
  smul_add := fun b x y => M.smul_add (phi.invHom.fn b) x y
  add_smul := fun b1 b2 x => by
    rw [phi.invHom.map_add, M.add_smul]
  mul_smul := fun b1 b2 x => by
    rw [phi.invHom.map_mul, M.mul_smul]
  one_smul := fun x => by
    rw [phi.invHom.map_one, M.one_smul]

private def transportFgProj {A B : CommRingS} (phi : RingIsoS A B) (P : FgProjMod A) :
    FgProjMod B where
  mod := restrictMod phi P.mod
  rankBound := P.rankBound
  sec := {
    fn := fun x i => phi.toHom.fn (P.sec.fn x i)
    map_zero := funext fun i =>
      Eq.trans (congrArg phi.toHom.fn (congrFun P.sec.map_zero i)) phi.toHom.map_zero
    map_add := fun x y => funext fun i =>
      Eq.trans (congrArg phi.toHom.fn (congrFun (P.sec.map_add x y) i)) (phi.toHom.map_add _ _)
    map_smul := fun b x => funext fun i =>
      Eq.trans
        (congrArg phi.toHom.fn (congrFun (P.sec.map_smul (phi.invHom.fn b) x) i))
        (Eq.trans (phi.toHom.map_mul _ _) (congrArg (fun r => B.mul r _) (phi.right_inv b)))
  }
  ret := {
    fn := fun v => P.ret.fn (fun i => phi.invHom.fn (v i))
    map_zero :=
      Eq.trans
        (congrArg P.ret.fn (funext fun _ => phi.invHom.map_zero))
        P.ret.map_zero
    map_add := fun v w =>
      Eq.trans
        (congrArg P.ret.fn (funext fun i => phi.invHom.map_add (v i) (w i)))
        (P.ret.map_add (fun i => phi.invHom.fn (v i)) (fun i => phi.invHom.fn (w i)))
    map_smul := fun b v =>
      Eq.trans
        (congrArg P.ret.fn (funext fun i => phi.invHom.map_mul b (v i)))
        (P.ret.map_smul (phi.invHom.fn b) (fun i => phi.invHom.fn (v i)))
  }
  ret_sec := by
    apply rmodHom_ext
    intro x
    dsimp only [RModHomS.comp, RModHomS.id, restrictMod]
    have hfun : (fun i => phi.invHom.fn (phi.toHom.fn (P.sec.fn x i))) = P.sec.fn x :=
      funext fun i => phi.left_inv (P.sec.fn x i)
    rw [hfun]
    exact congrArg (fun f => f.fn x) P.ret_sec

private def transportHom {A B : CommRingS} (phi : RingIsoS A B)
    {P Q : FgProjMod A} (f : RModHomS P.mod Q.mod) :
    RModHomS (transportFgProj phi P).mod (transportFgProj phi Q).mod where
  fn := f.fn
  map_zero := f.map_zero
  map_add := f.map_add
  map_smul := fun b x => f.map_smul (phi.invHom.fn b) x

private def ringIsoSymm {A B : CommRingS} (phi : RingIsoS A B) : RingIsoS B A where
  toHom := phi.invHom
  invHom := phi.toHom
  left_inv := phi.right_inv
  right_inv := phi.left_inv

private def addCatEquivOfRingIso {A B : CommRingS} (phi : RingIsoS A B) :
    AddCatEquiv A B where
  F_obj := transportFgProj phi
  F_map := transportHom phi
  F_id := fun _ => rmodHom_ext fun _ => rfl
  F_comp := fun _ _ => rmodHom_ext fun _ => rfl
  G_obj := transportFgProj (ringIsoSymm phi)
  G_map := transportHom (ringIsoSymm phi)
  G_id := fun _ => rmodHom_ext fun _ => rfl
  G_comp := fun _ _ => rmodHom_ext fun _ => rfl
  unit := fun P => {
    toHom := {
      fn := fun x => x
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun a x => by
        dsimp only [transportFgProj, restrictMod, ringIsoSymm]
        rw [phi.left_inv]
    }
    invHom := {
      fn := fun x => x
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun a x => by
        dsimp only [transportFgProj, restrictMod, ringIsoSymm]
        rw [phi.left_inv]
    }
    left_inv := rmodHom_ext fun _ => rfl
    right_inv := rmodHom_ext fun _ => rfl
  }
  unit_nat := fun _ => rmodHom_ext fun _ => rfl
  counit := fun Q => {
    toHom := {
      fn := fun x => x
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun b x => by
        dsimp only [transportFgProj, restrictMod, ringIsoSymm]
        rw [phi.right_inv]
    }
    invHom := {
      fn := fun x => x
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun b x => by
        dsimp only [transportFgProj, restrictMod, ringIsoSymm]
        rw [phi.right_inv]
    }
    left_inv := rmodHom_ext fun _ => rfl
    right_inv := rmodHom_ext fun _ => rfl
  }
  counit_nat := fun _ => rmodHom_ext fun _ => rfl
  F_add := fun _ _ => rmodHom_ext fun _ => rfl
  G_add := fun _ _ => rmodHom_ext fun _ => rfl

private def sqrt2El : zSqrt2.R := (0, 1)
private def negSqrt2El : zSqrt2.R := (0, -1)

private def algA : CommAlgS zSqrt2 := quadAlg zSqrt2 sqrt2El
private def algB : CommAlgS zSqrt2 := quadAlg zSqrt2 negSqrt2El

private def conjSqrt2 (u : zSqrt2.R) : zSqrt2.R := (u.1, -u.2)

private lemma conjSqrt2_invol (u : zSqrt2.R) : conjSqrt2 (conjSqrt2 u) = u := by
  cases u with | mk a b =>
  exact Prod.ext rfl (Int.neg_neg b)

private lemma conjSqrt2_add (u v : zSqrt2.R) :
    conjSqrt2 (zSqrt2.add u v) = zSqrt2.add (conjSqrt2 u) (conjSqrt2 v) := by
  cases u with | mk u1 u2 =>
  cases v with | mk v1 v2 =>
  apply Prod.ext <;> dsimp only [conjSqrt2, zSqrt2] <;> omega

private lemma conjSqrt2_mul (u v : zSqrt2.R) :
    conjSqrt2 (zSqrt2.mul u v) = zSqrt2.mul (conjSqrt2 u) (conjSqrt2 v) := by
  cases u with | mk u1 u2 =>
  cases v with | mk v1 v2 =>
  apply Prod.ext <;> dsimp only [conjSqrt2, zSqrt2]
  · rw [Int.mul_neg, Int.mul_neg 2 u2, Int.neg_mul, Int.neg_neg]
  · rw [Int.mul_neg, Int.neg_mul, Int.neg_add]

private lemma int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

private def ringIsoAB : RingIsoS algA.toCommRingS algB.toCommRingS where
  toHom := {
    fn := fun x => (conjSqrt2 x.1, conjSqrt2 x.2)
    map_zero := rfl
    map_one := rfl
    map_add := fun _ _ => Prod.ext (conjSqrt2_add _ _) (conjSqrt2_add _ _)
    map_mul := fun x y => by
      cases x with | mk x1 x2 =>
      cases y with | mk y1 y2 =>
      apply Prod.ext
      · dsimp only [algA, algB, quadAlg]
        rw [conjSqrt2_add, conjSqrt2_mul, conjSqrt2_mul, conjSqrt2_mul]
        rfl
      · dsimp only [algA, algB, quadAlg]
        rw [conjSqrt2_add, conjSqrt2_mul, conjSqrt2_mul]
  }
  invHom := {
    fn := fun y => (conjSqrt2 y.1, conjSqrt2 y.2)
    map_zero := rfl
    map_one := rfl
    map_add := fun _ _ => Prod.ext (conjSqrt2_add _ _) (conjSqrt2_add _ _)
    map_mul := fun x y => by
      cases x with | mk x1 x2 =>
      cases y with | mk y1 y2 =>
      apply Prod.ext
      · dsimp only [algA, algB, quadAlg]
        rw [conjSqrt2_add, conjSqrt2_mul, conjSqrt2_mul, conjSqrt2_mul]
        rfl
      · dsimp only [algA, algB, quadAlg]
        rw [conjSqrt2_add, conjSqrt2_mul, conjSqrt2_mul]
  }
  left_inv := fun _ => Prod.ext (conjSqrt2_invol _) (conjSqrt2_invol _)
  right_inv := fun _ => Prod.ext (conjSqrt2_invol _) (conjSqrt2_invol _)

private lemma no_algIso_AB : IsEmpty (AlgIsoS algA algB) := by
  constructor
  intro iso
  let f := iso.toHom
  let s2 : zSqrt2.R := (0, 1)
  let genX : algA.R := ((0, 0), (1, 0))
  have hgenSq : algA.mul genX genX = algA.algMap.fn s2 := rfl
  have hfSq : algB.mul (f.fn genX) (f.fn genX) = algB.algMap.fn s2 := by
    rw [← f.map_mul, hgenSq, f.commutes s2]
  cases hfx : f.fn genX with
  | mk u v =>
    rw [hfx] at hfSq
    have hfst : zSqrt2.add (zSqrt2.mul u u) (zSqrt2.mul (0, -1) (zSqrt2.mul v v)) = (0, 1) :=
      congrArg Prod.fst hfSq
    have hsnd : zSqrt2.add (zSqrt2.mul u v) (zSqrt2.mul v u) = (0, 0) :=
      congrArg Prod.snd hfSq
    rw [zSqrt2.mul_comm v u] at hsnd
    have h2uv : zSqrt2.mul u v = (0, 0) := by
      cases huv : zSqrt2.mul u v with
      | mk p q =>
        rw [huv] at hsnd
        have hp : p + p = 0 := congrArg Prod.fst hsnd
        have hq : q + q = 0 := congrArg Prod.snd hsnd
        exact Prod.ext (by omega) (by omega)
    cases zSqrt2_domain u v h2uv with
    | inl hu =>
      rw [hu] at hfst
      cases v with | mk a b =>
      dsimp only [zSqrt2] at hfst
      have h1 : -(a * a + 2 * (b * b)) = 1 := by
        have hfst2 := congrArg Prod.snd hfst
        dsimp only at hfst2
        have h2b : 2 * b * b = 2 * (b * b) := Int.mul_assoc 2 b b
        omega
      have ha : 0 ≤ a * a := int_sq_nonneg a
      have hb : 0 ≤ b * b := int_sq_nonneg b
      omega
    | inr hv =>
      rw [hv] at hfst
      cases u with | mk a b =>
      dsimp only [zSqrt2] at hfst
      have h2 : a * b + b * a = 1 := by
        have hfst2 := congrArg Prod.snd hfst
        dsimp only at hfst2
        omega
      have hab : a * b = b * a := Int.mul_comm a b
      omega

private theorem part2b_additive_counterexample :
    ∃ (k : CommRingS) (A B : CommAlgS k),
      k.one ≠ k.zero ∧
      (∀ a b : k.R, k.mul a b = k.zero → a = k.zero ∨ b = k.zero) ∧
      Nonempty (AddCatEquiv A.toCommRingS B.toCommRingS) ∧
      IsEmpty (AlgIsoS A B) :=
  ⟨zSqrt2, algA, algB,
    by intro h; have h1 : (1 : Int) = (0 : Int) := congrArg Prod.fst h; exact Int.one_ne_zero h1,
    zSqrt2_domain,
    ⟨addCatEquivOfRingIso ringIsoAB⟩,
    no_algIso_AB⟩

-- ============================================================================
-- Section 5: Brandenburg Epimorphism Obstruction (Part 3)
-- ============================================================================

private theorem part3_epi_obstruction :
    IsCatEpi intRing mulTwoHom ∧ ¬ Function.Surjective mulTwoHom.fn := by
  constructor
  · intro T g h hgh
    apply rmodHom_ext
    intro x
    have hsec : T.sec.fn (g.fn x) = T.sec.fn (h.fn x) := by
      funext i
      let two : intRing.R := (2 : Int)
      let a : Int := T.sec.fn (g.fn x) i
      let b : Int := T.sec.fn (h.fn x) i
      have hval : (T.sec.fn (g.fn (mulTwoHom.fn x)) i : Int) =
          (T.sec.fn (h.fn (mulTwoHom.fn x)) i : Int) :=
        congrFun (congrArg (fun f => T.sec.fn (f.fn x)) hgh) i
      have hg2 : (T.sec.fn (g.fn (mulTwoHom.fn x)) i : Int) = (2 : Int) * a := by
        have h1 : mulTwoHom.fn x = (freeFgProj intRing 1).mod.smul two x := rfl
        rw [h1, g.map_smul, T.sec.map_smul]
        rfl
      have hh2 : (T.sec.fn (h.fn (mulTwoHom.fn x)) i : Int) = (2 : Int) * b := by
        have h1 : mulTwoHom.fn x = (freeFgProj intRing 1).mod.smul two x := rfl
        rw [h1, h.map_smul, T.sec.map_smul]
        rfl
      rw [hg2, hh2] at hval
      exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) hval
    have hret := congrArg T.ret.fn hsec
    have hlg : T.ret.fn (T.sec.fn (g.fn x)) = g.fn x := congrArg (fun f => f.fn (g.fn x)) T.ret_sec
    have hlh : T.ret.fn (T.sec.fn (h.fn x)) = h.fn x := congrArg (fun f => f.fn (h.fn x)) T.ret_sec
    rw [hlg, hlh] at hret
    exact hret
  · intro hsurj
    rcases hsurj (fun _ => (1 : Int)) with ⟨x, hx⟩
    let a : Int := x ⟨0, Nat.zero_lt_one⟩
    have h0 : (2 : Int) * a = (1 : Int) := congrFun hx ⟨0, Nat.zero_lt_one⟩
    omega

-- ============================================================================
-- Section 6: Non-Degenerate Non-Free Projective Witness (Part 4)
-- ============================================================================

private def prodIntRing : CommRingS where
  R := Int × Int
  zero := (0, 0)
  one := (1, 1)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  mul := fun x y => (x.1 * y.1, x.2 * y.2)
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_zero := fun _ => Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_neg := fun _ => Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)
  mul_assoc := fun _ _ _ => Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _)
  mul_comm := fun _ _ => Prod.ext (Int.mul_comm _ _) (Int.mul_comm _ _)
  mul_one := fun _ => Prod.ext (Int.mul_one _) (Int.mul_one _)
  left_distrib := fun _ _ _ => Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)

private def leftFactorMod : RModS prodIntRing where
  M := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := fun a x => Int.mul a.1 x
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  smul_add := fun a x y => Int.mul_add a.1 x y
  add_smul := fun a b x => Int.add_mul a.1 b.1 x
  mul_smul := fun a b x => Int.mul_assoc a.1 b.1 x
  one_smul := fun x => Int.one_mul x

private def leftFactorProj : FgProjMod prodIntRing where
  mod := leftFactorMod
  rankBound := 1
  sec := {
    fn := fun x _ => (x, 0)
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_smul := fun a _ => funext fun _ => Prod.ext rfl (Int.mul_zero a.2).symm
  }
  ret := {
    fn := fun v => (v ⟨0, Nat.zero_lt_one⟩).1
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  ret_sec := rmodHom_ext fun _ => rfl

private theorem part4_nonfree_projective :
    ∃ (R : CommRingS) (P : FgProjMod R),
      R.one ≠ R.zero ∧
      (∃ x y : P.mod.M, x ≠ y) ∧
      (∀ n : Nat, IsEmpty (RModIsoS P.mod (freeFgProj R n).mod)) := by
  refine ⟨prodIntRing, leftFactorProj, ?_, ⟨(0 : Int), (1 : Int), by intro h; exact Int.zero_ne_one h⟩, ?_⟩
  · intro h
    have h1 : (1 : Int) = (0 : Int) := congrArg Prod.fst h
    exact Int.one_ne_zero h1
  · intro n
    constructor
    intro iso
    cases n with
    | zero =>
      let z0 : leftFactorProj.mod.M := (0 : Int)
      let z1 : leftFactorProj.mod.M := (1 : Int)
      have h01 : iso.toHom.fn z0 = iso.toHom.fn z1 :=
        funext fun i => Fin.elim0 i
      have hinv := congrArg iso.invHom.fn h01
      have hl0 : iso.invHom.fn (iso.toHom.fn z0) = z0 := congrArg (fun f => f.fn z0) iso.left_inv
      have hl1 : iso.invHom.fn (iso.toHom.fn z1) = z1 := congrArg (fun f => f.fn z1) iso.left_inv
      rw [hl0, hl1] at hinv
      exact Int.zero_ne_one hinv
    | succ m =>
      let r01 : prodIntRing.R := (0, 1)
      let e : (freeFgProj prodIntRing (m + 1)).mod.M := fun _ => r01
      let x : leftFactorProj.mod.M := iso.invHom.fn e
      have hsmul0 : leftFactorProj.mod.smul r01 x = leftFactorProj.mod.zero := Int.zero_mul x
      have heq : iso.toHom.fn (leftFactorProj.mod.smul r01 x) = e := by
        rw [iso.toHom.map_smul]
        have hrx : iso.toHom.fn x = e := congrArg (fun f => f.fn e) iso.right_inv
        rw [hrx]
        funext _
        rfl
      rw [hsmul0, iso.toHom.map_zero] at heq
      have h0 := congrFun heq ⟨0, Nat.zero_lt_succ m⟩
      have h02 : (0 : Int) = (1 : Int) := congrArg Prod.snd h0
      exact Int.zero_ne_one h02

end OMA.P_mo_434525

theorem OMA.solution : type_of% @OMA.S_mo_434525.main :=
  ⟨OMA.P_mo_434525.part1_center_bijective,
   OMA.P_mo_434525.part1b_klin_equiv_iso,
   OMA.P_mo_434525.part1c_klin_tensor_iso,
   OMA.P_mo_434525.part2a_cat_equiv_monoid_iso,
   OMA.P_mo_434525.part2b_additive_counterexample,
   OMA.P_mo_434525.part3_epi_obstruction,
   OMA.P_mo_434525.part4_nonfree_projective⟩
