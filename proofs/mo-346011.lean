import OMAStatements.S_mo_346011

namespace OMA.P_mo_346011

open OMA.S_mo_346011

/-! ### Part 1: Composition and Colimit-at-Infinity Canonical Isomorphism -/

private def compInterleaving {V W U : PersMod} {f1 g1 f2 g2 : ShiftMap}
    (I1 : Interleaving V W f1 g1) (I2 : Interleaving W U f2 g2) :
    Interleaving V U (f2.comp f1) (g1.comp g2) where
  toW := {
    app := fun t x => I2.toW.app (f1.toFun t) (I1.toW.app t x)
    nat := fun {s t} h x => by
      have h1 := I2.toW.nat (f1.mono h) (I1.toW.app s x)
      have h2 := I1.toW.nat h x
      change (U.shift f2).trans (f1.mono h) (I2.toW.app (f1.toFun s) (I1.toW.app s x)) =
        I2.toW.app (f1.toFun t) (I1.toW.app t (V.trans h x))
      rw [h1]
      exact congrArg (I2.toW.app (f1.toFun t)) h2
  }
  toV := {
    app := fun t z => I1.toV.app (g2.toFun t) (I2.toV.app t z)
    nat := fun {s t} h z => by
      have h1 := I1.toV.nat (g2.mono h) (I2.toV.app s z)
      have h2 := I2.toV.nat h z
      change (V.shift g1).trans (g2.mono h) (I1.toV.app (g2.toFun s) (I2.toV.app s z)) =
        I1.toV.app (g2.toFun t) (I2.toV.app t (U.trans h z))
      rw [h1]
      exact congrArg (I1.toV.app (g2.toFun t)) h2
  }
  left_tri := fun t x => by
    have h1 := congrArg (I1.toV.app (g2.toFun (f2.toFun (f1.toFun t))))
      (I2.left_tri (f1.toFun t) (I1.toW.app t x))
    have h2 := (I1.toV.nat ((ShiftMap.comp g2 f2).ge_id (f1.toFun t)) (I1.toW.app t x)).symm
    have h3 := congrArg (V.trans (g1.mono ((ShiftMap.comp g2 f2).ge_id (f1.toFun t)))) (I1.left_tri t x)
    have h4 := V.trans_comp ((ShiftMap.comp g1 f1).ge_id t)
      (g1.mono ((ShiftMap.comp g2 f2).ge_id (f1.toFun t))) x
    exact h1.trans (h2.trans (h3.trans h4))
  right_tri := fun t z => by
    have h1 := congrArg (I2.toW.app (f1.toFun (g1.toFun (g2.toFun t))))
      (I1.right_tri (g2.toFun t) (I2.toV.app t z))
    have h2 := (I2.toW.nat ((ShiftMap.comp f1 g1).ge_id (g2.toFun t)) (I2.toV.app t z)).symm
    have h3 := congrArg (U.trans (f2.mono ((ShiftMap.comp f1 g1).ge_id (g2.toFun t)))) (I2.right_tri t z)
    have h4 := U.trans_comp ((ShiftMap.comp f2 g2).ge_id t)
      (f2.mono ((ShiftMap.comp f1 g1).ge_id (g2.toFun t))) z
    exact h1.trans (h2.trans (h3.trans h4))

private theorem part1a :
    ∀ (V W U : PersMod) (f1 g1 f2 g2 : ShiftMap),
      Nonempty (Interleaving V W f1 g1) →
      Nonempty (Interleaving W U f2 g2) →
      Nonempty (Interleaving V U (f2.comp f1) (g1.comp g2)) :=
  fun _ _ _ _ _ _ _ ⟨I1⟩ ⟨I2⟩ => ⟨compInterleaving I1 I2⟩

private theorem part1b :
    ∀ (V W : PersMod) (f g : ShiftMap) (I : Interleaving V W f g),
      (∀ x : ColimInfty V, colimMapOfShift I.toV (colimMapOfShift I.toW x) = x) ∧
      (∀ y : ColimInfty W, colimMapOfShift I.toW (colimMapOfShift I.toV y) = y) := by
  intro V W f g I
  constructor
  · intro x
    refine Quotient.inductionOn x (fun ⟨t, v⟩ => ?_)
    apply Quotient.sound
    refine ⟨g.toFun (f.toFun t), Nat.le_refl _, (ShiftMap.comp g f).ge_id t, ?_⟩
    exact (V.trans_id _ _).trans (I.left_tri t v)
  · intro y
    refine Quotient.inductionOn y (fun ⟨t, w⟩ => ?_)
    apply Quotient.sound
    refine ⟨f.toFun (g.toFun t), Nat.le_refl _, (ShiftMap.comp f g).ge_id t, ?_⟩
    exact (W.trans_id _ _).trans (I.right_tri t w)

/-! ### Part 2: Sublevel-Set Coarse Interleaving Stability -/

private theorem part2 :
    ∀ (X : Type) (f g : X → Nat) (rho theta : ShiftMap),
      (∀ x : X, f x ≤ rho.toFun (g x)) →
      (∀ x : X, g x ≤ theta.toFun (f x)) →
      Nonempty (Interleaving (sublevelPersMod X f) (sublevelPersMod X g) theta rho) := by
  intro X f g rho theta hfr hgt
  refine ⟨{
    toW := {
      app := fun _ x => ⟨x.1, Nat.le_trans (hgt x.1) (theta.mono x.2)⟩
      nat := fun _ _ => rfl
    }
    toV := {
      app := fun _ y => ⟨y.1, Nat.le_trans (hfr y.1) (rho.mono y.2)⟩
      nat := fun _ _ => rfl
    }
    left_tri := fun _ _ => rfl
    right_tri := fun _ _ => rfl
  }⟩

/-! ### Part 3: Coarse-Equivalence and Quasi-Isometry Stability for Vietoris-Rips pi_0 -/

private def vrPush {X Y : NatMetricSpace} (phi : X.Carrier → Y.Carrier)
    (rho : ShiftMap) (c : Nat)
    (hctrl : ∀ x1 x2 : X.Carrier, Y.dist (phi x1) (phi x2) ≤ rho.toFun (X.dist x1 x2)) :
    PersHom (vrPi0 X) ((vrPi0 Y).shift (ShiftMap.comp (ShiftMap.add c) rho)) where
  app := fun t =>
    Quotient.lift (fun x => Quotient.mk (vrSetoid Y (rho.toFun t + c)) (phi x))
      (fun _ _ hrel => by
        apply Quotient.sound
        induction hrel with
        | refl a => exact VRRel.refl (phi a)
        | step hd _ ih =>
          have h1 : Y.dist (phi _) (phi _) ≤ rho.toFun t + c :=
            Nat.le_trans (Nat.le_trans (hctrl _ _) (rho.mono hd)) (Nat.le_add_right _ c)
          exact VRRel.step h1 ih)
  nat := fun _ q => Quotient.inductionOn q (fun _ => rfl)

private def coarseInterleaving {X Y : NatMetricSpace} {rho theta : ShiftMap} {c : Nat}
    (E : CoarseEquiv X Y rho theta c) :
    Interleaving (vrPi0 X) (vrPi0 Y)
      (ShiftMap.comp (ShiftMap.add c) rho)
      (ShiftMap.comp (ShiftMap.add c) theta) where
  toW := vrPush E.toY rho c E.ctrlY
  toV := vrPush E.toX theta c E.ctrlX
  left_tri := fun t q =>
    Quotient.inductionOn q (fun x => by
      apply Quotient.sound
      have hd : X.dist (E.toX (E.toY x)) x ≤ theta.toFun (rho.toFun t + c) + c :=
        Nat.le_trans (E.closeX x) (Nat.le_add_left c _)
      exact VRRel.step hd (VRRel.refl x))
  right_tri := fun t q =>
    Quotient.inductionOn q (fun y => by
      apply Quotient.sound
      have hd : Y.dist (E.toY (E.toX y)) y ≤ rho.toFun (theta.toFun t + c) + c :=
        Nat.le_trans (E.closeY y) (Nat.le_add_left c _)
      exact VRRel.step hd (VRRel.refl y))

private theorem part3a :
    ∀ (X Y : NatMetricSpace) (rho theta : ShiftMap) (c : Nat),
      Nonempty (CoarseEquiv X Y rho theta c) →
      Nonempty (Interleaving (vrPi0 X) (vrPi0 Y)
        (ShiftMap.comp (ShiftMap.add c) rho)
        (ShiftMap.comp (ShiftMap.add c) theta)) :=
  fun _ _ _ _ _ ⟨E⟩ => ⟨coarseInterleaving E⟩

private theorem part3b :
    ∀ (X Y : NatMetricSpace) (A B c : Nat) (hA : 1 ≤ A),
      Nonempty (QuasiIsometry X Y A B c hA) →
      Nonempty (Interleaving (vrPi0 X) (vrPi0 Y)
        (ShiftMap.affine A (B + c) hA)
        (ShiftMap.affine A (B + c) hA)) := by
  intro X Y A B c hA ⟨E⟩
  have hshift : ShiftMap.comp (ShiftMap.add c) (ShiftMap.affine A B hA) =
      ShiftMap.affine A (B + c) hA := by
    have hext : ∀ {f g : ShiftMap}, f.toFun = g.toFun → f = g := by
      intro f g hfun
      cases f; cases g
      dsimp only at hfun
      subst hfun
      rfl
    exact hext (funext fun t => Nat.add_assoc (A * t) B c)
  rw [← hshift]
  exact ⟨coarseInterleaving E⟩

/-! ### Part 4: Non-Degenerate Positive and Negative Witnesses -/

/-- Two-point metric space on Bool with distance d between false and true. -/
private def twoPtMetric (d : Nat) : NatMetricSpace where
  Carrier := Bool
  dist := fun a b => match a, b with
    | false, false => 0
    | true, true => 0
    | false, true => d
    | true, false => d
  dist_self := fun a => by cases a <;> rfl
  dist_symm := fun a b => by cases a <;> cases b <;> rfl
  dist_triangle := fun a b c => by
    cases a <;> cases b <;> cases c
    · exact Nat.le_refl 0
    · exact Nat.le_add_left d 0
    · exact Nat.zero_le _
    · exact Nat.le_add_right d 0
    · exact Nat.le_add_right d 0
    · exact Nat.zero_le _
    · exact Nat.le_add_left d 0
    · exact Nat.le_refl 0

private lemma vrRel_twoPt_eq {d t : Nat} (h : d ≤ t) (a b : (twoPtMetric d).Carrier) :
    VRRel (twoPtMetric d) t a b := by
  cases a <;> cases b
  · exact VRRel.refl (X := twoPtMetric d) false
  · exact VRRel.step (X := twoPtMetric d) (y := true) h (VRRel.refl (X := twoPtMetric d) true)
  · exact VRRel.step (X := twoPtMetric d) (y := false) h (VRRel.refl (X := twoPtMetric d) false)
  · exact VRRel.refl (X := twoPtMetric d) true

private lemma vrRel_twoPt_imp_eq {d t : Nat} (hlt : t < d) {a b : (twoPtMetric d).Carrier}
    (hrel : VRRel (twoPtMetric d) t a b) : a = b := by
  induction hrel with
  | refl _ => rfl
  | @step x y z hd _ ih =>
    cases x <;> cases y
    · exact ih
    · exact absurd hd (Nat.not_le_of_gt hlt)
    · exact absurd hd (Nat.not_le_of_gt hlt)
    · exact ih

private lemma vrPi0_twoPt_subsingleton {d t : Nat} (h : d ≤ t)
    (p q : (vrPi0 (twoPtMetric d)).obj t) : p = q :=
  Quotient.inductionOn₂ p q (fun a b => Quotient.sound (vrRel_twoPt_eq h a b))

private lemma vrPi0_twoPt_ne {d t : Nat} (hlt : t < d) :
    Quotient.mk (vrSetoid (twoPtMetric d) t) false ≠
    Quotient.mk (vrSetoid (twoPtMetric d) t) true := by
  intro heq
  have hrel : VRRel (twoPtMetric d) t false true := Quotient.exact heq
  exact Bool.false_ne_true (vrRel_twoPt_imp_eq hlt hrel)

private theorem part4a :
    ∃ (X Y : Nat → NatMetricSpace),
      (∀ n : Nat, Nonempty (QuasiIsometry (X n) (Y n) 2 0 0 (by decide))) ∧
      (∀ n : Nat, Nonempty (Interleaving (vrPi0 (X n)) (vrPi0 (Y n))
        (ShiftMap.affine 2 0 (by decide)) (ShiftMap.affine 2 0 (by decide)))) ∧
      (∀ delta : Nat, ∃ n : Nat,
        ¬ Nonempty (Interleaving (vrPi0 (X n)) (vrPi0 (Y n))
          (ShiftMap.add delta) (ShiftMap.add delta))) := by
  refine ⟨fun n => twoPtMetric n, fun n => twoPtMetric (2 * n), ?_, ?_, ?_⟩
  · intro n
    have h4 : n ≤ 2 * (2 * n) + 0 := by
      have h1 : n ≤ 2 * n := Nat.le_mul_of_pos_left n (by decide)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_left (2 * n) (by decide))
    refine ⟨{
      toY := id
      toX := id
      ctrlY := fun a b => by cases a <;> cases b <;> exact Nat.le_refl _
      ctrlX := fun a b => by
        cases a <;> cases b
        · exact Nat.le_refl 0
        · exact h4
        · exact h4
        · exact Nat.le_refl 0
      closeX := fun a => by cases a <;> exact Nat.le_refl 0
      closeY := fun a => by cases a <;> exact Nat.le_refl 0
    }⟩
  · intro n
    have h4 : n ≤ 2 * (2 * n) + 0 := by
      have h1 : n ≤ 2 * n := Nat.le_mul_of_pos_left n (by decide)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_left (2 * n) (by decide))
    have hqi : Nonempty (QuasiIsometry (twoPtMetric n) (twoPtMetric (2 * n)) 2 0 0 (by decide)) :=
      ⟨{
        toY := id
        toX := id
        ctrlY := fun a b => by cases a <;> cases b <;> exact Nat.le_refl _
        ctrlX := fun a b => by
          cases a <;> cases b
          · exact Nat.le_refl 0
          · exact h4
          · exact h4
          · exact Nat.le_refl 0
        closeX := fun a => by cases a <;> exact Nat.le_refl 0
        closeY := fun a => by cases a <;> exact Nat.le_refl 0
      }⟩
    exact part3b (twoPtMetric n) (twoPtMetric (2 * n)) 2 0 0 (by decide) hqi
  · intro delta
    refine ⟨2 * delta + 1, ?_⟩
    rintro ⟨I⟩
    let n : Nat := 2 * delta + 1
    let y0 : (vrPi0 (twoPtMetric (2 * n))).obj n := Quotient.mk (vrSetoid (twoPtMetric (2 * n)) n) false
    let y1 : (vrPi0 (twoPtMetric (2 * n))).obj n := Quotient.mk (vrSetoid (twoPtMetric (2 * n)) n) true
    have hmid : I.toV.app n y0 = I.toV.app n y1 :=
      vrPi0_twoPt_subsingleton (Nat.le_add_right n delta) (I.toV.app n y0) (I.toV.app n y1)
    have hcomp := congrArg (I.toW.app (n + delta)) hmid
    have h0 := I.right_tri n y0
    have h1 := I.right_tri n y1
    have hlt : n + delta + delta < 2 * n := by omega
    exact vrPi0_twoPt_ne hlt (h0.symm.trans (hcomp.trans h1))

private theorem part4b :
    ∃ (V1 V2 : PersMod),
      Nonempty (V1.obj 0) ∧ Nonempty (V2.obj 0) ∧
      (∀ f g : ShiftMap, ¬ Nonempty (Interleaving V1 V2 f g)) := by
  refine ⟨constPersMod Unit, constPersMod Bool, ⟨()⟩, ⟨false⟩, ?_⟩
  intro f g ⟨I⟩
  have hinv := (part1b (constPersMod Unit) (constPersMod Bool) f g I).2
  let c0 : ColimInfty (constPersMod Bool) := Quotient.mk (colimSetoid (constPersMod Bool)) ⟨0, false⟩
  let c1 : ColimInfty (constPersMod Bool) := Quotient.mk (colimSetoid (constPersMod Bool)) ⟨0, true⟩
  have hu : ∀ p q : ColimInfty (constPersMod Unit), p = q := fun p q =>
    Quotient.inductionOn₂ p q (fun ⟨t1, u1⟩ ⟨t2, u2⟩ => by
      cases u1; cases u2
      apply Quotient.sound
      exact ⟨Nat.max t1 t2, Nat.le_max_left t1 t2, Nat.le_max_right t1 t2, rfl⟩)
  have hmid : colimMapOfShift I.toV c0 = colimMapOfShift I.toV c1 := hu _ _
  have heq : c0 = c1 := by
    have h1 := congrArg (colimMapOfShift I.toW) hmid
    rw [hinv c0, hinv c1] at h1
    exact h1
  obtain ⟨_, _, _, hft⟩ := Quotient.exact heq
  exact Bool.false_ne_true hft

end OMA.P_mo_346011

theorem OMA.solution : type_of% @OMA.S_mo_346011.main :=
  ⟨OMA.P_mo_346011.part1a,
   OMA.P_mo_346011.part1b,
   OMA.P_mo_346011.part2,
   OMA.P_mo_346011.part3a,
   OMA.P_mo_346011.part3b,
   OMA.P_mo_346011.part4a,
   OMA.P_mo_346011.part4b⟩
