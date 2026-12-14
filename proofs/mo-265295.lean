import OMAStatements.S_mo_265295

/-!
# Proof of `mo-265295` (*K-theory space of a C*-algebra*)

Proves all four parts of `OMA.S_mo_265295.main`:
1. Stably abelian `π₁` via the 3-cycle naturality argument (`p = y ⊕ y`).
2. Construction of the `AddCommGroup` structure on `Telescope M e` and proof of its
   Grothendieck group completion universal property when `e` is cofinal.
3. Yoneda isomorphism `T ≅ K` between objects representing `X ↦ Tel(P(X), e_X)` and
   `X ↦ P(X)^{gr}`.
4. Explicit counterexample in the non-unital / stably projectionless regime where `T` is
   terminal (`Hom(-, T) ≅ PUnit`) while `Hom(-, K)` has distinct elements.
-/

namespace OMA.P_mo_265295

open OMA.S_mo_265295

universe u

section Part1

private theorem shift_loop (M : SymMonoidalCat.{u})
    (h3 : ∀ y, M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y) =
      M.cat.id (M.tensorObj (M.tensorObj y y) y))
    (y : M.cat.Obj) (a : M.cat.Hom y y) :
    M.tensorHom (M.cat.id (M.tensorObj y y)) a =
      M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y) := by
  calc
    M.tensorHom (M.cat.id (M.tensorObj y y)) a
        = M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) a)
            (M.cat.id (M.tensorObj (M.tensorObj y y) y)) := (M.cat.comp_id _).symm
    _ = M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) a)
            (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y)) := by
          rw [h3 y]
    _ = M.cat.comp (M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) a)
            (M.braid (M.tensorObj y y) y)) (M.assocInv y y y) := (M.cat.assoc _ _ _).symm
    _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y)
            (M.tensorHom a (M.cat.id (M.tensorObj y y)))) (M.assocInv y y y) := by
          rw [← M.braid_nat (M.cat.id (M.tensorObj y y)) a]
    _ = M.cat.comp (M.braid (M.tensorObj y y) y)
            (M.cat.comp (M.tensorHom a (M.cat.id (M.tensorObj y y))) (M.assocInv y y y)) :=
          M.cat.assoc _ _ _
    _ = M.cat.comp (M.braid (M.tensorObj y y) y)
            (M.cat.comp (M.tensorHom a (M.tensorHom (M.cat.id y) (M.cat.id y)))
              (M.assocInv y y y)) := by
          rw [M.tensor_id y y]
    _ = M.cat.comp (M.braid (M.tensorObj y y) y)
            (M.cat.comp (M.assocInv y y y)
              (M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y))) := by
          rw [← M.assocInv_nat a (M.cat.id y) (M.cat.id y)]
    _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y))
            (M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y)) := (M.cat.assoc _ _ _).symm
    _ = M.cat.comp (M.cat.id (M.tensorObj (M.tensorObj y y) y))
            (M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y)) := by
          rw [h3 y]
    _ = M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y) := M.cat.id_comp _

private theorem part1 (M : SymMonoidalCat.{u})
    (h3 : ∀ y, M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y) =
      M.cat.id (M.tensorObj (M.tensorObj y y) y))
    (y : M.cat.Obj) (a b : M.cat.Hom y y) :
    ∃ p : M.cat.Obj,
      M.cat.comp (M.tensorHom (M.cat.id p) a) (M.tensorHom (M.cat.id p) b) =
        M.cat.comp (M.tensorHom (M.cat.id p) b) (M.tensorHom (M.cat.id p) a) := by
  refine ⟨M.tensorObj y y, ?_⟩
  have ha := shift_loop M h3 y a
  calc
    M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) a)
        (M.tensorHom (M.cat.id (M.tensorObj y y)) b)
        = M.cat.comp (M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y))
            (M.tensorHom (M.cat.id (M.tensorObj y y)) b) := by rw [ha]
    _ = M.tensorHom (M.cat.comp (M.tensorHom a (M.cat.id y)) (M.cat.id (M.tensorObj y y)))
            (M.cat.comp (M.cat.id y) b) := M.tensor_comp _ _ _ _
    _ = M.tensorHom (M.tensorHom a (M.cat.id y)) b := by
          rw [M.cat.comp_id, M.cat.id_comp]
    _ = M.tensorHom (M.cat.comp (M.cat.id (M.tensorObj y y)) (M.tensorHom a (M.cat.id y)))
            (M.cat.comp b (M.cat.id y)) := by
          rw [M.cat.id_comp, M.cat.comp_id]
    _ = M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) b)
            (M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y)) :=
          (M.tensor_comp _ _ _ _).symm
    _ = M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) b)
            (M.tensorHom (M.cat.id (M.tensorObj y y)) a) := by rw [← ha]

end Part1

section Part2

private theorem ac_left_comm {M : Type u} [AddCommMonoid M] (a b c : M) :
    a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private theorem ac_add_nsmul {M : Type u} [AddCommMonoid M] (m n : ℕ) (x : M) :
    (m + n) • x = m • x + n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, succ_nsmul, ih, succ_nsmul, add_assoc]

private theorem hom_map_nsmul {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (n : ℕ) (x : A) : f (n • x) = n • f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih]

private theorem ac_neg_zero {H : Type u} [AddCommGroup H] : -(0 : H) = 0 := by
  rw [← add_zero (-(0 : H)), neg_add_cancel]

private theorem ac_sub_zero {H : Type u} [AddCommGroup H] (a : H) : a - 0 = a := by
  rw [sub_eq_add_neg, ac_neg_zero, add_zero]

private theorem ac_neg_add {H : Type u} [AddCommGroup H] (a b : H) :
    -(a + b) = -a + -b := by
  calc
    -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + -a) + (b + -b)) := by
          rw [add_comm a (-a), neg_add_cancel, add_comm b (-b), neg_add_cancel, zero_add]
    _ = (-(a + b) + (a + b)) + (-a + -b) := by
          simp only [add_assoc, ac_left_comm, add_comm]
    _ = -a + -b := by rw [neg_add_cancel, zero_add]

private theorem ac_eq_sub_of_add_eq {H : Type u} [AddCommGroup H] {a b c : H}
    (h : a + b = c) : a = c - b := by
  rw [← h, sub_eq_add_neg, add_assoc, add_comm b (-b), neg_add_cancel, add_zero]

private theorem ac_sub_eq_sub {H : Type u} [AddCommGroup H] {a b c d : H}
    (h : a + d = c + b) : a - b = c - d := by
  calc
    a - b = a + -b := sub_eq_add_neg a b
    _ = (a + -b) + (d + -d) := by rw [add_comm d (-d), neg_add_cancel, add_zero]
    _ = (a + d) + (-b + -d) := by simp only [add_assoc, ac_left_comm]
    _ = (c + b) + (-b + -d) := by rw [h]
    _ = c + ((b + -b) + -d) := by simp only [add_assoc]
    _ = c + -d := by rw [add_comm b (-b), neg_add_cancel, zero_add]
    _ = c - d := (sub_eq_add_neg c d).symm

private def telZero {M : Type u} [AddCommMonoid M] (e : M) : Telescope M e :=
  Quot.mk (TelRel e) (0, 0)

private def telAdd {M : Type u} [AddCommMonoid M] (e : M) :
    Telescope M e → Telescope M e → Telescope M e :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => Quot.mk (TelRel e) (p.1 + q.1, p.2 + q.2))
      (fun q₁ q₂ ⟨k, hk⟩ => by
        apply Quot.sound
        refine ⟨k, ?_⟩
        calc
          p.1 + q₁.1 + (p.2 + q₂.2 + k) • e
              = p.1 + (q₁.1 + (q₂.2 + k) • e) + p.2 • e := by
                  simp only [ac_add_nsmul, add_assoc, ac_left_comm, add_comm]
          _ = p.1 + (q₂.1 + (q₁.2 + k) • e) + p.2 • e := by rw [hk]
          _ = p.1 + q₂.1 + (p.2 + q₁.2 + k) • e := by
                  simp only [ac_add_nsmul, add_assoc, ac_left_comm, add_comm]))
    (fun p₁ p₂ ⟨k, hk⟩ => by
      funext t
      refine Quot.inductionOn t fun q => ?_
      apply Quot.sound
      refine ⟨k, ?_⟩
      calc
        p₁.1 + q.1 + (p₂.2 + q.2 + k) • e
            = (p₁.1 + (p₂.2 + k) • e) + (q.1 + q.2 • e) := by
                simp only [ac_add_nsmul, add_assoc, ac_left_comm, add_comm]
        _ = (p₂.1 + (p₁.2 + k) • e) + (q.1 + q.2 • e) := by rw [hk]
        _ = p₂.1 + q.1 + (p₁.2 + q.2 + k) • e := by
                simp only [ac_add_nsmul, add_assoc, ac_left_comm, add_comm])

private noncomputable def telNeg {M : Type u} [AddCommMonoid M] (e : M)
    (hcof : IsCofinal e) : Telescope M e → Telescope M e :=
  Quot.lift
    (fun p =>
      let y := Classical.choose (hcof p.1)
      let m := Classical.choose (Classical.choose_spec (hcof p.1))
      Quot.mk (TelRel e) (y + p.2 • e, m))
    (fun p₁ p₂ ⟨k, hk⟩ => by
      dsimp only
      let y₁ := Classical.choose (hcof p₁.1)
      let m₁ := Classical.choose (Classical.choose_spec (hcof p₁.1))
      have hm₁ : p₁.1 + y₁ = m₁ • e := Classical.choose_spec (Classical.choose_spec (hcof p₁.1))
      let y₂ := Classical.choose (hcof p₂.1)
      let m₂ := Classical.choose (Classical.choose_spec (hcof p₂.1))
      have hm₂ : p₂.1 + y₂ = m₂ • e := Classical.choose_spec (Classical.choose_spec (hcof p₂.1))
      apply Quot.sound
      refine ⟨k, ?_⟩
      calc
        y₁ + p₁.2 • e + (m₂ + k) • e
            = y₁ + (p₁.2 • e + (m₂ • e + k • e)) := by
                rw [ac_add_nsmul, add_assoc]
        _ = y₁ + (p₁.2 • e + ((p₂.1 + y₂) + k • e)) := by rw [← hm₂]
        _ = (y₁ + y₂) + (p₂.1 + (p₁.2 + k) • e) := by
                simp only [ac_add_nsmul, add_assoc, ac_left_comm, add_comm]
        _ = (y₁ + y₂) + (p₁.1 + (p₂.2 + k) • e) := by rw [← hk]
        _ = y₂ + (p₂.2 • e + ((p₁.1 + y₁) + k • e)) := by
                simp only [ac_add_nsmul, add_assoc, ac_left_comm, add_comm]
        _ = y₂ + (p₂.2 • e + (m₁ • e + k • e)) := by rw [hm₁]
        _ = y₂ + p₂.2 • e + (m₁ + k) • e := by
                rw [ac_add_nsmul, add_assoc])

private structure TelGroupData (M : Type u) (instM : AddCommMonoid M) (e : M) where
  inst : AddCommGroup (@Telescope M instM e)
  zero_eq : (letI := inst; (0 : @Telescope M instM e)) = @telZero M instM e
  add_eq : ∀ a b : @Telescope M instM e,
    (letI := inst; a + b) = @telAdd M instM e a b
  ι : @AddMonoidHom M (@Telescope M instM e) instM.toAddZeroClass.toAddZero
    inst.toAddZeroClass.toAddZero
  ι_apply : ∀ x, ι x = @telescopeOf M instM e x
  isGC : @IsGroupCompletion M instM (@Telescope M instM e) inst ι

private noncomputable def mkTelGroupData (M : Type u) (instM : AddCommMonoid M) (e : M)
    (hcof : @IsCofinal M instM e) : TelGroupData M instM e := by
  letI : AddCommMonoid M := instM
  let inst : AddCommGroup (Telescope M e) :=
    { add := telAdd e
      zero := telZero e
      neg := telNeg e hcof
      nsmul := @nsmulRec (Telescope M e) ⟨telZero e⟩ ⟨telAdd e⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec (Telescope M e) ⟨telZero e⟩ ⟨telAdd e⟩ ⟨telNeg e hcof⟩
        (@nsmulRec (Telescope M e) ⟨telZero e⟩ ⟨telAdd e⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      add_assoc := fun a b c => by
        refine Quot.inductionOn a fun p => Quot.inductionOn b fun q =>
          Quot.inductionOn c fun r => ?_
        change Quot.mk (TelRel e) (p.1 + q.1 + r.1, p.2 + q.2 + r.2) =
          Quot.mk (TelRel e) (p.1 + (q.1 + r.1), p.2 + (q.2 + r.2))
        rw [add_assoc, Nat.add_assoc]
      zero_add := fun a => by
        refine Quot.inductionOn a fun p => ?_
        change Quot.mk (TelRel e) (0 + p.1, 0 + p.2) = Quot.mk (TelRel e) (p.1, p.2)
        rw [zero_add, Nat.zero_add]
      add_zero := fun a => by
        refine Quot.inductionOn a fun p => ?_
        change Quot.mk (TelRel e) (p.1 + 0, p.2 + 0) = Quot.mk (TelRel e) (p.1, p.2)
        rw [add_zero, Nat.add_zero]
      add_comm := fun a b => by
        refine Quot.inductionOn a fun p => Quot.inductionOn b fun q => ?_
        change Quot.mk (TelRel e) (p.1 + q.1, p.2 + q.2) =
          Quot.mk (TelRel e) (q.1 + p.1, q.2 + p.2)
        rw [add_comm p.1 q.1, Nat.add_comm p.2 q.2]
      neg_add_cancel := fun a => by
        refine Quot.inductionOn a fun p => ?_
        let y := Classical.choose (hcof p.1)
        let m := Classical.choose (Classical.choose_spec (hcof p.1))
        have hm : p.1 + y = m • e := Classical.choose_spec (Classical.choose_spec (hcof p.1))
        change Quot.mk (TelRel e) (y + p.2 • e + p.1, m + p.2) = Quot.mk (TelRel e) (0, 0)
        apply Quot.sound
        refine ⟨0, ?_⟩
        calc
          y + p.2 • e + p.1 + (0 + 0) • e
              = (p.1 + y) + p.2 • e := by
                  rw [Nat.add_zero, zero_nsmul, add_zero, add_comm (y + p.2 • e) p.1,
                    ← add_assoc]
          _ = m • e + p.2 • e := by rw [hm]
          _ = 0 + (m + p.2 + 0) • e := by
                  rw [zero_add, Nat.add_zero, ac_add_nsmul] }
  letI : AddCommGroup (Telescope M e) := inst
  let ι : M →+ Telescope M e :=
    { toFun := telescopeOf e
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hnsmul_iota : ∀ (n : ℕ) (x : M),
      n • telescopeOf e x = (Quot.mk (TelRel e) (n • x, 0) : Telescope M e) := by
    intro n x
    induction n with
    | zero =>
      change telZero e = Quot.mk (TelRel e) (0 • x, 0)
      rw [zero_nsmul]
      rfl
    | succ n ih =>
      rw [succ_nsmul, ih]
      change Quot.mk (TelRel e) (n • x + x, 0 + 0) = Quot.mk (TelRel e) ((n + 1) • x, 0)
      rw [Nat.add_zero, succ_nsmul]
  let telMk : M × ℕ → Telescope M e := fun p => Quot.mk (TelRel e) p
  have hshift : ∀ (p : M × ℕ),
      telMk p + p.2 • telescopeOf e e = telescopeOf e p.1 := by
    intro p
    rw [hnsmul_iota p.2 e]
    change Quot.mk (TelRel e) (p.1 + p.2 • e, p.2 + 0) = Quot.mk (TelRel e) (p.1, 0)
    apply Quot.sound
    refine ⟨0, ?_⟩
    rw [Nat.add_zero, Nat.zero_add, Nat.add_zero, zero_nsmul, add_zero]
  have hGC : IsGroupCompletion M (Telescope M e) ι := by
    intro H _ f
    let lift : Telescope M e →+ H :=
      { toFun := Quot.lift
          (fun p => f p.1 - p.2 • f e)
          (fun p q ⟨k, hk⟩ => by
            have hf := congrArg f hk
            simp only [map_add, hom_map_nsmul] at hf
            have h1 : f p.1 + q.2 • f e + k • f e = f q.1 + p.2 • f e + k • f e := by
              rw [ac_add_nsmul, ac_add_nsmul] at hf
              rw [add_assoc, add_assoc]
              exact hf
            have h2 : f p.1 + q.2 • f e = f q.1 + p.2 • f e := add_right_cancel h1
            exact ac_sub_eq_sub h2)
        map_zero' := by
          change f 0 - 0 • f e = 0
          rw [map_zero, zero_nsmul, ac_sub_zero]
        map_add' := fun a b => by
          refine Quot.inductionOn a fun p => Quot.inductionOn b fun q => ?_
          change f (p.1 + q.1) - (p.2 + q.2) • f e = (f p.1 - p.2 • f e) + (f q.1 - q.2 • f e)
          rw [map_add, ac_add_nsmul, sub_eq_add_neg, ac_neg_add, sub_eq_add_neg, sub_eq_add_neg]
          rw [add_assoc, add_assoc, ac_left_comm (f q.1) (-(p.2 • f e))] }
    refine ⟨lift, ?_, ?_⟩
    · apply DFunLike.ext
      intro x
      change f x - 0 • f e = f x
      rw [zero_nsmul, ac_sub_zero]
    · intro g hg
      apply DFunLike.ext
      intro t
      refine Quot.inductionOn t fun p => ?_
      have hs := congrArg g (hshift p)
      rw [g.map_add, hom_map_nsmul] at hs
      have hge : g (telescopeOf e e) = f e := congrArg (fun h => h e) hg
      have hgx : g (telescopeOf e p.1) = f p.1 := congrArg (fun h => h p.1) hg
      rw [hge, hgx] at hs
      change g (telMk p) = f p.1 - p.2 • f e
      exact ac_eq_sub_of_add_eq hs
  exact ⟨inst, rfl, fun _ _ => rfl, ι, fun _ => rfl, hGC⟩

private theorem part2 (M : Type u) [AddCommMonoid M] (e : M) (hcof : IsCofinal e) :
    ∃ (inst : AddCommGroup (Telescope M e))
      (ι : @AddMonoidHom M (Telescope M e) _ inst.toAddZeroClass.toAddZero),
      (∀ x, ι x = telescopeOf e x) ∧
      @IsGroupCompletion M _ (Telescope M e) inst ι :=
  let d := mkTelGroupData M ‹AddCommMonoid M› e hcof
  ⟨d.inst, d.ι, d.ι_apply, d.isGC⟩

end Part2

section Part3

private theorem gc_unique {M G H : Type u} [AddCommMonoid M] [AddCommGroup G] [AddCommGroup H]
    {ι : M →+ G} (hGC : IsGroupCompletion M G ι) {g₁ g₂ : G →+ H}
    (h : ∀ x, g₁ (ι x) = g₂ (ι x)) : ∀ a, g₁ a = g₂ a := by
  have h1 : g₁.comp ι = g₂.comp ι := DFunLike.ext _ _ h
  have huniq := (Classical.choose_spec (hGC H (g₂.comp ι))).2
  have heq : g₁ = g₂ := (huniq g₁ h1).trans (huniq g₂ rfl).symm
  intro a
  exact congrArg (fun k => k a) heq

private noncomputable def gcMap {M G H : Type u} [AddCommMonoid M] [AddCommGroup G]
    [AddCommGroup H] {ι : M →+ G} (hGC : IsGroupCompletion M G ι) (f : M →+ H) : G →+ H :=
  Classical.choose (hGC H f)

private theorem gcMap_apply {M G H : Type u} [AddCommMonoid M] [AddCommGroup G]
    [AddCommGroup H] {ι : M →+ G} (hGC : IsGroupCompletion M G ι) (f : M →+ H) (x : M) :
    gcMap hGC f (ι x) = f x :=
  congrArg (fun k => k x) (Classical.choose_spec (hGC H f)).1

private noncomputable def telescopeMapHom {C : SmallCat.{u}} (P : CofinalMonoidPresheaf C)
    {X Y : C.Obj} (f : C.Hom X Y) :
    @AddMonoidHom
      (@Telescope (P.obj Y) (P.addCommMonoid Y) (P.cofinalElem Y))
      (@Telescope (P.obj X) (P.addCommMonoid X) (P.cofinalElem X))
      (mkTelGroupData (P.obj Y) (P.addCommMonoid Y) (P.cofinalElem Y)
        (P.cofinal_spec Y)).inst.toAddZeroClass.toAddZero
      (mkTelGroupData (P.obj X) (P.addCommMonoid X) (P.cofinalElem X)
        (P.cofinal_spec X)).inst.toAddZeroClass.toAddZero :=
  letI := P.addCommMonoid X
  letI := P.addCommMonoid Y
  let dX := mkTelGroupData (P.obj X) (P.addCommMonoid X) (P.cofinalElem X) (P.cofinal_spec X)
  let dY := mkTelGroupData (P.obj Y) (P.addCommMonoid Y) (P.cofinalElem Y) (P.cofinal_spec Y)
  letI := dX.inst
  letI := dY.inst
  { toFun := telescopeMap P f
    map_zero' := by
      rw [dY.zero_eq, dX.zero_eq]
      change Quot.mk (TelRel (P.cofinalElem X)) (P.map f 0, 0) =
        Quot.mk (TelRel (P.cofinalElem X)) (0, 0)
      rw [map_zero]
    map_add' := fun a b => by
      rw [dY.add_eq, dX.add_eq]
      refine Quot.inductionOn a fun p => Quot.inductionOn b fun q => ?_
      change Quot.mk (TelRel (P.cofinalElem X)) (P.map f (p.1 + q.1), p.2 + q.2) =
        Quot.mk (TelRel (P.cofinalElem X)) (P.map f p.1 + P.map f q.1, p.2 + q.2)
      rw [map_add] }

private theorem part3 (C : SmallCat.{u}) (P : CofinalMonoidPresheaf C) (T K : C.Obj)
    (hT : RepresentsTelescope P T) (hK : RepresentsGroupCompletion P K) :
    AreIso C T K := by
  let d : ∀ X, TelGroupData (P.obj X) (P.addCommMonoid X) (P.cofinalElem X) :=
    fun X => mkTelGroupData (P.obj X) (P.addCommMonoid X) (P.cofinalElem X) (P.cofinal_spec X)
  let φ : ∀ X, @AddMonoidHom
      (@Telescope (P.obj X) (P.addCommMonoid X) (P.cofinalElem X)) (hK.grp X)
      (d X).inst.toAddZeroClass.toAddZero (hK.addCommGroup X).toAddZeroClass.toAddZero :=
    fun X => @gcMap (P.obj X) _ (hK.grp X) (P.addCommMonoid X) (d X).inst
      (hK.addCommGroup X) (d X).ι (d X).isGC (hK.ι X)
  have hφ_spec : ∀ X x, φ X ((d X).ι x) = hK.ι X x :=
    fun X x => @gcMap_apply (P.obj X) _ (hK.grp X) (P.addCommMonoid X) (d X).inst
      (hK.addCommGroup X) (d X).ι (d X).isGC (hK.ι X) x
  let ψ : ∀ X, @AddMonoidHom
      (hK.grp X) (@Telescope (P.obj X) (P.addCommMonoid X) (P.cofinalElem X))
      (hK.addCommGroup X).toAddZeroClass.toAddZero (d X).inst.toAddZeroClass.toAddZero :=
    fun X => @gcMap (P.obj X) (hK.grp X) _ (P.addCommMonoid X) (hK.addCommGroup X)
      (d X).inst (hK.ι X) (hK.isGC X) (d X).ι
  have hψ_spec : ∀ X x, ψ X (hK.ι X x) = (d X).ι x :=
    fun X x => @gcMap_apply (P.obj X) (hK.grp X) _ (P.addCommMonoid X) (hK.addCommGroup X)
      (d X).inst (hK.ι X) (hK.isGC X) (d X).ι x
  have hψφ : ∀ X t, ψ X (φ X t) = t := fun X t =>
    @gc_unique (P.obj X) _ _ (P.addCommMonoid X) (d X).inst (d X).inst (d X).ι (d X).isGC
      (@AddMonoidHom.comp _ _ _ (d X).inst.toAddZeroClass.toAddZero
        (hK.addCommGroup X).toAddZeroClass.toAddZero (d X).inst.toAddZeroClass.toAddZero
        (ψ X) (φ X))
      (@AddMonoidHom.id _ (d X).inst.toAddZeroClass.toAddZero)
      (fun x => by
        change ψ X (φ X ((d X).ι x)) = (d X).ι x
        rw [hφ_spec X x, hψ_spec X x]) t
  have hφψ : ∀ X g, φ X (ψ X g) = g := fun X g =>
    @gc_unique (P.obj X) (hK.grp X) (hK.grp X) (P.addCommMonoid X) (hK.addCommGroup X)
      (hK.addCommGroup X) (hK.ι X) (hK.isGC X)
      (@AddMonoidHom.comp _ _ _ (hK.addCommGroup X).toAddZeroClass.toAddZero
        (d X).inst.toAddZeroClass.toAddZero (hK.addCommGroup X).toAddZeroClass.toAddZero
        (φ X) (ψ X))
      (@AddMonoidHom.id _ (hK.addCommGroup X).toAddZeroClass.toAddZero)
      (fun x => by
        change φ X (ψ X (hK.ι X x)) = hK.ι X x
        rw [hψ_spec X x, hφ_spec X x]) g
  have hφ_nat : ∀ {X Y} (f : C.Hom X Y) t,
      hK.grpMap f (φ Y t) = φ X (telescopeMap P f t) := fun {X Y} f t =>
    @gc_unique (P.obj Y) _ (hK.grp X) (P.addCommMonoid Y) (d Y).inst (hK.addCommGroup X)
      (d Y).ι (d Y).isGC
      (@AddMonoidHom.comp _ _ _ (d Y).inst.toAddZeroClass.toAddZero
        (hK.addCommGroup Y).toAddZeroClass.toAddZero (hK.addCommGroup X).toAddZeroClass.toAddZero
        (hK.grpMap f) (φ Y))
      (@AddMonoidHom.comp _ _ _ (d Y).inst.toAddZeroClass.toAddZero
        (d X).inst.toAddZeroClass.toAddZero (hK.addCommGroup X).toAddZeroClass.toAddZero
        (φ X) (telescopeMapHom P f))
      (fun y => by
        change hK.grpMap f (φ Y ((d Y).ι y)) = φ X (telescopeMap P f ((d Y).ι y))
        rw [hφ_spec Y y, hK.grpMap_ι]
        have htm : telescopeMap P f ((d Y).ι y) = (d X).ι (P.map f y) := by
          rw [(d Y).ι_apply, (d X).ι_apply]
          rfl
        rw [htm, hφ_spec X (P.map f y)]) t
  have hψ_nat : ∀ {X Y} (f : C.Hom X Y) g,
      telescopeMap P f (ψ Y g) = ψ X (hK.grpMap f g) := by
    intro X Y f g
    have h := congrArg (ψ X) (hφ_nat f (ψ Y g))
    rw [hφψ Y g, hψφ X] at h
    exact h.symm
  let u : C.Hom T K := hK.fromGrp T (φ T (hT.toTel T (C.id T)))
  let v : C.Hom K T := hT.fromTel K (ψ K (hK.toGrp K (C.id K)))
  refine ⟨u, v, ?_, ?_⟩
  · have hstep : hT.toTel T (C.comp u v) = hT.toTel T (C.id T) := by
      calc
        hT.toTel T (C.comp u v)
            = telescopeMap P u (hT.toTel K v) := hT.nat u v
        _ = telescopeMap P u (ψ K (hK.toGrp K (C.id K))) := by
              rw [hT.right_inv]
        _ = ψ T (hK.grpMap u (hK.toGrp K (C.id K))) := hψ_nat u _
        _ = ψ T (hK.toGrp T (C.comp u (C.id K))) := by rw [← hK.nat]
        _ = ψ T (hK.toGrp T u) := by rw [C.comp_id]
        _ = ψ T (φ T (hT.toTel T (C.id T))) := by rw [hK.right_inv]
        _ = hT.toTel T (C.id T) := hψφ T _
    calc
      C.comp u v = hT.fromTel T (hT.toTel T (C.comp u v)) := (hT.left_inv T _).symm
      _ = hT.fromTel T (hT.toTel T (C.id T)) := by rw [hstep]
      _ = C.id T := hT.left_inv T _
  · have hstep : hK.toGrp K (C.comp v u) = hK.toGrp K (C.id K) := by
      calc
        hK.toGrp K (C.comp v u)
            = hK.grpMap v (hK.toGrp T u) := hK.nat v u
        _ = hK.grpMap v (φ T (hT.toTel T (C.id T))) := by
              rw [hK.right_inv]
        _ = φ K (telescopeMap P v (hT.toTel T (C.id T))) := hφ_nat v _
        _ = φ K (hT.toTel K (C.comp v (C.id T))) := by rw [← hT.nat]
        _ = φ K (hT.toTel K v) := by rw [C.comp_id]
        _ = φ K (ψ K (hK.toGrp K (C.id K))) := by rw [hT.right_inv]
        _ = hK.toGrp K (C.id K) := hφψ K _
    calc
      C.comp v u = hK.fromGrp K (hK.toGrp K (C.comp v u)) := (hK.left_inv K _).symm
      _ = hK.fromGrp K (hK.toGrp K (C.id K)) := by rw [hstep]
      _ = C.id K := hK.left_inv K _

end Part3

section Part4

private def twoObjType : Bool → Type
  | false => PUnit
  | true => Bool

private def counterCat : SmallCat.{0} where
  Obj := Bool
  Hom X Y := twoObjType X → twoObjType Y
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private theorem part4 :
    ∃ (C : SmallCat.{0}) (T K : C.Obj),
      (∀ X, Nonempty (C.Hom X T) ∧ ∀ f g : C.Hom X T, f = g) ∧
      (∃ (X : C.Obj) (k₁ k₂ : C.Hom X K), k₁ ≠ k₂) ∧
      ¬ AreIso C T K := by
  refine ⟨counterCat, false, true, ?_, ?_, ?_⟩
  · intro X
    refine ⟨⟨fun _ => PUnit.unit⟩, fun f g => ?_⟩
    funext x
    cases f x
    cases g x
    rfl
  · refine ⟨false, (fun _ => false), (fun _ => true), ?_⟩
    intro h
    have h0 := congrFun h PUnit.unit
    exact Bool.false_ne_true h0
  · rintro ⟨f, g, _, hgf⟩
    have hfalse : f (g false) = false := congrFun hgf false
    have htrue : f (g true) = true := congrFun hgf true
    have hunit : g false = g true := by
      cases g false
      cases g true
      rfl
    rw [hunit] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

end Part4

end OMA.P_mo_265295

theorem OMA.solution : type_of% @OMA.S_mo_265295.main :=
  ⟨OMA.P_mo_265295.part1, OMA.P_mo_265295.part2, OMA.P_mo_265295.part3, OMA.P_mo_265295.part4⟩
