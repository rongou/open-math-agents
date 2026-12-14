import OMAStatements.S_mo_251597

namespace OMA.P_mo_251597

open OMA.S_mo_251597

/-! ## Section 1: Lex Category Helpers (`prodMap`, `powObj`, `powLift`, `powMap`) -/

private theorem q0 {L : LexCat.{u, v}} {T : PointedProtoSig} {A B : ProtoAlg L T}
    {f g : ProtoHom L T A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private theorem q3 {X Y : TopSpace} {f g : ContinuousMap X Y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

private theorem q4 (L : LexCat.{u, v}) {X Y X' Y' : L.cat.Obj}
    (f : L.cat.Hom X X') (g : L.cat.Hom Y Y') :
    L.cat.comp (prodMap L f g) (L.prod X' Y').fst = L.cat.comp (L.prod X Y).fst f :=
  (L.prod X' Y').lift_fst _ _

private theorem q5 (L : LexCat.{u, v}) {X Y X' Y' : L.cat.Obj}
    (f : L.cat.Hom X X') (g : L.cat.Hom Y Y') :
    L.cat.comp (prodMap L f g) (L.prod X' Y').snd = L.cat.comp (L.prod X Y).snd g :=
  (L.prod X' Y').lift_snd _ _

private theorem q6 (L : LexCat.{u, v}) (X Y : L.cat.Obj) :
    prodMap L (L.cat.id X) (L.cat.id Y) = L.cat.id (L.prod X Y).obj := by
  symm
  unfold prodMap
  apply (L.prod X Y).lift_uniq
  · rw [L.cat.id_comp, L.cat.comp_id]
  · rw [L.cat.id_comp, L.cat.comp_id]

private theorem q7 (L : LexCat.{u, v}) {X Y X' Y' X'' Y'' : L.cat.Obj}
    (f1 : L.cat.Hom X X') (g1 : L.cat.Hom Y Y')
    (f2 : L.cat.Hom X' X'') (g2 : L.cat.Hom Y' Y'') :
    L.cat.comp (prodMap L f1 g1) (prodMap L f2 g2) =
    prodMap L (L.cat.comp f1 f2) (L.cat.comp g1 g2) := by
  unfold prodMap
  apply (L.prod X'' Y'').lift_uniq
  · rw [L.cat.comp_assoc, (L.prod X'' Y'').lift_fst,
        ← L.cat.comp_assoc, (L.prod X' Y').lift_fst, L.cat.comp_assoc]
  · rw [L.cat.comp_assoc, (L.prod X'' Y'').lift_snd,
        ← L.cat.comp_assoc, (L.prod X' Y').lift_snd, L.cat.comp_assoc]

private theorem q8 (L : LexCat.{u, v}) {W' W X Y : L.cat.Obj}
    (h : L.cat.Hom W' W) (f : L.cat.Hom W X) (g : L.cat.Hom W Y) :
    L.cat.comp h ((L.prod X Y).lift f g) =
    (L.prod X Y).lift (L.cat.comp h f) (L.cat.comp h g) := by
  apply (L.prod X Y).lift_uniq
  · rw [L.cat.comp_assoc, (L.prod X Y).lift_fst]
  · rw [L.cat.comp_assoc, (L.prod X Y).lift_snd]

private theorem q9 (L : LexCat.{u, v}) {W X Y X' Y' : L.cat.Obj}
    (f : L.cat.Hom W X) (g : L.cat.Hom W Y)
    (p : L.cat.Hom X X') (q : L.cat.Hom Y Y') :
    L.cat.comp ((L.prod X Y).lift f g) (prodMap L p q) =
    (L.prod X' Y').lift (L.cat.comp f p) (L.cat.comp g q) := by
  apply (L.prod X' Y').lift_uniq
  · rw [L.cat.comp_assoc, q4, ← L.cat.comp_assoc, (L.prod X Y).lift_fst]
  · rw [L.cat.comp_assoc, q5, ← L.cat.comp_assoc, (L.prod X Y).lift_snd]

private theorem q10 {C : Cat.{u, v}} {X Y : C.Obj} (P : BinaryProd C X Y)
    {W : C.Obj} {u v : C.Hom W P.obj}
    (h1 : C.comp u P.fst = C.comp v P.fst)
    (h2 : C.comp u P.snd = C.comp v P.snd) : u = v := by
  have hu := P.lift_uniq (C.comp v P.fst) (C.comp v P.snd) u h1 h2
  have hv := P.lift_uniq (C.comp v P.fst) (C.comp v P.snd) v rfl rfl
  exact hu.trans hv.symm

private theorem q11 {C : Cat.{u, v}} {A B D : C.Obj} {f : C.Hom A D} {g : C.Hom B D}
    (pb : PullbackCone C f g) {W : C.Obj} {u v : C.Hom W pb.obj}
    (h1 : C.comp u pb.fst = C.comp v pb.fst)
    (h2 : C.comp u pb.snd = C.comp v pb.snd) : u = v := by
  have hcomm : C.comp (C.comp v pb.fst) f = C.comp (C.comp v pb.snd) g := by
    rw [C.comp_assoc, pb.comm, ← C.comp_assoc]
  have hu := pb.lift_uniq (C.comp v pb.fst) (C.comp v pb.snd) hcomm u h1 h2
  have hv := pb.lift_uniq (C.comp v pb.fst) (C.comp v pb.snd) hcomm v rfl rfl
  exact hu.trans hv.symm

private theorem q12 (L : LexCat.{u, v}) (X : L.cat.Obj) :
    ∀ k : Nat, powMap L (L.cat.id X) k = L.cat.id (powObj L X k)
  | 0 => (L.term.uniq (L.cat.id L.term.obj)).symm
  | k + 1 => by
      dsimp only [powMap, powObj]
      rw [q12 L X k, q6]

private theorem q13 (L : LexCat.{u, v}) {X Y Z : L.cat.Obj}
    (f : L.cat.Hom X Y) (g : L.cat.Hom Y Z) :
    ∀ k : Nat, L.cat.comp (powMap L f k) (powMap L g k) = powMap L (L.cat.comp f g) k
  | 0 => L.term.uniq _
  | k + 1 => by
      change L.cat.comp (prodMap L f (powMap L f k)) (prodMap L g (powMap L g k)) =
        prodMap L (L.cat.comp f g) (powMap L (L.cat.comp f g) k)
      rw [q7, q13 L f g k]

private theorem q14 (L : LexCat.{u, v}) {W' W X : L.cat.Obj}
    (h : L.cat.Hom W' W) :
    ∀ {k : Nat} (fs : Fin k → L.cat.Hom W X),
      L.cat.comp h (powLift L fs) = powLift L (fun i => L.cat.comp h (fs i))
  | 0, _ => L.term.uniq _
  | k + 1, fs => by
      change L.cat.comp h ((L.prod X (powObj L X k)).lift (fs ⟨0, Nat.zero_lt_succ k⟩)
          (powLift L (fun j : Fin k => fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))) =
        (L.prod X (powObj L X k)).lift (L.cat.comp h (fs ⟨0, Nat.zero_lt_succ k⟩))
          (powLift L (fun j : Fin k => L.cat.comp h (fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)))
      rw [q8, q14 L h]

private theorem q15 (L : LexCat.{u, v}) {W X Y : L.cat.Obj}
    (g : L.cat.Hom X Y) :
    ∀ {k : Nat} (fs : Fin k → L.cat.Hom W X),
      L.cat.comp (powLift L fs) (powMap L g k) = powLift L (fun i => L.cat.comp (fs i) g)
  | 0, _ => L.term.uniq _
  | k + 1, fs => by
      change L.cat.comp ((L.prod X (powObj L X k)).lift (fs ⟨0, Nat.zero_lt_succ k⟩)
          (powLift L (fun j : Fin k => fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)))
          (prodMap L g (powMap L g k)) =
        (L.prod Y (powObj L Y k)).lift (L.cat.comp (fs ⟨0, Nat.zero_lt_succ k⟩) g)
          (powLift L (fun j : Fin k => L.cat.comp (fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) g))
      rw [q9, q15 L g]

private theorem q16 (L : LexCat.{u, v}) {W X : L.cat.Obj} :
    ∀ {k : Nat} (fs : Fin k → L.cat.Hom W X) (i : Fin k),
      L.cat.comp (powLift L fs) (powProj L X i) = fs i
  | 0, _, i => Fin.elim0 i
  | k + 1, fs, ⟨0, _⟩ => (L.prod X (powObj L X k)).lift_fst _ _
  | k + 1, fs, ⟨j + 1, hj⟩ => by
      change L.cat.comp ((L.prod X (powObj L X k)).lift (fs ⟨0, Nat.zero_lt_succ k⟩)
          (powLift L (fun t : Fin k => fs ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)))
          (L.cat.comp (L.prod X (powObj L X k)).snd (powProj L X ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) = _
      rw [← L.cat.comp_assoc, (L.prod X (powObj L X k)).lift_snd]
      exact q16 L (fun t : Fin k => fs ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem q17 (L : LexCat.{u, v}) {W X : L.cat.Obj} :
    ∀ {k : Nat} (fs : Fin k → L.cat.Hom W X) (h : L.cat.Hom W (powObj L X k)),
      (∀ i : Fin k, L.cat.comp h (powProj L X i) = fs i) → h = powLift L fs
  | 0, _, h, _ => L.term.uniq h
  | k + 1, fs, h, hi => by
      change h = (L.prod X (powObj L X k)).lift (fs ⟨0, Nat.zero_lt_succ k⟩)
          (powLift L (fun j : Fin k => fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
      apply (L.prod X (powObj L X k)).lift_uniq
      · exact hi ⟨0, Nat.zero_lt_succ k⟩
      · apply q17 L (fun j : Fin k => fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
        intro j
        let h' : L.cat.Hom W (L.prod X (powObj L X k)).obj := h
        have hj : L.cat.comp h' (L.cat.comp (L.prod X (powObj L X k)).snd (powProj L X j)) =
            fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := hi ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        rw [← L.cat.comp_assoc] at hj
        exact hj

private theorem q18 (L : LexCat.{u, v}) {X Y : L.cat.Obj} (f : L.cat.Hom X Y) :
    ∀ {k : Nat} (i : Fin k),
      L.cat.comp (powMap L f k) (powProj L Y i) = L.cat.comp (powProj L X i) f
  | 0, i => Fin.elim0 i
  | k + 1, ⟨0, _⟩ => q4 L f (powMap L f k)
  | k + 1, ⟨j + 1, hj⟩ => by
      change L.cat.comp (prodMap L f (powMap L f k))
          (L.cat.comp (L.prod Y (powObj L Y k)).snd (powProj L Y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) =
        L.cat.comp (L.cat.comp (L.prod X (powObj L X k)).snd (powProj L X ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) f
      rw [← L.cat.comp_assoc, q5, L.cat.comp_assoc, q18 L f ⟨j, Nat.lt_of_succ_lt_succ hj⟩,
          ← L.cat.comp_assoc]

/-! ## Section 2: Part 1 — `ModCat L T` is Pointed, Lex, and Bourn Protomodular -/

/-- Terminal/zero `T`-algebra on `L.term.obj`. -/
private def q19 (L : LexCat.{u, v}) (T : PointedProtoSig) : ProtoAlg L T where
  carrier := L.term.obj
  zero := L.term.toTerm L.term.obj
  alpha := fun _ => L.term.toTerm _
  theta := L.term.toTerm _
  extra := fun _ => L.term.toTerm _
  alpha_diag := fun _ => by rw [L.term.uniq (L.cat.comp _ _), L.term.uniq (L.cat.comp _ _)]
  theta_alpha := by rw [L.term.uniq (L.cat.comp _ _), L.term.uniq (L.prod L.term.obj L.term.obj).fst]
  extra_zero := fun _ => L.term.uniq _

private def q20 (L : LexCat.{u, v}) (T : PointedProtoSig) : ZeroObj (ModCat L T) where
  obj := q19 L T
  toZero := fun A =>
    { hom := L.term.toTerm A.carrier
      pres_zero := L.term.uniq _
      pres_alpha := fun _ => by dsimp only [q19]; rw [L.term.uniq (L.cat.comp _ _), L.term.uniq (L.cat.comp _ _)]
      pres_theta := by dsimp only [q19]; rw [L.term.uniq (L.cat.comp _ _), L.term.uniq (L.cat.comp _ _)]
      pres_extra := fun _ => by dsimp only [q19]; rw [L.term.uniq (L.cat.comp _ _), L.term.uniq (L.cat.comp _ _)] }
  fromZero := fun A =>
    { hom := A.zero
      pres_zero := by
        have h1 : L.term.toTerm L.term.obj = L.cat.id L.term.obj := (L.term.uniq _).symm
        change L.cat.comp (L.term.toTerm L.term.obj) A.zero = A.zero
        rw [h1, L.cat.id_comp]
      pres_alpha := fun i => by
        have hdiag : prodMap L A.zero A.zero =
            L.cat.comp (L.cat.comp (L.term.toTerm _) A.zero)
              ((L.prod A.carrier A.carrier).lift (L.cat.id A.carrier) (L.cat.id A.carrier)) := by
          apply q10 (L.prod A.carrier A.carrier)
          · rw [q4, L.cat.comp_assoc, (L.prod A.carrier A.carrier).lift_fst, L.cat.comp_id,
                L.term.uniq (L.prod L.term.obj L.term.obj).fst]
          · rw [q5, L.cat.comp_assoc, (L.prod A.carrier A.carrier).lift_snd, L.cat.comp_id,
                L.term.uniq (L.prod L.term.obj L.term.obj).snd]
        change L.cat.comp (L.term.toTerm _) A.zero = L.cat.comp (prodMap L A.zero A.zero) (A.alpha i)
        rw [hdiag, L.cat.comp_assoc, A.alpha_diag i, ← L.cat.comp_assoc, L.term.uniq (L.cat.comp _ _)]
      pres_theta := by
        change L.cat.comp (L.term.toTerm _) A.zero = L.cat.comp (prodMap L (powMap L A.zero T.n) A.zero) A.theta
        have hpm : prodMap L (powMap L A.zero T.n) A.zero =
            L.cat.comp (L.cat.comp (L.term.toTerm _) A.zero)
              (L.cat.comp ((L.prod A.carrier A.carrier).lift (L.cat.id A.carrier) (L.cat.id A.carrier))
                ((L.prod (powObj L A.carrier T.n) A.carrier).lift
                  (powLift L (fun i : Fin T.n => A.alpha i))
                  (L.prod A.carrier A.carrier).snd)) := by
          apply q10 (L.prod (powObj L A.carrier T.n) A.carrier)
          · rw [q4, L.cat.comp_assoc, L.cat.comp_assoc, L.cat.comp_assoc,
                (L.prod (powObj L A.carrier T.n) A.carrier).lift_fst]
            have hL : L.cat.comp (L.prod (powObj L L.term.obj T.n) L.term.obj).fst (powMap L A.zero T.n) =
                powLift L (fun _ : Fin T.n => L.cat.comp (L.term.toTerm _) A.zero) := by
              apply q17
              intro i
              rw [L.cat.comp_assoc, q18, ← L.cat.comp_assoc, L.term.uniq (L.cat.comp _ _)]
            let W0 := (L.prod (powObj L L.term.obj T.n) L.term.obj).obj
            have hR : L.cat.comp (L.term.toTerm W0)
                (L.cat.comp A.zero
                  (L.cat.comp ((L.prod A.carrier A.carrier).lift (L.cat.id A.carrier) (L.cat.id A.carrier))
                    (powLift L (fun i : Fin T.n => A.alpha i)))) =
                powLift L (fun _ : Fin T.n => L.cat.comp (L.term.toTerm W0) A.zero) := by
              apply q17
              intro i
              erw [L.cat.comp_assoc, L.cat.comp_assoc, L.cat.comp_assoc, q16,
                  ← L.cat.comp_assoc, A.alpha_diag i, ← L.cat.comp_assoc, L.term.uniq (L.cat.comp _ _)]
            exact hL.trans hR.symm
          · rw [q5, L.cat.comp_assoc, L.cat.comp_assoc, L.cat.comp_assoc,
                (L.prod (powObj L A.carrier T.n) A.carrier).lift_snd,
                (L.prod A.carrier A.carrier).lift_snd, L.cat.comp_id,
                L.term.uniq (L.prod (powObj L L.term.obj T.n) L.term.obj).snd]
        rw [hpm, L.cat.comp_assoc, L.cat.comp_assoc, L.cat.comp_assoc, A.theta_alpha,
            (L.prod A.carrier A.carrier).lift_fst, L.cat.comp_id]
      pres_extra := fun op => by
        dsimp only [q19]
        have hpm : powMap L A.zero (T.arity op) =
            L.cat.comp (L.term.toTerm _) (powLift L (fun _ : Fin (T.arity op) => A.zero)) := by
          rw [q14]
          apply q17 L (fun _ => L.cat.comp (L.term.toTerm _) A.zero)
          intro i
          rw [q18, L.term.uniq (powProj L L.term.obj i)]
        rw [hpm, L.cat.comp_assoc, A.extra_zero op] }
  uniq_to := fun f => q0 (L.term.uniq f.hom)
  uniq_from := fun {A} f => q0 (by
    have h1 := f.pres_zero
    have h2 : L.term.toTerm L.term.obj = L.cat.id L.term.obj := (L.term.uniq _).symm
    change L.cat.comp (L.term.toTerm L.term.obj) f.hom = A.zero at h1
    erw [h2, L.cat.id_comp] at h1
    exact h1)

/-- Product `T`-algebra `A × B` in `L`. -/
private def q21 (L : LexCat.{u, v}) (T : PointedProtoSig) (A B : ProtoAlg L T) :
    ProtoAlg L T where
  carrier := (L.prod A.carrier B.carrier).obj
  zero := (L.prod A.carrier B.carrier).lift A.zero B.zero
  alpha := fun i =>
    (L.prod A.carrier B.carrier).lift
      (L.cat.comp (prodMap L (L.prod A.carrier B.carrier).fst (L.prod A.carrier B.carrier).fst) (A.alpha i))
      (L.cat.comp (prodMap L (L.prod A.carrier B.carrier).snd (L.prod A.carrier B.carrier).snd) (B.alpha i))
  theta :=
    (L.prod A.carrier B.carrier).lift
      (L.cat.comp (prodMap L (powMap L (L.prod A.carrier B.carrier).fst T.n) (L.prod A.carrier B.carrier).fst) A.theta)
      (L.cat.comp (prodMap L (powMap L (L.prod A.carrier B.carrier).snd T.n) (L.prod A.carrier B.carrier).snd) B.theta)
  extra := fun op =>
    (L.prod A.carrier B.carrier).lift
      (L.cat.comp (powMap L (L.prod A.carrier B.carrier).fst (T.arity op)) (A.extra op))
      (L.cat.comp (powMap L (L.prod A.carrier B.carrier).snd (T.arity op)) (B.extra op))
  alpha_diag := fun i => by
    rw [q8, q8]
    apply (L.prod A.carrier B.carrier).lift_uniq
    · rw [(L.prod A.carrier B.carrier).lift_fst, ← L.cat.comp_assoc, q9,
          L.cat.id_comp]
      have hd : (L.prod A.carrier A.carrier).lift (L.prod A.carrier B.carrier).fst (L.prod A.carrier B.carrier).fst =
          L.cat.comp (L.prod A.carrier B.carrier).fst ((L.prod A.carrier A.carrier).lift (L.cat.id A.carrier) (L.cat.id A.carrier)) := by
        rw [q8, L.cat.comp_id]
      rw [hd, L.cat.comp_assoc, A.alpha_diag i, ← L.cat.comp_assoc, L.term.uniq (L.cat.comp _ _)]
    · rw [(L.prod A.carrier B.carrier).lift_snd, ← L.cat.comp_assoc, q9,
          L.cat.id_comp]
      have hd : (L.prod B.carrier B.carrier).lift (L.prod A.carrier B.carrier).snd (L.prod A.carrier B.carrier).snd =
          L.cat.comp (L.prod A.carrier B.carrier).snd ((L.prod B.carrier B.carrier).lift (L.cat.id B.carrier) (L.cat.id B.carrier)) := by
        rw [q8, L.cat.comp_id]
      rw [hd, L.cat.comp_assoc, B.alpha_diag i, ← L.cat.comp_assoc, L.term.uniq (L.cat.comp _ _)]
  theta_alpha := by
    rw [q8]
    symm
    apply (L.prod A.carrier B.carrier).lift_uniq
    · rw [← L.cat.comp_assoc, q9, q15]
      have h1 : (L.prod (powObj L A.carrier T.n) A.carrier).lift
          (powLift L (fun i => L.cat.comp
            ((L.prod A.carrier B.carrier).lift
              (L.cat.comp (prodMap L (L.prod A.carrier B.carrier).fst (L.prod A.carrier B.carrier).fst) (A.alpha i))
              (L.cat.comp (prodMap L (L.prod A.carrier B.carrier).snd (L.prod A.carrier B.carrier).snd) (B.alpha i)))
            (L.prod A.carrier B.carrier).fst))
          (L.cat.comp (L.prod (L.prod A.carrier B.carrier).obj (L.prod A.carrier B.carrier).obj).snd (L.prod A.carrier B.carrier).fst) =
          L.cat.comp (prodMap L (L.prod A.carrier B.carrier).fst (L.prod A.carrier B.carrier).fst)
            ((L.prod (powObj L A.carrier T.n) A.carrier).lift
              (powLift L (fun i => A.alpha i)) (L.prod A.carrier A.carrier).snd) := by
        rw [q8, q14, q5]
        congr 1
        · congr 1; funext i; exact (L.prod A.carrier B.carrier).lift_fst _ _
      rw [h1, L.cat.comp_assoc, A.theta_alpha, q4]
    · rw [← L.cat.comp_assoc, q9, q15]
      have h2 : (L.prod (powObj L B.carrier T.n) B.carrier).lift
          (powLift L (fun i => L.cat.comp
            ((L.prod A.carrier B.carrier).lift
              (L.cat.comp (prodMap L (L.prod A.carrier B.carrier).fst (L.prod A.carrier B.carrier).fst) (A.alpha i))
              (L.cat.comp (prodMap L (L.prod A.carrier B.carrier).snd (L.prod A.carrier B.carrier).snd) (B.alpha i)))
            (L.prod A.carrier B.carrier).snd))
          (L.cat.comp (L.prod (L.prod A.carrier B.carrier).obj (L.prod A.carrier B.carrier).obj).snd (L.prod A.carrier B.carrier).snd) =
          L.cat.comp (prodMap L (L.prod A.carrier B.carrier).snd (L.prod A.carrier B.carrier).snd)
            ((L.prod (powObj L B.carrier T.n) B.carrier).lift
              (powLift L (fun i => B.alpha i)) (L.prod B.carrier B.carrier).snd) := by
        rw [q8, q14, q5]
        congr 1
        · congr 1; funext i; exact (L.prod A.carrier B.carrier).lift_snd _ _
      rw [h2, L.cat.comp_assoc, B.theta_alpha, q4]
  extra_zero := fun op => by
    rw [q8]
    apply (L.prod A.carrier B.carrier).lift_uniq
    · rw [(L.prod A.carrier B.carrier).lift_fst, ← L.cat.comp_assoc, q15]
      have hf : (fun _ : Fin (T.arity op) => L.cat.comp ((L.prod A.carrier B.carrier).lift A.zero B.zero) (L.prod A.carrier B.carrier).fst) =
          (fun _ => A.zero) := funext fun _ => (L.prod A.carrier B.carrier).lift_fst _ _
      rw [hf, A.extra_zero op]
    · rw [(L.prod A.carrier B.carrier).lift_snd, ← L.cat.comp_assoc, q15]
      have hf : (fun _ : Fin (T.arity op) => L.cat.comp ((L.prod A.carrier B.carrier).lift A.zero B.zero) (L.prod A.carrier B.carrier).snd) =
          (fun _ => B.zero) := funext fun _ => (L.prod A.carrier B.carrier).lift_snd _ _
      rw [hf, B.extra_zero op]

private def q22 (L : LexCat.{u, v}) (T : PointedProtoSig) (A B : ProtoAlg L T) :
    BinaryProd (ModCat L T) A B where
  obj := q21 L T A B
  fst :=
    { hom := (L.prod A.carrier B.carrier).fst
      pres_zero := (L.prod A.carrier B.carrier).lift_fst _ _
      pres_alpha := fun i => (L.prod A.carrier B.carrier).lift_fst _ _
      pres_theta := (L.prod A.carrier B.carrier).lift_fst _ _
      pres_extra := fun op => (L.prod A.carrier B.carrier).lift_fst _ _ }
  snd :=
    { hom := (L.prod A.carrier B.carrier).snd
      pres_zero := (L.prod A.carrier B.carrier).lift_snd _ _
      pres_alpha := fun i => (L.prod A.carrier B.carrier).lift_snd _ _
      pres_theta := (L.prod A.carrier B.carrier).lift_snd _ _
      pres_extra := fun op => (L.prod A.carrier B.carrier).lift_snd _ _ }
  lift := fun {Z} f g =>
    { hom := (L.prod A.carrier B.carrier).lift f.hom g.hom
      pres_zero := by
        dsimp only [q21]
        rw [q8, f.pres_zero, g.pres_zero]
      pres_alpha := fun i => by
        dsimp only [q21]
        rw [q8, q8, ← L.cat.comp_assoc, ← L.cat.comp_assoc,
            q7, q7, (L.prod A.carrier B.carrier).lift_fst,
            (L.prod A.carrier B.carrier).lift_snd, f.pres_alpha i, g.pres_alpha i]
      pres_theta := by
        dsimp only [q21]
        rw [q8, q8, ← L.cat.comp_assoc, ← L.cat.comp_assoc,
            q7, q7, q13, q13,
            (L.prod A.carrier B.carrier).lift_fst, (L.prod A.carrier B.carrier).lift_snd,
            f.pres_theta, g.pres_theta]
      pres_extra := fun op => by
        dsimp only [q21]
        rw [q8, q8, ← L.cat.comp_assoc, ← L.cat.comp_assoc,
            q13, q13,
            (L.prod A.carrier B.carrier).lift_fst, (L.prod A.carrier B.carrier).lift_snd,
            f.pres_extra op, g.pres_extra op] }
  lift_fst := fun f g => q0 ((L.prod A.carrier B.carrier).lift_fst f.hom g.hom)
  lift_snd := fun f g => q0 ((L.prod A.carrier B.carrier).lift_snd f.hom g.hom)
  lift_uniq := fun f g h hf hg =>
    q0 ((L.prod A.carrier B.carrier).lift_uniq f.hom g.hom h.hom
      (congrArg ProtoHom.hom hf) (congrArg ProtoHom.hom hg))

/-- Pullback `T`-algebra `A ×_C B` in `L`. -/
private def q23 (L : LexCat.{u, v}) (T : PointedProtoSig) {A B C : ProtoAlg L T}
    (f : ProtoHom L T A C) (g : ProtoHom L T B C) : ProtoAlg L T where
  carrier := (L.pullback f.hom g.hom).obj
  zero := (L.pullback f.hom g.hom).lift A.zero B.zero (by rw [f.pres_zero, g.pres_zero])
  alpha := fun i =>
    (L.pullback f.hom g.hom).lift
      (L.cat.comp (prodMap L (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst) (A.alpha i))
      (L.cat.comp (prodMap L (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd) (B.alpha i))
      (by
        rw [L.cat.comp_assoc, f.pres_alpha i, ← L.cat.comp_assoc, q7,
            L.cat.comp_assoc, g.pres_alpha i, ← L.cat.comp_assoc, q7,
            (L.pullback f.hom g.hom).comm])
  theta :=
    (L.pullback f.hom g.hom).lift
      (L.cat.comp (prodMap L (powMap L (L.pullback f.hom g.hom).fst T.n) (L.pullback f.hom g.hom).fst) A.theta)
      (L.cat.comp (prodMap L (powMap L (L.pullback f.hom g.hom).snd T.n) (L.pullback f.hom g.hom).snd) B.theta)
      (by
        rw [L.cat.comp_assoc, f.pres_theta, ← L.cat.comp_assoc, q7, q13,
            L.cat.comp_assoc, g.pres_theta, ← L.cat.comp_assoc, q7, q13,
            (L.pullback f.hom g.hom).comm])
  extra := fun op =>
    (L.pullback f.hom g.hom).lift
      (L.cat.comp (powMap L (L.pullback f.hom g.hom).fst (T.arity op)) (A.extra op))
      (L.cat.comp (powMap L (L.pullback f.hom g.hom).snd (T.arity op)) (B.extra op))
      (by
        rw [L.cat.comp_assoc, f.pres_extra op, ← L.cat.comp_assoc, q13,
            L.cat.comp_assoc, g.pres_extra op, ← L.cat.comp_assoc, q13,
            (L.pullback f.hom g.hom).comm])
  alpha_diag := fun i => by
    apply q11 (L.pullback f.hom g.hom)
    · rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_fst, L.cat.comp_assoc,
          (L.pullback f.hom g.hom).lift_fst, ← L.cat.comp_assoc, q9, L.cat.id_comp]
      have hd : (L.prod A.carrier A.carrier).lift (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst =
          L.cat.comp (L.pullback f.hom g.hom).fst ((L.prod A.carrier A.carrier).lift (L.cat.id A.carrier) (L.cat.id A.carrier)) := by
        rw [q8, L.cat.comp_id]
      rw [hd, L.cat.comp_assoc, A.alpha_diag i, ← L.cat.comp_assoc, L.term.uniq (L.cat.comp _ _)]
    · rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_snd, L.cat.comp_assoc,
          (L.pullback f.hom g.hom).lift_snd, ← L.cat.comp_assoc, q9, L.cat.id_comp]
      have hd : (L.prod B.carrier B.carrier).lift (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd =
          L.cat.comp (L.pullback f.hom g.hom).snd ((L.prod B.carrier B.carrier).lift (L.cat.id B.carrier) (L.cat.id B.carrier)) := by
        rw [q8, L.cat.comp_id]
      rw [hd, L.cat.comp_assoc, B.alpha_diag i, ← L.cat.comp_assoc, L.term.uniq (L.cat.comp _ _)]
  theta_alpha := by
    apply q11 (L.pullback f.hom g.hom)
    · rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_fst, ← L.cat.comp_assoc,
          q9, q15]
      have hcomm : ∀ i : Fin T.n,
          L.cat.comp (L.cat.comp (prodMap L (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst) (A.alpha i)) f.hom =
          L.cat.comp (L.cat.comp (prodMap L (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd) (B.alpha i)) g.hom :=
        fun i => by
          rw [L.cat.comp_assoc, f.pres_alpha i, ← L.cat.comp_assoc, q7,
              L.cat.comp_assoc, g.pres_alpha i, ← L.cat.comp_assoc, q7,
              (L.pullback f.hom g.hom).comm]
      have hlift : (L.prod (powObj L A.carrier T.n) A.carrier).lift
          (powLift L (fun i => L.cat.comp ((L.pullback f.hom g.hom).lift
            (L.cat.comp (prodMap L (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst) (A.alpha i))
            (L.cat.comp (prodMap L (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd) (B.alpha i)) (hcomm i))
            (L.pullback f.hom g.hom).fst))
          (L.cat.comp (L.prod (L.pullback f.hom g.hom).obj (L.pullback f.hom g.hom).obj).snd (L.pullback f.hom g.hom).fst) =
          L.cat.comp (prodMap L (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst)
            ((L.prod (powObj L A.carrier T.n) A.carrier).lift
              (powLift L (fun i => A.alpha i)) (L.prod A.carrier A.carrier).snd) := by
        rw [q8, q14, q5]
        congr 1; congr 1; funext i; exact (L.pullback f.hom g.hom).lift_fst _ _ _
      rw [hlift, L.cat.comp_assoc, A.theta_alpha, q4]
    · rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_snd, ← L.cat.comp_assoc,
          q9, q15]
      have hcomm : ∀ i : Fin T.n,
          L.cat.comp (L.cat.comp (prodMap L (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst) (A.alpha i)) f.hom =
          L.cat.comp (L.cat.comp (prodMap L (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd) (B.alpha i)) g.hom :=
        fun i => by
          rw [L.cat.comp_assoc, f.pres_alpha i, ← L.cat.comp_assoc, q7,
              L.cat.comp_assoc, g.pres_alpha i, ← L.cat.comp_assoc, q7,
              (L.pullback f.hom g.hom).comm]
      have hlift : (L.prod (powObj L B.carrier T.n) B.carrier).lift
          (powLift L (fun i => L.cat.comp ((L.pullback f.hom g.hom).lift
            (L.cat.comp (prodMap L (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst) (A.alpha i))
            (L.cat.comp (prodMap L (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd) (B.alpha i)) (hcomm i))
            (L.pullback f.hom g.hom).snd))
          (L.cat.comp (L.prod (L.pullback f.hom g.hom).obj (L.pullback f.hom g.hom).obj).snd (L.pullback f.hom g.hom).snd) =
          L.cat.comp (prodMap L (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd)
            ((L.prod (powObj L B.carrier T.n) B.carrier).lift
              (powLift L (fun i => B.alpha i)) (L.prod B.carrier B.carrier).snd) := by
        rw [q8, q14, q5]
        congr 1; congr 1; funext i; exact (L.pullback f.hom g.hom).lift_snd _ _ _
      rw [hlift, L.cat.comp_assoc, B.theta_alpha, q4]
  extra_zero := fun op => by
    let pb := L.pullback f.hom g.hom
    have h0 : L.cat.comp A.zero f.hom = L.cat.comp B.zero g.hom := by rw [f.pres_zero, g.pres_zero]
    apply pb.lift_uniq
    · rw [L.cat.comp_assoc, pb.lift_fst, ← L.cat.comp_assoc, q15]
      have hf : (fun _ : Fin (T.arity op) => L.cat.comp (pb.lift A.zero B.zero h0) pb.fst) =
          (fun _ => A.zero) := funext fun _ => pb.lift_fst _ _ _
      rw [hf, A.extra_zero op]
    · rw [L.cat.comp_assoc, pb.lift_snd, ← L.cat.comp_assoc, q15]
      have hf : (fun _ : Fin (T.arity op) => L.cat.comp (pb.lift A.zero B.zero h0) pb.snd) =
          (fun _ => B.zero) := funext fun _ => pb.lift_snd _ _ _
      rw [hf, B.extra_zero op]

private def q24 (L : LexCat.{u, v}) (T : PointedProtoSig) {A B C : ProtoAlg L T}
    (f : ProtoHom L T A C) (g : ProtoHom L T B C) :
    PullbackCone (ModCat L T) f g where
  obj := q23 L T f g
  fst :=
    { hom := (L.pullback f.hom g.hom).fst
      pres_zero := (L.pullback f.hom g.hom).lift_fst _ _ _
      pres_alpha := fun i => (L.pullback f.hom g.hom).lift_fst _ _ _
      pres_theta := (L.pullback f.hom g.hom).lift_fst _ _ _
      pres_extra := fun op => (L.pullback f.hom g.hom).lift_fst _ _ _ }
  snd :=
    { hom := (L.pullback f.hom g.hom).snd
      pres_zero := (L.pullback f.hom g.hom).lift_snd _ _ _
      pres_alpha := fun i => (L.pullback f.hom g.hom).lift_snd _ _ _
      pres_theta := (L.pullback f.hom g.hom).lift_snd _ _ _
      pres_extra := fun op => (L.pullback f.hom g.hom).lift_snd _ _ _ }
  comm := q0 (L.pullback f.hom g.hom).comm
  lift := fun {W} u v huv =>
    let pb := L.pullback f.hom g.hom
    let l := pb.lift u.hom v.hom (congrArg ProtoHom.hom huv)
    { hom := l
      pres_zero := by
        apply pb.lift_uniq
        · erw [L.cat.comp_assoc, pb.lift_fst, u.pres_zero]
        · erw [L.cat.comp_assoc, pb.lift_snd, v.pres_zero]
      pres_alpha := fun i => by
        apply q11 pb
        · erw [L.cat.comp_assoc, pb.lift_fst, u.pres_alpha i, L.cat.comp_assoc]
          dsimp only [q23]
          erw [pb.lift_fst, ← L.cat.comp_assoc, q7, pb.lift_fst]
        · erw [L.cat.comp_assoc, pb.lift_snd, v.pres_alpha i, L.cat.comp_assoc]
          dsimp only [q23]
          erw [pb.lift_snd, ← L.cat.comp_assoc, q7, pb.lift_snd]
      pres_theta := by
        apply q11 pb
        · erw [L.cat.comp_assoc, pb.lift_fst, u.pres_theta, L.cat.comp_assoc]
          dsimp only [q23]
          erw [pb.lift_fst, ← L.cat.comp_assoc, q7, q13, pb.lift_fst]
        · erw [L.cat.comp_assoc, pb.lift_snd, v.pres_theta, L.cat.comp_assoc]
          dsimp only [q23]
          erw [pb.lift_snd, ← L.cat.comp_assoc, q7, q13, pb.lift_snd]
      pres_extra := fun op => by
        apply q11 pb
        · erw [L.cat.comp_assoc, pb.lift_fst, u.pres_extra op, L.cat.comp_assoc]
          dsimp only [q23]
          erw [pb.lift_fst, ← L.cat.comp_assoc, q13, pb.lift_fst]
        · erw [L.cat.comp_assoc, pb.lift_snd, v.pres_extra op, L.cat.comp_assoc]
          dsimp only [q23]
          erw [pb.lift_snd, ← L.cat.comp_assoc, q13, pb.lift_snd] }
  lift_fst := fun u v huv => q0 ((L.pullback f.hom g.hom).lift_fst u.hom v.hom _)
  lift_snd := fun u v huv => q0 ((L.pullback f.hom g.hom).lift_snd u.hom v.hom _)
  lift_uniq := fun u v huv k hk1 hk2 =>
    q0 ((L.pullback f.hom g.hom).lift_uniq u.hom v.hom _ k.hom
      (congrArg ProtoHom.hom hk1) (congrArg ProtoHom.hom hk2))

/-- The lex category structure on `ModCat L T`. -/
private def q25 (L : LexCat.{1, 0}) (T : PointedProtoSig) : LexCat.{1, 0} where
  cat := ModCat L T
  term :=
    { obj := (q20 L T).obj
      toTerm := (q20 L T).toZero
      uniq := (q20 L T).uniq_to }
  prod := q22 L T
  pullback := fun f g => q24 L T f g

/-- Canonical kernel of `p : A → B` in `ModCat L T` via pullback along `0 → B`. -/
private def q26 (L : LexCat.{1, 0}) (T : PointedProtoSig) {A B : ProtoAlg L T}
    (p : ProtoHom L T A B) : KernelCone (ModCat L T) (q20 L T) p :=
  let Z := q20 L T
  let pb := q24 L T p (Z.fromZero B)
  { obj := pb.obj
    ker := pb.fst
    comm := by
      rw [pb.comm]
      have huniq : pb.snd = Z.toZero pb.obj := Z.uniq_to pb.snd
      rw [huniq]
      rfl
    lift := fun {W} u hu =>
      pb.lift u (Z.toZero W) hu
    lift_ker := fun u hu => pb.lift_fst u (Z.toZero _) hu
    lift_uniq := fun {W} u hu k hk =>
      pb.lift_uniq u (Z.toZero W) hu k hk (Z.uniq_to _) }

/-- Any two-sided inverse in `L.cat` of a `ProtoHom` is automatically a `ProtoHom`. -/
private def q27 (L : LexCat.{1, 0}) (T : PointedProtoSig) {A B : ProtoAlg L T}
    (f : ProtoHom L T A B) (g : L.cat.Hom B.carrier A.carrier)
    (hfg : L.cat.comp f.hom g = L.cat.id A.carrier)
    (hgf : L.cat.comp g f.hom = L.cat.id B.carrier) : ProtoHom L T B A where
  hom := g
  pres_zero := by
    rw [← f.pres_zero, L.cat.comp_assoc, hfg, L.cat.comp_id]
  pres_alpha := fun i => by
    have h1 := congrArg (fun x => L.cat.comp (prodMap L g g) (L.cat.comp x g)) (f.pres_alpha i)
    have hL : L.cat.comp (prodMap L g g) (L.cat.comp (L.cat.comp (A.alpha i) f.hom) g) =
        L.cat.comp (prodMap L g g) (A.alpha i) := by
      rw [L.cat.comp_assoc (A.alpha i) f.hom g, hfg, L.cat.comp_id]
    have hR : L.cat.comp (prodMap L g g) (L.cat.comp (L.cat.comp (prodMap L f.hom f.hom) (B.alpha i)) g) =
        L.cat.comp (B.alpha i) g := by
      rw [← L.cat.comp_assoc (prodMap L g g), ← L.cat.comp_assoc (prodMap L g g),
          q7, hgf, q6, L.cat.id_comp]
    rw [hL, hR] at h1
    exact h1.symm
  pres_theta := by
    have h1 := congrArg (fun x => L.cat.comp (prodMap L (powMap L g T.n) g) (L.cat.comp x g)) f.pres_theta
    have hL : L.cat.comp (prodMap L (powMap L g T.n) g) (L.cat.comp (L.cat.comp A.theta f.hom) g) =
        L.cat.comp (prodMap L (powMap L g T.n) g) A.theta := by
      rw [L.cat.comp_assoc A.theta f.hom g, hfg, L.cat.comp_id]
    have hR : L.cat.comp (prodMap L (powMap L g T.n) g)
        (L.cat.comp (L.cat.comp (prodMap L (powMap L f.hom T.n) f.hom) B.theta) g) =
        L.cat.comp B.theta g := by
      rw [← L.cat.comp_assoc (prodMap L (powMap L g T.n) g),
          ← L.cat.comp_assoc (prodMap L (powMap L g T.n) g),
          q7, q13, hgf, q12, q6, L.cat.id_comp]
    rw [hL, hR] at h1
    exact h1.symm
  pres_extra := fun op => by
    have h1 := congrArg (fun x => L.cat.comp (powMap L g (T.arity op)) (L.cat.comp x g)) (f.pres_extra op)
    have hL : L.cat.comp (powMap L g (T.arity op)) (L.cat.comp (L.cat.comp (A.extra op) f.hom) g) =
        L.cat.comp (powMap L g (T.arity op)) (A.extra op) := by
      rw [L.cat.comp_assoc (A.extra op) f.hom g, hfg, L.cat.comp_id]
    have hR : L.cat.comp (powMap L g (T.arity op))
        (L.cat.comp (L.cat.comp (powMap L f.hom (T.arity op)) (B.extra op)) g) =
        L.cat.comp (B.extra op) g := by
      rw [← L.cat.comp_assoc (powMap L g (T.arity op)),
          ← L.cat.comp_assoc (powMap L g (T.arity op)),
          q13, hgf, q12, L.cat.id_comp]
    rw [hL, hR] at h1
    exact h1.symm

/--
**Bourn Protomodularity (Split Short Five Lemma)** for `ModCat L T` in any lex category `L`.
-/
private theorem q28 (L : LexCat.{1, 0}) (T : PointedProtoSig) :
    SatisfiesSplitShortFive (ModCat L T) (q20 L T) := by
  intro A B A' B' p s hsp p' s' hsp' K K' f g hfp hsf kf hkf hg hkf_iso
  rcases hg with ⟨gInv, hgg1, hgg2⟩
  rcases hkf_iso with ⟨kfInv, hkk1, hkk2⟩
  -- Canonical kernels K0 and K0' via pullbacks in L, isomorphic to K and K'
  let Z := q20 L T
  let K0 := q26 L T p
  let K0' := q26 L T p'
  let pb := L.pullback p.hom (Z.fromZero B).hom
  let pb' := L.pullback p'.hom (Z.fromZero B').hom
  -- Isomorphisms K0 ≅ K and K0' ≅ K'
  let eK : ProtoHom L T K0.obj K.obj := K.lift K0.ker K0.comm
  let eK_inv : ProtoHom L T K.obj K0.obj := K0.lift K.ker K.comm
  have heK_ker : L.cat.comp eK.hom K.ker.hom = pb.fst :=
    congrArg ProtoHom.hom (K.lift_ker K0.ker K0.comm)
  have heK_inv_ker : L.cat.comp eK_inv.hom pb.fst = K.ker.hom :=
    congrArg ProtoHom.hom (K0.lift_ker K.ker K.comm)
  let eK' : ProtoHom L T K0'.obj K'.obj := K'.lift K0'.ker K0'.comm
  let eK'_inv : ProtoHom L T K'.obj K0'.obj := K0'.lift K'.ker K'.comm
  have heK'_ker : L.cat.comp eK'.hom K'.ker.hom = pb'.fst :=
    congrArg ProtoHom.hom (K'.lift_ker K0'.ker K0'.comm)
  -- For any split epi (p, s), construct the canonical lift d_i : A → K.obj in L
  let mkDiff : ∀ {X Y : ProtoAlg L T} (pp : ProtoHom L T X Y) (ss : ProtoHom L T Y X)
      (_ : (ModCat L T).comp ss pp = (ModCat L T).id Y)
      (KK : KernelCone (ModCat L T) Z pp) (i : Fin T.n),
      L.cat.Hom X.carrier KK.obj.carrier :=
    fun {X Y} pp ss hss KK i =>
      let d_raw : L.cat.Hom X.carrier X.carrier :=
        L.cat.comp ((L.prod X.carrier X.carrier).lift (L.cat.id X.carrier) (L.cat.comp pp.hom ss.hom)) (X.alpha i)
      have hd_zero : L.cat.comp d_raw pp.hom = L.cat.comp (L.term.toTerm X.carrier) (Z.fromZero Y).hom := by
        dsimp only [d_raw]
        rw [L.cat.comp_assoc, pp.pres_alpha i, ← L.cat.comp_assoc, q9, L.cat.id_comp]
        have hss_hom : L.cat.comp ss.hom pp.hom = L.cat.id Y.carrier := congrArg ProtoHom.hom hss
        rw [L.cat.comp_assoc, hss_hom, L.cat.comp_id]
        have hd : (L.prod Y.carrier Y.carrier).lift pp.hom pp.hom =
            L.cat.comp pp.hom ((L.prod Y.carrier Y.carrier).lift (L.cat.id Y.carrier) (L.cat.id Y.carrier)) := by
          rw [q8, L.cat.comp_id]
        rw [hd, L.cat.comp_assoc, Y.alpha_diag i, ← L.cat.comp_assoc, L.term.uniq (L.cat.comp _ _)]
        rfl
      let d_K0 : L.cat.Hom X.carrier (L.pullback pp.hom (Z.fromZero Y).hom).obj :=
        (L.pullback pp.hom (Z.fromZero Y).hom).lift d_raw (L.term.toTerm X.carrier) hd_zero
      let KK0 := q26 L T pp
      L.cat.comp d_K0 (KK.lift KK0.ker KK0.comm).hom
  -- Key property: mkDiff composed with KK.ker.hom is d_raw
  have mkDiff_ker : ∀ {X Y : ProtoAlg L T} (pp : ProtoHom L T X Y) (ss : ProtoHom L T Y X)
      (hss : (ModCat L T).comp ss pp = (ModCat L T).id Y)
      (KK : KernelCone (ModCat L T) Z pp) (i : Fin T.n),
      L.cat.comp (mkDiff pp ss hss KK i) KK.ker.hom =
        L.cat.comp ((L.prod X.carrier X.carrier).lift (L.cat.id X.carrier) (L.cat.comp pp.hom ss.hom)) (X.alpha i) := by
    intro X Y pp ss hss KK i
    dsimp only [mkDiff]
    have hlk : L.cat.comp (KK.lift (q26 L T pp).ker (q26 L T pp).comm).hom KK.ker.hom =
        (L.pullback pp.hom (Z.fromZero Y).hom).fst :=
      congrArg ProtoHom.hom (KK.lift_ker _ _)
    erw [L.cat.comp_assoc, hlk, (L.pullback pp.hom (Z.fromZero Y).hom).lift_fst]
  -- Define psi : A → K^n × B and phi : K^n × B → A (and similarly psi', phi')
  let psi : L.cat.Hom A.carrier (L.prod (powObj L K.obj.carrier T.n) B.carrier).obj :=
    (L.prod (powObj L K.obj.carrier T.n) B.carrier).lift
      (powLift L (fun i => mkDiff p s hsp K i)) p.hom
  let phi : L.cat.Hom (L.prod (powObj L K.obj.carrier T.n) B.carrier).obj A.carrier :=
    L.cat.comp (prodMap L (powMap L K.ker.hom T.n) s.hom) A.theta
  let psi' : L.cat.Hom A'.carrier (L.prod (powObj L K'.obj.carrier T.n) B'.carrier).obj :=
    (L.prod (powObj L K'.obj.carrier T.n) B'.carrier).lift
      (powLift L (fun i => mkDiff p' s' hsp' K' i)) p'.hom
  let phi' : L.cat.Hom (L.prod (powObj L K'.obj.carrier T.n) B'.carrier).obj A'.carrier :=
    L.cat.comp (prodMap L (powMap L K'.ker.hom T.n) s'.hom) A'.theta
  -- Section-retraction identity: psi ∘ phi = id_A (and psi' ∘ phi' = id_{A'})
  have hpsi_phi : L.cat.comp psi phi = L.cat.id A.carrier := by
    dsimp only [psi, phi]
    rw [← L.cat.comp_assoc, q9, q15]
    have h1 : (L.prod (powObj L A.carrier T.n) A.carrier).lift
        (powLift L (fun i => L.cat.comp (mkDiff p s hsp K i) K.ker.hom)) (L.cat.comp p.hom s.hom) =
        L.cat.comp ((L.prod A.carrier A.carrier).lift (L.cat.id A.carrier) (L.cat.comp p.hom s.hom))
          ((L.prod (powObj L A.carrier T.n) A.carrier).lift
            (powLift L (fun i => A.alpha i)) (L.prod A.carrier A.carrier).snd) := by
      rw [q8, q14, (L.prod A.carrier A.carrier).lift_snd]
      congr 1; congr 1; funext i; exact mkDiff_ker p s hsp K i
    rw [h1, L.cat.comp_assoc, A.theta_alpha, (L.prod A.carrier A.carrier).lift_fst]
  have hpsi'_phi' : L.cat.comp psi' phi' = L.cat.id A'.carrier := by
    dsimp only [psi', phi']
    rw [← L.cat.comp_assoc, q9, q15]
    have h1 : (L.prod (powObj L A'.carrier T.n) A'.carrier).lift
        (powLift L (fun i => L.cat.comp (mkDiff p' s' hsp' K' i) K'.ker.hom)) (L.cat.comp p'.hom s'.hom) =
        L.cat.comp ((L.prod A'.carrier A'.carrier).lift (L.cat.id A'.carrier) (L.cat.comp p'.hom s'.hom))
          ((L.prod (powObj L A'.carrier T.n) A'.carrier).lift
            (powLift L (fun i => A'.alpha i)) (L.prod A'.carrier A'.carrier).snd) := by
      rw [q8, q14, (L.prod A'.carrier A'.carrier).lift_snd]
      congr 1; congr 1; funext i; exact mkDiff_ker p' s' hsp' K' i
    rw [h1, L.cat.comp_assoc, A'.theta_alpha, (L.prod A'.carrier A'.carrier).lift_fst]
  -- Naturality of psi and phi with respect to (f, g, kf)
  have hfp_hom : L.cat.comp f.hom p'.hom = L.cat.comp p.hom g.hom := congrArg ProtoHom.hom hfp
  have hsf_hom : L.cat.comp s.hom f.hom = L.cat.comp g.hom s'.hom := congrArg ProtoHom.hom hsf
  have hkf_hom : L.cat.comp kf.hom K'.ker.hom = L.cat.comp K.ker.hom f.hom := congrArg ProtoHom.hom hkf
  have hnat_diff : ∀ i : Fin T.n,
      L.cat.comp f.hom (mkDiff p' s' hsp' K' i) = L.cat.comp (mkDiff p s hsp K i) kf.hom := by
    intro i
    -- Prove equality after composing with K'.ker.hom, then cancel K'.ker.hom via pb'
    have hker_eq : L.cat.comp (L.cat.comp f.hom (mkDiff p' s' hsp' K' i)) K'.ker.hom =
        L.cat.comp (L.cat.comp (mkDiff p s hsp K i) kf.hom) K'.ker.hom := by
      rw [L.cat.comp_assoc, mkDiff_ker p' s' hsp' K' i,
          L.cat.comp_assoc (mkDiff p s hsp K i) kf.hom K'.ker.hom, hkf_hom,
          ← L.cat.comp_assoc (mkDiff p s hsp K i) K.ker.hom f.hom, mkDiff_ker p s hsp K i,
          L.cat.comp_assoc, f.pres_alpha i, ← L.cat.comp_assoc, ← L.cat.comp_assoc,
          q8, L.cat.comp_id, q9, L.cat.id_comp]
      congr 2
      rw [← L.cat.comp_assoc, hfp_hom, L.cat.comp_assoc, ← hsf_hom, ← L.cat.comp_assoc]
    -- Since K'.ker.hom = eK'_inv.hom ∘ pb'.fst is a mono in L.cat, cancel it!
    have hmon : ∀ (u v : L.cat.Hom A.carrier K'.obj.carrier),
        L.cat.comp u K'.ker.hom = L.cat.comp v K'.ker.hom → u = v := by
      intro u v huv
      have he1 : (ModCat L T).comp eK'_inv eK' = (ModCat L T).id K'.obj := by
        have hlift : (ModCat L T).comp eK'_inv eK' = K'.lift K'.ker K'.comm := by
          apply K'.lift_uniq
          rw [(ModCat L T).comp_assoc, K'.lift_ker, K0'.lift_ker]
        have hid : (ModCat L T).id K'.obj = K'.lift K'.ker K'.comm :=
          K'.lift_uniq K'.ker K'.comm ((ModCat L T).id K'.obj) ((ModCat L T).id_comp K'.ker)
        rw [hlift, ← hid]
      have he1_hom : L.cat.comp eK'_inv.hom eK'.hom = L.cat.id K'.obj.carrier :=
        congrArg ProtoHom.hom he1
      have hpb_eq : L.cat.comp u eK'_inv.hom = L.cat.comp v eK'_inv.hom := by
        have hfst : L.cat.comp (L.cat.comp u eK'_inv.hom) pb'.fst =
            L.cat.comp (L.cat.comp v eK'_inv.hom) pb'.fst := by
          have hlk' : L.cat.comp eK'_inv.hom pb'.fst = K'.ker.hom :=
            congrArg ProtoHom.hom (K0'.lift_ker K'.ker K'.comm)
          erw [L.cat.comp_assoc, L.cat.comp_assoc, hlk', huv]
        have hsnd : L.cat.comp (L.cat.comp u eK'_inv.hom) pb'.snd =
            L.cat.comp (L.cat.comp v eK'_inv.hom) pb'.snd := by
          exact (L.term.uniq _).trans (L.term.uniq _).symm
        exact q11 pb' hfst hsnd
      calc u = L.cat.comp u (L.cat.id K'.obj.carrier) := (L.cat.comp_id u).symm
        _ = L.cat.comp u (L.cat.comp eK'_inv.hom eK'.hom) := by rw [he1_hom]
        _ = L.cat.comp (L.cat.comp u eK'_inv.hom) eK'.hom := (L.cat.comp_assoc _ _ _).symm
        _ = L.cat.comp (L.cat.comp v eK'_inv.hom) eK'.hom := by rw [hpb_eq]
        _ = L.cat.comp v (L.cat.comp eK'_inv.hom eK'.hom) := L.cat.comp_assoc _ _ _
        _ = L.cat.comp v (L.cat.id K'.obj.carrier) := by rw [he1_hom]
        _ = v := L.cat.comp_id v
    exact hmon _ _ hker_eq
  have hnat_psi : L.cat.comp f.hom psi' =
      L.cat.comp psi (prodMap L (powMap L kf.hom T.n) g.hom) := by
    dsimp only [psi, psi']
    rw [q8, q9, q14, q15, hfp_hom]
    congr 1; congr 1; funext i; exact hnat_diff i
  have hnat_phi : L.cat.comp phi f.hom =
      L.cat.comp (prodMap L (powMap L kf.hom T.n) g.hom) phi' := by
    dsimp only [phi, phi']
    rw [L.cat.comp_assoc, f.pres_theta, ← L.cat.comp_assoc, ← L.cat.comp_assoc,
        q7, q7, q13, q13, hkf_hom, hsf_hom]
  -- Construct candidate two-sided inverse in L.cat
  let midInv := prodMap L (powMap L kfInv.hom T.n) gInv.hom
  let fInv_hom : L.cat.Hom A'.carrier A.carrier :=
    L.cat.comp psi' (L.cat.comp midInv phi)
  have hg1 : L.cat.comp g.hom gInv.hom = L.cat.id B.carrier := congrArg ProtoHom.hom hgg1
  have hg2 : L.cat.comp gInv.hom g.hom = L.cat.id B'.carrier := congrArg ProtoHom.hom hgg2
  have hk1 : L.cat.comp kf.hom kfInv.hom = L.cat.id K.obj.carrier := congrArg ProtoHom.hom hkk1
  have hk2 : L.cat.comp kfInv.hom kf.hom = L.cat.id K'.obj.carrier := congrArg ProtoHom.hom hkk2
  have hff1 : L.cat.comp f.hom fInv_hom = L.cat.id A.carrier := by
    dsimp only [fInv_hom, midInv]
    rw [← L.cat.comp_assoc, hnat_psi, L.cat.comp_assoc, ← L.cat.comp_assoc (prodMap L _ _),
        q7, q13, hk1, hg1, q12, q6, L.cat.id_comp, hpsi_phi]
  have hff2 : L.cat.comp fInv_hom f.hom = L.cat.id A'.carrier := by
    dsimp only [fInv_hom, midInv]
    rw [L.cat.comp_assoc, L.cat.comp_assoc, hnat_phi, ← L.cat.comp_assoc (prodMap L _ _),
        q7, q13, hk2, hg2, q12, q6, L.cat.id_comp, hpsi'_phi']
  exact ⟨q27 L T f fInv_hom hff1 hff2, q0 hff1, q0 hff2⟩

/-! ## Section 3: Part 2 — General Regularity / Homologicality Criterion -/

private theorem q29 {C : Cat.{u, v}} {X Y Y' : C.Obj}
    (e : C.Hom X Y) (i : C.Hom Y Y') (he : IsRegularEpi C e) (hi : IsIso C i) :
    IsRegularEpi C (C.comp e i) := by
  rcases he with ⟨R, p1, p2, hp, huniv⟩
  rcases hi with ⟨iInv, hi1, hi2⟩
  refine ⟨R, p1, p2, ?_, ?_⟩
  · rw [← C.comp_assoc, hp, C.comp_assoc]
  · intro Z h hh
    rcases huniv h hh with ⟨u, hu, hu_uniq⟩
    refine ⟨C.comp iInv u, ?_, ?_⟩
    · rw [C.comp_assoc, ← C.comp_assoc i, hi1, C.id_comp, hu]
    · intro u' hu'
      have heq : C.comp i u' = u := hu_uniq (C.comp i u') (by rw [← C.comp_assoc, hu'])
      calc u' = C.comp (C.id Y') u' := (C.id_comp u').symm
        _ = C.comp (C.comp iInv i) u' := by rw [hi2]
        _ = C.comp iInv (C.comp i u') := C.comp_assoc _ _ _
        _ = C.comp iInv u := by rw [heq]

private theorem q30 {C : Cat.{u, v}} {X' X Y : C.Obj}
    (i : C.Hom X' X) (e : C.Hom X Y) (hi : IsIso C i) (he : IsRegularEpi C e) :
    IsRegularEpi C (C.comp i e) := by
  rcases he with ⟨R, p1, p2, hp, huniv⟩
  rcases hi with ⟨iInv, hi1, hi2⟩
  refine ⟨R, C.comp p1 iInv, C.comp p2 iInv, ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc iInv, hi2, C.id_comp,
        C.comp_assoc, ← C.comp_assoc iInv, hi2, C.id_comp, hp]
  · intro Z h hh
    have hh' : C.comp p1 (C.comp iInv h) = C.comp p2 (C.comp iInv h) := by
      rw [← C.comp_assoc, ← C.comp_assoc, hh]
    rcases huniv (C.comp iInv h) hh' with ⟨u, hu, hu_uniq⟩
    refine ⟨u, ?_, ?_⟩
    · rw [C.comp_assoc, hu, ← C.comp_assoc, hi1, C.id_comp]
    · intro u' hu'
      apply hu_uniq u'
      rw [← hu', ← C.comp_assoc, ← C.comp_assoc, hi2, C.id_comp]

private theorem q31 {C : Cat.{u, v}} {X I Y : C.Obj}
    (e : C.Hom X I) (m : C.Hom I Y) (hreg : IsRegularEpi C (C.comp e m)) (hm : IsMono C m) :
    IsIso C m := by
  rcases hreg with ⟨R, p1, p2, hp, huniv⟩
  have hpe : C.comp p1 e = C.comp p2 e :=
    hm _ _ (by rw [C.comp_assoc, C.comp_assoc]; exact hp)
  rcases huniv e hpe with ⟨u, hu, _⟩
  have h1 : C.comp (C.comp e m) (C.comp u m) = C.comp (C.comp e m) (C.id Y) := by
    rw [← C.comp_assoc, hu, C.comp_id]
  have hreg_epi : ∀ {Z} (a b : C.Hom Y Z), C.comp (C.comp e m) a = C.comp (C.comp e m) b → a = b := by
    intro Z a b hab
    have ha : C.comp p1 (C.comp (C.comp e m) a) = C.comp p2 (C.comp (C.comp e m) a) := by
      rw [← C.comp_assoc, hp, C.comp_assoc]
    rcases huniv (C.comp (C.comp e m) a) ha with ⟨w, _, hw⟩
    rw [hw a rfl, hw b hab.symm]
  have hum : C.comp u m = C.id Y := hreg_epi _ _ h1
  have hmu : C.comp m u = C.id I := hm _ _ (by rw [C.comp_assoc, hum, C.comp_id, C.id_comp])
  exact ⟨u, hmu, hum⟩

private theorem q32 (L : LexCat.{1, 0}) (T : PointedProtoSig)
    (E : ∀ {A B : L.cat.Obj}, L.cat.Hom A B → Prop)
    (hE_pb : ∀ {A B C : L.cat.Obj} (e : L.cat.Hom A B) (g : L.cat.Hom C B),
      E e → E (L.pullback e g).snd)
    (hE_reg : ∀ {A B : ProtoAlg L T} (e : ProtoHom L T A B),
      E e.hom → IsRegularEpi (ModCat L T) e)
    (hfact : ∀ {A B : ProtoAlg L T} (f : ProtoHom L T A B),
      ∃ (I : ProtoAlg L T) (e : ProtoHom L T A I) (m : ProtoHom L T I B),
        (ModCat L T).comp e m = f ∧ E e.hom ∧ IsMono (ModCat L T) m) :
    ∃ (ML : LexCat.{1, 0}), ML.cat = ModCat L T ∧ IsHomological ML := by
  refine ⟨q25 L T, rfl, q20 L T, q28 L T, ?_, ?_⟩
  · -- Regular-epi / mono factorization
    intro A B f
    rcases hfact f with ⟨I, e, m, hcomp, hEe, hm⟩
    exact ⟨I, e, m, hcomp, hE_reg e hEe, hm⟩
  · -- Pullback stability of regular epimorphisms
    intro (A : ProtoAlg L T) (B : ProtoAlg L T) (C : ProtoAlg L T) (e : ProtoHom L T A B) (g : ProtoHom L T C B) he
    rcases hfact e with ⟨I, e', m, hem, hEe', hm⟩
    have hm_iso : IsIso (ModCat L T) m := q31 (C := ModCat L T) e' m (by change IsRegularEpi (ModCat L T) e at he; rw [← hem] at he; exact he) hm
    rcases hm_iso with ⟨mInv, hm1, hm2⟩
    -- Compare pullback(e, g) with pullback(e', g ∘ mInv)
    let pb1 := q24 L T e g
    let g' := (ModCat L T).comp g mInv
    let pb2 := q24 L T e' g'
    have hcomm12 : (ModCat L T).comp pb1.fst e' = (ModCat L T).comp pb1.snd g' := by
      have hc0 : (ModCat L T).comp pb1.fst ((ModCat L T).comp e' m) = (ModCat L T).comp pb1.snd g := by
        rw [hem]; exact pb1.comm
      have hc := congrArg (fun x => (ModCat L T).comp x mInv) hc0
      erw [← (ModCat L T).comp_assoc pb1.fst e' m,
          (ModCat L T).comp_assoc _ m mInv, hm1, (ModCat L T).comp_id] at hc
      erw [(ModCat L T).comp_assoc] at hc
      exact hc
    let u12 : ProtoHom L T pb1.obj pb2.obj := pb2.lift pb1.fst pb1.snd hcomm12
    have hcomm21 : (ModCat L T).comp pb2.fst e = (ModCat L T).comp pb2.snd g := by
      erw [← hem, ← (ModCat L T).comp_assoc, pb2.comm, (ModCat L T).comp_assoc,
          (ModCat L T).comp_assoc, hm2, (ModCat L T).comp_id]
    let u21 : ProtoHom L T pb2.obj pb1.obj := pb1.lift pb2.fst pb2.snd hcomm21
    have hu12_21 : (ModCat L T).comp u12 u21 = (ModCat L T).id pb1.obj := by
      have h1 : (ModCat L T).comp u12 u21 = pb1.lift pb1.fst pb1.snd pb1.comm := by
        apply pb1.lift_uniq
        · erw [(ModCat L T).comp_assoc, pb1.lift_fst, pb2.lift_fst]
        · erw [(ModCat L T).comp_assoc, pb1.lift_snd, pb2.lift_snd]
      have hid : (ModCat L T).id pb1.obj = pb1.lift pb1.fst pb1.snd pb1.comm :=
        pb1.lift_uniq pb1.fst pb1.snd pb1.comm ((ModCat L T).id pb1.obj)
          ((ModCat L T).id_comp _) ((ModCat L T).id_comp _)
      exact h1.trans hid.symm
    have hu21_12 : (ModCat L T).comp u21 u12 = (ModCat L T).id pb2.obj := by
      have h1 : (ModCat L T).comp u21 u12 = pb2.lift pb2.fst pb2.snd pb2.comm := by
        apply pb2.lift_uniq
        · erw [(ModCat L T).comp_assoc, pb2.lift_fst, pb1.lift_fst]
        · erw [(ModCat L T).comp_assoc, pb2.lift_snd, pb1.lift_snd]
      have hid : (ModCat L T).id pb2.obj = pb2.lift pb2.fst pb2.snd pb2.comm :=
        pb2.lift_uniq pb2.fst pb2.snd pb2.comm ((ModCat L T).id pb2.obj)
          ((ModCat L T).id_comp _) ((ModCat L T).id_comp _)
      exact h1.trans hid.symm
    have hpb2_reg : IsRegularEpi (ModCat L T) pb2.snd :=
      hE_reg pb2.snd (hE_pb e'.hom g'.hom hEe')
    have hpb1_eq : pb1.snd = (ModCat L T).comp u12 pb2.snd :=
      (pb2.lift_snd pb1.fst pb1.snd hcomm12).symm
    change IsRegularEpi (ModCat L T) pb1.snd
    rw [hpb1_eq]
    exact q30 u12 pb2.snd ⟨u21, hu12_21, hu21_12⟩ hpb2_reg

/-! ## Section 4: Part 3 — What is Special About `Top` (Borceux–Clementino) -/

/-- Helper: `powObj topLexCat X k` has carrier isomorphic to `k`-tuples. -/
private def q33 {X : TopSpace} (c : X.Carrier) :
    ∀ k : Nat, (powObj topLexCat X k).Carrier
  | 0 => PUnit.unit
  | k + 1 => (c, q33 c k)

private def q34 {X : TopSpace} :
    ∀ {k : Nat}, (Fin k → X.Carrier) → (powObj topLexCat X k).Carrier
  | 0, _ => PUnit.unit
  | k + 1, f => (f ⟨0, Nat.zero_lt_succ k⟩, q34 (fun j : Fin k => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))

private theorem q35 {W X : TopSpace} :
    ∀ {k : Nat} (fs : Fin k → topLexCat.cat.Hom W X) (w : W.Carrier),
      (powLift topLexCat fs).toFun w = q34 (fun i => (fs i).toFun w)
  | 0, _, _ => rfl
  | k + 1, fs, w => by
      change ((fs ⟨0, Nat.zero_lt_succ k⟩).toFun w, (powLift topLexCat (fun j : Fin k => fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).toFun w) = _
      rw [q35]
      rfl

private theorem q36 {X Y : TopSpace} (f : topLexCat.cat.Hom X Y) :
    ∀ {k : Nat} (v : Fin k → X.Carrier),
      (powMap topLexCat f k).toFun (q34 v) = q34 (fun i => f.toFun (v i))
  | 0, _ => rfl
  | k + 1, v => by
      change (f.toFun (v ⟨0, Nat.zero_lt_succ k⟩), (powMap topLexCat f k).toFun (q34 (fun j : Fin k => v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))) = _
      rw [q36 f]
      rfl

private theorem q37 {T : PointedProtoSig} (A : ProtoAlg topLexCat T)
    (i : Fin T.n) (x : A.carrier.Carrier) :
    (A.alpha i).toFun (x, x) = A.zero.toFun PUnit.unit :=
  congrFun (congrArg ContinuousMap.toFun (A.alpha_diag i)) x

private theorem q38 {T : PointedProtoSig} (A : ProtoAlg topLexCat T)
    (x y : A.carrier.Carrier) :
    A.theta.toFun (q34 (fun i : Fin T.n => (A.alpha i).toFun (x, y)), y) = x := by
  have h := congrFun (congrArg ContinuousMap.toFun A.theta_alpha) (x, y)
  change A.theta.toFun ((powLift topLexCat (fun i : Fin T.n => A.alpha i)).toFun (x, y), y) = x at h
  erw [q35] at h
  exact h

private theorem q39 {T : PointedProtoSig} (A : ProtoAlg topLexCat T)
    (y : A.carrier.Carrier) :
    A.theta.toFun (q34 (fun _ : Fin T.n => A.zero.toFun PUnit.unit), y) = y := by
  have h := q38 A y y
  have heq : (fun i : Fin T.n => (A.alpha i).toFun (y, y)) = (fun _ : Fin T.n => A.zero.toFun PUnit.unit) :=
    funext fun i => q37 A i y
  rw [heq] at h
  exact h

private def q40 (X Y : TopSpace) (c : Y.Carrier) : ContinuousMap X Y where
  toFun := fun _ => c
  continuous := fun V _ => by
    have heq : (fun _ : X.Carrier => V c) =
        (fun x : X.Carrier => ∃ U : X.Carrier → Prop, (V c ∧ U = fun _ => True) ∧ U x) := by
      funext x
      exact propext ⟨fun hv => ⟨fun _ => True, ⟨hv, rfl⟩, trivial⟩, fun ⟨_, ⟨hv, _⟩, _⟩ => hv⟩
    rw [heq]
    exact X.isOpen_sUnion _ (fun U ⟨_, hU⟩ => by rw [hU]; exact X.isOpen_univ)

/--
Core Borceux–Clementino openness lemma: for any topological `T`-algebra `A`, any `T`-homomorphism
`f : A → B` (even without assuming continuity of `B`'s operations) whose fibers saturate `U`
via `f⁻¹(f(U))`, if `U` is open in `A` then `f⁻¹(f(U))` is open in `A`.
-/
private theorem q41 {T : PointedProtoSig}
    {A B : ProtoAlg topLexCat T} (f : ProtoHom topLexCat T A B)
    (U : A.carrier.Carrier → Prop) (hU : A.carrier.IsOpen U) :
    A.carrier.IsOpen (fun a => ∃ u, U u ∧ f.hom.toFun u = f.hom.toFun a) := by
  have heq : (fun a => ∃ u, U u ∧ f.hom.toFun u = f.hom.toFun a) =
      (fun a => ∃ W : A.carrier.Carrier → Prop,
        (A.carrier.IsOpen W ∧ ∀ x, W x → ∃ u, U u ∧ f.hom.toFun u = f.hom.toFun x) ∧ W a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨u, huU, hfua⟩
      -- Continuous translation t(x) = θ(α_0(u, a), ..., α_{n-1}(u, a), x)
      let cTuple : ContinuousMap A.carrier (powObj topLexCat A.carrier T.n) :=
        powLift topLexCat (fun i : Fin T.n => q40 A.carrier A.carrier ((A.alpha i).toFun (u, a)))
      let pairMap : ContinuousMap A.carrier (topProd (powObj topLexCat A.carrier T.n) A.carrier) :=
        (topLexCat.prod (powObj topLexCat A.carrier T.n) A.carrier).lift cTuple (topSmallCat.id A.carrier)
      let t : ContinuousMap A.carrier A.carrier := topSmallCat.comp pairMap A.theta
      let W : A.carrier.Carrier → Prop := fun x => U (t.toFun x)
      have hW_open : A.carrier.IsOpen W := t.continuous U hU
      have hta : t.toFun a = u := by
        change A.theta.toFun ((powLift topLexCat (fun i : Fin T.n => q40 A.carrier A.carrier ((A.alpha i).toFun (u, a)))).toFun a, a) = u
        erw [q35]
        exact q38 A u a
      have hWa : W a := by
        dsimp only [W]
        rw [hta]
        exact huU
      have hW_sub : ∀ x, W x → ∃ u', U u' ∧ f.hom.toFun u' = f.hom.toFun x := by
        intro x hxW
        refine ⟨t.toFun x, hxW, ?_⟩
        -- Show f(t(x)) = f(x)
        have hft : f.hom.toFun (t.toFun x) =
            B.theta.toFun (q34 (fun i : Fin T.n => f.hom.toFun ((A.alpha i).toFun (u, a))), f.hom.toFun x) := by
          have hth := congrFun (congrArg ContinuousMap.toFun f.pres_theta) (cTuple.toFun x, x)
          change f.hom.toFun (A.theta.toFun (cTuple.toFun x, x)) =
            B.theta.toFun ((powMap topLexCat f.hom T.n).toFun (cTuple.toFun x), f.hom.toFun x) at hth
          change f.hom.toFun (A.theta.toFun (cTuple.toFun x, x)) = _
          rw [hth]
          dsimp only [cTuple]
          erw [q35, q36]
          rfl
        have hfa : ∀ i : Fin T.n, f.hom.toFun ((A.alpha i).toFun (u, a)) = B.zero.toFun PUnit.unit := by
          intro i
          have hal := congrFun (congrArg ContinuousMap.toFun (f.pres_alpha i)) (u, a)
          dsimp only [topLexCat, topSmallCat, prodMap] at hal
          rw [hal, hfua, q37 B i (f.hom.toFun a)]
        rw [hft]
        have hfun : (fun i : Fin T.n => f.hom.toFun ((A.alpha i).toFun (u, a))) =
            (fun _ : Fin T.n => B.zero.toFun PUnit.unit) := funext hfa
        rw [hfun, q39 B (f.hom.toFun x)]
      exact ⟨W, ⟨hW_open, hW_sub⟩, hWa⟩
    · rintro ⟨W, ⟨_, hW_sub⟩, hWa⟩
      exact hW_sub a hWa
  rw [heq]
  exact A.carrier.isOpen_sUnion _ (fun _ h => h.1)

/-- Part 3a: Every quotient `T`-homomorphism in `Top` is an open map. -/
private theorem q42 {T : PointedProtoSig}
    {A B : ProtoAlg topLexCat T} (f : ProtoHom topLexCat T A B)
    (hq : IsQuotientMap f.hom) : IsOpenMap f.hom := by
  intro U hU
  rw [hq.2]
  exact q41 f U hU

/-- Part 3b: Open surjections in `Top` are quotient maps and pullback-stable. -/
private theorem q43 {X Y Z : TopSpace}
    (e : ContinuousMap X Z) (g : ContinuousMap Y Z)
    (hsurj : IsSurjective e.toFun) (hopen : IsOpenMap e) :
    IsQuotientMap e ∧
    IsSurjective (topLexCat.pullback e g).snd.toFun ∧
    IsOpenMap (topLexCat.pullback e g).snd := by
  refine ⟨⟨hsurj, fun V => ⟨fun hV => e.continuous V hV, fun hpre => ?_⟩⟩, ?_, ?_⟩
  · have heq : V = (fun z => ∃ x, V (e.toFun x) ∧ e.toFun x = z) := by
      funext z
      apply propext
      constructor
      · intro hz
        rcases hsurj z with ⟨x, hx⟩
        exact ⟨x, by rw [hx]; exact hz, hx⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx
    rw [heq]
    exact hopen _ hpre
  · intro y
    rcases hsurj (g.toFun y) with ⟨x, hx⟩
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  · intro U hU
    -- Show image of U under snd is open in Y
    have heq : (fun y : Y.Carrier => ∃ p : { p : X.Carrier × Y.Carrier // e.toFun p.1 = g.toFun p.2 },
          U p ∧ p.1.2 = y) =
        (fun y => ∃ V : Y.Carrier → Prop,
          (Y.IsOpen V ∧ ∀ y', V y' → ∃ p : { p : X.Carrier × Y.Carrier // e.toFun p.1 = g.toFun p.2 },
            U p ∧ p.1.2 = y') ∧ V y) := by
      funext y
      apply propext
      constructor
      · rintro ⟨p, hpU, hpy⟩
        rcases hU p hpU with ⟨W, hW, hpW, hsubW⟩
        rcases hW p.1 hpW with ⟨W1, W2, hW1, hW2, hp1, hp2, hsubP⟩
        let V : Y.Carrier → Prop := fun y' => W2 y' ∧ ∃ x', W1 x' ∧ e.toFun x' = g.toFun y'
        have hV_open : Y.IsOpen V :=
          Y.isOpen_inter W2 _ hW2 (g.continuous _ (hopen W1 hW1))
        have hVy : V y := ⟨by rw [← hpy]; exact hp2, p.1.1, hp1, by rw [← hpy]; exact p.2⟩
        have hV_sub : ∀ y', V y' → ∃ q : { q : X.Carrier × Y.Carrier // e.toFun q.1 = g.toFun q.2 },
            U q ∧ q.1.2 = y' := by
          intro y' ⟨hyW2, x', hxW1, heq'⟩
          exact ⟨⟨(x', y'), heq'⟩, hsubW ⟨(x', y'), heq'⟩ (hsubP (x', y') hxW1 hyW2), rfl⟩
        exact ⟨V, ⟨hV_open, hV_sub⟩, hVy⟩
      · rintro ⟨V, ⟨_, hV_sub⟩, hVy⟩
        exact hV_sub y hVy
    change Y.IsOpen (fun y : Y.Carrier => ∃ p : { p : X.Carrier × Y.Carrier // e.toFun p.1 = g.toFun p.2 }, U p ∧ p.1.2 = y)
    rw [heq]
    exact Y.isOpen_sUnion _ (fun _ h => h.1)

/-- Finite products of open surjections in `Top` are open surjections. -/
private theorem q44 {X Y X' Y' : TopSpace}
    (f : ContinuousMap X X') (g : ContinuousMap Y Y')
    (hfs : IsSurjective f.toFun) (hfo : IsOpenMap f)
    (hgs : IsSurjective g.toFun) (hgo : IsOpenMap g) :
    IsSurjective (prodMap topLexCat f g).toFun ∧ IsOpenMap (prodMap topLexCat f g) := by
  constructor
  · intro p
    rcases hfs p.1 with ⟨x, hx⟩
    rcases hgs p.2 with ⟨y, hy⟩
    exact ⟨(x, y), Prod.ext hx hy⟩
  · intro W hW p ⟨q, hqW, hqp⟩
    rcases hW q hqW with ⟨U, V, hU, hV, hqU, hqV, hsub⟩
    refine ⟨fun x' => ∃ x, U x ∧ f.toFun x = x', fun y' => ∃ y, V y ∧ g.toFun y = y',
      hfo U hU, hgo V hV,
      ⟨q.1, hqU, congrArg Prod.fst hqp⟩, ⟨q.2, hqV, congrArg Prod.snd hqp⟩, ?_⟩
    rintro r ⟨x, hxU, hfx⟩ ⟨y, hyV, hgy⟩
    exact ⟨(x, y), hsub (x, y) hxU hyV, Prod.ext hfx hgy⟩

private theorem q45 {X Y : TopSpace}
    (f : ContinuousMap X Y) (hfs : IsSurjective f.toFun) (hfo : IsOpenMap f) :
    ∀ k : Nat, IsSurjective (powMap topLexCat f k).toFun ∧ IsOpenMap (powMap topLexCat f k)
  | 0 => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ _ => trivial⟩
  | k + 1 => by
      rcases q45 f hfs hfo k with ⟨hs, ho⟩
      exact q44 f (powMap topLexCat f k) hfs hfo hs ho

/-- Helper: descending a continuous map along a quotient map in `Top`. -/
private theorem q46 {X Y Z : TopSpace}
    (q : ContinuousMap X Y) (hq : IsQuotientMap q)
    (u : Y.Carrier → Z.Carrier)
    (hcomp : ∀ V, Z.IsOpen V → X.IsOpen (fun x => V (u (q.toFun x)))) :
    ∀ V, Z.IsOpen V → Y.IsOpen (fun y => V (u y)) := by
  intro V hV
  rw [hq.2]
  exact hcomp V hV

/-- Open surjections in `ModCat topLexCat T` are regular epimorphisms. -/
private theorem q47 {T : PointedProtoSig}
    {A B : ProtoAlg topLexCat T} (e : ProtoHom topLexCat T A B)
    (hs : IsSurjective e.hom.toFun) (ho : IsOpenMap e.hom) :
    IsRegularEpi (ModCat topLexCat T) e := by
  let pb := q24 topLexCat T e e
  refine ⟨pb.obj, pb.fst, pb.snd, pb.comm, ?_⟩
  intro Z h hh
  have hfib : ∀ x y : A.carrier.Carrier, e.hom.toFun x = e.hom.toFun y →
      h.hom.toFun x = h.hom.toFun y := by
    intro x y hxy
    exact congrFun (congrArg (fun k => k.hom.toFun) hh) ⟨(x, y), hxy⟩
  -- Define u : B → Z by choosing a preimage (unique choice via Classical.choose)
  let uFun : B.carrier.Carrier → Z.carrier.Carrier :=
    fun b => h.hom.toFun (Classical.choose (hs b))
  have hu_comp : ∀ x : A.carrier.Carrier, uFun (e.hom.toFun x) = h.hom.toFun x := by
    intro x
    exact hfib _ x (Classical.choose_spec (hs (e.hom.toFun x)))
  have hq : IsQuotientMap e.hom := (q43 e.hom (topSmallCat.id B.carrier) hs ho).1
  have hu_cont : ∀ V, Z.carrier.IsOpen V → B.carrier.IsOpen (fun b => V (uFun b)) :=
    q46 e.hom hq uFun (fun V hV => by
      have heq : (fun x => V (uFun (e.hom.toFun x))) = (fun x => V (h.hom.toFun x)) :=
        funext fun x => by rw [hu_comp x]
      rw [heq]
      exact h.hom.continuous V hV)
  let uMap : ContinuousMap B.carrier Z.carrier := ⟨uFun, hu_cont⟩
  have heu : topLexCat.cat.comp e.hom uMap = h.hom :=
    q3 (funext hu_comp)
  -- Verify uMap is a ProtoHom using surjectivity of e^k
  let uHom : ProtoHom topLexCat T B Z :=
    { hom := uMap
      pres_zero := by
        apply q3
        funext u
        cases u
        have he0 : e.hom.toFun (A.zero.toFun PUnit.unit) = B.zero.toFun PUnit.unit :=
          congrFun (congrArg ContinuousMap.toFun e.pres_zero) PUnit.unit
        have hh0 : h.hom.toFun (A.zero.toFun PUnit.unit) = Z.zero.toFun PUnit.unit :=
          congrFun (congrArg ContinuousMap.toFun h.pres_zero) PUnit.unit
        change uFun (B.zero.toFun PUnit.unit) = Z.zero.toFun PUnit.unit
        rw [← he0, hu_comp, hh0]
      pres_alpha := fun i => by
        apply q3
        funext p
        rcases p with ⟨b1, b2⟩
        rcases hs b1 with ⟨x, hx⟩
        rcases hs b2 with ⟨y, hy⟩
        rw [← hx, ← hy]
        have h1 := congrFun (congrArg ContinuousMap.toFun (e.pres_alpha i)) (x, y)
        have h2 := congrFun (congrArg ContinuousMap.toFun (h.pres_alpha i)) (x, y)
        change e.hom.toFun ((A.alpha i).toFun (x, y)) = (B.alpha i).toFun (e.hom.toFun x, e.hom.toFun y) at h1
        change h.hom.toFun ((A.alpha i).toFun (x, y)) = (Z.alpha i).toFun (h.hom.toFun x, h.hom.toFun y) at h2
        change uFun ((B.alpha i).toFun (e.hom.toFun x, e.hom.toFun y)) =
          (Z.alpha i).toFun (uFun (e.hom.toFun x), uFun (e.hom.toFun y))
        rw [← h1, hu_comp, h2, hu_comp, hu_comp]
      pres_theta := by
        apply q3
        funext p
        rcases p with ⟨bs, b2⟩
        rcases (q45 e.hom hs ho T.n).1 bs with ⟨xs, hxs⟩
        rcases hs b2 with ⟨y, hy⟩
        rw [← hxs, ← hy]
        have h1 := congrFun (congrArg ContinuousMap.toFun e.pres_theta) (xs, y)
        have h2 := congrFun (congrArg ContinuousMap.toFun h.pres_theta) (xs, y)
        change e.hom.toFun (A.theta.toFun (xs, y)) = B.theta.toFun ((powMap topLexCat e.hom T.n).toFun xs, e.hom.toFun y) at h1
        change h.hom.toFun (A.theta.toFun (xs, y)) = Z.theta.toFun ((powMap topLexCat h.hom T.n).toFun xs, h.hom.toFun y) at h2
        change uFun (B.theta.toFun ((powMap topLexCat e.hom T.n).toFun xs, e.hom.toFun y)) =
          Z.theta.toFun ((powMap topLexCat uMap T.n).toFun ((powMap topLexCat e.hom T.n).toFun xs), uFun (e.hom.toFun y))
        rw [← h1, hu_comp, h2, hu_comp]
        have hpc := congrFun (congrArg ContinuousMap.toFun (q13 topLexCat e.hom uMap T.n)) xs
        change (powMap topLexCat uMap T.n).toFun ((powMap topLexCat e.hom T.n).toFun xs) =
          (powMap topLexCat (topLexCat.cat.comp e.hom uMap) T.n).toFun xs at hpc
        rw [heu] at hpc
        rw [hpc]
      pres_extra := fun op => by
        apply q3
        funext bs
        rcases (q45 e.hom hs ho (T.arity op)).1 bs with ⟨xs, hxs⟩
        rw [← hxs]
        have h1 := congrFun (congrArg ContinuousMap.toFun (e.pres_extra op)) xs
        have h2 := congrFun (congrArg ContinuousMap.toFun (h.pres_extra op)) xs
        change e.hom.toFun ((A.extra op).toFun xs) = (B.extra op).toFun ((powMap topLexCat e.hom (T.arity op)).toFun xs) at h1
        change h.hom.toFun ((A.extra op).toFun xs) = (Z.extra op).toFun ((powMap topLexCat h.hom (T.arity op)).toFun xs) at h2
        change uFun ((B.extra op).toFun ((powMap topLexCat e.hom (T.arity op)).toFun xs)) =
          (Z.extra op).toFun ((powMap topLexCat uMap (T.arity op)).toFun ((powMap topLexCat e.hom (T.arity op)).toFun xs))
        rw [← h1, hu_comp, h2]
        have hpc := congrFun (congrArg ContinuousMap.toFun (q13 topLexCat e.hom uMap (T.arity op))) xs
        change (powMap topLexCat uMap (T.arity op)).toFun ((powMap topLexCat e.hom (T.arity op)).toFun xs) =
          (powMap topLexCat (topLexCat.cat.comp e.hom uMap) (T.arity op)).toFun xs at hpc
        rw [heu] at hpc
        rw [hpc] }
  refine ⟨uHom, q0 heu, ?_⟩
  intro u' hu'
  apply q0
  apply q3
  funext b
  rcases hs b with ⟨x, hx⟩
  rw [← hx]
  have h1 : u'.hom.toFun (e.hom.toFun x) = h.hom.toFun x :=
    congrFun (congrArg (fun k => k.hom.toFun) hu') x
  exact h1.trans (hu_comp x).symm

/-- Quotient topology on `Quot r` for a relation `r` on `X`. -/
private def q48 (X : TopSpace) (r : X.Carrier → X.Carrier → Prop) : TopSpace where
  Carrier := Quot r
  IsOpen := fun V => X.IsOpen (fun x => V (Quot.mk r x))
  isOpen_univ := X.isOpen_univ
  isOpen_inter := fun U V hU hV => X.isOpen_inter _ _ hU hV
  isOpen_sUnion := fun S hS => by
    have heq : (fun x => ∃ U, S U ∧ U (Quot.mk r x)) =
        (fun x => ∃ W : X.Carrier → Prop, (∃ U, S U ∧ W = fun x' => U (Quot.mk r x')) ∧ W x) := by
      funext x
      exact propext ⟨fun ⟨U, hSU, hUx⟩ => ⟨_, ⟨U, hSU, rfl⟩, hUx⟩,
        fun ⟨_, ⟨U, hSU, rfl⟩, hUx⟩ => ⟨U, hSU, hUx⟩⟩
    rw [heq]
    exact X.isOpen_sUnion _ (fun _ ⟨U, hSU, hW⟩ => by rw [hW]; exact hS U hSU)

private def q49 (X : TopSpace) (r : X.Carrier → X.Carrier → Prop) :
    ContinuousMap X (q48 X r) where
  toFun := Quot.mk r
  continuous := fun _ hV => hV

/-- Inductive congruence relation on `(powObj topLexCat A.carrier k).Carrier`. -/
private def q50 {A B : TopSpace} (f : A.Carrier → B.Carrier) :
    ∀ {k : Nat}, (powObj topLexCat A k).Carrier → (powObj topLexCat A k).Carrier → Prop
  | 0, _, _ => True
  | _ + 1, p, q => f p.1 = f q.1 ∧ q50 f p.2 q.2

private theorem q51 {A B : TopSpace} (f : ContinuousMap A B) :
    ∀ {k : Nat} (p q : (powObj topLexCat A k).Carrier),
      q50 f.toFun p q ↔ (powMap topLexCat f k).toFun p = (powMap topLexCat f k).toFun q
  | 0, _, _ => ⟨fun _ => rfl, fun _ => trivial⟩
  | k + 1, p, q => by
      dsimp only [q50, powMap, prodMap, topLexCat, topSmallCat]
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h1 ((q51 f p.2 q.2).1 h2)
      · intro h
        exact ⟨congrArg Prod.fst h, (q51 f p.2 q.2).2 (congrArg Prod.snd h)⟩

private theorem q52 {α β : Type} (f : α → β) (x y : α) :
    Quot.mk (fun a b => f a = f b) x = Quot.mk (fun a b => f a = f b) y ↔ f x = f y := by
  constructor
  · intro h
    have hlift : Quot.lift f (fun _ _ hab => hab) (Quot.mk _ x) =
        Quot.lift f (fun _ _ hab => hab) (Quot.mk _ y) := congrArg _ h
    exact hlift
  · intro h
    exact Quot.sound h

/-- Factorization of any `f : ProtoHom topLexCat T A B` into an open surjection and a monomorphism. -/
private theorem q53 {T : PointedProtoSig}
    {A B : ProtoAlg topLexCat T} (f : ProtoHom topLexCat T A B) :
    ∃ (I : ProtoAlg topLexCat T) (e : ProtoHom topLexCat T A I) (m : ProtoHom topLexCat T I B),
      (ModCat topLexCat T).comp e m = f ∧
      (IsSurjective e.hom.toFun ∧ IsOpenMap e.hom) ∧
      IsMono (ModCat topLexCat T) m := by
  let rel : A.carrier.Carrier → A.carrier.Carrier → Prop := fun x y => f.hom.toFun x = f.hom.toFun y
  let Q : TopSpace := q48 A.carrier rel
  let q : ContinuousMap A.carrier Q := q49 A.carrier rel
  have hq_surj : IsSurjective q.toFun := fun y => Quot.inductionOn y (fun x => ⟨x, rfl⟩)
  -- Crucially: q is an OPEN map by the Borceux–Clementino translation lemma (before Q has continuous ops!)
  have hq_open : IsOpenMap q := by
    intro U hU
    change A.carrier.IsOpen (fun a => ∃ u, U u ∧ Quot.mk rel u = Quot.mk rel a)
    have heq : (fun a => ∃ u, U u ∧ Quot.mk rel u = Quot.mk rel a) =
        (fun a => ∃ u, U u ∧ f.hom.toFun u = f.hom.toFun a) := by
      funext a
      exact propext ⟨fun ⟨u, hu, hq⟩ => ⟨u, hu, (q52 f.hom.toFun u a).1 hq⟩,
        fun ⟨u, hu, hf⟩ => ⟨u, hu, Quot.sound hf⟩⟩
    rw [heq]
    exact q41 f U hU
  -- Since q is an open surjection, q × q, q^k, and q^n × q are open surjections, hence quotient maps!
  have hq2_os := q44 q q hq_surj hq_open hq_surj hq_open
  have hq2_quot : IsQuotientMap (prodMap topLexCat q q) :=
    (q43 (prodMap topLexCat q q) (topSmallCat.id _) hq2_os.1 hq2_os.2).1
  have hqk_os := q45 q hq_surj hq_open
  have hqk_quot : ∀ k, IsQuotientMap (powMap topLexCat q k) := fun k =>
    (q43 (powMap topLexCat q k) (topSmallCat.id _) (hqk_os k).1 (hqk_os k).2).1
  have hqnt_os := q44 (powMap topLexCat q T.n) q (hqk_os T.n).1 (hqk_os T.n).2 hq_surj hq_open
  have hqnt_quot : IsQuotientMap (prodMap topLexCat (powMap topLexCat q T.n) q) :=
    (q43 _ (topSmallCat.id _) hqnt_os.1 hqnt_os.2).1
  -- Descend m : Q → B (injective continuous map)
  let mFun : Q.Carrier → B.carrier.Carrier := Quot.lift f.hom.toFun (fun _ _ h => h)
  have hm_cont : ∀ V, B.carrier.IsOpen V → Q.IsOpen (fun y => V (mFun y)) :=
    fun V hV => f.hom.continuous V hV
  let mMap : ContinuousMap Q B.carrier := ⟨mFun, hm_cont⟩
  have hm_inj : ∀ y1 y2 : Q.Carrier, mFun y1 = mFun y2 → y1 = y2 := by
    intro y1 y2
    exact Quot.inductionOn y1 (fun x1 => Quot.inductionOn y2 (fun x2 h => Quot.sound h))
  have hqm : topLexCat.cat.comp q mMap = f.hom := q3 rfl
  -- Helper: descend operations on Q via Classical.choose on surjectivity of q^k
  -- (since q^k is surjective and f preserves operations, the descended function is well-defined & continuous)
  let qZero : ContinuousMap topUnit Q := topSmallCat.comp A.zero q
  let qAlphaFun : Fin T.n → (topProd Q Q).Carrier → Q.Carrier := fun i p =>
    q.toFun ((A.alpha i).toFun (Classical.choose (hq2_os.1 p)))
  have hqAlpha_comp : ∀ (i : Fin T.n) (x : (topProd A.carrier A.carrier).Carrier),
      qAlphaFun i ((prodMap topLexCat q q).toFun x) = q.toFun ((A.alpha i).toFun x) := by
    intro i x
    apply Quot.sound
    have hc := Classical.choose_spec (hq2_os.1 ((prodMap topLexCat q q).toFun x))
    have h1 : f.hom.toFun (Classical.choose (hq2_os.1 ((prodMap topLexCat q q).toFun x))).1 = f.hom.toFun x.1 :=
      (q52 f.hom.toFun _ _).1 (congrArg Prod.fst hc)
    have h2 : f.hom.toFun (Classical.choose (hq2_os.1 ((prodMap topLexCat q q).toFun x))).2 = f.hom.toFun x.2 :=
      (q52 f.hom.toFun _ _).1 (congrArg Prod.snd hc)
    have ha1 := congrFun (congrArg ContinuousMap.toFun (f.pres_alpha i)) (Classical.choose (hq2_os.1 ((prodMap topLexCat q q).toFun x)))
    have ha2 := congrFun (congrArg ContinuousMap.toFun (f.pres_alpha i)) x
    change f.hom.toFun ((A.alpha i).toFun (Classical.choose (hq2_os.1 ((prodMap topLexCat q q).toFun x)))) =
      (B.alpha i).toFun (f.hom.toFun (Classical.choose (hq2_os.1 ((prodMap topLexCat q q).toFun x))).1,
        f.hom.toFun (Classical.choose (hq2_os.1 ((prodMap topLexCat q q).toFun x))).2) at ha1
    change f.hom.toFun ((A.alpha i).toFun x) = (B.alpha i).toFun (f.hom.toFun x.1, f.hom.toFun x.2) at ha2
    change f.hom.toFun ((A.alpha i).toFun (Classical.choose (hq2_os.1 ((prodMap topLexCat q q).toFun x)))) =
      f.hom.toFun ((A.alpha i).toFun x)
    rw [ha1, ha2, h1, h2]
  let qAlpha : Fin T.n → ContinuousMap (topProd Q Q) Q := fun i =>
    ⟨qAlphaFun i, q46 (prodMap topLexCat q q) hq2_quot (qAlphaFun i)
      (fun V hV => by
        have heq : (fun x => V (qAlphaFun i ((prodMap topLexCat q q).toFun x))) =
            (fun x => V (q.toFun ((A.alpha i).toFun x))) := funext fun x => by rw [hqAlpha_comp i x]
        rw [heq]
        exact (A.alpha i).continuous _ (q.continuous V hV))⟩
  let qThetaFun : (topProd (powObj topLexCat Q T.n) Q).Carrier → Q.Carrier := fun p =>
    q.toFun (A.theta.toFun (Classical.choose (hqnt_os.1 p)))
  have hqTheta_comp : ∀ x : (topProd (powObj topLexCat A.carrier T.n) A.carrier).Carrier,
      qThetaFun ((prodMap topLexCat (powMap topLexCat q T.n) q).toFun x) = q.toFun (A.theta.toFun x) := by
    intro x
    apply Quot.sound
    have hc := Classical.choose_spec (hqnt_os.1 ((prodMap topLexCat (powMap topLexCat q T.n) q).toFun x))
    have h1 : (powMap topLexCat f.hom T.n).toFun (Classical.choose (hqnt_os.1 ((prodMap topLexCat (powMap topLexCat q T.n) q).toFun x))).1 =
        (powMap topLexCat f.hom T.n).toFun x.1 := by
      have hm1 := congrArg (powMap topLexCat mMap T.n).toFun (congrArg Prod.fst hc)
      have hpc1 := congrFun (congrArg ContinuousMap.toFun (q13 topLexCat q mMap T.n))
        (Classical.choose (hqnt_os.1 ((prodMap topLexCat (powMap topLexCat q T.n) q).toFun x))).1
      have hpc2 := congrFun (congrArg ContinuousMap.toFun (q13 topLexCat q mMap T.n)) x.1
      change (powMap topLexCat mMap T.n).toFun ((powMap topLexCat q T.n).toFun _) =
        (powMap topLexCat (topLexCat.cat.comp q mMap) T.n).toFun _ at hpc1
      change (powMap topLexCat mMap T.n).toFun ((powMap topLexCat q T.n).toFun _) =
        (powMap topLexCat (topLexCat.cat.comp q mMap) T.n).toFun _ at hpc2
      rw [hqm] at hpc1 hpc2
      rw [← hpc1, ← hpc2]
      exact hm1
    have h2 : f.hom.toFun (Classical.choose (hqnt_os.1 ((prodMap topLexCat (powMap topLexCat q T.n) q).toFun x))).2 = f.hom.toFun x.2 :=
      (q52 f.hom.toFun _ _).1 (congrArg Prod.snd hc)
    let c := Classical.choose (hqnt_os.1 ((prodMap topLexCat (powMap topLexCat q T.n) q).toFun x))
    have ht1 : f.hom.toFun (A.theta.toFun c) =
        B.theta.toFun ((powMap topLexCat f.hom T.n).toFun c.1, f.hom.toFun c.2) :=
      congrFun (congrArg ContinuousMap.toFun f.pres_theta) c
    have ht2 : f.hom.toFun (A.theta.toFun x) =
        B.theta.toFun ((powMap topLexCat f.hom T.n).toFun x.1, f.hom.toFun x.2) :=
      congrFun (congrArg ContinuousMap.toFun f.pres_theta) x
    change f.hom.toFun (A.theta.toFun c) = f.hom.toFun (A.theta.toFun x)
    rw [ht1, ht2, h1, h2]
  let qTheta : ContinuousMap (topProd (powObj topLexCat Q T.n) Q) Q :=
    ⟨qThetaFun, q46 (prodMap topLexCat (powMap topLexCat q T.n) q) hqnt_quot qThetaFun
      (fun V hV => by
        have heq : (fun x => V (qThetaFun ((prodMap topLexCat (powMap topLexCat q T.n) q).toFun x))) =
            (fun x => V (q.toFun (A.theta.toFun x))) := funext fun x => by rw [hqTheta_comp x]
        rw [heq]
        exact A.theta.continuous _ (q.continuous V hV))⟩
  let qExtraFun : ∀ op : T.Op, (powObj topLexCat Q (T.arity op)).Carrier → Q.Carrier := fun op p =>
    q.toFun ((A.extra op).toFun (Classical.choose ((hqk_os (T.arity op)).1 p)))
  have hqExtra_comp : ∀ (op : T.Op) (x : (powObj topLexCat A.carrier (T.arity op)).Carrier),
      qExtraFun op ((powMap topLexCat q (T.arity op)).toFun x) = q.toFun ((A.extra op).toFun x) := by
    intro op x
    apply Quot.sound
    have hc := Classical.choose_spec ((hqk_os (T.arity op)).1 ((powMap topLexCat q (T.arity op)).toFun x))
    have h1 : (powMap topLexCat f.hom (T.arity op)).toFun (Classical.choose ((hqk_os (T.arity op)).1 ((powMap topLexCat q (T.arity op)).toFun x))) =
        (powMap topLexCat f.hom (T.arity op)).toFun x := by
      have hm1 := congrArg (powMap topLexCat mMap (T.arity op)).toFun hc
      have hpc1 := congrFun (congrArg ContinuousMap.toFun (q13 topLexCat q mMap (T.arity op)))
        (Classical.choose ((hqk_os (T.arity op)).1 ((powMap topLexCat q (T.arity op)).toFun x)))
      have hpc2 := congrFun (congrArg ContinuousMap.toFun (q13 topLexCat q mMap (T.arity op))) x
      change (powMap topLexCat mMap (T.arity op)).toFun ((powMap topLexCat q (T.arity op)).toFun _) =
        (powMap topLexCat (topLexCat.cat.comp q mMap) (T.arity op)).toFun _ at hpc1
      change (powMap topLexCat mMap (T.arity op)).toFun ((powMap topLexCat q (T.arity op)).toFun _) =
        (powMap topLexCat (topLexCat.cat.comp q mMap) (T.arity op)).toFun _ at hpc2
      rw [hqm] at hpc1 hpc2
      rw [← hpc1, ← hpc2]
      exact hm1
    have he1 := congrFun (congrArg ContinuousMap.toFun (f.pres_extra op)) (Classical.choose ((hqk_os (T.arity op)).1 ((powMap topLexCat q (T.arity op)).toFun x)))
    have he2 := congrFun (congrArg ContinuousMap.toFun (f.pres_extra op)) x
    change f.hom.toFun ((A.extra op).toFun _) = (B.extra op).toFun ((powMap topLexCat f.hom (T.arity op)).toFun _) at he1
    change f.hom.toFun ((A.extra op).toFun x) = (B.extra op).toFun ((powMap topLexCat f.hom (T.arity op)).toFun x) at he2
    change f.hom.toFun ((A.extra op).toFun _) = f.hom.toFun ((A.extra op).toFun x)
    rw [he1, he2, h1]
  let qExtra : ∀ op : T.Op, ContinuousMap (powObj topLexCat Q (T.arity op)) Q := fun op =>
    ⟨qExtraFun op, q46 (powMap topLexCat q (T.arity op)) (hqk_quot (T.arity op)) (qExtraFun op)
      (fun V hV => by
        have heq : (fun x => V (qExtraFun op ((powMap topLexCat q (T.arity op)).toFun x))) =
            (fun x => V (q.toFun ((A.extra op).toFun x))) := funext fun x => by rw [hqExtra_comp op x]
        rw [heq]
        exact (A.extra op).continuous _ (q.continuous V hV))⟩
  -- Assemble ProtoAlg on Q
  let QAlg : ProtoAlg topLexCat T :=
    { carrier := Q
      zero := qZero
      alpha := qAlpha
      theta := qTheta
      extra := qExtra
      alpha_diag := fun i => by
        apply q3
        funext y
        rcases hq_surj y with ⟨x, rfl⟩
        change qAlphaFun i (q.toFun x, q.toFun x) = q.toFun (A.zero.toFun PUnit.unit)
        have h1 := hqAlpha_comp i (x, x)
        dsimp only [prodMap, topLexCat, topSmallCat] at h1
        rw [h1, q37 A i x]
      theta_alpha := by
        apply q3
        funext p
        rcases p with ⟨p1, p2⟩
        rcases hq_surj p1 with ⟨x, rfl⟩
        rcases hq_surj p2 with ⟨y, rfl⟩
        change qThetaFun ((powLift topLexCat qAlpha).toFun (q.toFun x, q.toFun y), q.toFun y) = q.toFun x
        erw [q35]
        have hpa : q34 (fun i : Fin T.n => (qAlpha i).toFun (q.toFun x, q.toFun y)) =
            (powMap topLexCat q T.n).toFun (q34 (fun i : Fin T.n => (A.alpha i).toFun (x, y))) := by
          erw [q36]
          congr 1; funext i
          exact hqAlpha_comp i (x, y)
        rw [hpa]
        have ht : qThetaFun ((powMap topLexCat q T.n).toFun (q34 (fun i : Fin T.n => (A.alpha i).toFun (x, y))), q.toFun y) =
            q.toFun (A.theta.toFun (q34 (fun i : Fin T.n => (A.alpha i).toFun (x, y)), y)) :=
          hqTheta_comp (q34 (fun i : Fin T.n => (A.alpha i).toFun (x, y)), y)
        rw [ht, q38 A x y]
      extra_zero := fun op => by
        apply q3
        funext u
        cases u
        change qExtraFun op ((powLift topLexCat (fun _ => qZero)).toFun PUnit.unit) = q.toFun (A.zero.toFun PUnit.unit)
        erw [q35]
        have hpe : q34 (fun _ : Fin (T.arity op) => qZero.toFun PUnit.unit) =
            (powMap topLexCat q (T.arity op)).toFun ((powLift topLexCat (fun _ : Fin (T.arity op) => A.zero)).toFun PUnit.unit) := by
          erw [q35, q36]
          rfl
        rw [hpe, hqExtra_comp op]
        have hez : (A.extra op).toFun ((powLift topLexCat (fun _ : Fin (T.arity op) => A.zero)).toFun PUnit.unit) =
            A.zero.toFun PUnit.unit :=
          congrFun (congrArg ContinuousMap.toFun (A.extra_zero op)) PUnit.unit
        rw [hez] }
  let qHom : ProtoHom topLexCat T A QAlg :=
    { hom := q
      pres_zero := rfl
      pres_alpha := fun i => q3 (funext fun x => (hqAlpha_comp i x).symm)
      pres_theta := q3 (funext fun x => (hqTheta_comp x).symm)
      pres_extra := fun op => q3 (funext fun x => (hqExtra_comp op x).symm) }
  let mHom : ProtoHom topLexCat T QAlg B :=
    { hom := mMap
      pres_zero := by
        apply q3
        funext u
        cases u
        exact congrFun (congrArg ContinuousMap.toFun f.pres_zero) PUnit.unit
      pres_alpha := fun i => by
        apply q3
        funext p
        rcases hq2_os.1 p with ⟨x, rfl⟩
        have h1 := hqAlpha_comp i x
        have h2 := congrFun (congrArg ContinuousMap.toFun (f.pres_alpha i)) x
        dsimp only [QAlg, qAlpha, prodMap, topLexCat, topSmallCat] at h1 h2 ⊢
        rw [h1]
        exact h2
      pres_theta := by
        apply q3
        funext p
        rcases hqnt_os.1 p with ⟨x, rfl⟩
        have h1 := hqTheta_comp x
        have h2 := congrFun (congrArg ContinuousMap.toFun f.pres_theta) x
        dsimp only [QAlg, qTheta, prodMap, topLexCat, topSmallCat] at h1 h2 ⊢
        rw [h1]
        change f.hom.toFun (A.theta.toFun x) = _
        rw [h2]
        congr 2
        have hpc := congrFun (congrArg ContinuousMap.toFun (q13 topLexCat q mMap T.n)) x.1
        change (powMap topLexCat mMap T.n).toFun ((powMap topLexCat q T.n).toFun x.1) =
          (powMap topLexCat (topLexCat.cat.comp q mMap) T.n).toFun x.1 at hpc
        rw [hqm] at hpc
        exact hpc.symm
      pres_extra := fun op => by
        apply q3
        funext p
        rcases (hqk_os (T.arity op)).1 p with ⟨x, rfl⟩
        have h1 := hqExtra_comp op x
        have h2 := congrFun (congrArg ContinuousMap.toFun (f.pres_extra op)) x
        dsimp only [QAlg, qExtra, topLexCat, topSmallCat] at h1 h2 ⊢
        rw [h1]
        change f.hom.toFun ((A.extra op).toFun x) = _
        rw [h2]
        congr 1
        have hpc := congrFun (congrArg ContinuousMap.toFun (q13 topLexCat q mMap (T.arity op))) x
        change (powMap topLexCat mMap (T.arity op)).toFun ((powMap topLexCat q (T.arity op)).toFun x) =
          (powMap topLexCat (topLexCat.cat.comp q mMap) (T.arity op)).toFun x at hpc
        rw [hqm] at hpc
        exact hpc.symm }
  have hm_mono : IsMono (ModCat topLexCat T) mHom := by
    intro W u v huv
    apply q0
    apply q3
    funext w
    exact hm_inj _ _ (congrFun (congrArg (fun k => k.hom.toFun) huv) w)
  exact ⟨QAlg, qHom, mHom, q0 hqm, ⟨hq_surj, hq_open⟩, hm_mono⟩

/-- Part 3c: `Mod_T(Top)` is homological. -/
private theorem q54 (T : PointedProtoSig) :
    ∃ (ML : LexCat.{1, 0}), ML.cat = ModCat topLexCat T ∧ IsHomological ML :=
  q32 topLexCat T
    (fun f => IsSurjective f.toFun ∧ IsOpenMap f)
    (fun e g ⟨hs, ho⟩ =>
      let h := q43 e g hs ho
      ⟨h.2.1, h.2.2⟩)
    (fun e ⟨hs, ho⟩ => q47 e hs ho)
    (fun f => q53 f)

/-! ## Section 5: Part 4 — Non-Degenerate Witnesses -/

/-- Witness 4a: `Top` is not regular (4-point/3-point/2-point pullback failure of a quotient map). -/
private def q55 : TopSpace where
  Carrier := Fin 4
  -- Upsets of 0 < 1 and 2 < 3
  IsOpen := fun U => (U 0 → U 1) ∧ (U 2 → U 3)
  isOpen_univ := ⟨fun _ => trivial, fun _ => trivial⟩
  isOpen_inter := fun _ _ hU hV =>
    ⟨fun ⟨h1, h2⟩ => ⟨hU.1 h1, hV.1 h2⟩, fun ⟨h1, h2⟩ => ⟨hU.2 h1, hV.2 h2⟩⟩
  isOpen_sUnion := fun _ hS =>
    ⟨fun ⟨U, hSU, h0⟩ => ⟨U, hSU, (hS U hSU).1 h0⟩,
     fun ⟨U, hSU, h2⟩ => ⟨U, hSU, (hS U hSU).2 h2⟩⟩

private def q56 : TopSpace where
  Carrier := Fin 3
  -- Upsets of 0 < 1 < 2
  IsOpen := fun V => (V 0 → V 1) ∧ (V 1 → V 2)
  isOpen_univ := ⟨fun _ => trivial, fun _ => trivial⟩
  isOpen_inter := fun _ _ hU hV =>
    ⟨fun ⟨h1, h2⟩ => ⟨hU.1 h1, hV.1 h2⟩, fun ⟨h1, h2⟩ => ⟨hU.2 h1, hV.2 h2⟩⟩
  isOpen_sUnion := fun _ hS =>
    ⟨fun ⟨U, hSU, h0⟩ => ⟨U, hSU, (hS U hSU).1 h0⟩,
     fun ⟨U, hSU, h1⟩ => ⟨U, hSU, (hS U hSU).2 h1⟩⟩

private def q57 : TopSpace where
  Carrier := Fin 2
  -- Sierpinski space: 0 < 1 (i.e. V 0 → V 1)
  IsOpen := fun V => V 0 → V 1
  isOpen_univ := fun _ => trivial
  isOpen_inter := fun _ _ hU hV ⟨h1, h2⟩ => ⟨hU h1, hV h2⟩
  isOpen_sUnion := fun _ hS ⟨U, hSU, h0⟩ => ⟨U, hSU, hS U hSU h0⟩

private def q58 : Fin 4 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private def q59 : ContinuousMap q55 q56 where
  toFun := q58
  continuous := fun _ hV => ⟨hV.1, hV.2⟩

private def q60 : Fin 2 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2

private def q61 : ContinuousMap q57 q56 where
  toFun := q60
  continuous := fun _ hV h0 => hV.2 (hV.1 h0)

private theorem q62 :
    ∃ (A B C : TopSpace) (q : ContinuousMap A B) (g : ContinuousMap C B),
      IsQuotientMap q ∧ ¬ IsQuotientMap (topLexCat.pullback q g).snd := by
  refine ⟨q55, q56, q57, q59, q61, ?_, ?_⟩
  · refine ⟨?_, fun V => ⟨fun hV => ⟨hV.1, hV.2⟩, fun h => ⟨h.1, h.2⟩⟩⟩
    intro b
    match b with
    | ⟨0, _⟩ => exact ⟨(0 : Fin 4), rfl⟩
    | ⟨1, _⟩ => exact ⟨(1 : Fin 4), rfl⟩
    | ⟨2, _⟩ => exact ⟨(3 : Fin 4), rfl⟩
  · intro hq
    -- V = {0} is NOT open in q57, but its preimage in the pullback IS open!
    let V : Fin 2 → Prop := fun c => c = (0 : Fin 2)
    have hpre : (topLexCat.pullback q59 q61).obj.IsOpen (fun p => V p.1.2) := by
      rintro ⟨⟨a, c⟩, hEq⟩ hp
      have hp0 : c = (0 : Fin 2) := hp
      have hq0 : q58 a = (0 : Fin 3) := by
        change q58 a = q60 c at hEq
        rw [hp0] at hEq
        exact hEq
      have ha0 : a = (0 : Fin 4) := by
        rcases a with ⟨n, hn⟩
        match n, hn, hq0 with
        | 0, _, _ => rfl
        | 1, _, hq0 => exact Nat.noConfusion (congrArg Fin.val hq0)
        | 2, _, hq0 => exact Nat.noConfusion (congrArg Fin.val hq0)
        | 3, _, hq0 => exact Nat.noConfusion (congrArg Fin.val hq0)
      -- Witness open set W = {0, 1} × univ in q55 × q57
      let W1 : Fin 4 → Prop := fun x => x = (0 : Fin 4) ∨ x = (1 : Fin 4)
      have hW1 : q55.IsOpen W1 := ⟨fun _ => Or.inr rfl, fun h => by
        rcases h with h | h <;> exact absurd h (by decide)⟩
      refine ⟨fun q => W1 q.1, fun q hq => ⟨W1, fun _ => True, hW1, q57.isOpen_univ, hq, trivial, fun _ hr _ => hr⟩,
        Or.inl ha0, ?_⟩
      rintro ⟨⟨a', c'⟩, hyq⟩ hy
      rcases c' with ⟨m, hm⟩
      match m, hm, hyq with
      | 0, _, _ => rfl
      | 1, _, hyq =>
          change q58 a' = (2 : Fin 3) at hyq
          change a' = (0 : Fin 4) ∨ a' = (1 : Fin 4) at hy
          rcases hy with h0 | h1
          · rw [h0] at hyq; exact absurd (congrArg Fin.val hyq) (by decide)
          · rw [h1] at hyq; exact absurd (congrArg Fin.val hyq) (by decide)
    have hV_open : q57.IsOpen V := (hq.2 V).2 hpre
    have h01 : (1 : Fin 2) = 0 := hV_open rfl
    exact absurd h01 (by decide)

/-- Witness 4b: Non-protomodular topological monoid with a non-open quotient homomorphism. -/
private def q63 : TopSpace where
  Carrier := Bool × Bool
  IsOpen := fun U => ∀ a : Bool, U (a, false) → U (a, true)
  isOpen_univ := fun _ _ => trivial
  isOpen_inter := fun _ _ hU hV a ⟨h1, h2⟩ => ⟨hU a h1, hV a h2⟩
  isOpen_sUnion := fun _ hS a ⟨U, hSU, h0⟩ => ⟨U, hSU, hS U hSU a h0⟩

private def q64 : TopSpace where
  Carrier := Bool
  IsOpen := fun V => V false → V true
  isOpen_univ := fun _ => trivial
  isOpen_inter := fun _ _ hU hV ⟨h1, h2⟩ => ⟨hU h1, hV h2⟩
  isOpen_sUnion := fun _ hS ⟨U, hSU, h0⟩ => ⟨U, hSU, hS U hSU h0⟩

private def q65 : TopMonoid where
  space := q63
  one := (true, true)
  mul :=
    { toFun := fun p => (p.1.1 && p.2.1, p.1.2 && p.2.2)
      continuous := fun U hU p hp => by
        let U1 : Bool × Bool → Prop := fun x => x.1 = p.1.1 ∧ (p.1.2 = true → x.2 = true)
        let U2 : Bool × Bool → Prop := fun y => y.1 = p.2.1 ∧ (p.2.2 = true → y.2 = true)
        have hU1 : q63.IsOpen U1 := fun a ⟨ha, h⟩ => ⟨ha, fun _ => rfl⟩
        have hU2 : q63.IsOpen U2 := fun a ⟨ha, h⟩ => ⟨ha, fun _ => rfl⟩
        refine ⟨U1, U2, hU1, hU2, ⟨rfl, fun h => h⟩, ⟨rfl, fun h => h⟩, ?_⟩
        rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        dsimp only at hx1 hx2 hy1 hy2 hp ⊢
        rw [hx1, hy1]
        cases hp12 : p.1.2 <;> cases hp22 : p.2.2
        · rw [hp12, hp22] at hp; cases x2 <;> cases y2 <;> first | exact hp | exact hU _ hp
        · rw [hp12, hp22] at hp; cases x2 <;> cases y2 <;> first | exact hp | exact hU _ hp
        · rw [hp12, hp22] at hp; cases x2 <;> cases y2 <;> first | exact hp | exact hU _ hp
        · rw [hp12, hp22] at hp
          rw [hx2 hp12, hy2 hp22]
          exact hp }
  one_mul := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  mul_one := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private def q66 : TopMonoid where
  space := q64
  one := true
  mul :=
    { toFun := fun p => p.1 && p.2
      continuous := fun V hV p hp => by
        let U1 : Bool → Prop := fun x => p.1 = true → x = true
        let U2 : Bool → Prop := fun y => p.2 = true → y = true
        have hU1 : q64.IsOpen U1 := fun _ _ => rfl
        have hU2 : q64.IsOpen U2 := fun _ _ => rfl
        refine ⟨U1, U2, hU1, hU2, fun h => h, fun h => h, ?_⟩
        rintro ⟨x, y⟩ hx hy
        dsimp only at hx hy hp ⊢
        cases hp1 : p.1 <;> cases hp2 : p.2
        · rw [hp1, hp2] at hp; cases x <;> cases y <;> first | exact hp | exact hV hp
        · rw [hp1, hp2] at hp; cases x <;> cases y <;> first | exact hp | exact hV hp
        · rw [hp1, hp2] at hp; cases x <;> cases y <;> first | exact hp | exact hV hp
        · rw [hp1, hp2] at hp; rw [hx hp1, hy hp2]; exact hp }
  one_mul := fun x => by cases x <;> rfl
  mul_one := fun x => by cases x <;> rfl
  mul_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl

private def q67 : TopMonoidHom q65 q66 where
  map :=
    { toFun := fun p => p.1 && p.2
      continuous := fun V hV a h => by
        cases a
        · exact h
        · exact hV h }
  pres_one := rfl
  pres_mul := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private theorem q68 :
    ∃ (M N : TopMonoid) (f : TopMonoidHom M N),
      IsQuotientMap f.map ∧ ¬ IsOpenMap f.map := by
  refine ⟨q65, q66, q67, ?_, ?_⟩
  · refine ⟨?_, fun V => ⟨fun hV => q67.map.continuous V hV, fun hpre hf => hpre true hf⟩⟩
    intro b
    cases b
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, true), rfl⟩
  · intro hopen
    let U : Bool × Bool → Prop := fun p => p = (false, true)
    have hU : q63.IsOpen U := fun a h => by
      cases a <;> exact absurd h (by decide)
    have hImg := hopen U hU
    have hFalse : (∃ x, U x ∧ q67.map.toFun x = false) := ⟨(false, true), rfl, rfl⟩
    rcases hImg hFalse with ⟨x, hxU, hxt⟩
    rw [hxU] at hxt
    change false = true at hxt
    exact Bool.noConfusion hxt

/-- Witness 4c: Non-trivial `n = 1` and `n = 2` topological pointed protomodular algebras. -/
private def q69 (α : Type) : TopSpace where
  Carrier := α
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

private def q70 : PointedProtoSig where
  n := 1
  hn := Nat.le_refl 1
  Op := Empty
  arity := Empty.elim

private theorem q71 (α : Type) :
    ∀ (k : Nat) (U : (powObj topLexCat (q69 α) k).Carrier → Prop),
      (powObj topLexCat (q69 α) k).IsOpen U
  | 0, _ => trivial
  | k + 1, U => fun p hp =>
      ⟨fun x => x = p.1, fun y => y = p.2, trivial, q71 α k _, rfl, rfl,
        fun ⟨q1, q2⟩ hq1 hq2 => by
          dsimp only at hq1 hq2
          rw [hq1, hq2]
          exact hp⟩

private theorem q72 {X Y : TopSpace}
    (hX : ∀ U, X.IsOpen U) (hY : ∀ V, Y.IsOpen V)
    (W : (topProd X Y).Carrier → Prop) : (topProd X Y).IsOpen W :=
  fun p hp => ⟨fun x => x = p.1, fun y => y = p.2, hX _, hY _, rfl, rfl,
    fun ⟨q1, q2⟩ hq1 hq2 => by
      dsimp only at hq1 hq2
      rw [hq1, hq2]
      exact hp⟩

private def q73 : ProtoAlg topLexCat q70 where
  carrier := q69 Bool
  zero := ⟨fun _ => false, fun _ _ => trivial⟩
  alpha := fun _ => ⟨fun p => xor p.1 p.2, fun _ _ => q72 (fun _ => trivial) (fun _ => trivial) _⟩
  theta := ⟨fun p => xor p.1.1 p.2, fun _ _ => q72 (q71 Bool 1) (fun _ => trivial) _⟩
  extra := fun op => Empty.elim op
  alpha_diag := fun _ => q3 (funext fun x => by cases x <;> rfl)
  theta_alpha := q3 (funext fun ⟨x, y⟩ => by cases x <;> cases y <;> rfl)
  extra_zero := fun op => Empty.elim op

private def q74 : PointedProtoSig where
  n := 2
  hn := by decide
  Op := Empty
  arity := Empty.elim

private def q75 : ProtoAlg topLexCat q74 where
  carrier := q69 (Bool × Bool)
  zero := ⟨fun _ => (false, false), fun _ _ => trivial⟩
  alpha := fun i =>
    if i.1 = 0 then
      ⟨fun p => (xor p.1.1 p.2.1, false), fun _ _ => q72 (fun _ => trivial) (fun _ => trivial) _⟩
    else
      ⟨fun p => (false, xor p.1.2 p.2.2), fun _ _ => q72 (fun _ => trivial) (fun _ => trivial) _⟩
  theta := ⟨fun p => (xor p.1.1.1 p.2.1, xor p.1.2.1.2 p.2.2), fun _ _ =>
    q72 (q71 (Bool × Bool) 2) (fun _ => trivial) _⟩
  extra := fun op => Empty.elim op
  alpha_diag := fun i => q3 (funext fun ⟨a, b⟩ => by
    match i with
    | ⟨0, _⟩ => cases a <;> cases b <;> rfl
    | ⟨1, _⟩ => cases a <;> cases b <;> rfl)
  theta_alpha := q3 (funext fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl)
  extra_zero := fun op => Empty.elim op

end OMA.P_mo_251597

theorem OMA.solution : type_of% @OMA.S_mo_251597.main := by
  open OMA.S_mo_251597 OMA.P_mo_251597 in
  refine ⟨?_, ?_, ?_, q62, q68, ?_, ?_⟩
  · intro L T
    exact ⟨q25 L T, q20 L T, rfl, q28 L T⟩
  · intro L T E hE_pb hE_reg hfact
    exact q32 L T E hE_pb hE_reg hfact
  · intro T
    exact ⟨fun f hq => q42 f hq,
           fun e g hs ho => q43 e g hs ho,
           q54 T⟩
  · exact ⟨q70, q73, rfl, false, true, fun h => Bool.noConfusion h⟩
  · exact ⟨q74, q75, rfl, ((true, false), (false, false)), fun h => Bool.noConfusion (congrArg Prod.fst h)⟩
