import OMAStatements.S_mo_381683

namespace OMA.P_mo_381683

open OMA.S_mo_381683

/-! ## Section 1: Generic Free-Group Evaluation and Abelian Group Laws -/

private def evalFreeGrp {α G : Type} (z : G) (a : G → G → G) (n : G → G) (f : α → G) :
    FreeGrp α → G
  | .zero => z
  | .gen x => f x
  | .add x y => a (evalFreeGrp z a n f x) (evalFreeGrp z a n f y)
  | .neg x => n (evalFreeGrp z a n f x)

private lemma K0Cat.add_assoc {E : ExactEmbedding} (x y z : K0Cat E) :
    K0Cat.add (K0Cat.add x y) z = K0Cat.add x (K0Cat.add y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  exact Quot.sound (.add_assoc a b c)

private lemma K0Cat.add_comm {E : ExactEmbedding} (x y : K0Cat E) :
    K0Cat.add x y = K0Cat.add y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  exact Quot.sound (.add_comm a b)

private lemma K0Cat.zero_add {E : ExactEmbedding} (x : K0Cat E) :
    K0Cat.add (K0Cat.zero E) x = x := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (.zero_add a)

private lemma K0Cat.add_zero {E : ExactEmbedding} (x : K0Cat E) :
    K0Cat.add x (K0Cat.zero E) = x := by
  rw [K0Cat.add_comm, K0Cat.zero_add]

private lemma K0Cat.add_neg {E : ExactEmbedding} (x : K0Cat E) :
    K0Cat.add x (K0Cat.neg x) = K0Cat.zero E := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (.add_neg a)

private lemma K0Cat.neg_add {E : ExactEmbedding} (x : K0Cat E) :
    K0Cat.add (K0Cat.neg x) x = K0Cat.zero E := by
  rw [K0Cat.add_comm, K0Cat.add_neg]

private lemma K0Cat.eq_neg_of_add_eq_zero {E : ExactEmbedding} {x y : K0Cat E}
    (h : K0Cat.add x y = K0Cat.zero E) : x = K0Cat.neg y := by
  calc x = K0Cat.add x (K0Cat.zero E) := (K0Cat.add_zero x).symm
    _ = K0Cat.add x (K0Cat.add y (K0Cat.neg y)) := by rw [K0Cat.add_neg]
    _ = K0Cat.add (K0Cat.add x y) (K0Cat.neg y) := (K0Cat.add_assoc x y _).symm
    _ = K0Cat.add (K0Cat.zero E) (K0Cat.neg y) := by rw [h]
    _ = K0Cat.neg y := K0Cat.zero_add _

private lemma K0Cat.neg_zero {E : ExactEmbedding} :
    K0Cat.neg (K0Cat.zero E) = K0Cat.zero E :=
  (K0Cat.eq_neg_of_add_eq_zero (K0Cat.zero_add (K0Cat.zero E))).symm

private lemma K0Cat.neg_add_distrib {E : ExactEmbedding} (x y : K0Cat E) :
    K0Cat.neg (K0Cat.add x y) = K0Cat.add (K0Cat.neg x) (K0Cat.neg y) := by
  symm
  apply K0Cat.eq_neg_of_add_eq_zero
  calc K0Cat.add (K0Cat.add (K0Cat.neg x) (K0Cat.neg y)) (K0Cat.add x y)
      = K0Cat.add (K0Cat.neg x) (K0Cat.add (K0Cat.neg y) (K0Cat.add y x)) := by
          rw [K0Cat.add_assoc, K0Cat.add_comm x y]
    _ = K0Cat.add (K0Cat.neg x) (K0Cat.add (K0Cat.add (K0Cat.neg y) y) x) := by
          rw [K0Cat.add_assoc]
    _ = K0Cat.add (K0Cat.neg x) x := by rw [K0Cat.neg_add, K0Cat.zero_add]
    _ = K0Cat.zero E := K0Cat.neg_add x

private lemma K0Cat.ofObj_ses {E : ExactEmbedding} {X Y Z : ObjC E} (h : E.IsSES X.val Y.val Z.val) :
    K0Cat.ofObj E Y = K0Cat.add (K0Cat.ofObj E X) (K0Cat.ofObj E Z) :=
  Quot.sound (.ses X Y Z h)

private lemma K0Cat.ofObj_zero {E : ExactEmbedding} :
    K0Cat.ofObj E ⟨E.zeroObj, E.inC_zero⟩ = K0Cat.zero E := by
  have h := K0Cat.ofObj_ses (E := E)
    (X := ⟨E.zeroObj, E.inC_zero⟩) (Y := ⟨E.zeroObj, E.inC_zero⟩) (Z := ⟨E.zeroObj, E.inC_zero⟩)
    (E.ses_id_left E.zeroObj)
  let z := K0Cat.ofObj E ⟨E.zeroObj, E.inC_zero⟩
  calc z = K0Cat.add z (K0Cat.zero E) := (K0Cat.add_zero z).symm
    _ = K0Cat.add z (K0Cat.add z (K0Cat.neg z)) := by rw [K0Cat.add_neg]
    _ = K0Cat.add (K0Cat.add z z) (K0Cat.neg z) := (K0Cat.add_assoc z z _).symm
    _ = K0Cat.add z (K0Cat.neg z) := by rw [← h]
    _ = K0Cat.zero E := K0Cat.add_neg z

private def K0Cat.lift {E : ExactEmbedding} {G : Type}
    (z : G) (a : G → G → G) (n : G → G)
    (hassoc : ∀ x y w, a (a x y) w = a x (a y w))
    (hcomm : ∀ x y, a x y = a y x)
    (hzero : ∀ x, a z x = x)
    (hneg : ∀ x, a x (n x) = z)
    (f : ObjC E → G)
    (hses : ∀ X Y Z : ObjC E, E.IsSES X.val Y.val Z.val → f Y = a (f X) (f Z)) :
    K0Cat E → G :=
  Quot.lift (evalFreeGrp z a n f) (by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cong_add _ _ ih₁ ih₂ => simp only [evalFreeGrp, ih₁, ih₂]
    | cong_neg _ ih => simp only [evalFreeGrp, ih]
    | add_assoc u v w => exact hassoc _ _ _
    | add_comm u v => exact hcomm _ _
    | zero_add u => exact hzero _
    | add_neg u => exact hneg _
    | ses X Y Z hs => exact hses X Y Z hs)

private lemma K0Wald.add_assoc {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (x y z : K0Wald E Acyc) :
    K0Wald.add (K0Wald.add x y) z = K0Wald.add x (K0Wald.add y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  exact Quot.sound (.add_assoc a b c)

private lemma K0Wald.add_comm {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (x y : K0Wald E Acyc) :
    K0Wald.add x y = K0Wald.add y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  exact Quot.sound (.add_comm a b)

private lemma K0Wald.zero_add {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (x : K0Wald E Acyc) :
    K0Wald.add (K0Wald.zero E Acyc) x = x := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (.zero_add a)

private lemma K0Wald.add_zero {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (x : K0Wald E Acyc) :
    K0Wald.add x (K0Wald.zero E Acyc) = x := by
  rw [K0Wald.add_comm, K0Wald.zero_add]

private lemma K0Wald.add_neg {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (x : K0Wald E Acyc) :
    K0Wald.add x (K0Wald.neg x) = K0Wald.zero E Acyc := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (.add_neg a)

private lemma K0Wald.neg_add {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (x : K0Wald E Acyc) :
    K0Wald.add (K0Wald.neg x) x = K0Wald.zero E Acyc := by
  rw [K0Wald.add_comm, K0Wald.add_neg]

private lemma K0Wald.eq_neg_of_add_eq_zero {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    {x y : K0Wald E Acyc} (h : K0Wald.add x y = K0Wald.zero E Acyc) : x = K0Wald.neg y := by
  calc x = K0Wald.add x (K0Wald.zero E Acyc) := (K0Wald.add_zero x).symm
    _ = K0Wald.add x (K0Wald.add y (K0Wald.neg y)) := by rw [K0Wald.add_neg]
    _ = K0Wald.add (K0Wald.add x y) (K0Wald.neg y) := (K0Wald.add_assoc x y _).symm
    _ = K0Wald.add (K0Wald.zero E Acyc) (K0Wald.neg y) := by rw [h]
    _ = K0Wald.neg y := K0Wald.zero_add _

private lemma K0Wald.neg_neg {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (x : K0Wald E Acyc) : K0Wald.neg (K0Wald.neg x) = x :=
  (K0Wald.eq_neg_of_add_eq_zero (K0Wald.add_neg x)).symm

private lemma K0Wald.neg_zero {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop} :
    K0Wald.neg (K0Wald.zero E Acyc) = K0Wald.zero E Acyc :=
  (K0Wald.eq_neg_of_add_eq_zero (K0Wald.zero_add (K0Wald.zero E Acyc))).symm

private lemma K0Wald.neg_add_distrib {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (x y : K0Wald E Acyc) :
    K0Wald.neg (K0Wald.add x y) = K0Wald.add (K0Wald.neg x) (K0Wald.neg y) := by
  symm
  apply K0Wald.eq_neg_of_add_eq_zero
  calc K0Wald.add (K0Wald.add (K0Wald.neg x) (K0Wald.neg y)) (K0Wald.add x y)
      = K0Wald.add (K0Wald.neg x) (K0Wald.add (K0Wald.neg y) (K0Wald.add y x)) := by
          rw [K0Wald.add_assoc, K0Wald.add_comm x y]
    _ = K0Wald.add (K0Wald.neg x) (K0Wald.add (K0Wald.add (K0Wald.neg y) y) x) := by
          rw [K0Wald.add_assoc]
    _ = K0Wald.add (K0Wald.neg x) x := by rw [K0Wald.neg_add, K0Wald.zero_add]
    _ = K0Wald.zero E Acyc := K0Wald.neg_add x

private def K0Wald.lift {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop} {G : Type}
    (z : G) (a : G → G → G) (n : G → G)
    (hassoc : ∀ x y w, a (a x y) w = a x (a y w))
    (hcomm : ∀ x y, a x y = a y x)
    (hzero : ∀ x, a z x = x)
    (hneg : ∀ x, a x (n x) = z)
    (f : BoundedComplex E → G)
    (hdeg : ∀ X Y Z : BoundedComplex E, IsDegSES E X Y Z → f Y = a (f X) (f Z))
    (hpad : ∀ C : BoundedComplex E, f (padZero E C) = f C)
    (hacyc : ∀ C : BoundedComplex E, Acyc C → f C = z) :
    K0Wald E Acyc → G :=
  Quot.lift (evalFreeGrp z a n f) (by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cong_add _ _ ih₁ ih₂ => simp only [evalFreeGrp, ih₁, ih₂]
    | cong_neg _ ih => simp only [evalFreeGrp, ih]
    | add_assoc u v w => exact hassoc _ _ _
    | add_comm u v => exact hcomm _ _
    | zero_add u => exact hzero _
    | add_neg u => exact hneg _
    | deg_ses X Y Z hs => exact hdeg X Y Z hs
    | pad_zero C => exact hpad C
    | acyc C hc => exact hacyc C hc)

private def K0Fib.neg {E : ExactEmbedding} : K0Fib E → K0Fib E :=
  Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ h => Quot.sound (.cong_neg h))

private def K0Fib.lift {E : ExactEmbedding} {G : Type}
    (z : G) (a : G → G → G) (n : G → G)
    (hassoc : ∀ x y w, a (a x y) w = a x (a y w))
    (hcomm : ∀ x y, a x y = a y x)
    (hzero : ∀ x, a z x = x)
    (hneg : ∀ x, a x (n x) = z)
    (f : Q1AcyclicComplex E → G)
    (hdeg : ∀ X Y Z : Q1AcyclicComplex E, IsDegSES E X.val Y.val Z.val → f Y = a (f X) (f Z))
    (hacyc : ∀ C : Q1AcyclicComplex E, IsQ2Acyclic E C.val → f C = z) :
    K0Fib E → G :=
  Quot.lift (evalFreeGrp z a n f) (by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cong_add _ _ ih₁ ih₂ => simp only [evalFreeGrp, ih₁, ih₂]
    | cong_neg _ ih => simp only [evalFreeGrp, ih]
    | add_assoc u v w => exact hassoc _ _ _
    | add_comm u v => exact hcomm _ _
    | zero_add u => exact hzero _
    | add_neg u => exact hneg _
    | deg_ses X Y Z hs => exact hdeg X Y Z hs
    | acyc C hc => exact hacyc C hc)

/-! ## Section 2: Clause 1 — `q_2 ⊆ q_1` and Gillet–Waldhausen Isomorphism -/

private lemma q2_imp_q1 (E : ExactEmbedding) (C : BoundedComplex E) :
    IsQ2Acyclic E C → IsQ1Acyclic E C :=
  fun ⟨Z, h0, h1, _, hses⟩ => ⟨Z, h0, h1, fun _ => trivial, hses⟩

private lemma eulerPrefix_succ (E : ExactEmbedding) (C : BoundedComplex E) (k : Nat)
    (hk : k + 1 ≤ C.len + 1) :
    eulerPrefix E C (k + 1) hk =
      if k % 2 = 0 then K0Cat.add (eulerPrefix E C k (Nat.le_of_succ_le hk)) (K0Cat.ofObj E (C.obj ⟨k, hk⟩))
      else K0Cat.add (eulerPrefix E C k (Nat.le_of_succ_le hk)) (K0Cat.neg (K0Cat.ofObj E (C.obj ⟨k, hk⟩))) :=
  rfl

private lemma eulerChar_deg_ses (E : ExactEmbedding) (X Y Z : BoundedComplex E)
    (h : IsDegSES E X Y Z) :
    eulerChar E Y = K0Cat.add (eulerChar E X) (eulerChar E Z) := by
  rcases X with ⟨nX, oX⟩
  rcases Y with ⟨nY, oY⟩
  rcases Z with ⟨nZ, oZ⟩
  rcases h with ⟨hXY, hYZ, hses⟩
  dsimp only at hXY hYZ hses
  subst hXY
  subst hYZ
  suffices ∀ (k : Nat) (hk : k ≤ nX + 1),
      eulerPrefix E ⟨nX, oY⟩ k hk =
        K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk) (eulerPrefix E ⟨nX, oZ⟩ k hk) by
    exact this (nX + 1) (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
      intro _
      exact (K0Cat.zero_add (K0Cat.zero E)).symm
  | succ k ih =>
      intro hk
      have hk' : k ≤ nX + 1 := Nat.le_of_succ_le hk
      have hprev := ih hk'
      have hs : K0Cat.ofObj E (oY ⟨k, hk⟩) =
          K0Cat.add (K0Cat.ofObj E (oX ⟨k, hk⟩)) (K0Cat.ofObj E (oZ ⟨k, hk⟩)) :=
        K0Cat.ofObj_ses (hses ⟨k, hk⟩)
      rw [eulerPrefix_succ, eulerPrefix_succ, eulerPrefix_succ]
      split
      · rw [hprev, hs]
        calc K0Cat.add (K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk') (eulerPrefix E ⟨nX, oZ⟩ k hk'))
              (K0Cat.add (K0Cat.ofObj E (oX ⟨k, hk⟩)) (K0Cat.ofObj E (oZ ⟨k, hk⟩)))
            = K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk')
                (K0Cat.add (eulerPrefix E ⟨nX, oZ⟩ k hk')
                  (K0Cat.add (K0Cat.ofObj E (oX ⟨k, hk⟩)) (K0Cat.ofObj E (oZ ⟨k, hk⟩)))) :=
                K0Cat.add_assoc _ _ _
          _ = K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk')
                (K0Cat.add (K0Cat.ofObj E (oX ⟨k, hk⟩))
                  (K0Cat.add (eulerPrefix E ⟨nX, oZ⟩ k hk') (K0Cat.ofObj E (oZ ⟨k, hk⟩)))) := by
                rw [← K0Cat.add_assoc (eulerPrefix E ⟨nX, oZ⟩ k hk'),
                    K0Cat.add_comm (eulerPrefix E ⟨nX, oZ⟩ k hk'),
                    K0Cat.add_assoc]
          _ = K0Cat.add (K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk') (K0Cat.ofObj E (oX ⟨k, hk⟩)))
                (K0Cat.add (eulerPrefix E ⟨nX, oZ⟩ k hk') (K0Cat.ofObj E (oZ ⟨k, hk⟩))) :=
                (K0Cat.add_assoc _ _ _).symm
      · rw [hprev, hs, K0Cat.neg_add_distrib]
        calc K0Cat.add (K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk') (eulerPrefix E ⟨nX, oZ⟩ k hk'))
              (K0Cat.add (K0Cat.neg (K0Cat.ofObj E (oX ⟨k, hk⟩)))
                (K0Cat.neg (K0Cat.ofObj E (oZ ⟨k, hk⟩))))
            = K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk')
                (K0Cat.add (eulerPrefix E ⟨nX, oZ⟩ k hk')
                  (K0Cat.add (K0Cat.neg (K0Cat.ofObj E (oX ⟨k, hk⟩)))
                    (K0Cat.neg (K0Cat.ofObj E (oZ ⟨k, hk⟩))))) :=
                K0Cat.add_assoc _ _ _
          _ = K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk')
                (K0Cat.add (K0Cat.neg (K0Cat.ofObj E (oX ⟨k, hk⟩)))
                  (K0Cat.add (eulerPrefix E ⟨nX, oZ⟩ k hk')
                    (K0Cat.neg (K0Cat.ofObj E (oZ ⟨k, hk⟩))))) := by
                rw [← K0Cat.add_assoc (eulerPrefix E ⟨nX, oZ⟩ k hk'),
                    K0Cat.add_comm (eulerPrefix E ⟨nX, oZ⟩ k hk'),
                    K0Cat.add_assoc]
          _ = K0Cat.add (K0Cat.add (eulerPrefix E ⟨nX, oX⟩ k hk')
                  (K0Cat.neg (K0Cat.ofObj E (oX ⟨k, hk⟩))))
                (K0Cat.add (eulerPrefix E ⟨nX, oZ⟩ k hk')
                  (K0Cat.neg (K0Cat.ofObj E (oZ ⟨k, hk⟩)))) :=
                (K0Cat.add_assoc _ _ _).symm

private lemma eulerPrefix_padZero (E : ExactEmbedding) (C : BoundedComplex E) :
    ∀ (k : Nat) (hk : k ≤ C.len + 1) (hk' : k ≤ (padZero E C).len + 1),
      eulerPrefix E (padZero E C) k hk' = eulerPrefix E C k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro hk hk'
      rw [eulerPrefix_succ, eulerPrefix_succ]
      rw [ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hk')]
      have hobj : (padZero E C).obj ⟨k, hk'⟩ = C.obj ⟨k, hk⟩ := by
        dsimp only [padZero]
        exact dif_pos hk
      rw [hobj]

private lemma eulerChar_padZero (E : ExactEmbedding) (C : BoundedComplex E) :
    eulerChar E (padZero E C) = eulerChar E C := by
  change eulerPrefix E (padZero E C) ((C.len + 1) + 1) (Nat.le_refl _) =
    eulerPrefix E C (C.len + 1) (Nat.le_refl _)
  rw [eulerPrefix_succ E (padZero E C) (C.len + 1) (Nat.le_refl _)]
  rw [eulerPrefix_padZero E C (C.len + 1) (Nat.le_refl _) (Nat.le_succ _)]
  have hobj : (padZero E C).obj ⟨C.len + 1, Nat.le_refl _⟩ = ⟨E.zeroObj, E.inC_zero⟩ := by
    dsimp only [padZero]
    exact dif_neg (Nat.lt_irrefl _)
  rw [hobj, K0Cat.ofObj_zero, K0Cat.neg_zero]
  split <;> exact K0Cat.add_zero _

private lemma eulerChar_q2Acyclic (E : ExactEmbedding) (C : BoundedComplex E)
    (h : IsQ2Acyclic E C) : eulerChar E C = K0Cat.zero E := by
  rcases h with ⟨Z, h0, h1, hinC, hses⟩
  have htel : ∀ (k : Nat) (hk : k ≤ C.len + 1),
      eulerPrefix E C k hk =
        if k % 2 = 0 then K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk⟩, hinC _⟩)
        else K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk⟩, hinC _⟩ := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [eulerPrefix, Nat.zero_mod, ite_true]
        have hZ0 : (⟨Z ⟨0, Nat.zero_lt_succ _⟩, hinC _⟩ : ObjC E) = ⟨E.zeroObj, E.inC_zero⟩ :=
          Subtype.ext h0
        rw [hZ0, K0Cat.ofObj_zero, K0Cat.neg_zero]
    | succ k ih =>
        intro hk
        have hk' : k ≤ C.len + 1 := Nat.le_of_succ_le hk
        have hprev := ih hk'
        have hs : K0Cat.ofObj E (C.obj ⟨k, hk⟩) =
            K0Cat.add
              (K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩)
              (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩) :=
          K0Cat.ofObj_ses (hses ⟨k, hk⟩)
        rw [eulerPrefix_succ]
        by_cases hpar : k % 2 = 0
        · have hpar1 : ¬ ((k + 1) % 2 = 0) := by omega
          simp only [hpar, ite_true, hpar1, ite_false]
          rw [hprev, hs]
          simp only [hpar, ite_true]
          calc K0Cat.add (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩))
                (K0Cat.add (K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩)
                  (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩))
              = K0Cat.add (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩))
                  (K0Cat.add (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩)
                    (K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩)) := by
                  rw [K0Cat.add_comm (K0Cat.ofObj E ⟨Z ⟨k + 1, _⟩, _⟩)]
            _ = K0Cat.add
                  (K0Cat.add (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩))
                    (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩))
                  (K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩) :=
                  (K0Cat.add_assoc _ _ _).symm
            _ = K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩ := by
                  rw [K0Cat.neg_add, K0Cat.zero_add]
        · have hpar1 : (k + 1) % 2 = 0 := by omega
          simp only [hpar, ite_false, hpar1, ite_true]
          rw [hprev, hs, K0Cat.neg_add_distrib]
          simp only [hpar, ite_false]
          calc K0Cat.add (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩)
                (K0Cat.add (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩))
                  (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩)))
              = K0Cat.add (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩)
                  (K0Cat.add (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩))
                    (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩))) := by
                  rw [K0Cat.add_comm (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k + 1, _⟩, _⟩))]
            _ = K0Cat.add
                  (K0Cat.add (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩)
                    (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k, Nat.lt_succ_of_le hk'⟩, hinC _⟩)))
                  (K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩)) :=
                  (K0Cat.add_assoc _ _ _).symm
            _ = K0Cat.neg (K0Cat.ofObj E ⟨Z ⟨k + 1, Nat.succ_lt_succ hk⟩, hinC _⟩) := by
                  rw [K0Cat.add_neg, K0Cat.zero_add]
  rw [eulerChar, htel (C.len + 1) (Nat.le_refl _)]
  have hZ1 : (⟨Z ⟨C.len + 1, Nat.lt_succ_self _⟩, hinC _⟩ : ObjC E) = ⟨E.zeroObj, E.inC_zero⟩ :=
    Subtype.ext h1
  rw [hZ1, K0Cat.ofObj_zero, K0Cat.neg_zero]
  split <;> rfl

private def eulerMap (E : ExactEmbedding) : K0Q2 E → K0Cat E :=
  K0Wald.lift (K0Cat.zero E) K0Cat.add K0Cat.neg
    K0Cat.add_assoc K0Cat.add_comm K0Cat.zero_add K0Cat.add_neg
    (eulerChar E) (eulerChar_deg_ses E) (eulerChar_padZero E) (eulerChar_q2Acyclic E)

private lemma eulerMap_add (E : ExactEmbedding) (x y : K0Q2 E) :
    eulerMap E (K0Wald.add x y) = K0Cat.add (eulerMap E x) (eulerMap E y) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  rfl

private lemma eulerMap_neg (E : ExactEmbedding) (x : K0Q2 E) :
    eulerMap E (K0Wald.neg x) = K0Cat.neg (eulerMap E x) := by
  induction x using Quot.ind with | _ u =>
  rfl

private def singleMap (E : ExactEmbedding) : K0Cat E → K0Q2 E :=
  K0Cat.lift (K0Wald.zero E (IsQ2Acyclic E)) K0Wald.add K0Wald.neg
    K0Wald.add_assoc K0Wald.add_comm K0Wald.zero_add K0Wald.add_neg
    (fun X => K0Wald.ofComplex (singleComplex E X))
    (fun X Y Z h => Quot.sound (.deg_ses (singleComplex E X) (singleComplex E Y) (singleComplex E Z)
      ⟨rfl, rfl, fun _ => h⟩))

private lemma singleMap_add (E : ExactEmbedding) (x y : K0Cat E) :
    singleMap E (K0Cat.add x y) = K0Wald.add (singleMap E x) (singleMap E y) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  rfl

private lemma singleMap_neg (E : ExactEmbedding) (x : K0Cat E) :
    singleMap E (K0Cat.neg x) = K0Wald.neg (singleMap E x) := by
  induction x using Quot.ind with | _ u =>
  rfl

private def shiftComplex (E : ExactEmbedding) (k : Nat) (X : ObjC E) : BoundedComplex E where
  len := k
  obj := fun i => if i.val = k then X else ⟨E.zeroObj, E.inC_zero⟩

private def coneComplex (E : ExactEmbedding) (k : Nat) (X : ObjC E) : BoundedComplex E where
  len := k + 1
  obj := fun i => if i.val = k ∨ i.val = k + 1 then X else ⟨E.zeroObj, E.inC_zero⟩

private lemma coneComplex_q2Acyclic (E : ExactEmbedding) (k : Nat) (X : ObjC E) :
    IsQ2Acyclic E (coneComplex E k X) := by
  refine ⟨fun j => if j.val = k + 1 then X.val else E.zeroObj, ?_, ?_, ?_, ?_⟩
  · exact if_neg (Nat.zero_ne_add_one k)
  · change (if k + 1 + 1 = k + 1 then X.val else E.zeroObj) = E.zeroObj
    exact if_neg (Nat.ne_of_gt (Nat.lt_succ_self (k + 1)))
  · intro j
    dsimp only
    by_cases hj : j.val = k + 1
    · rw [if_pos hj]; exact X.property
    · rw [if_neg hj]; exact E.inC_zero
  · intro i
    dsimp only [coneComplex]
    by_cases hi1 : i.val = k
    · rw [if_pos (by omega : i.val + 1 = k + 1), if_pos (Or.inl hi1), if_neg (by omega : i.val ≠ k + 1)]
      exact E.ses_id_left X.val
    · by_cases hi2 : i.val = k + 1
      · rw [if_neg (by omega : i.val + 1 ≠ k + 1), if_pos (Or.inr hi2), if_pos hi2]
        exact E.ses_id_right X.val
      · rw [if_neg (by omega : i.val + 1 ≠ k + 1), if_neg (by intro h; cases h <;> contradiction),
            if_neg hi2]
        exact E.ses_id_left E.zeroObj

private lemma shiftComplex_succ (E : ExactEmbedding) (k : Nat) (X : ObjC E) :
    K0Wald.ofComplex (Acyc := IsQ2Acyclic E) (shiftComplex E (k + 1) X) =
      K0Wald.neg (K0Wald.ofComplex (Acyc := IsQ2Acyclic E) (shiftComplex E k X)) := by
  apply K0Wald.eq_neg_of_add_eq_zero
  have hses : IsDegSES E (shiftComplex E (k + 1) X) (coneComplex E k X)
      (padZero E (shiftComplex E k X)) := by
    refine ⟨rfl, rfl, fun i => ?_⟩
    have hi_lt : i.val < k + 2 := i.isLt
    dsimp only [shiftComplex, coneComplex, padZero]
    by_cases hi1 : i.val = k
    · rw [if_neg (by omega : i.val ≠ k + 1), if_pos (Or.inl hi1), dif_pos (by omega : i.val < k + 1),
          if_pos hi1]
      exact E.ses_id_right X.val
    · by_cases hi2 : i.val = k + 1
      · rw [if_pos hi2, if_pos (Or.inr hi2), dif_neg (by omega : ¬ (i.val < k + 1))]
        exact E.ses_id_left X.val
      · rw [if_neg hi2, if_neg (by intro h; cases h <;> contradiction),
            dif_pos (by omega : i.val < k + 1), if_neg hi1]
        exact E.ses_id_left E.zeroObj
  have h1 : K0Wald.ofComplex (Acyc := IsQ2Acyclic E) (coneComplex E k X) =
      K0Wald.add (K0Wald.ofComplex (shiftComplex E (k + 1) X))
        (K0Wald.ofComplex (padZero E (shiftComplex E k X))) :=
    Quot.sound (.deg_ses _ _ _ hses)
  have h2 : K0Wald.ofComplex (Acyc := IsQ2Acyclic E) (coneComplex E k X) =
      K0Wald.zero E (IsQ2Acyclic E) :=
    Quot.sound (.acyc _ (coneComplex_q2Acyclic E k X))
  have h3 : K0Wald.ofComplex (Acyc := IsQ2Acyclic E) (padZero E (shiftComplex E k X)) =
      K0Wald.ofComplex (shiftComplex E k X) :=
    Quot.sound (.pad_zero _)
  rw [h3] at h1
  exact h1.symm.trans h2

private lemma shiftComplex_eq (E : ExactEmbedding) (k : Nat) (X : ObjC E) :
    K0Wald.ofComplex (Acyc := IsQ2Acyclic E) (shiftComplex E k X) =
      if k % 2 = 0 then K0Wald.ofComplex (singleComplex E X)
      else K0Wald.neg (K0Wald.ofComplex (singleComplex E X)) := by
  induction k with
  | zero =>
      simp only [Nat.zero_mod, ite_true]
      congr 1
      dsimp only [shiftComplex, singleComplex]
      congr 1
      funext i
      have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
      exact if_pos hi
  | succ k ih =>
      rw [shiftComplex_succ, ih]
      by_cases hpar : k % 2 = 0
      · have hpar1 : ¬ ((k + 1) % 2 = 0) := by omega
        simp only [hpar, ite_true, hpar1, ite_false]
      · have hpar1 : (k + 1) % 2 = 0 := by omega
        simp only [hpar, ite_false, hpar1, ite_true, K0Wald.neg_neg]

private lemma singleMap_eulerChar (E : ExactEmbedding) (C : BoundedComplex E) :
    singleMap E (eulerChar E C) = K0Wald.ofComplex C := by
  rcases C with ⟨n, o⟩
  induction n with
  | zero =>
      have hC : (⟨0, o⟩ : BoundedComplex E) = singleComplex E (o ⟨0, Nat.zero_lt_succ 0⟩) := by
        dsimp only [singleComplex]
        congr 1
        funext i
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        rw [hi]
      have he : eulerChar E ⟨0, o⟩ = K0Cat.ofObj E (o ⟨0, Nat.zero_lt_succ 0⟩) := by
        simp only [eulerChar, eulerPrefix, Nat.zero_mod, ite_true, K0Cat.zero_add]
      rw [he, hC]
      rfl
  | succ n ih =>
      let Cinit : BoundedComplex E := ⟨n, fun i => o ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
      have hses : IsDegSES E (shiftComplex E (n + 1) (o ⟨n + 1, Nat.lt_succ_self _⟩))
          ⟨n + 1, o⟩ (padZero E Cinit) := by
        refine ⟨rfl, rfl, fun i => ?_⟩
        have hi_lt : i.val < n + 2 := i.isLt
        dsimp only [shiftComplex, padZero, Cinit]
        by_cases hi : i.val = n + 1
        · have hfin : i = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext hi
          rw [if_pos hi, dif_neg (by omega : ¬ (i.val < n + 1)), hfin]
          exact E.ses_id_left _
        · rw [if_neg hi, dif_pos (by omega : i.val < n + 1)]
          exact E.ses_id_right _
      have hdeg : K0Wald.ofComplex (Acyc := IsQ2Acyclic E) ⟨n + 1, o⟩ =
          K0Wald.add
            (K0Wald.ofComplex (shiftComplex E (n + 1) (o ⟨n + 1, Nat.lt_succ_self _⟩)))
            (K0Wald.ofComplex (padZero E Cinit)) :=
        Quot.sound (.deg_ses _ _ _ hses)
      have hpad : K0Wald.ofComplex (Acyc := IsQ2Acyclic E) (padZero E Cinit) =
          K0Wald.ofComplex Cinit :=
        Quot.sound (.pad_zero Cinit)
      have hpref : ∀ (k : Nat) (hk : k ≤ n + 1),
          eulerPrefix E ⟨n + 1, o⟩ k (Nat.le_trans hk (Nat.le_succ _)) = eulerPrefix E Cinit k hk := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
            intro hk
            rw [eulerPrefix_succ, eulerPrefix_succ, ihk (Nat.le_of_succ_le hk)]
      have heul : eulerChar E ⟨n + 1, o⟩ =
          if (n + 1) % 2 = 0 then
            K0Cat.add (eulerChar E Cinit) (K0Cat.ofObj E (o ⟨n + 1, Nat.lt_succ_self _⟩))
          else
            K0Cat.add (eulerChar E Cinit) (K0Cat.neg (K0Cat.ofObj E (o ⟨n + 1, Nat.lt_succ_self _⟩))) := by
        unfold eulerChar
        rw [eulerPrefix_succ E ⟨n + 1, o⟩ (n + 1) (Nat.le_refl _)]
        rw [hpref (n + 1) (Nat.le_refl _)]
      rw [hdeg, hpad, ← ih (fun i => o ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
          shiftComplex_eq, heul]
      by_cases hpar : (n + 1) % 2 = 0
      · simp only [hpar, ite_true]
        rw [singleMap_add, K0Wald.add_comm]
        rfl
      · simp only [hpar, ite_false]
        rw [singleMap_add, singleMap_neg, K0Wald.add_comm]
        rfl

private def gilletWaldhausen (E : ExactEmbedding) : K0Q2 E ≃ K0Cat E where
  toFun := eulerMap E
  invFun := singleMap E
  left_inv x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | gen C => exact singleMap_eulerChar E C
    | add u v ihu ihv =>
        change singleMap E (K0Cat.add (eulerMap E (Quot.mk _ u)) (eulerMap E (Quot.mk _ v))) =
          K0Wald.add (Quot.mk _ u) (Quot.mk _ v)
        rw [singleMap_add]
        exact congrArg₂ K0Wald.add ihu ihv
    | neg u ihu =>
        change singleMap E (K0Cat.neg (eulerMap E (Quot.mk _ u))) = K0Wald.neg (Quot.mk _ u)
        rw [singleMap_neg]
        exact congrArg K0Wald.neg ihu
  right_inv x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | gen X =>
        change eulerChar E (singleComplex E X) = K0Cat.ofObj E X
        simp only [eulerChar, eulerPrefix, singleComplex, Nat.zero_mod, ite_true, K0Cat.zero_add]
    | add u v ihu ihv =>
        change eulerMap E (K0Wald.add (singleMap E (Quot.mk _ u)) (singleMap E (Quot.mk _ v))) =
          K0Cat.add (Quot.mk _ u) (Quot.mk _ v)
        rw [eulerMap_add]
        exact congrArg₂ K0Cat.add ihu ihv
    | neg u ihu =>
        change eulerMap E (K0Wald.neg (singleMap E (Quot.mk _ u))) = K0Cat.neg (Quot.mk _ u)
        rw [eulerMap_neg]
        exact congrArg K0Cat.neg ihu

/-! ## Section 3: Clause 2 — Waldhausen Fibration / Localization Exact Sequence -/

private def phiMap (E : ExactEmbedding) : K0Q2 E → K0Q1 E :=
  K0Wald.lift (K0Wald.zero E (IsQ1Acyclic E)) K0Wald.add K0Wald.neg
    K0Wald.add_assoc K0Wald.add_comm K0Wald.zero_add K0Wald.add_neg
    (fun C => K0Wald.ofComplex C)
    (fun X Y Z h => Quot.sound (.deg_ses X Y Z h))
    (fun C => Quot.sound (.pad_zero C))
    (fun C h => Quot.sound (.acyc C (q2_imp_q1 E C h)))

private lemma phiMap_add (E : ExactEmbedding) (x y : K0Q2 E) :
    phiMap E (K0Wald.add x y) = K0Wald.add (phiMap E x) (phiMap E y) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  rfl

private lemma phiMap_neg (E : ExactEmbedding) (x : K0Q2 E) :
    phiMap E (K0Wald.neg x) = K0Wald.neg (phiMap E x) := by
  induction x using Quot.ind with | _ u =>
  rfl

private def jMap (E : ExactEmbedding) : K0Fib E → K0Q2 E :=
  K0Fib.lift (K0Wald.zero E (IsQ2Acyclic E)) K0Wald.add K0Wald.neg
    K0Wald.add_assoc K0Wald.add_comm K0Wald.zero_add K0Wald.add_neg
    (fun C => K0Wald.ofComplex C.val)
    (fun X Y Z h => Quot.sound (.deg_ses X.val Y.val Z.val h))
    (fun C h => Quot.sound (.acyc C.val h))

private lemma jMap_add (E : ExactEmbedding) (x y : K0Fib E) :
    jMap E (K0Fib.add x y) = K0Wald.add (jMap E x) (jMap E y) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  rfl

private lemma jMap_neg (E : ExactEmbedding) (x : K0Fib E) :
    jMap E (K0Fib.neg x) = K0Wald.neg (jMap E x) := by
  induction x using Quot.ind with | _ u =>
  rfl

private lemma phiMap_jMap (E : ExactEmbedding) (z : K0Fib E) :
    phiMap E (jMap E z) = K0Wald.zero E (IsQ1Acyclic E) := by
  induction z using Quot.ind with | _ a =>
  induction a with
  | zero => rfl
  | gen C => exact Quot.sound (.acyc C.val C.property)
  | add u v ihu ihv =>
      change phiMap E (K0Wald.add (jMap E (Quot.mk _ u)) (jMap E (Quot.mk _ v))) = _
      rw [phiMap_add, ihu, ihv, K0Wald.zero_add]
  | neg u ihu =>
      change phiMap E (K0Wald.neg (jMap E (Quot.mk _ u))) = _
      rw [phiMap_neg, ihu, K0Wald.neg_zero]

private def qModRel (E : ExactEmbedding) (x y : K0Q2 E) : Prop :=
  ∃ z : K0Fib E, K0Wald.add y (jMap E z) = x

private def qModSetoid (E : ExactEmbedding) : Setoid (K0Q2 E) where
  r := qModRel E
  iseqv :=
    { refl := fun x => ⟨K0Fib.zero E, K0Wald.add_zero x⟩
      symm := fun {x y} ⟨z, hz⟩ => ⟨K0Fib.neg z, by
        rw [← hz, jMap_neg, K0Wald.add_assoc, K0Wald.add_neg, K0Wald.add_zero]⟩
      trans := fun {x y w} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ⟨K0Fib.add z₂ z₁, by
        rw [jMap_add, ← K0Wald.add_assoc, hz₂, hz₁]⟩ }

private def QMod (E : ExactEmbedding) : Type := Quotient (qModSetoid E)

private def QMod.zero (E : ExactEmbedding) : QMod E :=
  Quotient.mk (qModSetoid E) (K0Wald.zero E (IsQ2Acyclic E))

private def QMod.add {E : ExactEmbedding} : QMod E → QMod E → QMod E :=
  Quotient.lift₂ (fun x y => Quotient.mk (qModSetoid E) (K0Wald.add x y)) (by
    intro x₁ y₁ x₂ y₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    apply Quotient.sound
    refine ⟨K0Fib.add z₁ z₂, ?_⟩
    rw [jMap_add]
    calc K0Wald.add (K0Wald.add x₂ y₂) (K0Wald.add (jMap E z₁) (jMap E z₂))
        = K0Wald.add x₂ (K0Wald.add y₂ (K0Wald.add (jMap E z₁) (jMap E z₂))) :=
            K0Wald.add_assoc _ _ _
      _ = K0Wald.add x₂ (K0Wald.add (jMap E z₁) (K0Wald.add y₂ (jMap E z₂))) := by
            rw [← K0Wald.add_assoc y₂, K0Wald.add_comm y₂, K0Wald.add_assoc]
      _ = K0Wald.add (K0Wald.add x₂ (jMap E z₁)) (K0Wald.add y₂ (jMap E z₂)) :=
            (K0Wald.add_assoc _ _ _).symm
      _ = K0Wald.add x₁ y₁ := by rw [hz₁, hz₂])

private def QMod.neg {E : ExactEmbedding} : QMod E → QMod E :=
  Quotient.lift (fun x => Quotient.mk (qModSetoid E) (K0Wald.neg x)) (by
    intro x₁ x₂ ⟨z, hz⟩
    apply Quotient.sound
    refine ⟨K0Fib.neg z, ?_⟩
    rw [jMap_neg, ← K0Wald.neg_add_distrib, hz])

private def psiMap (E : ExactEmbedding) : K0Q1 E → QMod E :=
  K0Wald.lift (QMod.zero E) QMod.add QMod.neg
    (fun x y w => by
      induction x using Quotient.ind with | _ a =>
      induction y using Quotient.ind with | _ b =>
      induction w using Quotient.ind with | _ c =>
      exact congrArg (Quotient.mk _) (K0Wald.add_assoc a b c))
    (fun x y => by
      induction x using Quotient.ind with | _ a =>
      induction y using Quotient.ind with | _ b =>
      exact congrArg (Quotient.mk _) (K0Wald.add_comm a b))
    (fun x => by
      induction x using Quotient.ind with | _ a =>
      exact congrArg (Quotient.mk _) (K0Wald.zero_add a))
    (fun x => by
      induction x using Quotient.ind with | _ a =>
      exact congrArg (Quotient.mk _) (K0Wald.add_neg a))
    (fun C => Quotient.mk (qModSetoid E) (K0Wald.ofComplex C))
    (fun X Y Z h => congrArg (Quotient.mk _) (Quot.sound (.deg_ses X Y Z h)))
    (fun C => congrArg (Quotient.mk _) (Quot.sound (.pad_zero C)))
    (fun C hC => Quotient.sound ⟨K0Fib.ofComplex ⟨C, hC⟩, K0Wald.zero_add _⟩)

private lemma psiMap_add (E : ExactEmbedding) (x y : K0Q1 E) :
    psiMap E (K0Wald.add x y) = QMod.add (psiMap E x) (psiMap E y) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  rfl

private lemma psiMap_neg (E : ExactEmbedding) (x : K0Q1 E) :
    psiMap E (K0Wald.neg x) = QMod.neg (psiMap E x) := by
  induction x using Quot.ind with | _ u =>
  rfl

private lemma psiMap_phiMap (E : ExactEmbedding) (x : K0Q2 E) :
    psiMap E (phiMap E x) = Quotient.mk (qModSetoid E) x := by
  induction x using Quot.ind with | _ a =>
  induction a with
  | zero => rfl
  | gen C => rfl
  | add u v ihu ihv =>
      change psiMap E (K0Wald.add (phiMap E (Quot.mk _ u)) (phiMap E (Quot.mk _ v))) = _
      rw [psiMap_add, ihu, ihv]
      rfl
  | neg u ihu =>
      change psiMap E (K0Wald.neg (phiMap E (Quot.mk _ u))) = _
      rw [psiMap_neg, ihu]
      rfl

private lemma phiMap_surj (E : ExactEmbedding) (y : K0Q1 E) : ∃ x : K0Q2 E, phiMap E x = y := by
  induction y using Quot.ind with | _ a =>
  refine ⟨Quot.mk _ a, ?_⟩
  induction a with
  | zero => rfl
  | gen C => rfl
  | add u v ihu ihv =>
      change K0Wald.add (phiMap E (Quot.mk _ u)) (phiMap E (Quot.mk _ v)) = _
      rw [ihu, ihv]
      rfl
  | neg u ihu =>
      change K0Wald.neg (phiMap E (Quot.mk _ u)) = _
      rw [ihu]
      rfl

private lemma phiMap_exact (E : ExactEmbedding) (x : K0Q2 E) :
    phiMap E x = K0Wald.zero E (IsQ1Acyclic E) ↔ ∃ z : K0Fib E, jMap E z = x := by
  constructor
  · intro h
    have hq : Quotient.mk (qModSetoid E) x = Quotient.mk (qModSetoid E) (K0Wald.zero E (IsQ2Acyclic E)) := by
      rw [← psiMap_phiMap, h]
      rfl
    rcases Quotient.exact hq with ⟨z, hz⟩
    rw [K0Wald.zero_add] at hz
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact phiMap_jMap E z

/-! ## Section 4: Clause 3 — Kernel-Closure Sufficiency -/

private lemma q1_imp_q2_of_kernelClosed (E : ExactEmbedding) (hKC : KernelClosed E)
    (C : BoundedComplex E) (h : IsQ1Acyclic E C) : IsQ2Acyclic E C := by
  rcases h with ⟨Z, h0, h1, _, hses⟩
  have hinC : ∀ (k : Nat) (hk : k < C.len + 2), E.inC (Z ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have : (⟨0, hk⟩ : Fin (C.len + 2)) = ⟨0, Nat.zero_lt_succ _⟩ := rfl
        rw [this, h0]
        exact E.inC_zero
    | succ k ih =>
        intro hk
        have hlt : k < C.len + 1 := Nat.lt_of_succ_lt_succ hk
        exact hKC _ _ _ (hses ⟨k, hlt⟩) (C.obj ⟨k, hlt⟩).property (ih (Nat.lt_succ_of_lt hlt))
  exact ⟨Z, h0, h1, fun k => hinC k.val k.isLt, hses⟩

private def phiInvOfKernelClosed (E : ExactEmbedding) (hKC : KernelClosed E) :
    K0Q1 E → K0Q2 E :=
  K0Wald.lift (K0Wald.zero E (IsQ2Acyclic E)) K0Wald.add K0Wald.neg
    K0Wald.add_assoc K0Wald.add_comm K0Wald.zero_add K0Wald.add_neg
    (fun C => K0Wald.ofComplex C)
    (fun X Y Z h => Quot.sound (.deg_ses X Y Z h))
    (fun C => Quot.sound (.pad_zero C))
    (fun C h => Quot.sound (.acyc C (q1_imp_q2_of_kernelClosed E hKC C h)))

private lemma phiInv_add (E : ExactEmbedding) (hKC : KernelClosed E) (x y : K0Q1 E) :
    phiInvOfKernelClosed E hKC (K0Wald.add x y) =
      K0Wald.add (phiInvOfKernelClosed E hKC x) (phiInvOfKernelClosed E hKC y) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  rfl

private lemma phiInv_neg (E : ExactEmbedding) (hKC : KernelClosed E) (x : K0Q1 E) :
    phiInvOfKernelClosed E hKC (K0Wald.neg x) = K0Wald.neg (phiInvOfKernelClosed E hKC x) := by
  induction x using Quot.ind with | _ u =>
  rfl

private def phiEquivOfKernelClosed (E : ExactEmbedding) (hKC : KernelClosed E) :
    K0Q2 E ≃ K0Q1 E where
  toFun := phiMap E
  invFun := phiInvOfKernelClosed E hKC
  left_inv x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | gen C => rfl
    | add u v ihu ihv =>
        change phiInvOfKernelClosed E hKC (K0Wald.add (phiMap E (Quot.mk _ u)) (phiMap E (Quot.mk _ v))) =
          K0Wald.add (Quot.mk _ u) (Quot.mk _ v)
        rw [phiInv_add]
        exact congrArg₂ K0Wald.add ihu ihv
    | neg u ihu =>
        change phiInvOfKernelClosed E hKC (K0Wald.neg (phiMap E (Quot.mk _ u))) =
          K0Wald.neg (Quot.mk _ u)
        rw [phiInv_neg]
        exact congrArg K0Wald.neg ihu
  right_inv y := by
    induction y using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | gen C => rfl
    | add u v ihu ihv =>
        change phiMap E (K0Wald.add (phiInvOfKernelClosed E hKC (Quot.mk _ u))
          (phiInvOfKernelClosed E hKC (Quot.mk _ v))) = K0Wald.add (Quot.mk _ u) (Quot.mk _ v)
        rw [phiMap_add]
        exact congrArg₂ K0Wald.add ihu ihv
    | neg u ihu =>
        change phiMap E (K0Wald.neg (phiInvOfKernelClosed E hKC (Quot.mk _ u))) =
          K0Wald.neg (Quot.mk _ u)
        rw [phiMap_neg]
        exact congrArg K0Wald.neg ihu

/-! ## Section 5: Clause 4 — Positive Witness `intFreeEmb` -/

private def k0IntToInt : K0Cat intFreeEmb → Int :=
  K0Cat.lift (0 : Int) (· + ·) (- ·)
    Int.add_assoc Int.add_comm Int.zero_add Int.add_right_neg
    (fun X => Int.ofNat X.val)
    (fun X Y Z h => by
      rcases X with ⟨x, _⟩; rcases Y with ⟨y, _⟩; rcases Z with ⟨z, _⟩
      let x' : Nat := x; let y' : Nat := y; let z' : Nat := z
      have h' : y' = x' + z' := h
      change (y' : Int) = (x' : Int) + (z' : Int)
      omega)

private def intToK0Int : Int → K0Cat intFreeEmb
  | Int.ofNat n => K0Cat.ofObj intFreeEmb ⟨n, trivial⟩
  | Int.negSucc n => K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨n + 1, trivial⟩)

private lemma k0Int_ofNat_add (m n : Nat) :
    K0Cat.ofObj intFreeEmb ⟨m + n, trivial⟩ =
      K0Cat.add (K0Cat.ofObj intFreeEmb ⟨m, trivial⟩) (K0Cat.ofObj intFreeEmb ⟨n, trivial⟩) :=
  K0Cat.ofObj_ses (E := intFreeEmb) (X := ⟨m, trivial⟩) (Y := ⟨m + n, trivial⟩)
    (Z := ⟨n, trivial⟩) rfl

private lemma intToK0Int_neg (k : Int) :
    intToK0Int (-k) = K0Cat.neg (intToK0Int k) := by
  cases k with
  | ofNat n =>
      cases n with
      | zero =>
          change K0Cat.ofObj intFreeEmb ⟨intFreeEmb.zeroObj, intFreeEmb.inC_zero⟩ =
            K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨intFreeEmb.zeroObj, intFreeEmb.inC_zero⟩)
          rw [K0Cat.ofObj_zero, K0Cat.neg_zero]
      | succ n => rfl
  | negSucc n =>
      change K0Cat.ofObj intFreeEmb ⟨n + 1, trivial⟩ =
        K0Cat.neg (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨n + 1, trivial⟩))
      exact K0Cat.eq_neg_of_add_eq_zero (K0Cat.add_neg _)

private lemma k0Int_sub_ofNat (m n : Nat) :
    intToK0Int ((m : Int) - (n : Int)) =
      K0Cat.add (K0Cat.ofObj intFreeEmb ⟨m, trivial⟩)
        (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨n, trivial⟩)) := by
  by_cases h : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((n + d : Nat) : Int) - (n : Int) = Int.ofNat d := by
      change ((n + d : Nat) : Int) - (n : Int) = (d : Int); omega
    rw [hsub, k0Int_ofNat_add]
    change K0Cat.ofObj intFreeEmb ⟨d, trivial⟩ = _
    calc K0Cat.ofObj intFreeEmb ⟨d, trivial⟩
        = K0Cat.add (K0Cat.ofObj intFreeEmb ⟨d, trivial⟩) (K0Cat.zero intFreeEmb) :=
            (K0Cat.add_zero _).symm
      _ = K0Cat.add (K0Cat.ofObj intFreeEmb ⟨d, trivial⟩)
            (K0Cat.add (K0Cat.ofObj intFreeEmb ⟨n, trivial⟩)
              (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨n, trivial⟩))) := by
            rw [K0Cat.add_neg]
      _ = K0Cat.add (K0Cat.add (K0Cat.ofObj intFreeEmb ⟨n, trivial⟩)
              (K0Cat.ofObj intFreeEmb ⟨d, trivial⟩))
            (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨n, trivial⟩)) := by
            rw [← K0Cat.add_assoc, K0Cat.add_comm (K0Cat.ofObj intFreeEmb ⟨d, trivial⟩)]
  · have hle : m + 1 ≤ n := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsub : (m : Int) - ((m + 1 + d : Nat) : Int) = Int.negSucc d := by omega
    rw [hsub]
    change K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨d + 1, trivial⟩) = _
    have hsum : m + 1 + d = m + (d + 1) := by omega
    rw [hsum, k0Int_ofNat_add, K0Cat.neg_add_distrib]
    calc K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨d + 1, trivial⟩)
        = K0Cat.add (K0Cat.zero intFreeEmb) (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨d + 1, trivial⟩)) :=
            (K0Cat.zero_add _).symm
      _ = K0Cat.add
            (K0Cat.add (K0Cat.ofObj intFreeEmb ⟨m, trivial⟩)
              (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨m, trivial⟩)))
            (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨d + 1, trivial⟩)) := by
            rw [K0Cat.add_neg]
      _ = K0Cat.add (K0Cat.ofObj intFreeEmb ⟨m, trivial⟩)
            (K0Cat.add (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨m, trivial⟩))
              (K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨d + 1, trivial⟩))) :=
            K0Cat.add_assoc _ _ _

private lemma intToK0Int_add (a b : Int) :
    intToK0Int (a + b) = K0Cat.add (intToK0Int a) (intToK0Int b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change K0Cat.ofObj intFreeEmb ⟨m + n, trivial⟩ = _
          exact k0Int_ofNat_add m n
      | negSucc n =>
          have h : (Int.ofNat m) + (Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
            change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
          rw [h]
          exact k0Int_sub_ofNat m (n + 1)
  | negSucc m =>
      cases b with
      | ofNat n =>
          have h : (Int.negSucc m) + (Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
            change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
          rw [h, K0Cat.add_comm]
          exact k0Int_sub_ofNat n (m + 1)
      | negSucc n =>
          have h : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by omega
          rw [h]
          have hidx : (⟨m + n + 1 + 1, trivial⟩ : ObjC intFreeEmb) =
              ⟨(m + 1) + (n + 1), trivial⟩ := Subtype.ext (by change m + n + 1 + 1 = (m + 1) + (n + 1); omega)
          change K0Cat.neg (K0Cat.ofObj intFreeEmb ⟨m + n + 1 + 1, trivial⟩) = _
          rw [hidx, k0Int_ofNat_add, K0Cat.neg_add_distrib]
          rfl

private def k0CatIntEquiv : K0Cat intFreeEmb ≃ Int where
  toFun := k0IntToInt
  invFun := intToK0Int
  left_inv x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero =>
        change K0Cat.ofObj intFreeEmb ⟨intFreeEmb.zeroObj, intFreeEmb.inC_zero⟩ = K0Cat.zero intFreeEmb
        exact K0Cat.ofObj_zero
    | gen X =>
        rcases X with ⟨n, hn⟩
        rfl
    | add u v ihu ihv =>
        change intToK0Int (k0IntToInt (Quot.mk _ u) + k0IntToInt (Quot.mk _ v)) =
          K0Cat.add (Quot.mk _ u) (Quot.mk _ v)
        rw [intToK0Int_add, ihu, ihv]
    | neg u ihu =>
        change intToK0Int (- k0IntToInt (Quot.mk _ u)) = K0Cat.neg (Quot.mk _ u)
        rw [intToK0Int_neg, ihu]
  right_inv k := by
    cases k with
    | ofNat n =>
        change Int.ofNat n = Int.ofNat n
        rfl
    | negSucc n =>
        change - (Int.ofNat (n + 1)) = Int.negSucc n
        rfl

/-! ## Section 6: Clause 5 — Negative Witness `a3ExactEmb` -/

private def zsmulCat {E : ExactEmbedding} (k : Int) (x : K0Cat E) : K0Cat E :=
  match k with
  | Int.ofNat n => Nat.rec (K0Cat.zero E) (fun _ acc => K0Cat.add acc x) n
  | Int.negSucc n => K0Cat.neg (Nat.rec (K0Cat.zero E) (fun _ acc => K0Cat.add acc x) (n + 1))

private lemma zsmulCat_ofNat_add {E : ExactEmbedding} (m n : Nat) (x : K0Cat E) :
    zsmulCat (Int.ofNat (m + n)) x = K0Cat.add (zsmulCat (Int.ofNat m) x) (zsmulCat (Int.ofNat n) x) := by
  induction n with
  | zero => exact (K0Cat.add_zero _).symm
  | succ n ih =>
      change K0Cat.add (zsmulCat (Int.ofNat (m + n)) x) x =
        K0Cat.add (zsmulCat (Int.ofNat m) x) (K0Cat.add (zsmulCat (Int.ofNat n) x) x)
      rw [ih, K0Cat.add_assoc]

private lemma zsmulCat_neg {E : ExactEmbedding} (k : Int) (x : K0Cat E) :
    zsmulCat (-k) x = K0Cat.neg (zsmulCat k x) := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => exact K0Cat.neg_zero.symm
      | succ n => rfl
  | negSucc n =>
      exact K0Cat.eq_neg_of_add_eq_zero (K0Cat.add_neg _)

private lemma zsmulCat_sub_ofNat {E : ExactEmbedding} (m n : Nat) (x : K0Cat E) :
    zsmulCat ((m : Int) - (n : Int)) x =
      K0Cat.add (zsmulCat (Int.ofNat m) x) (K0Cat.neg (zsmulCat (Int.ofNat n) x)) := by
  by_cases h : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((n + d : Nat) : Int) - (n : Int) = Int.ofNat d := by
      change ((n + d : Nat) : Int) - (n : Int) = (d : Int); omega
    rw [hsub, zsmulCat_ofNat_add]
    calc zsmulCat (Int.ofNat d) x
        = K0Cat.add (zsmulCat (Int.ofNat d) x) (K0Cat.zero E) := (K0Cat.add_zero _).symm
      _ = K0Cat.add (zsmulCat (Int.ofNat d) x)
            (K0Cat.add (zsmulCat (Int.ofNat n) x) (K0Cat.neg (zsmulCat (Int.ofNat n) x))) := by
            rw [K0Cat.add_neg]
      _ = K0Cat.add (K0Cat.add (zsmulCat (Int.ofNat n) x) (zsmulCat (Int.ofNat d) x))
            (K0Cat.neg (zsmulCat (Int.ofNat n) x)) := by
            rw [← K0Cat.add_assoc, K0Cat.add_comm (zsmulCat (Int.ofNat d) x)]
  · have hle : m + 1 ≤ n := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsub : (m : Int) - ((m + 1 + d : Nat) : Int) = Int.negSucc d := by omega
    rw [hsub]
    have hsum : m + 1 + d = m + (d + 1) := by omega
    rw [hsum]
    have hL : zsmulCat (Int.negSucc d) x = K0Cat.neg (zsmulCat (Int.ofNat (d + 1)) x) := rfl
    rw [hL, zsmulCat_ofNat_add m (d + 1) x, K0Cat.neg_add_distrib]
    calc K0Cat.neg (zsmulCat (Int.ofNat (d + 1)) x)
        = K0Cat.add (K0Cat.zero E) (K0Cat.neg (zsmulCat (Int.ofNat (d + 1)) x)) :=
            (K0Cat.zero_add _).symm
      _ = K0Cat.add
            (K0Cat.add (zsmulCat (Int.ofNat m) x) (K0Cat.neg (zsmulCat (Int.ofNat m) x)))
            (K0Cat.neg (zsmulCat (Int.ofNat (d + 1)) x)) := by
            rw [K0Cat.add_neg]
      _ = K0Cat.add (zsmulCat (Int.ofNat m) x)
            (K0Cat.add (K0Cat.neg (zsmulCat (Int.ofNat m) x))
              (K0Cat.neg (zsmulCat (Int.ofNat (d + 1)) x))) :=
            K0Cat.add_assoc _ _ _

private lemma zsmulCat_add {E : ExactEmbedding} (a b : Int) (x : K0Cat E) :
    zsmulCat (a + b) x = K0Cat.add (zsmulCat a x) (zsmulCat b x) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => exact zsmulCat_ofNat_add m n x
      | negSucc n =>
          have h : (Int.ofNat m) + (Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
            change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
          rw [h]
          exact zsmulCat_sub_ofNat m (n + 1) x
  | negSucc m =>
      cases b with
      | ofNat n =>
          have h : (Int.negSucc m) + (Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
            change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
          rw [h, K0Cat.add_comm]
          exact zsmulCat_sub_ofNat n (m + 1) x
      | negSucc n =>
          have h : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by omega
          rw [h]
          have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
          have hL : zsmulCat (Int.negSucc (m + n + 1)) x =
              K0Cat.neg (zsmulCat (Int.ofNat (m + n + 1 + 1)) x) := rfl
          rw [hL, hidx, zsmulCat_ofNat_add, K0Cat.neg_add_distrib]
          rfl

private def z4Add (x y : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private def z4Neg (x : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)

private def a3S0 : ObjC a3ExactEmb := ⟨⟨1, 0, 0, 0, 0⟩, rfl⟩
private def a3P01 : ObjC a3ExactEmb := ⟨⟨0, 0, 1, 0, 0⟩, rfl⟩
private def a3P12 : ObjC a3ExactEmb := ⟨⟨0, 0, 0, 1, 0⟩, rfl⟩
private def a3S2 : ObjC a3ExactEmb := ⟨⟨0, 0, 0, 0, 1⟩, rfl⟩

private def k0CatA3ToZ4 : K0Cat a3ExactEmb → Int × Int × Int × Int :=
  K0Cat.lift (0, 0, 0, 0) z4Add z4Neg
    (fun _ _ _ => by simp only [z4Add, Int.add_assoc])
    (fun _ _ => by simp only [z4Add, Int.add_comm])
    (fun _ => by simp only [z4Add, Int.zero_add])
    (fun _ => by simp only [z4Add, z4Neg, Int.add_right_neg])
    (fun X => ((X.val.a : Int), (X.val.b : Int), (X.val.c : Int), (X.val.d : Int)))
    (fun X Y Z ⟨δ₀, δ₁, _, h2, h3, _, ha, _, hd, hb, hc⟩ => by
      have hXs : X.val.s = 0 := X.property
      have hZs : Z.val.s = 0 := Z.property
      have hδ0 : δ₀ = 0 := by omega
      have hδ1 : δ₁ = 0 := by omega
      simp only [z4Add, Prod.mk.injEq]
      refine ⟨by omega, by omega, by omega, by omega⟩)

private lemma k0CatA3ToZ4_add (x y : K0Cat a3ExactEmb) :
    k0CatA3ToZ4 (K0Cat.add x y) = z4Add (k0CatA3ToZ4 x) (k0CatA3ToZ4 y) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  rfl

private lemma k0CatA3ToZ4_neg (x : K0Cat a3ExactEmb) :
    k0CatA3ToZ4 (K0Cat.neg x) = z4Neg (k0CatA3ToZ4 x) := by
  induction x using Quot.ind with | _ u =>
  rfl

private def z4ToK0CatA3 (v : Int × Int × Int × Int) : K0Cat a3ExactEmb :=
  K0Cat.add
    (K0Cat.add (zsmulCat v.1 (K0Cat.ofObj a3ExactEmb a3S0))
      (zsmulCat v.2.1 (K0Cat.ofObj a3ExactEmb a3P01)))
    (K0Cat.add (zsmulCat v.2.2.1 (K0Cat.ofObj a3ExactEmb a3P12))
      (zsmulCat v.2.2.2 (K0Cat.ofObj a3ExactEmb a3S2)))

private lemma z4ToK0CatA3_add (u v : Int × Int × Int × Int) :
    z4ToK0CatA3 (z4Add u v) = K0Cat.add (z4ToK0CatA3 u) (z4ToK0CatA3 v) := by
  simp only [z4ToK0CatA3, z4Add, zsmulCat_add]
  have swap4 : ∀ p q r s : K0Cat a3ExactEmb,
      K0Cat.add (K0Cat.add p q) (K0Cat.add r s) = K0Cat.add (K0Cat.add p r) (K0Cat.add q s) := by
    intro p q r s
    rw [K0Cat.add_assoc, ← K0Cat.add_assoc q, K0Cat.add_comm q r, K0Cat.add_assoc r, ← K0Cat.add_assoc]
  rw [swap4 (zsmulCat u.1 _) (zsmulCat v.1 _),
      swap4 (zsmulCat u.2.2.1 _) (zsmulCat v.2.2.1 _),
      swap4]

private lemma z4ToK0CatA3_neg (u : Int × Int × Int × Int) :
    z4ToK0CatA3 (z4Neg u) = K0Cat.neg (z4ToK0CatA3 u) := by
  simp only [z4ToK0CatA3, z4Neg, zsmulCat_neg, K0Cat.neg_add_distrib]

private lemma k0CatA3_ofObj_split (X : ObjC a3ExactEmb) :
    K0Cat.ofObj a3ExactEmb X =
      z4ToK0CatA3 ((X.val.a : Int), (X.val.b : Int), (X.val.c : Int), (X.val.d : Int)) := by
  rcases X with ⟨⟨a, s, b, c, d⟩, hs⟩
  dsimp only [a3ExactEmb] at hs
  subst hs
  have hgen : ∀ (x : ObjC a3ExactEmb) (k : Nat),
      K0Cat.ofObj a3ExactEmb ⟨⟨k * x.val.a, 0, k * x.val.b, k * x.val.c, k * x.val.d⟩, rfl⟩ =
        zsmulCat (Int.ofNat k) (K0Cat.ofObj a3ExactEmb x) := by
    intro x k
    induction k with
    | zero =>
        simp only [Nat.zero_mul]
        exact K0Cat.ofObj_zero
    | succ k ih =>
        have hstep : a3ExactEmb.IsSES
            ⟨k * x.val.a, 0, k * x.val.b, k * x.val.c, k * x.val.d⟩
            ⟨(k + 1) * x.val.a, 0, (k + 1) * x.val.b, (k + 1) * x.val.c, (k + 1) * x.val.d⟩
            x.val := by
          have hxs : x.val.s = 0 := x.property
          refine ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Nat.succ_mul, Nat.add_zero, hxs]
        have heq := K0Cat.ofObj_ses (E := a3ExactEmb)
          (X := ⟨⟨k * x.val.a, 0, k * x.val.b, k * x.val.c, k * x.val.d⟩, rfl⟩)
          (Y := ⟨⟨(k + 1) * x.val.a, 0, (k + 1) * x.val.b, (k + 1) * x.val.c, (k + 1) * x.val.d⟩, rfl⟩)
          (Z := x) hstep
        rw [heq, ih]
        rfl
  have ha : K0Cat.ofObj a3ExactEmb ⟨⟨a, 0, 0, 0, 0⟩, rfl⟩ =
      zsmulCat (Int.ofNat a) (K0Cat.ofObj a3ExactEmb a3S0) := by
    simpa only [a3S0, Nat.mul_one, Nat.mul_zero] using hgen a3S0 a
  have hb : K0Cat.ofObj a3ExactEmb ⟨⟨0, 0, b, 0, 0⟩, rfl⟩ =
      zsmulCat (Int.ofNat b) (K0Cat.ofObj a3ExactEmb a3P01) := by
    simpa only [a3P01, Nat.mul_one, Nat.mul_zero] using hgen a3P01 b
  have hc : K0Cat.ofObj a3ExactEmb ⟨⟨0, 0, 0, c, 0⟩, rfl⟩ =
      zsmulCat (Int.ofNat c) (K0Cat.ofObj a3ExactEmb a3P12) := by
    simpa only [a3P12, Nat.mul_one, Nat.mul_zero] using hgen a3P12 c
  have hd : K0Cat.ofObj a3ExactEmb ⟨⟨0, 0, 0, 0, d⟩, rfl⟩ =
      zsmulCat (Int.ofNat d) (K0Cat.ofObj a3ExactEmb a3S2) := by
    simpa only [a3S2, Nat.mul_one, Nat.mul_zero] using hgen a3S2 d
  have h1 : K0Cat.ofObj a3ExactEmb ⟨⟨a, 0, b, c, d⟩, rfl⟩ =
      K0Cat.add (K0Cat.ofObj a3ExactEmb ⟨⟨a, 0, b, 0, 0⟩, rfl⟩)
        (K0Cat.ofObj a3ExactEmb ⟨⟨0, 0, 0, c, d⟩, rfl⟩) :=
    K0Cat.ofObj_ses (E := a3ExactEmb)
      ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        rfl, rfl, (Nat.zero_add d).symm, rfl, (Nat.zero_add c).symm⟩
  have h2 : K0Cat.ofObj a3ExactEmb ⟨⟨a, 0, b, 0, 0⟩, rfl⟩ =
      K0Cat.add (K0Cat.ofObj a3ExactEmb ⟨⟨a, 0, 0, 0, 0⟩, rfl⟩)
        (K0Cat.ofObj a3ExactEmb ⟨⟨0, 0, b, 0, 0⟩, rfl⟩) :=
    K0Cat.ofObj_ses (E := a3ExactEmb)
      ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        rfl, rfl, rfl, (Nat.zero_add b).symm, rfl⟩
  have h3 : K0Cat.ofObj a3ExactEmb ⟨⟨0, 0, 0, c, d⟩, rfl⟩ =
      K0Cat.add (K0Cat.ofObj a3ExactEmb ⟨⟨0, 0, 0, c, 0⟩, rfl⟩)
        (K0Cat.ofObj a3ExactEmb ⟨⟨0, 0, 0, 0, d⟩, rfl⟩) :=
    K0Cat.ofObj_ses (E := a3ExactEmb)
      ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        rfl, rfl, (Nat.zero_add d).symm, rfl, rfl⟩
  rw [h1, h2, h3, ha, hb, hc, hd]
  rfl

private lemma k0CatA3ToZ4_zsmul (k : Int) (x : K0Cat a3ExactEmb) :
    k0CatA3ToZ4 (zsmulCat k x) =
      (k * (k0CatA3ToZ4 x).1, k * (k0CatA3ToZ4 x).2.1,
       k * (k0CatA3ToZ4 x).2.2.1, k * (k0CatA3ToZ4 x).2.2.2) := by
  have hnat : ∀ n : Nat,
      k0CatA3ToZ4 (zsmulCat (Int.ofNat n) x) =
        ((n : Int) * (k0CatA3ToZ4 x).1, (n : Int) * (k0CatA3ToZ4 x).2.1,
         (n : Int) * (k0CatA3ToZ4 x).2.2.1, (n : Int) * (k0CatA3ToZ4 x).2.2.2) := by
    intro n
    induction n with
    | zero =>
        change (0, 0, 0, 0) = _
        simp only [Int.natCast_zero, Int.zero_mul]
    | succ n ih =>
        change k0CatA3ToZ4 (K0Cat.add (zsmulCat (Int.ofNat n) x) x) = _
        rw [k0CatA3ToZ4_add, ih]
        simp only [z4Add, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
      change k0CatA3ToZ4 (K0Cat.neg (zsmulCat (Int.ofNat (n + 1)) x)) = _
      rw [k0CatA3ToZ4_neg, hnat (n + 1)]
      have hns : Int.negSucc n = - ((n + 1 : Nat) : Int) := by omega
      rw [hns]
      simp only [z4Neg, Int.neg_mul]

private def k0CatA3Equiv : K0Cat a3ExactEmb ≃ (Int × Int × Int × Int) where
  toFun := k0CatA3ToZ4
  invFun := z4ToK0CatA3
  left_inv x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero =>
        change z4ToK0CatA3 (0, 0, 0, 0) = K0Cat.zero a3ExactEmb
        simp only [z4ToK0CatA3, zsmulCat, K0Cat.zero_add]
    | gen X => exact (k0CatA3_ofObj_split X).symm
    | add u v ihu ihv =>
        change z4ToK0CatA3 (z4Add (k0CatA3ToZ4 (Quot.mk _ u)) (k0CatA3ToZ4 (Quot.mk _ v))) =
          K0Cat.add (Quot.mk _ u) (Quot.mk _ v)
        rw [z4ToK0CatA3_add, ihu, ihv]
    | neg u ihu =>
        change z4ToK0CatA3 (z4Neg (k0CatA3ToZ4 (Quot.mk _ u))) = K0Cat.neg (Quot.mk _ u)
        rw [z4ToK0CatA3_neg, ihu]
  right_inv v := by
    rcases v with ⟨a, b, c, d⟩
    simp only [z4ToK0CatA3, k0CatA3ToZ4_add, k0CatA3ToZ4_zsmul]
    simp only [k0CatA3ToZ4, K0Cat.lift, K0Cat.ofObj, evalFreeGrp, a3S0, a3P01, a3P12, a3S2, z4Add,
      Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩

private lemma a3_not_kernelClosed : ¬ KernelClosed a3ExactEmb := by
  intro hKC
  have hses : a3ExactEmb.IsSES ⟨0, 1, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0⟩ ⟨1, 0, 0, 0, 0⟩ :=
    ⟨1, 0, Nat.le_refl 1, Nat.le_refl 1, Nat.zero_le 0, Nat.zero_le 0,
      rfl, rfl, rfl, rfl, rfl⟩
  have h := hKC ⟨0, 1, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0⟩ ⟨1, 0, 0, 0, 0⟩ hses rfl rfl
  exact Nat.one_ne_zero h

private lemma a3Witness_q1Acyclic : IsQ1Acyclic a3ExactEmb a3WitnessComplex := by
  refine ⟨fun k =>
    match k.val with
    | 0 => ⟨0, 0, 0, 0, 0⟩
    | 1 => ⟨1, 0, 0, 0, 0⟩
    | 2 => ⟨0, 1, 0, 0, 0⟩
    | 3 => ⟨0, 0, 0, 0, 1⟩
    | _ => ⟨0, 0, 0, 0, 0⟩,
    rfl, rfl, fun _ => trivial, fun i => ?_⟩
  rcases i with ⟨i, hi⟩
  dsimp only [a3WitnessComplex] at hi
  match i with
  | 0 => exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      rfl, rfl, rfl, rfl, rfl⟩
  | 1 => exact ⟨1, 0, Nat.le_refl 1, Nat.le_refl 1, Nat.zero_le _, Nat.zero_le _,
      rfl, rfl, rfl, rfl, rfl⟩
  | 2 => exact ⟨0, 1, Nat.zero_le _, Nat.zero_le _, Nat.le_refl 1, Nat.le_refl 1,
      rfl, rfl, rfl, rfl, rfl⟩
  | 3 => exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      rfl, rfl, rfl, rfl, rfl⟩
  | i + 4 => exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 4 i))

private lemma a3Witness_not_q2Acyclic : ¬ IsQ2Acyclic a3ExactEmb a3WitnessComplex := by
  rintro ⟨Z, h0, _, hinC, hses⟩
  have h1 : Z ⟨1, by decide⟩ = ⟨1, 0, 0, 0, 0⟩ := by
    have hs0 := hses ⟨0, by decide⟩
    have hZ0 : Z ⟨0, by decide⟩ = A3Obj.zero := h0
    rw [hZ0] at hs0
    exact a3ExactEmb.ses_zero_right_eq _ _ hs0
  have hs1 := hses ⟨1, by decide⟩
  rw [h1] at hs1
  rcases hs1 with ⟨δ₀, δ₁, _, h2, _, _, ha, _, _, _, _⟩
  have hin2 : (Z ⟨2, by decide⟩).s = 0 := hinC ⟨2, by decide⟩
  change (0 : Nat) + δ₀ = (Z ⟨2, by decide⟩).a + 1 at ha
  change δ₀ ≤ (Z ⟨2, by decide⟩).s at h2
  omega

private def z3Add (x y : Int × Int × Int) : Int × Int × Int :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

private def z3Neg (x : Int × Int × Int) : Int × Int × Int :=
  (-x.1, -x.2.1, -x.2.2)

private def a3DimVec (X : A3Obj) : Int × Int × Int :=
  (((X.a + X.b : Nat) : Int), ((X.s + X.b + X.c : Nat) : Int), ((X.c + X.d : Nat) : Int))

private lemma a3DimVec_ses {X Y Z : A3Obj} (h : A3Obj.IsSES X Y Z) :
    a3DimVec Y = z3Add (a3DimVec X) (a3DimVec Z) := by
  rcases h with ⟨δ₀, δ₁, _, _, _, _, ha, hs, hd, hb, hc⟩
  simp only [a3DimVec, z3Add, Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

private def a3DimPrefix (C : BoundedComplex a3ExactEmb) :
    (k : Nat) → k ≤ C.len + 1 → Int × Int × Int
  | 0, _ => (0, 0, 0)
  | k + 1, hk =>
      let prev := a3DimPrefix C k (Nat.le_of_succ_le hk)
      let term := a3DimVec (C.obj ⟨k, hk⟩).val
      if k % 2 = 0 then z3Add prev term else z3Add prev (z3Neg term)

private lemma a3DimPrefix_succ (C : BoundedComplex a3ExactEmb) (k : Nat) (hk : k + 1 ≤ C.len + 1) :
    a3DimPrefix C (k + 1) hk =
      if k % 2 = 0 then z3Add (a3DimPrefix C k (Nat.le_of_succ_le hk)) (a3DimVec (C.obj ⟨k, hk⟩).val)
      else z3Add (a3DimPrefix C k (Nat.le_of_succ_le hk)) (z3Neg (a3DimVec (C.obj ⟨k, hk⟩).val)) :=
  rfl

private def a3DimEuler (C : BoundedComplex a3ExactEmb) : Int × Int × Int :=
  a3DimPrefix C (C.len + 1) (Nat.le_refl _)

private lemma a3DimEuler_deg_ses (X Y Z : BoundedComplex a3ExactEmb) (h : IsDegSES a3ExactEmb X Y Z) :
    a3DimEuler Y = z3Add (a3DimEuler X) (a3DimEuler Z) := by
  rcases X with ⟨nX, oX⟩
  rcases Y with ⟨nY, oY⟩
  rcases Z with ⟨nZ, oZ⟩
  rcases h with ⟨hXY, hYZ, hses⟩
  dsimp only at hXY hYZ hses
  subst hXY
  subst hYZ
  suffices ∀ (k : Nat) (hk : k ≤ nX + 1),
      a3DimPrefix ⟨nX, oY⟩ k hk = z3Add (a3DimPrefix ⟨nX, oX⟩ k hk) (a3DimPrefix ⟨nX, oZ⟩ k hk) by
    exact this (nX + 1) (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hs := a3DimVec_ses (hses ⟨k, hk⟩)
      rw [a3DimPrefix_succ, a3DimPrefix_succ, a3DimPrefix_succ, hprev, hs]
      split <;> (simp only [z3Add, z3Neg, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩)

private lemma a3DimPrefix_padZero (C : BoundedComplex a3ExactEmb) :
    ∀ (k : Nat) (hk : k ≤ C.len + 1) (hk' : k ≤ (padZero a3ExactEmb C).len + 1),
      a3DimPrefix (padZero a3ExactEmb C) k hk' = a3DimPrefix C k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro hk hk'
      rw [a3DimPrefix_succ, a3DimPrefix_succ, ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hk')]
      have hobj : (padZero a3ExactEmb C).obj ⟨k, hk'⟩ = C.obj ⟨k, hk⟩ := by
        dsimp only [padZero]
        exact dif_pos hk
      rw [hobj]

private lemma a3DimEuler_padZero (C : BoundedComplex a3ExactEmb) :
    a3DimEuler (padZero a3ExactEmb C) = a3DimEuler C := by
  change a3DimPrefix (padZero a3ExactEmb C) ((C.len + 1) + 1) (Nat.le_refl _) =
    a3DimPrefix C (C.len + 1) (Nat.le_refl _)
  rw [a3DimPrefix_succ (padZero a3ExactEmb C) (C.len + 1) (Nat.le_refl _)]
  rw [a3DimPrefix_padZero C (C.len + 1) (Nat.le_refl _) (Nat.le_succ _)]
  have hobj : (padZero a3ExactEmb C).obj ⟨C.len + 1, Nat.le_refl _⟩ = ⟨A3Obj.zero, rfl⟩ := by
    dsimp only [padZero]
    exact dif_neg (Nat.lt_irrefl _)
  rw [hobj]
  simp only [A3Obj.zero, a3DimVec, z3Add, z3Neg]
  split <;> simp

private lemma a3DimEuler_q1Acyclic (C : BoundedComplex a3ExactEmb) (h : IsQ1Acyclic a3ExactEmb C) :
    a3DimEuler C = (0, 0, 0) := by
  rcases h with ⟨Z, h0, h1, _, hses⟩
  have htel : ∀ (k : Nat) (hk : k ≤ C.len + 1),
      a3DimPrefix C k hk =
        if k % 2 = 0 then z3Neg (a3DimVec (Z ⟨k, Nat.lt_succ_of_le hk⟩))
        else a3DimVec (Z ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [a3DimPrefix, Nat.zero_mod, ite_true]
        have hZ0 : Z ⟨0, Nat.zero_lt_succ _⟩ = A3Obj.zero := h0
        rw [hZ0]
        rfl
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hs := a3DimVec_ses (hses ⟨k, hk⟩)
        rw [a3DimPrefix_succ, hprev, hs]
        by_cases hpar : k % 2 = 0
        · have hpar1 : ¬ ((k + 1) % 2 = 0) := by omega
          simp only [hpar, ite_true, hpar1, ite_false, z3Add, z3Neg]
          rcases a3DimVec (Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) with ⟨u1, u2, u3⟩
          rcases a3DimVec (Z ⟨k + 1, Nat.succ_lt_succ hk⟩) with ⟨v1, v2, v3⟩
          simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega⟩
        · have hpar1 : (k + 1) % 2 = 0 := by omega
          simp only [hpar, ite_false, hpar1, ite_true, z3Add, z3Neg]
          rcases a3DimVec (Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) with ⟨u1, u2, u3⟩
          rcases a3DimVec (Z ⟨k + 1, Nat.succ_lt_succ hk⟩) with ⟨v1, v2, v3⟩
          simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega⟩
  rw [a3DimEuler, htel (C.len + 1) (Nat.le_refl _)]
  have hZ1 : Z ⟨C.len + 1, Nat.lt_succ_self _⟩ = A3Obj.zero := h1
  rw [hZ1]
  split <;> rfl

private def k0Q1A3ToZ3 : K0Q1 a3ExactEmb → Int × Int × Int :=
  K0Wald.lift (0, 0, 0) z3Add z3Neg
    (fun _ _ _ => by simp only [z3Add, Int.add_assoc])
    (fun _ _ => by simp only [z3Add, Int.add_comm])
    (fun _ => by simp only [z3Add, Int.zero_add])
    (fun _ => by simp only [z3Add, z3Neg, Int.add_right_neg])
    a3DimEuler a3DimEuler_deg_ses a3DimEuler_padZero a3DimEuler_q1Acyclic

private lemma k0Q1A3ToZ3_add (x y : K0Q1 a3ExactEmb) :
    k0Q1A3ToZ3 (K0Wald.add x y) = z3Add (k0Q1A3ToZ3 x) (k0Q1A3ToZ3 y) := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  rfl

private lemma k0Q1A3ToZ3_neg (x : K0Q1 a3ExactEmb) :
    k0Q1A3ToZ3 (K0Wald.neg x) = z3Neg (k0Q1A3ToZ3 x) := by
  induction x using Quot.ind with | _ u =>
  rfl

private def z3ToK0Q1A3 (v : Int × Int × Int) : K0Q1 a3ExactEmb :=
  phiMap a3ExactEmb (singleMap a3ExactEmb (z4ToK0CatA3 (v.1 - v.2.1, v.2.1, 0, v.2.2)))

private lemma phi_single_add (x y : K0Cat a3ExactEmb) :
    phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.add x y)) =
      K0Wald.add (phiMap a3ExactEmb (singleMap a3ExactEmb x))
        (phiMap a3ExactEmb (singleMap a3ExactEmb y)) := by
  rw [singleMap_add, phiMap_add]

private lemma phi_single_neg (x : K0Cat a3ExactEmb) :
    phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.neg x)) =
      K0Wald.neg (phiMap a3ExactEmb (singleMap a3ExactEmb x)) := by
  rw [singleMap_neg, phiMap_neg]

private lemma z4ToK0CatA3_m1101 :
    z4ToK0CatA3 (-1, 1, 0, 1) =
      K0Cat.add
        (K0Cat.add (K0Cat.neg (K0Cat.ofObj a3ExactEmb a3S0)) (K0Cat.ofObj a3ExactEmb a3P01))
        (K0Cat.ofObj a3ExactEmb a3S2) := by
  have hm1 : zsmulCat (-1) (K0Cat.ofObj a3ExactEmb a3S0) =
      K0Cat.neg (K0Cat.ofObj a3ExactEmb a3S0) := by
    change K0Cat.neg (K0Cat.add (K0Cat.zero a3ExactEmb) (K0Cat.ofObj a3ExactEmb a3S0)) = _
    rw [K0Cat.zero_add]
  have h1p : zsmulCat 1 (K0Cat.ofObj a3ExactEmb a3P01) = K0Cat.ofObj a3ExactEmb a3P01 :=
    K0Cat.zero_add _
  have h0 : zsmulCat 0 (K0Cat.ofObj a3ExactEmb a3P12) = K0Cat.zero a3ExactEmb := rfl
  have h1s : zsmulCat 1 (K0Cat.ofObj a3ExactEmb a3S2) = K0Cat.ofObj a3ExactEmb a3S2 :=
    K0Cat.zero_add _
  simp only [z4ToK0CatA3, hm1, h1p, h0, h1s, K0Cat.zero_add]

private lemma k0Q1A3_p12_rel :
    phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3P12)) =
      phiMap a3ExactEmb (singleMap a3ExactEmb (z4ToK0CatA3 (-1, 1, 0, 1))) := by
  have hw0 : phiMap a3ExactEmb (K0Wald.ofComplex a3WitnessComplex) =
      K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) :=
    Quot.sound (.acyc a3WitnessComplex a3Witness_q1Acyclic)
  have heul : eulerChar a3ExactEmb a3WitnessComplex =
      K0Cat.add
        (K0Cat.add
          (K0Cat.add (K0Cat.ofObj a3ExactEmb a3S0) (K0Cat.neg (K0Cat.ofObj a3ExactEmb a3P01)))
          (K0Cat.ofObj a3ExactEmb a3P12))
        (K0Cat.neg (K0Cat.ofObj a3ExactEmb a3S2)) := by
    simp only [eulerChar, eulerPrefix, a3WitnessComplex, a3S0, a3P01, a3P12, a3S2, K0Cat.zero_add]
    rfl
  have hrel : K0Wald.add
      (K0Wald.add
        (K0Wald.add (phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3S0)))
          (K0Wald.neg (phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3P01)))))
        (phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3P12))))
      (K0Wald.neg (phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3S2)))) =
      K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) := by
    rw [← phi_single_neg, ← phi_single_neg, ← phi_single_add, ← phi_single_add, ← phi_single_add,
        ← heul, singleMap_eulerChar, hw0]
  rw [z4ToK0CatA3_m1101, phi_single_add, phi_single_add, phi_single_neg]
  let s0 := phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3S0))
  let p01 := phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3P01))
  let p12 := phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3P12))
  let s2 := phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3S2))
  have hsum : K0Wald.add p12 (K0Wald.neg (K0Wald.add (K0Wald.add (K0Wald.neg s0) p01) s2)) =
      K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) := by
    rw [K0Wald.neg_add_distrib, K0Wald.neg_add_distrib, K0Wald.neg_neg]
    calc K0Wald.add p12 (K0Wald.add (K0Wald.add s0 (K0Wald.neg p01)) (K0Wald.neg s2))
        = K0Wald.add (K0Wald.add p12 (K0Wald.add s0 (K0Wald.neg p01))) (K0Wald.neg s2) :=
            (K0Wald.add_assoc _ _ _).symm
      _ = K0Wald.add (K0Wald.add (K0Wald.add s0 (K0Wald.neg p01)) p12) (K0Wald.neg s2) := by
            rw [K0Wald.add_comm p12]
      _ = K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) := hrel
  have hneg := K0Wald.eq_neg_of_add_eq_zero hsum
  rw [K0Wald.neg_neg] at hneg
  exact hneg

private lemma z3ToK0Q1A3_z4 (v : Int × Int × Int × Int) :
    z3ToK0Q1A3 (v.1 + v.2.1, v.2.1 + v.2.2.1, v.2.2.1 + v.2.2.2) =
      phiMap a3ExactEmb (singleMap a3ExactEmb (z4ToK0CatA3 v)) := by
  rcases v with ⟨a, b, c, d⟩
  have hdecomp : (a, b, c, d) = z4Add (a - c, b + c, 0, c + d) (c, -c, c, -c) := by
    simp only [z4Add, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hzero : phiMap a3ExactEmb (singleMap a3ExactEmb (z4ToK0CatA3 (c, -c, c, -c))) =
      K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) := by
    have h1 : z4ToK0CatA3 (c, -c, c, -c) =
        zsmulCat c (K0Cat.add
          (K0Cat.add (K0Cat.ofObj a3ExactEmb a3S0) (K0Cat.neg (K0Cat.ofObj a3ExactEmb a3P01)))
          (K0Cat.add (K0Cat.ofObj a3ExactEmb a3P12) (K0Cat.neg (K0Cat.ofObj a3ExactEmb a3S2)))) := by
      have hdist : ∀ (k : Int) (x y : K0Cat a3ExactEmb),
          zsmulCat k (K0Cat.add x y) = K0Cat.add (zsmulCat k x) (zsmulCat k y) := by
        intro k x y
        have hnat : ∀ n : Nat,
            zsmulCat (Int.ofNat n) (K0Cat.add x y) =
              K0Cat.add (zsmulCat (Int.ofNat n) x) (zsmulCat (Int.ofNat n) y) := by
          intro n
          induction n with
          | zero => exact (K0Cat.zero_add _).symm
          | succ n ih =>
              change K0Cat.add (zsmulCat (Int.ofNat n) (K0Cat.add x y)) (K0Cat.add x y) = _
              rw [ih, K0Cat.add_assoc, ← K0Cat.add_assoc (zsmulCat (Int.ofNat n) y),
                  K0Cat.add_comm (zsmulCat (Int.ofNat n) y) x, K0Cat.add_assoc x, ← K0Cat.add_assoc]
              rfl
        cases k with
        | ofNat n => exact hnat n
        | negSucc n =>
            change K0Cat.neg (zsmulCat (Int.ofNat (n + 1)) (K0Cat.add x y)) = _
            rw [hnat (n + 1), K0Cat.neg_add_distrib]
            rfl
      have hneg_arg : ∀ (k : Int) (x : K0Cat a3ExactEmb),
          zsmulCat k (K0Cat.neg x) = K0Cat.neg (zsmulCat k x) := by
        intro k x
        apply K0Cat.eq_neg_of_add_eq_zero
        rw [← hdist, K0Cat.neg_add]
        have h0 : ∀ m : Nat, zsmulCat (Int.ofNat m) (K0Cat.zero a3ExactEmb) =
            K0Cat.zero a3ExactEmb := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
              change K0Cat.add (zsmulCat (Int.ofNat m) (K0Cat.zero a3ExactEmb))
                (K0Cat.zero a3ExactEmb) = _
              rw [ihm, K0Cat.zero_add]
        cases k with
        | ofNat n => exact h0 n
        | negSucc n =>
            change K0Cat.neg (zsmulCat (Int.ofNat (n + 1)) (K0Cat.zero a3ExactEmb)) = _
            rw [h0 (n + 1), K0Cat.neg_zero]
      rw [hdist, hdist, hdist, hneg_arg, hneg_arg]
      simp only [z4ToK0CatA3, zsmulCat_neg]
    rw [h1]
    have hbase : phiMap a3ExactEmb (singleMap a3ExactEmb
        (K0Cat.add
          (K0Cat.add (K0Cat.ofObj a3ExactEmb a3S0) (K0Cat.neg (K0Cat.ofObj a3ExactEmb a3P01)))
          (K0Cat.add (K0Cat.ofObj a3ExactEmb a3P12) (K0Cat.neg (K0Cat.ofObj a3ExactEmb a3S2))))) =
        K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) := by
      rw [phi_single_add, phi_single_add, phi_single_add, phi_single_neg, phi_single_neg,
          k0Q1A3_p12_rel, z4ToK0CatA3_m1101, phi_single_add, phi_single_add, phi_single_neg]
      let s0 := phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3S0))
      let p01 := phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3P01))
      let s2 := phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.ofObj a3ExactEmb a3S2))
      calc K0Wald.add (K0Wald.add s0 (K0Wald.neg p01))
            (K0Wald.add (K0Wald.add (K0Wald.add (K0Wald.neg s0) p01) s2) (K0Wald.neg s2))
          = K0Wald.add (K0Wald.add s0 (K0Wald.neg p01))
              (K0Wald.add (K0Wald.neg s0) p01) := by
              rw [K0Wald.add_assoc (K0Wald.add (K0Wald.neg s0) p01), K0Wald.add_neg, K0Wald.add_zero]
        _ = K0Wald.add s0 (K0Wald.add (K0Wald.neg p01) (K0Wald.add p01 (K0Wald.neg s0))) := by
              rw [K0Wald.add_assoc, K0Wald.add_comm (K0Wald.neg s0) p01]
        _ = K0Wald.add s0 (K0Wald.neg s0) := by
              rw [← K0Wald.add_assoc (K0Wald.neg p01), K0Wald.neg_add, K0Wald.zero_add]
        _ = K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) := K0Wald.add_neg s0
    have hmul : ∀ (k : Int) (x : K0Cat a3ExactEmb),
        phiMap a3ExactEmb (singleMap a3ExactEmb x) = K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) →
        phiMap a3ExactEmb (singleMap a3ExactEmb (zsmulCat k x)) =
          K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) := by
      intro k x hx
      have hnat : ∀ n : Nat,
          phiMap a3ExactEmb (singleMap a3ExactEmb (zsmulCat (Int.ofNat n) x)) =
            K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
            change phiMap a3ExactEmb (singleMap a3ExactEmb
              (K0Cat.add (zsmulCat (Int.ofNat n) x) x)) = _
            rw [phi_single_add, ih, hx, K0Wald.zero_add]
      cases k with
      | ofNat n => exact hnat n
      | negSucc n =>
          change phiMap a3ExactEmb (singleMap a3ExactEmb
            (K0Cat.neg (zsmulCat (Int.ofNat (n + 1)) x))) = _
          rw [phi_single_neg, hnat (n + 1), K0Wald.neg_zero]
    exact hmul c _ hbase
  have hR : phiMap a3ExactEmb (singleMap a3ExactEmb (z4ToK0CatA3 (a, b, c, d))) =
      phiMap a3ExactEmb (singleMap a3ExactEmb (z4ToK0CatA3 (a - c, b + c, 0, c + d))) := by
    rw [hdecomp, z4ToK0CatA3_add, phi_single_add, hzero, K0Wald.add_zero]
  rw [hR]
  dsimp only [z3ToK0Q1A3]
  have ha : (a + b) - (b + c) = a - c := by omega
  rw [ha]

private lemma k0Q1A3ToZ3_phi_single (x : K0Cat a3ExactEmb) :
    k0Q1A3ToZ3 (phiMap a3ExactEmb (singleMap a3ExactEmb x)) =
      let v := k0CatA3ToZ4 x
      (v.1 + v.2.1, v.2.1 + v.2.2.1, v.2.2.1 + v.2.2.2) := by
  induction x using Quot.ind with | _ a =>
  induction a with
  | zero => rfl
  | gen X =>
      have hXs : X.val.s = 0 := X.property
      simp only [k0Q1A3ToZ3, phiMap, singleMap, K0Cat.lift, K0Wald.lift, K0Wald.ofComplex,
        evalFreeGrp, a3DimEuler, a3DimPrefix, singleComplex, a3DimVec,
        Nat.zero_mod, ite_true, z3Add, Int.zero_add, k0CatA3ToZ4, hXs, Nat.zero_add,
        Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
  | add u v ihu ihv =>
      let xu : K0Cat a3ExactEmb := Quot.mk _ u
      let xv : K0Cat a3ExactEmb := Quot.mk _ v
      change k0Q1A3ToZ3 (phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.add xu xv))) =
        let w := k0CatA3ToZ4 (K0Cat.add xu xv)
        (w.1 + w.2.1, w.2.1 + w.2.2.1, w.2.2.1 + w.2.2.2)
      rw [phi_single_add, k0Q1A3ToZ3_add, k0CatA3ToZ4_add, ihu, ihv]
      simp only [xu, xv, z4Add, z3Add, Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
  | neg u ihu =>
      let xu : K0Cat a3ExactEmb := Quot.mk _ u
      change k0Q1A3ToZ3 (phiMap a3ExactEmb (singleMap a3ExactEmb (K0Cat.neg xu))) =
        let w := k0CatA3ToZ4 (K0Cat.neg xu)
        (w.1 + w.2.1, w.2.1 + w.2.2.1, w.2.2.1 + w.2.2.2)
      rw [phi_single_neg, k0Q1A3ToZ3_neg, k0CatA3ToZ4_neg, ihu]
      simp only [xu, z4Neg, z3Neg, Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩

private def k0Q1A3Equiv : K0Q1 a3ExactEmb ≃ (Int × Int × Int) where
  toFun := k0Q1A3ToZ3
  invFun := z3ToK0Q1A3
  left_inv y := by
    rcases phiMap_surj a3ExactEmb y with ⟨x, rfl⟩
    have hx : x = singleMap a3ExactEmb (eulerMap a3ExactEmb x) :=
      ((gilletWaldhausen a3ExactEmb).left_inv x).symm
    rw [hx, k0Q1A3ToZ3_phi_single, z3ToK0Q1A3_z4]
    have he : z4ToK0CatA3 (k0CatA3ToZ4 (eulerMap a3ExactEmb x)) = eulerMap a3ExactEmb x :=
      k0CatA3Equiv.left_inv (eulerMap a3ExactEmb x)
    rw [he]
  right_inv v := by
    rcases v with ⟨x, y, z⟩
    dsimp only [z3ToK0Q1A3]
    rw [k0Q1A3ToZ3_phi_single]
    have h4 : k0CatA3ToZ4 (z4ToK0CatA3 (x - y, y, 0, z)) = (x - y, y, 0, z) :=
      k0CatA3Equiv.right_inv (x - y, y, 0, z)
    rw [h4]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

/-! ## Section 7: Final Assembly of `OMA.S_mo_381683.main` -/

private theorem main_proof :
    (∀ (E : ExactEmbedding),
      (∀ C : BoundedComplex E, IsQ2Acyclic E C → IsQ1Acyclic E C) ∧
      ∃ e : K0Q2 E ≃ K0Cat E,
        (∀ C : BoundedComplex E, e (K0Wald.ofComplex C) = eulerChar E C) ∧
        (∀ X : ObjC E, e.symm (K0Cat.ofObj E X) = K0Wald.ofComplex (singleComplex E X))) ∧
    (∀ (E : ExactEmbedding),
      ∃ (Φ : K0Q2 E → K0Q1 E) (j : K0Fib E → K0Q2 E),
        (∀ C : BoundedComplex E, Φ (K0Wald.ofComplex C) = K0Wald.ofComplex C) ∧
        (∀ C : Q1AcyclicComplex E, j (K0Fib.ofComplex C) = K0Wald.ofComplex C.val) ∧
        (∀ x y, Φ (K0Wald.add x y) = K0Wald.add (Φ x) (Φ y)) ∧
        (∀ x y, j (K0Fib.add x y) = K0Wald.add (j x) (j y)) ∧
        (∀ y : K0Q1 E, ∃ x : K0Q2 E, Φ x = y) ∧
        (∀ x : K0Q2 E, Φ x = K0Wald.zero E (IsQ1Acyclic E) ↔ ∃ z : K0Fib E, j z = x)) ∧
    (∀ (E : ExactEmbedding), KernelClosed E →
      (∀ C : BoundedComplex E, IsQ1Acyclic E C ↔ IsQ2Acyclic E C) ∧
      ∃ e : K0Q2 E ≃ K0Q1 E,
        ∀ C : BoundedComplex E, e (K0Wald.ofComplex C) = K0Wald.ofComplex C) ∧
    (KernelClosed intFreeEmb ∧
      (∃ e₂ : K0Q2 intFreeEmb ≃ Int,
        ∀ n : Nat, e₂ (K0Wald.ofComplex (singleComplex intFreeEmb ⟨n, trivial⟩)) = (n : Int)) ∧
      (∃ e₁ : K0Q1 intFreeEmb ≃ Int,
        ∀ n : Nat, e₁ (K0Wald.ofComplex (singleComplex intFreeEmb ⟨n, trivial⟩)) = (n : Int))) ∧
    (¬ KernelClosed a3ExactEmb ∧
      IsQ1Acyclic a3ExactEmb a3WitnessComplex ∧
      ¬ IsQ2Acyclic a3ExactEmb a3WitnessComplex ∧
      (K0Wald.ofComplex (Acyc := IsQ2Acyclic a3ExactEmb) a3WitnessComplex ≠
        K0Wald.zero a3ExactEmb (IsQ2Acyclic a3ExactEmb)) ∧
      (K0Wald.ofComplex (Acyc := IsQ1Acyclic a3ExactEmb) a3WitnessComplex =
        K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb)) ∧
      (∃ e₂ : K0Q2 a3ExactEmb ≃ (Int × Int × Int × Int),
        ∀ X : ObjC a3ExactEmb,
          e₂ (K0Wald.ofComplex (singleComplex a3ExactEmb X)) =
            ((X.val.a : Int), (X.val.b : Int), (X.val.c : Int), (X.val.d : Int))) ∧
      (∃ e₁ : K0Q1 a3ExactEmb ≃ (Int × Int × Int),
        ∀ X : ObjC a3ExactEmb,
          e₁ (K0Wald.ofComplex (singleComplex a3ExactEmb X)) =
            (((X.val.a + X.val.b : Nat) : Int),
             ((X.val.b + X.val.c : Nat) : Int),
             ((X.val.c + X.val.d : Nat) : Int)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E
    exact ⟨q2_imp_q1 E, gilletWaldhausen E, fun _ => rfl, fun _ => rfl⟩
  · intro E
    exact ⟨phiMap E, jMap E, fun _ => rfl, fun _ => rfl, phiMap_add E, jMap_add E,
      phiMap_surj E, phiMap_exact E⟩
  · intro E hKC
    exact ⟨fun C => ⟨q1_imp_q2_of_kernelClosed E hKC C, q2_imp_q1 E C⟩,
      phiEquivOfKernelClosed E hKC, fun _ => rfl⟩
  · have hKCint : KernelClosed intFreeEmb := fun _ _ _ _ _ _ => trivial
    refine ⟨hKCint, ?_, ?_⟩
    · refine ⟨(gilletWaldhausen intFreeEmb).trans k0CatIntEquiv, fun n => ?_⟩
      change k0IntToInt (eulerChar intFreeEmb (singleComplex intFreeEmb ⟨n, trivial⟩)) = (n : Int)
      simp only [eulerChar, eulerPrefix, singleComplex, Nat.zero_mod, ite_true, K0Cat.zero_add]
      rfl
    · refine ⟨(phiEquivOfKernelClosed intFreeEmb hKCint).symm.trans
          ((gilletWaldhausen intFreeEmb).trans k0CatIntEquiv), fun n => ?_⟩
      change k0IntToInt (eulerChar intFreeEmb (singleComplex intFreeEmb ⟨n, trivial⟩)) = (n : Int)
      simp only [eulerChar, eulerPrefix, singleComplex, Nat.zero_mod, ite_true, K0Cat.zero_add]
      rfl
  · refine ⟨a3_not_kernelClosed, a3Witness_q1Acyclic, a3Witness_not_q2Acyclic, ?_, ?_, ?_, ?_⟩
    · intro h
      have hval := congrArg (fun x => k0CatA3ToZ4 (eulerMap a3ExactEmb x)) h
      have hL : k0CatA3ToZ4 (eulerMap a3ExactEmb (K0Wald.ofComplex a3WitnessComplex)) =
          (1, -1, 1, -1) := by
        simp only [eulerMap, K0Wald.lift, K0Wald.ofComplex, evalFreeGrp, eulerChar, eulerPrefix,
          a3WitnessComplex, K0Cat.zero_add]
        rfl
      have hR : k0CatA3ToZ4 (eulerMap a3ExactEmb (K0Wald.zero a3ExactEmb (IsQ2Acyclic a3ExactEmb))) =
          (0, 0, 0, 0) := rfl
      rw [hL, hR] at hval
      injection hval with h1
      exact absurd h1 (by decide)
    · exact Quot.sound (.acyc a3WitnessComplex a3Witness_q1Acyclic)
    · refine ⟨(gilletWaldhausen a3ExactEmb).trans k0CatA3Equiv, fun X => ?_⟩
      change k0CatA3ToZ4 (eulerChar a3ExactEmb (singleComplex a3ExactEmb X)) = _
      simp only [eulerChar, eulerPrefix, singleComplex, Nat.zero_mod, ite_true, K0Cat.zero_add]
      rfl
    · refine ⟨k0Q1A3Equiv, fun X => ?_⟩
      have hXs : X.val.s = 0 := X.property
      change a3DimEuler (singleComplex a3ExactEmb X) = _
      simp only [a3DimEuler, a3DimPrefix, singleComplex, a3DimVec, Nat.zero_mod, ite_true,
        z3Add, Int.zero_add, hXs, Nat.zero_add]

end OMA.P_mo_381683

theorem OMA.solution : type_of% @OMA.S_mo_381683.main :=
  OMA.P_mo_381683.main_proof
