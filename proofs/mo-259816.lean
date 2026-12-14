import OMAStatements.S_mo_259816

namespace OMA.S_mo_259816.Proof
open OMA.S_mo_259816

/-! # Proof of MathOverflow 259816

Constructive, choice-free proof of `OMA.S_mo_259816.main`:
1. Universal natural homomorphism `iota_A : Λ²(A/2) -> H₂(A, Z/2)` and the quadratic
   Pontryagin-square law `secH2 (a + b) = secH2 a + secH2 b + iota (a ∧ b)` at `p = 2`.
2. Unconditional non-functoriality obstruction at `p = 2` (neither a natural additive
   splitting of `betaH2` nor any natural family of additive bijections `H₂(A, Z/2) ≃ Λ²(A/2) × _2 A`),
   proved via an explicit mod-2 cocycle on `V₄ = Z/2 × Z/2` and the exact integral relation
   `countTrue1 (barD2 z) = 2 * countTT2 z` on `Z/2`.
3. Sharp contrast at odd prime `p = 3`: `secH2 A 3` is a natural additive splitting for all `A`,
   proved via an exact 8-term 3-chain boundary identity, plus non-vanishing on `Z/3 × Z/3`.
4. Cartan's functorial filtration in all degrees `n ≥ 0` via pure structural recursion on the
   cyclic decomposition `L`, plus all concrete non-degenerate witnesses.
-/

/-! ## Section 1: Abelian group, Bar1/Bar2, and H2 algebraic helpers -/

private theorem ab_add_zero (A : AbGroup) (a : A.Carrier) : A.add a A.zero = a :=
  Eq.trans (A.add_comm a A.zero) (A.zero_add a)

private theorem ab_add_right_neg (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero :=
  Eq.trans (A.add_comm a (A.neg a)) (A.add_left_neg a)

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg b) (A.neg a) := by
  have h : A.add (A.add (A.neg b) (A.neg a)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg a) a b, A.add_left_neg, A.zero_add, A.add_left_neg]
  have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (fun t => A.add (A.neg (A.neg a)) t) (A.add_left_neg a)
  rw [ab_add_zero, ← A.add_assoc, A.add_left_neg, A.zero_add] at h
  exact h.symm

private theorem ab_eq_of_sub_zero (A : AbGroup) (a b : A.Carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h2 := congrArg (fun t => A.add t b) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h2
  exact h2

private theorem ab_nsmul_map {A B : AbGroup} (f : AbHom A B) (k : Nat) (a : A.Carrier) :
    f.toFun (nsmul A k a) = nsmul B k (f.toFun a) := by
  induction k with
  | zero => exact f.map_zero
  | succ j ih =>
    show f.toFun (A.add (nsmul A j a) a) = B.add (nsmul B j (f.toFun a)) (f.toFun a)
    rw [f.map_add, ih]

private theorem bar1_add_assoc {A : AbGroup} (x y z : Bar1 A) :
    bar1Add (bar1Add x y) z = bar1Add x (bar1Add y z) := (bar1Group A).add_assoc x y z

private theorem bar1_zero_add {A : AbGroup} (x : Bar1 A) :
    bar1Add (bar1Zero A) x = x := (bar1Group A).zero_add x

private theorem bar1_add_zero {A : AbGroup} (x : Bar1 A) :
    bar1Add x (bar1Zero A) = x := ab_add_zero (bar1Group A) x

private theorem bar1_add_comm {A : AbGroup} (x y : Bar1 A) :
    bar1Add x y = bar1Add y x := (bar1Group A).add_comm x y

private theorem bar1_add_left_neg {A : AbGroup} (x : Bar1 A) :
    bar1Add (bar1Neg x) x = bar1Zero A := (bar1Group A).add_left_neg x

private theorem bar1_add_right_neg {A : AbGroup} (x : Bar1 A) :
    bar1Add x (bar1Neg x) = bar1Zero A := ab_add_right_neg (bar1Group A) x

private theorem bar1_neg_zero {A : AbGroup} :
    bar1Neg (bar1Zero A) = bar1Zero A := ab_neg_zero (bar1Group A)

private theorem bar1_neg_add {A : AbGroup} (x y : Bar1 A) :
    bar1Neg (bar1Add x y) = bar1Add (bar1Neg y) (bar1Neg x) := ab_neg_add (bar1Group A) x y

private theorem bar1_neg_neg {A : AbGroup} (x : Bar1 A) :
    bar1Neg (bar1Neg x) = x := ab_neg_neg (bar1Group A) x

private theorem bar2_add_assoc {A : AbGroup} (x y z : Bar2 A) :
    bar2Add (bar2Add x y) z = bar2Add x (bar2Add y z) := (bar2Group A).add_assoc x y z

private theorem bar2_zero_add {A : AbGroup} (x : Bar2 A) :
    bar2Add (bar2Zero A) x = x := (bar2Group A).zero_add x

private theorem bar2_add_zero {A : AbGroup} (x : Bar2 A) :
    bar2Add x (bar2Zero A) = x := ab_add_zero (bar2Group A) x

private theorem bar2_add_comm {A : AbGroup} (x y : Bar2 A) :
    bar2Add x y = bar2Add y x := (bar2Group A).add_comm x y

private theorem bar2_add_left_neg {A : AbGroup} (x : Bar2 A) :
    bar2Add (bar2Neg x) x = bar2Zero A := (bar2Group A).add_left_neg x

private theorem bar2_add_right_neg {A : AbGroup} (x : Bar2 A) :
    bar2Add x (bar2Neg x) = bar2Zero A := ab_add_right_neg (bar2Group A) x

private theorem bar2_neg_zero {A : AbGroup} :
    bar2Neg (bar2Zero A) = bar2Zero A := ab_neg_zero (bar2Group A)

private theorem bar2_neg_add {A : AbGroup} (x y : Bar2 A) :
    bar2Neg (bar2Add x y) = bar2Add (bar2Neg y) (bar2Neg x) := ab_neg_add (bar2Group A) x y

private theorem bar2_neg_neg {A : AbGroup} (x : Bar2 A) :
    bar2Neg (bar2Neg x) = x := ab_neg_neg (bar2Group A) x

private theorem bar2_gen_zero_left {A : AbGroup} (b : A.Carrier) :
    bar2Gen A.zero b = bar2Zero A := Quot.sound (Bar2Rel.gen_zero_left b)

private theorem bar2_gen_zero_right {A : AbGroup} (a : A.Carrier) :
    bar2Gen a A.zero = bar2Zero A := Quot.sound (Bar2Rel.gen_zero_right a)

private theorem bar1Eval_add {A : AbGroup} (x y : Bar1 A) :
    bar1Eval (bar1Add x y) = A.add (bar1Eval x) (bar1Eval y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => rfl

private theorem bar1Eval_neg {A : AbGroup} (x : Bar1 A) :
    bar1Eval (bar1Neg x) = A.neg (bar1Eval x) := by
  induction x using Quot.ind with
  | _ a => rfl

private theorem bar1Eval_map {A B : AbGroup} (f : AbHom A B) (x : Bar1 A) :
    bar1Eval (bar1Map f x) = f.toFun (bar1Eval x) := by
  induction x using Quot.ind with
  | _ e =>
    induction e with
    | zero => exact f.map_zero.symm
    | gen a => rfl
    | add p q ih1 ih2 =>
      show B.add (bar1Eval (bar1Map f (Quot.mk _ p))) (bar1Eval (bar1Map f (Quot.mk _ q))) =
        f.toFun (A.add (bar1Eval (Quot.mk _ p)) (bar1Eval (Quot.mk _ q)))
      rw [f.map_add, ih1, ih2]
    | neg p ih =>
      show B.neg (bar1Eval (bar1Map f (Quot.mk _ p))) = f.toFun (A.neg (bar1Eval (Quot.mk _ p)))
      rw [f.map_neg, ih]

private theorem bar2Map_torChain {A B : AbGroup} (f : AbHom A B) (k : Nat) (a : A.Carrier) :
    bar2Map f (torChain A k a) = torChain B k (f.toFun a) := by
  have hm2 : ∀ x y : Bar2 A, bar2Map f (bar2Add x y) = bar2Add (bar2Map f x) (bar2Map f y) :=
    (bar2MapHom f).map_add
  induction k with
  | zero => rfl
  | succ j ih =>
    show bar2Map f (bar2Add (torChain A j a) (bar2Gen a (nsmul A j a))) =
      bar2Add (torChain B j (f.toFun a)) (bar2Gen (f.toFun a) (nsmul B j (f.toFun a)))
    rw [hm2, ih]
    show bar2Add (torChain B j (f.toFun a)) (bar2Gen (f.toFun a) (f.toFun (nsmul A j a))) = _
    rw [ab_nsmul_map]

/-! ### `Z2Mod` and `H2` abelian group laws -/

private theorem z2Add_assoc {A : AbGroup} {m : Nat} (x y z : Z2Mod A m) :
    z2Add (z2Add x y) z = z2Add x (z2Add y z) := by
  apply Subtype.ext; apply Prod.ext
  · exact bar2_add_assoc _ _ _
  · exact bar1_add_assoc _ _ _

private theorem z2Zero_add {A : AbGroup} {m : Nat} (x : Z2Mod A m) :
    z2Add (z2Zero A m) x = x := by
  apply Subtype.ext; apply Prod.ext
  · exact bar2_zero_add _
  · exact bar1_zero_add _

private theorem z2Add_comm {A : AbGroup} {m : Nat} (x y : Z2Mod A m) :
    z2Add x y = z2Add y x := by
  apply Subtype.ext; apply Prod.ext
  · exact bar2_add_comm _ _
  · exact bar1_add_comm _ _

private theorem z2Add_left_neg {A : AbGroup} {m : Nat} (x : Z2Mod A m) :
    z2Add (z2Neg x) x = z2Zero A m := by
  apply Subtype.ext; apply Prod.ext
  · exact bar2_add_left_neg _
  · exact bar1_add_left_neg _

private def h2Group (A : AbGroup) (m : Nat) : AbGroup where
  Carrier := H2 A m
  zero := h2Zero A m
  add := h2Add
  neg := h2Neg
  add_assoc x y z := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c => exact congrArg (Quot.mk _) (z2Add_assoc a b c)
  zero_add x := by
    induction x using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (z2Zero_add a)
  add_comm x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact congrArg (Quot.mk _) (z2Add_comm a b)
  add_left_neg x := by
    induction x using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (z2Add_left_neg a)

private theorem h2Add_assoc {A : AbGroup} {m : Nat} (x y z : H2 A m) :
    h2Add (h2Add x y) z = h2Add x (h2Add y z) := (h2Group A m).add_assoc x y z

private theorem h2Zero_add {A : AbGroup} {m : Nat} (x : H2 A m) :
    h2Add (h2Zero A m) x = x := (h2Group A m).zero_add x

private theorem h2Add_zero {A : AbGroup} {m : Nat} (x : H2 A m) :
    h2Add x (h2Zero A m) = x := ab_add_zero (h2Group A m) x

private theorem h2Add_comm {A : AbGroup} {m : Nat} (x y : H2 A m) :
    h2Add x y = h2Add y x := (h2Group A m).add_comm x y

private theorem h2Add_left_neg {A : AbGroup} {m : Nat} (x : H2 A m) :
    h2Add (h2Neg x) x = h2Zero A m := (h2Group A m).add_left_neg x

private theorem h2Add_right_neg {A : AbGroup} {m : Nat} (x : H2 A m) :
    h2Add x (h2Neg x) = h2Zero A m := ab_add_right_neg (h2Group A m) x

private theorem h2Neg_add {A : AbGroup} {m : Nat} (x y : H2 A m) :
    h2Neg (h2Add x y) = h2Add (h2Neg y) (h2Neg x) := ab_neg_add (h2Group A m) x y

private theorem h2Neg_zero {A : AbGroup} {m : Nat} :
    h2Neg (h2Zero A m) = h2Zero A m := ab_neg_zero (h2Group A m)

private theorem h2_eq_of_sub_zero {A : AbGroup} {m : Nat} (x y : H2 A m)
    (h : h2Add x (h2Neg y) = h2Zero A m) : x = y := ab_eq_of_sub_zero (h2Group A m) x y h

private theorem h2Map_add {A B : AbGroup} {m : Nat} (f : AbHom A B) (x y : H2 A m) :
    h2Map f (h2Add x y) = h2Add (h2Map f x) (h2Map f y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext; apply Prod.ext
      · exact (bar2MapHom f).map_add a.1.1 b.1.1
      · exact (bar1MapHom f).map_add a.1.2 b.1.2

private theorem h2Map_neg {A B : AbGroup} {m : Nat} (f : AbHom A B) (x : H2 A m) :
    h2Map f (h2Neg x) = h2Neg (h2Map f x) := by
  induction x using Quot.ind with
  | _ a =>
    apply congrArg (Quot.mk _)
    apply Subtype.ext; apply Prod.ext
    · exact (bar2MapHom f).map_neg a.1.1
    · exact (bar1MapHom f).map_neg a.1.2

private theorem h2Map_zero {A B : AbGroup} {m : Nat} (f : AbHom A B) :
    h2Map f (h2Zero A m) = h2Zero B m := by
  apply congrArg (Quot.mk _)
  apply Subtype.ext; apply Prod.ext <;> rfl

private theorem betaH2_add {A : AbGroup} {m : Nat} (x y : H2 A m) :
    betaH2 A m (h2Add x y) = torAdd (betaH2 A m x) (betaH2 A m y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply Subtype.ext
      exact bar1Eval_add a.1.2 b.1.2

private theorem betaH2_neg_val {A : AbGroup} {m : Nat} (x : H2 A m) :
    (betaH2 A m (h2Neg x)).1 = A.neg (betaH2 A m x).1 := by
  induction x using Quot.ind with
  | _ a => exact bar1Eval_neg a.1.2

private theorem betaH2_natural {A B : AbGroup} {m : Nat} (f : AbHom A B) (x : H2 A m) :
    torMap f (betaH2 A m x) = betaH2 B m (h2Map f x) := by
  induction x using Quot.ind with
  | _ a =>
    apply Subtype.ext
    exact (bar1Eval_map f a.1.2).symm

private theorem betaH2_secH2 (A : AbGroup) (m : Nat) (a : TorSub A m) :
    betaH2 A m (secH2 A m a) = a :=
  Subtype.ext rfl

private theorem h2Map_secH2 {A B : AbGroup} {m : Nat} (f : AbHom A B) (a : TorSub A m) :
    h2Map f (secH2 A m a) = secH2 B m (torMap f a) := by
  apply congrArg (Quot.mk _)
  apply Subtype.ext; apply Prod.ext
  · exact bar2Map_torChain f m a.1
  · rfl

/-! ## Section 2: Helper for cancelling sums in `Bar2 A` -/

/-- Signed sum of elements of `Bar2 A`: `(true, x)` adds `+x`, `(false, x)` adds `-x`. -/
private def bar2SignedSum {A : AbGroup} : List (Bool × Bar2 A) → Bar2 A
  | [] => bar2Zero A
  | (true, x) :: xs => bar2Add x (bar2SignedSum xs)
  | (false, x) :: xs => bar2Add (bar2Neg x) (bar2SignedSum xs)

private theorem bar2SignedSum_append {A : AbGroup} (l1 l2 : List (Bool × Bar2 A)) :
    bar2SignedSum (l1 ++ l2) = bar2Add (bar2SignedSum l1) (bar2SignedSum l2) := by
  induction l1 with
  | nil => exact (bar2_zero_add _).symm
  | cons p ps ih =>
    rcases p with ⟨s, x⟩
    cases s with
    | true =>
      show bar2Add x (bar2SignedSum (ps ++ l2)) = bar2Add (bar2Add x (bar2SignedSum ps)) (bar2SignedSum l2)
      rw [ih, bar2_add_assoc]
    | false =>
      show bar2Add (bar2Neg x) (bar2SignedSum (ps ++ l2)) =
        bar2Add (bar2Add (bar2Neg x) (bar2SignedSum ps)) (bar2SignedSum l2)
      rw [ih, bar2_add_assoc]

private theorem bar2SignedSum_cons_swap {A : AbGroup} (p q : Bool × Bar2 A) (l : List (Bool × Bar2 A)) :
    bar2SignedSum (p :: q :: l) = bar2SignedSum (q :: p :: l) := by
  rcases p with ⟨s1, x1⟩; rcases q with ⟨s2, x2⟩
  cases s1 <;> cases s2
  · show bar2Add (bar2Neg x1) (bar2Add (bar2Neg x2) (bar2SignedSum l)) =
      bar2Add (bar2Neg x2) (bar2Add (bar2Neg x1) (bar2SignedSum l))
    rw [← bar2_add_assoc, bar2_add_comm (bar2Neg x1) (bar2Neg x2), bar2_add_assoc]
  · show bar2Add (bar2Neg x1) (bar2Add x2 (bar2SignedSum l)) =
      bar2Add x2 (bar2Add (bar2Neg x1) (bar2SignedSum l))
    rw [← bar2_add_assoc, bar2_add_comm (bar2Neg x1) x2, bar2_add_assoc]
  · show bar2Add x1 (bar2Add (bar2Neg x2) (bar2SignedSum l)) =
      bar2Add (bar2Neg x2) (bar2Add x1 (bar2SignedSum l))
    rw [← bar2_add_assoc, bar2_add_comm x1 (bar2Neg x2), bar2_add_assoc]
  · show bar2Add x1 (bar2Add x2 (bar2SignedSum l)) =
      bar2Add x2 (bar2Add x1 (bar2SignedSum l))
    rw [← bar2_add_assoc, bar2_add_comm x1 x2, bar2_add_assoc]

private def listRemoveAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: listRemoveAt n xs

private def listGetAt {α : Type} (d : α) : Nat → List α → α
  | _, [] => d
  | 0, x :: _ => x
  | n + 1, _ :: xs => listGetAt d n xs

private theorem bar2SignedSum_moveAt {A : AbGroup} (k : Nat) (l : List (Bool × Bar2 A))
    (hk : k < l.length) :
    bar2SignedSum l = bar2SignedSum (listGetAt (true, bar2Zero A) k l :: listRemoveAt k l) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => cases hk
    | cons _ _ => rfl
  | succ k ih =>
    cases l with
    | nil => cases hk
    | cons x xs =>
      have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
      have h1 : bar2SignedSum (x :: xs) =
          bar2SignedSum (x :: listGetAt (true, bar2Zero A) k xs :: listRemoveAt k xs) := by
        rcases x with ⟨s, v⟩
        cases s with
        | true => exact congrArg (bar2Add v) (ih xs hk')
        | false => exact congrArg (bar2Add (bar2Neg v)) (ih xs hk')
      exact Eq.trans h1 (bar2SignedSum_cons_swap x (listGetAt (true, bar2Zero A) k xs) (listRemoveAt k xs))

private theorem bar2SignedSum_cancel_head {A : AbGroup} (x : Bar2 A) (l : List (Bool × Bar2 A)) :
    bar2SignedSum ((true, x) :: (false, x) :: l) = bar2SignedSum l := by
  show bar2Add x (bar2Add (bar2Neg x) (bar2SignedSum l)) = bar2SignedSum l
  rw [← bar2_add_assoc, bar2_add_right_neg, bar2_zero_add]

private theorem bar2SignedSum_cancel_head' {A : AbGroup} (x : Bar2 A) (l : List (Bool × Bar2 A)) :
    bar2SignedSum ((false, x) :: (true, x) :: l) = bar2SignedSum l := by
  show bar2Add (bar2Neg x) (bar2Add x (bar2SignedSum l)) = bar2SignedSum l
  rw [← bar2_add_assoc, bar2_add_left_neg, bar2_zero_add]

private theorem bar2SignedSum_move_to_front {A : AbGroup} (l1 : List (Bool × Bar2 A))
    (p : Bool × Bar2 A) (l2 : List (Bool × Bar2 A)) :
    bar2SignedSum (l1 ++ p :: l2) = bar2SignedSum (p :: (l1 ++ l2)) := by
  induction l1 with
  | nil => rfl
  | cons q qs ih =>
    show bar2SignedSum (q :: (qs ++ p :: l2)) = bar2SignedSum (p :: q :: (qs ++ l2))
    rw [bar2SignedSum_cons_swap p q]
    rcases q with ⟨s, x⟩
    cases s with
    | true => exact congrArg (bar2Add x) ih
    | false => exact congrArg (bar2Add (bar2Neg x)) ih

private theorem bar2_d3_expand {A : AbGroup} (a b c : A.Carrier) :
    barD3 a b c = bar2SignedSum
      [(true, bar2Gen b c), (false, bar2Gen (A.add a b) c),
       (true, bar2Gen a (A.add b c)), (false, bar2Gen a b)] := by
  unfold barD3
  simp only [bar2SignedSum, bar2_add_zero]
  rw [bar2_add_assoc]

private theorem bar2_neg_d3_expand {A : AbGroup} (a b c : A.Carrier) :
    bar2Neg (barD3 a b c) = bar2SignedSum
      [(false, bar2Gen b c), (true, bar2Gen (A.add a b) c),
       (false, bar2Gen a (A.add b c)), (true, bar2Gen a b)] := by
  unfold barD3
  simp only [bar2SignedSum, bar2_add_zero]
  rw [bar2_neg_add, bar2_neg_add, bar2_neg_add, bar2_neg_neg, bar2_neg_neg]
  rw [bar2_add_comm (bar2Add (bar2Gen a b) (bar2Neg (bar2Gen a (A.add b c))))]
  rw [bar2_add_comm (bar2Gen (A.add a b) c) (bar2Neg (bar2Gen b c))]
  rw [bar2_add_comm (bar2Gen a b) (bar2Neg (bar2Gen a (A.add b c)))]
  rw [bar2_add_assoc]

/-! ## Section 3: Clause 1 — `iota : Λ²(A/2) -> H₂(A, Z/2)` and quadratic Pontryagin law -/

private def iotaExpr (A : AbGroup) : Ext2Expr A → H2 A 2
  | .zero => h2Zero A 2
  | .wedge a b => Quot.mk _ (pontryaginCycle 2 a b)
  | .add x y => h2Add (iotaExpr A x) (iotaExpr A y)
  | .neg x => h2Neg (iotaExpr A x)

private theorem pontryagin_twice_zero {A : AbGroup} (a b : A.Carrier) :
    h2Add (Quot.mk (H2Rel A 2) (pontryaginCycle 2 a b))
          (Quot.mk (H2Rel A 2) (pontryaginCycle 2 a b)) = h2Zero A 2 := by
  let u := bar2Add (bar2Gen a b) (bar2Neg (bar2Gen b a))
  have hmod : z2Add (pontryaginCycle 2 a b) (pontryaginCycle 2 a b) = modCycle 2 u := by
    apply Subtype.ext; apply Prod.ext
    · show bar2Add u u = bar2Add (bar2Add (bar2Zero A) u) u
      rw [bar2_zero_add]
    · show bar1Add (bar1Zero A) (bar1Zero A) = barD2 u
      rw [bar1_zero_add]
      have hpc : barD2 u = bar1Nsmul 2 (bar1Zero A) := (pontryaginCycle 2 a b).2
      rw [hpc]
      show bar1Zero A = bar1Add (bar1Add (bar1Zero A) (bar1Zero A)) (bar1Zero A)
      rw [bar1_zero_add, bar1_zero_add]
  change Quot.mk (H2Rel A 2) (z2Add (pontryaginCycle 2 a b) (pontryaginCycle 2 a b)) = _
  rw [hmod]
  exact Quot.sound (H2Rel.mod_zero u)

private theorem iotaExpr_twice_zero (A : AbGroup) (e : Ext2Expr A) :
    h2Add (iotaExpr A e) (iotaExpr A e) = h2Zero A 2 := by
  induction e with
  | zero => exact h2Zero_add _
  | wedge a b => exact pontryagin_twice_zero a b
  | add x y ih1 ih2 =>
    show h2Add (h2Add (iotaExpr A x) (iotaExpr A y)) (h2Add (iotaExpr A x) (iotaExpr A y)) = h2Zero A 2
    rw [h2Add_assoc (iotaExpr A x), ← h2Add_assoc (iotaExpr A y) (iotaExpr A x),
        h2Add_comm (iotaExpr A y) (iotaExpr A x), h2Add_assoc (iotaExpr A x) (iotaExpr A y),
        ← h2Add_assoc (iotaExpr A x) (iotaExpr A x), ih1, ih2, h2Zero_add]
  | neg x ih =>
    show h2Add (h2Neg (iotaExpr A x)) (h2Neg (iotaExpr A x)) = h2Zero A 2
    rw [← h2Neg_add, ih]
    exact ab_neg_zero (h2Group A 2)

private theorem pontryagin_add_left {A : AbGroup} (a b c : A.Carrier) :
    Quot.mk (H2Rel A 2) (pontryaginCycle 2 (A.add a b) c) =
      h2Add (Quot.mk (H2Rel A 2) (pontryaginCycle 2 a c))
            (Quot.mk (H2Rel A 2) (pontryaginCycle 2 b c)) := by
  apply Eq.symm
  apply h2_eq_of_sub_zero
  -- Show (p(a,c) + p(b,c)) - p(a+b,c) = d3(a,b,c) - d3(a,c,b) + d3(c,a,b) in Z2Mod A 2
  have h1 : bar2Add (bar2Add (bar2Add (bar2Gen a c) (bar2Neg (bar2Gen c a)))
              (bar2Add (bar2Gen b c) (bar2Neg (bar2Gen c b))))
            (bar2Neg (bar2Add (bar2Gen (A.add a b) c) (bar2Neg (bar2Gen c (A.add a b))))) =
            bar2Add (bar2Add (barD3 a b c) (bar2Neg (barD3 a c b))) (barD3 c a b) := by
    rw [bar2_d3_expand a b c, bar2_neg_d3_expand a c b, bar2_d3_expand c a b,
        ← bar2SignedSum_append, ← bar2SignedSum_append]
    -- Rewrite LHS into bar2SignedSum
    have hlhs : bar2Add (bar2Add (bar2Add (bar2Gen a c) (bar2Neg (bar2Gen c a)))
                  (bar2Add (bar2Gen b c) (bar2Neg (bar2Gen c b))))
                (bar2Neg (bar2Add (bar2Gen (A.add a b) c) (bar2Neg (bar2Gen c (A.add a b))))) =
                bar2SignedSum
                  [(true, bar2Gen a c), (false, bar2Gen c a),
                   (true, bar2Gen b c), (false, bar2Gen c b),
                   (true, bar2Gen c (A.add a b)), (false, bar2Gen (A.add a b) c)] := by
      rw [bar2_neg_add, bar2_neg_neg]
      simp only [bar2SignedSum, bar2_add_zero, bar2_add_assoc]
    rw [hlhs]
    -- Simplify RHS list by cancelling matching pairs
    simp only [List.cons_append, List.nil_append]
    rw [A.add_comm c b, A.add_comm c a]
    -- RHS list is:
    -- [(+,bc), (-,(a+b)c), (+,a(b+c)), (-,ab), (-,cb), (+,(a+c)b), (-,a(b+c)), (+,ac), (+,ab), (-,(a+c)b), (+,c(a+b)), (-,ca)]
    apply Eq.symm
    -- Cancel (+,a(b+c)) [idx 2] and (-,a(b+c)) [idx 6]:
    rw [bar2SignedSum_moveAt 6 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [bar2SignedSum_moveAt 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [bar2SignedSum_cancel_head]
    -- Now 10: [(+,bc), (-,(a+b)c), (-,ab), (-,cb), (+,(a+c)b), (+,ac), (+,ab), (-,(a+c)b), (+,c(a+b)), (-,ca)]
    -- Cancel (-,ab) [idx 2] and (+,ab) [idx 6]:
    rw [bar2SignedSum_moveAt 6 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [bar2SignedSum_moveAt 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [bar2SignedSum_cancel_head']
    -- Now 8: [(+,bc), (-,(a+b)c), (-,cb), (+,(a+c)b), (+,ac), (-,(a+c)b), (+,c(a+b)), (-,ca)]
    -- Cancel (+,(a+c)b) [idx 3] and (-,(a+c)b) [idx 5]:
    rw [bar2SignedSum_moveAt 5 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [bar2SignedSum_moveAt 4 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    rw [bar2SignedSum_cancel_head]
    -- Now 6: [(+,bc), (-,(a+b)c), (-,cb), (+,ac), (+,c(a+b)), (-,ca)]
    -- Match RHS: [(+,ac), (-,ca), (+,bc), (-,cb), (+,c(a+b)), (-,(a+b)c)]
    rw [bar2SignedSum_moveAt 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    apply congrArg (bar2Add (bar2Gen a c))
    rw [bar2SignedSum_moveAt 4 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
    apply congrArg (bar2Add (bar2Neg (bar2Gen c a)))
    apply congrArg (bar2Add (bar2Gen b c))
    rw [bar2SignedSum_cons_swap (false, bar2Gen (A.add a b) c) (false, bar2Gen c b)]
    apply congrArg (bar2Add (bar2Neg (bar2Gen c b)))
    rw [bar2SignedSum_cons_swap (false, bar2Gen (A.add a b) c) (true, bar2Gen c (A.add a b))]
  have hz : z2Add (z2Add (pontryaginCycle 2 a c) (pontryaginCycle 2 b c))
              (z2Neg (pontryaginCycle 2 (A.add a b) c)) =
            z2Add (z2Add (d3Cycle 2 a b c) (z2Neg (d3Cycle 2 a c b))) (d3Cycle 2 c a b) := by
    apply Subtype.ext; apply Prod.ext
    · exact h1
    · show bar1Add (bar1Add (bar1Zero A) (bar1Zero A)) (bar1Neg (bar1Zero A)) =
        bar1Add (bar1Add (bar1Zero A) (bar1Neg (bar1Zero A))) (bar1Zero A)
      rw [bar1_neg_zero, bar1_zero_add, bar1_zero_add]
  change Quot.mk (H2Rel A 2) _ = h2Zero A 2
  rw [hz]
  change h2Add (h2Add (Quot.mk _ (d3Cycle 2 a b c)) (h2Neg (Quot.mk _ (d3Cycle 2 a c b))))
      (Quot.mk _ (d3Cycle 2 c a b)) = h2Zero A 2
  rw [Quot.sound (H2Rel.d3_zero a b c), Quot.sound (H2Rel.d3_zero a c b),
      Quot.sound (H2Rel.d3_zero c a b)]
  show h2Add (h2Add (h2Zero A 2) (h2Neg (h2Zero A 2))) (h2Zero A 2) = h2Zero A 2
  rw [h2Neg_zero, h2Zero_add, h2Zero_add]

private theorem pontryagin_swap {A : AbGroup} (a b : A.Carrier) :
    Quot.mk (H2Rel A 2) (pontryaginCycle 2 b a) =
      h2Neg (Quot.mk (H2Rel A 2) (pontryaginCycle 2 a b)) := by
  apply congrArg (Quot.mk _)
  apply Subtype.ext; apply Prod.ext
  · show bar2Add (bar2Gen b a) (bar2Neg (bar2Gen a b)) =
      bar2Neg (bar2Add (bar2Gen a b) (bar2Neg (bar2Gen b a)))
    rw [bar2_neg_add, bar2_neg_neg]
  · exact bar1_neg_zero.symm

private theorem pontryagin_add_right {A : AbGroup} (a b c : A.Carrier) :
    Quot.mk (H2Rel A 2) (pontryaginCycle 2 a (A.add b c)) =
      h2Add (Quot.mk (H2Rel A 2) (pontryaginCycle 2 a b))
            (Quot.mk (H2Rel A 2) (pontryaginCycle 2 a c)) := by
  rw [pontryagin_swap (A.add b c) a, pontryagin_add_left b c a]
  let xb : H2 A 2 := Quot.mk (H2Rel A 2) (pontryaginCycle 2 b a)
  let xc : H2 A 2 := Quot.mk (H2Rel A 2) (pontryaginCycle 2 c a)
  have h1 : h2Neg (h2Add xb xc) = h2Add (h2Neg xc) (h2Neg xb) := h2Neg_add xb xc
  have h2 : h2Add (h2Neg xc) (h2Neg xb) = h2Add (h2Neg xb) (h2Neg xc) := h2Add_comm (h2Neg xc) (h2Neg xb)
  exact Eq.trans (Eq.trans h1 h2)
    (Eq.trans (congrArg (fun t => h2Add t (h2Neg xc)) (pontryagin_swap b a).symm)
      (congrArg (fun t => h2Add _ t) (pontryagin_swap c a).symm))

private def iotaMap (A : AbGroup) : Ext2 A 2 → H2 A 2 :=
  Quot.lift (iotaExpr A) (by
    intro x y h
    induction h with
    | add_assoc a b c => exact h2Add_assoc _ _ _
    | zero_add a => exact h2Zero_add _
    | add_comm a b => exact h2Add_comm _ _
    | add_left_neg a => exact h2Add_left_neg _
    | nsmul_zero a =>
      show h2Add (h2Add (h2Zero A 2) (iotaExpr A a)) (iotaExpr A a) = h2Zero A 2
      rw [h2Zero_add]
      exact iotaExpr_twice_zero A a
    | wedge_add_left a b c => exact pontryagin_add_left a b c
    | wedge_add_right a b c => exact pontryagin_add_right a b c
    | wedge_diag a =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext; apply Prod.ext
      · exact bar2_add_right_neg (bar2Gen a a)
      · rfl
    | add_cong _ _ ih1 ih2 => show h2Add _ _ = h2Add _ _; rw [ih1, ih2]
    | neg_cong _ ih => show h2Neg _ = h2Neg _; rw [ih]
    | refl _ => rfl)

private theorem iotaMap_add (A : AbGroup) (x y : Ext2 A 2) :
    iotaMap A (ext2Add x y) = h2Add (iotaMap A x) (iotaMap A y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => rfl

private theorem iotaMap_natural (A B : AbGroup) (f : AbHom A B) (x : Ext2 A 2) :
    h2Map f (iotaMap A x) = iotaMap B (ext2Map f x) := by
  induction x using Quot.ind with
  | _ e =>
    induction e with
    | zero => exact h2Map_zero f
    | wedge a b =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext; apply Prod.ext <;> rfl
    | add p q ih1 ih2 =>
      have h1 : h2Map f (iotaExpr A p) = iotaExpr B (ext2ExprMap f p) := ih1
      have h2 : h2Map f (iotaExpr A q) = iotaExpr B (ext2ExprMap f q) := ih2
      show h2Map f (h2Add (iotaExpr A p) (iotaExpr A q)) = h2Add (iotaExpr B _) (iotaExpr B _)
      rw [h2Map_add, h1, h2]
    | neg p ih =>
      have h1 : h2Map f (iotaExpr A p) = iotaExpr B (ext2ExprMap f p) := ih
      show h2Map f (h2Neg (iotaExpr A p)) = h2Neg (iotaExpr B _)
      rw [h2Map_neg, h1]

private theorem betaH2_iotaMap (A : AbGroup) (x : Ext2 A 2) :
    betaH2 A 2 (iotaMap A x) = torZero A 2 := by
  induction x using Quot.ind with
  | _ e =>
    induction e with
    | zero => rfl
    | wedge a b => rfl
    | add p q ih1 ih2 =>
      have h1 : betaH2 A 2 (iotaExpr A p) = torZero A 2 := ih1
      have h2 : betaH2 A 2 (iotaExpr A q) = torZero A 2 := ih2
      show betaH2 A 2 (h2Add (iotaExpr A p) (iotaExpr A q)) = torZero A 2
      rw [betaH2_add, h1, h2]
      apply Subtype.ext
      exact A.zero_add A.zero
    | neg p ih =>
      have h1 : betaH2 A 2 (iotaExpr A p) = torZero A 2 := ih
      show betaH2 A 2 (h2Neg (iotaExpr A p)) = torZero A 2
      apply Subtype.ext
      rw [betaH2_neg_val, h1]
      exact ab_neg_zero A

/-- Exact quadratic Pontryagin-square law at `p = 2`:
`secH2 A 2 (a + b) = secH2 A 2 a + secH2 A 2 b + iotaMap A (a ∧ b)`. -/
private theorem secH2_quad_p2 (A : AbGroup) (a b : TorSub A 2) :
    secH2 A 2 (torAdd a b) =
      h2Add (h2Add (secH2 A 2 a) (secH2 A 2 b)) (iotaMap A (ext2Wedge 2 a.1 b.1)) := by
  have ha2 : A.add a.1 a.1 = A.zero := by
    have h := a.2
    change A.add (A.add A.zero a.1) a.1 = A.zero at h
    rw [A.zero_add] at h
    exact h
  have hb2 : A.add b.1 b.1 = A.zero := by
    have h := b.2
    change A.add (A.add A.zero b.1) b.1 = A.zero at h
    rw [A.zero_add] at h
    exact h
  have htor2 : ∀ x : A.Carrier, torChain A 2 x = bar2Gen x x := by
    intro x
    show bar2Add (bar2Add (bar2Zero A) (bar2Gen x A.zero)) (bar2Gen x (A.add A.zero x)) = bar2Gen x x
    rw [bar2_gen_zero_right, bar2_zero_add, bar2_zero_add, A.zero_add]
  apply h2_eq_of_sub_zero
  have hsec2_pf : ∀ x : TorSub A 2, barD2 (torChain A 2 x.1) = bar1Nsmul 2 (bar1Gen x.1) := by
    intro x
    have hx2 : A.add x.1 x.1 = A.zero := by
      have h := x.2
      change A.add (A.add A.zero x.1) x.1 = A.zero at h
      rw [A.zero_add] at h
      exact h
    rw [htor2]
    show bar1Add (bar1Add (bar1Gen x.1) (bar1Neg (bar1Gen (A.add x.1 x.1)))) (bar1Gen x.1) =
      bar1Add (bar1Add (bar1Zero A) (bar1Gen x.1)) (bar1Gen x.1)
    have h0 : bar1Gen A.zero = bar1Zero A := Quot.sound Bar1Rel.gen_zero
    rw [hx2, h0, bar1_neg_zero, bar1_add_zero, bar1_zero_add]
  let sc (x : TorSub A 2) : Z2Mod A 2 := ⟨(torChain A 2 x.1, bar1Gen x.1), hsec2_pf x⟩
  have hsc_eq : ∀ x : TorSub A 2, secH2 A 2 x = Quot.mk (H2Rel A 2) (sc x) := by
    intro x; rfl
  -- Compare Z2Mod representatives with d3Cycle 2 a a b - d3Cycle 2 b a (a+b) - modCycle 2 [a|b]
  have hz : z2Add (sc (torAdd a b))
      (z2Neg (z2Add (z2Add (sc a) (sc b)) (pontryaginCycle 2 a.1 b.1))) =
      z2Add (z2Add (d3Cycle 2 a.1 a.1 b.1) (z2Neg (d3Cycle 2 b.1 a.1 (A.add a.1 b.1))))
        (z2Neg (modCycle 2 (bar2Gen a.1 b.1))) := by
    apply Subtype.ext; apply Prod.ext
    · -- First component (Bar2 A)
      show bar2Add (torChain A 2 (A.add a.1 b.1))
          (bar2Neg (bar2Add (bar2Add (torChain A 2 a.1) (torChain A 2 b.1))
            (bar2Add (bar2Gen a.1 b.1) (bar2Neg (bar2Gen b.1 a.1))))) =
        bar2Add (bar2Add (barD3 a.1 a.1 b.1) (bar2Neg (barD3 b.1 a.1 (A.add a.1 b.1))))
          (bar2Neg (bar2Nsmul 2 (bar2Gen a.1 b.1)))
      rw [htor2, htor2, htor2]
      have h2ab : bar2Nsmul 2 (bar2Gen a.1 b.1) = bar2Add (bar2Gen a.1 b.1) (bar2Gen a.1 b.1) := by
        show bar2Add (bar2Add (bar2Zero A) (bar2Gen a.1 b.1)) (bar2Gen a.1 b.1) = _
        rw [bar2_zero_add]
      rw [h2ab, bar2_d3_expand a.1 a.1 b.1, bar2_neg_d3_expand b.1 a.1 (A.add a.1 b.1)]
      -- Simplify LHS into bar2SignedSum
      have hlhs : bar2Add (bar2Gen (A.add a.1 b.1) (A.add a.1 b.1))
            (bar2Neg (bar2Add (bar2Add (bar2Gen a.1 a.1) (bar2Gen b.1 b.1))
              (bar2Add (bar2Gen a.1 b.1) (bar2Neg (bar2Gen b.1 a.1))))) =
          bar2SignedSum
            [(true, bar2Gen (A.add a.1 b.1) (A.add a.1 b.1)),
             (true, bar2Gen b.1 a.1), (false, bar2Gen a.1 b.1),
             (false, bar2Gen b.1 b.1), (false, bar2Gen a.1 a.1)] := by
        rw [bar2_neg_add, bar2_neg_add, bar2_neg_add, bar2_neg_neg]
        simp only [bar2SignedSum, bar2_add_zero, bar2_add_assoc]
      rw [hlhs]
      -- Simplify RHS into bar2SignedSum
      have hrhs : bar2Add
            (bar2Add
              (bar2SignedSum [(true, bar2Gen a.1 b.1), (false, bar2Gen (A.add a.1 a.1) b.1),
                              (true, bar2Gen a.1 (A.add a.1 b.1)), (false, bar2Gen a.1 a.1)])
              (bar2SignedSum [(false, bar2Gen a.1 (A.add a.1 b.1)),
                              (true, bar2Gen (A.add b.1 a.1) (A.add a.1 b.1)),
                              (false, bar2Gen b.1 (A.add a.1 (A.add a.1 b.1))),
                              (true, bar2Gen b.1 a.1)]))
            (bar2Neg (bar2Add (bar2Gen a.1 b.1) (bar2Gen a.1 b.1))) =
          bar2SignedSum
            [(true, bar2Gen a.1 b.1), (false, bar2Gen (A.add a.1 a.1) b.1),
             (true, bar2Gen a.1 (A.add a.1 b.1)), (false, bar2Gen a.1 a.1),
             (false, bar2Gen a.1 (A.add a.1 b.1)),
             (true, bar2Gen (A.add b.1 a.1) (A.add a.1 b.1)),
             (false, bar2Gen b.1 (A.add a.1 (A.add a.1 b.1))),
             (true, bar2Gen b.1 a.1),
             (false, bar2Gen a.1 b.1), (false, bar2Gen a.1 b.1)] := by
        rw [bar2_neg_add]
        have htail : bar2Add (bar2Neg (bar2Gen a.1 b.1)) (bar2Neg (bar2Gen a.1 b.1)) =
            bar2SignedSum [(false, bar2Gen a.1 b.1), (false, bar2Gen a.1 b.1)] := by
          simp only [bar2SignedSum, bar2_add_zero]
        rw [htail, ← bar2SignedSum_append, ← bar2SignedSum_append]
        rfl
      rw [hrhs]
      -- Simplify 2a = 0 and b+a = a+b
      have haab : A.add a.1 (A.add a.1 b.1) = b.1 := by
        rw [← A.add_assoc, ha2, A.zero_add]
      rw [ha2, bar2_gen_zero_left, A.add_comm b.1 a.1, haab]
      apply Eq.symm
      -- Remove (false, bar2Zero A) at idx 1
      rw [bar2SignedSum_moveAt 1 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      change bar2Add (bar2Neg (bar2Zero A)) _ = _
      rw [bar2_neg_zero, bar2_zero_add]
      -- Now 9: [(+,ab), (+,a(a+b)), (-,aa), (-,a(a+b)), (+,(a+b)(a+b)), (-,bb), (+,ba), (-,ab), (-,ab)]
      -- Cancel (+,ab) [idx 0] with (-,ab) [idx 7]
      rw [bar2SignedSum_moveAt 7 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_cancel_head']
      -- Now 7: [(+,a(a+b)), (-,aa), (-,a(a+b)), (+,(a+b)(a+b)), (-,bb), (+,ba), (-,ab)]
      -- Cancel (+,a(a+b)) [idx 0] with (-,a(a+b)) [idx 2]
      rw [bar2SignedSum_moveAt 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_cancel_head']
      -- Remaining 5 on LHS: [(-, aa), (+, (a+b)(a+b)), (-, bb), (+, ba), (-, ab)]
      rw [bar2SignedSum_moveAt 1 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      apply congrArg (bar2Add (bar2Gen (A.add a.1 b.1) (A.add a.1 b.1)))
      -- Remaining 4: [(-, aa), (-, bb), (+, ba), (-, ab)] vs [(+, ba), (-, ab), (-, bb), (-, aa)]
      rw [bar2SignedSum_moveAt 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      apply congrArg (bar2Add (bar2Gen b.1 a.1))
      rw [bar2SignedSum_moveAt 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      apply congrArg (bar2Add (bar2Neg (bar2Gen a.1 b.1)))
      rw [bar2SignedSum_cons_swap (false, bar2Gen a.1 a.1) (false, bar2Gen b.1 b.1)]
    · -- Second component (Bar1 A)
      show bar1Add (bar1Gen (A.add a.1 b.1))
          (bar1Neg (bar1Add (bar1Add (bar1Gen a.1) (bar1Gen b.1)) (bar1Zero A))) =
        bar1Add (bar1Add (bar1Zero A) (bar1Neg (bar1Zero A)))
          (bar1Neg (bar1Add (bar1Add (bar1Gen b.1) (bar1Neg (bar1Gen (A.add a.1 b.1)))) (bar1Gen a.1)))
      rw [bar1_add_zero, bar1_neg_zero, bar1_zero_add, bar1_zero_add]
      rw [bar1_neg_add, bar1_neg_add, bar1_neg_add, bar1_neg_neg]
      rw [bar1_add_comm (bar1Neg (bar1Gen a.1)), bar1_add_assoc (bar1Gen (A.add a.1 b.1)),
          bar1_add_comm (bar1Neg (bar1Gen b.1)) (bar1Neg (bar1Gen a.1))]
  -- Finish in H2 A 2
  rw [hsc_eq (torAdd a b), hsc_eq a, hsc_eq b]
  change Quot.mk (H2Rel A 2) (z2Add (sc (torAdd a b))
      (z2Neg (z2Add (z2Add (sc a) (sc b)) (pontryaginCycle 2 a.1 b.1)))) = h2Zero A 2
  rw [hz]
  change h2Add (h2Add (Quot.mk _ (d3Cycle 2 a.1 a.1 b.1))
      (h2Neg (Quot.mk _ (d3Cycle 2 b.1 a.1 (A.add a.1 b.1)))))
      (h2Neg (Quot.mk _ (modCycle 2 (bar2Gen a.1 b.1)))) = h2Zero A 2
  rw [Quot.sound (H2Rel.d3_zero a.1 a.1 b.1),
      Quot.sound (H2Rel.d3_zero b.1 a.1 (A.add a.1 b.1)),
      Quot.sound (H2Rel.mod_zero (bar2Gen a.1 b.1))]
  show h2Add (h2Add (h2Zero A 2) (h2Neg (h2Zero A 2))) (h2Neg (h2Zero A 2)) = h2Zero A 2
  rw [h2Neg_zero, h2Zero_add, h2Zero_add]

/-! ## Section 4: Clause 2 — Unconditional non-functoriality obstruction at `p = 2` -/

/-- Explicit mod-2 2-cocycle `ψ([x|y]) = x.1 && y.2` on `B̄₂(V₄)`. -/
private def v4CocycleExpr : Bar2Expr v4Group → Bool
  | .zero => false
  | .gen x y => x.1 && y.2
  | .add u v => xor (v4CocycleExpr u) (v4CocycleExpr v)
  | .neg u => v4CocycleExpr u

private theorem v4CocycleExpr_d3 (a b c : v4Group.Carrier) :
    xor (xor (b.1 && c.2) (xor a.1 b.1 && c.2))
        (xor (a.1 && xor b.2 c.2) (a.1 && b.2)) = false := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

private def v4CocycleBar2 : Bar2 v4Group → Bool :=
  Quot.lift v4CocycleExpr (by
    intro x y h
    induction h with
    | add_assoc a b c => exact z2Group.add_assoc _ _ _
    | zero_add a => exact z2Group.zero_add _
    | add_comm a b => exact z2Group.add_comm _ _
    | add_left_neg a => exact z2Group.add_left_neg _
    | gen_zero_left b => rfl
    | gen_zero_right a => exact Bool.and_false a.1
    | add_cong _ _ ih1 ih2 => show xor _ _ = xor _ _; rw [ih1, ih2]
    | neg_cong _ ih => exact ih
    | refl _ => rfl)

private theorem v4CocycleBar2_add (x y : Bar2 v4Group) :
    v4CocycleBar2 (bar2Add x y) = xor (v4CocycleBar2 x) (v4CocycleBar2 y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => rfl

private theorem v4CocycleBar2_neg (x : Bar2 v4Group) :
    v4CocycleBar2 (bar2Neg x) = v4CocycleBar2 x := by
  induction x using Quot.ind with
  | _ a => rfl

/-- Induced mod-2 cocycle `H₂(V₄, Z/2) -> Bool`. -/
private def v4Cocycle : H2 v4Group 2 → Bool :=
  Quot.lift (fun x => v4CocycleBar2 x.1.1) (by
    intro x y h
    induction h with
    | d3_zero a b c => exact v4CocycleExpr_d3 a b c
    | mod_zero u =>
      show v4CocycleBar2 (bar2Add (bar2Add (bar2Zero v4Group) u) u) = false
      rw [v4CocycleBar2_add, v4CocycleBar2_add]
      show xor (xor false (v4CocycleBar2 u)) (v4CocycleBar2 u) = false
      cases v4CocycleBar2 u <;> rfl
    | add_cong _ _ ih1 ih2 =>
      show v4CocycleBar2 (bar2Add _ _) = v4CocycleBar2 (bar2Add _ _)
      rw [v4CocycleBar2_add, v4CocycleBar2_add, ih1, ih2]
    | neg_cong _ ih =>
      show v4CocycleBar2 (bar2Neg _) = v4CocycleBar2 (bar2Neg _)
      rw [v4CocycleBar2_neg, v4CocycleBar2_neg, ih]
    | refl _ => rfl)

private theorem v4Cocycle_add (x y : H2 v4Group 2) :
    v4Cocycle (h2Add x y) = xor (v4Cocycle x) (v4Cocycle y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact v4CocycleBar2_add a.1.1 b.1.1

private theorem v4_pontryagin_ne_zero :
    Quot.mk (H2Rel v4Group 2) (pontryaginCycle 2 (true, false) (false, true)) ≠
      h2Zero v4Group 2 := by
  intro h
  have h2 := congrArg v4Cocycle h
  cases h2

/-- Integral coefficient of `[true]` in `B̄₁(Z/2)` and of `[true|true]` in `B̄₂(Z/2)`. -/
private def countTrue1Expr : Bar1Expr z2Group → Int
  | .zero => 0
  | .gen b => match b with | true => 1 | false => 0
  | .add x y => countTrue1Expr x + countTrue1Expr y
  | .neg x => -countTrue1Expr x

private def countTrue1 : Bar1 z2Group → Int :=
  Quot.lift countTrue1Expr (by
    intro x y h
    induction h with
    | add_assoc a b c => exact Int.add_assoc _ _ _
    | zero_add a => exact Int.zero_add _
    | add_comm a b => exact Int.add_comm _ _
    | add_left_neg a => exact Int.add_left_neg _
    | gen_zero => rfl
    | add_cong _ _ ih1 ih2 => show _ + _ = _ + _; rw [ih1, ih2]
    | neg_cong _ ih => show -_ = -_; rw [ih]
    | refl _ => rfl)

private def countTT2Expr : Bar2Expr z2Group → Int
  | .zero => 0
  | .gen a b => match a, b with | true, true => 1 | _, _ => 0
  | .add x y => countTT2Expr x + countTT2Expr y
  | .neg x => -countTT2Expr x

private def countTT2 : Bar2 z2Group → Int :=
  Quot.lift countTT2Expr (by
    intro x y h
    induction h with
    | add_assoc a b c => exact Int.add_assoc _ _ _
    | zero_add a => exact Int.zero_add _
    | add_comm a b => exact Int.add_comm _ _
    | add_left_neg a => exact Int.add_left_neg _
    | gen_zero_left b => rfl
    | gen_zero_right a => cases a <;> rfl
    | add_cong _ _ ih1 ih2 => show _ + _ = _ + _; rw [ih1, ih2]
    | neg_cong _ ih => show -_ = -_; rw [ih]
    | refl _ => rfl)

private theorem countTrue1_add (x y : Bar1 z2Group) :
    countTrue1 (bar1Add x y) = countTrue1 x + countTrue1 y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => rfl

private theorem countTrue1_neg (x : Bar1 z2Group) :
    countTrue1 (bar1Neg x) = -countTrue1 x := by
  induction x using Quot.ind with
  | _ a => rfl

/-- Exact integral boundary relation on `Z/2`: `countTrue1 (d₂ z) = countTT2 z + countTT2 z`. -/
private theorem countTrue1_barD2 (z : Bar2 z2Group) :
    countTrue1 (barD2 z) = countTT2 z + countTT2 z := by
  induction z using Quot.ind with
  | _ e =>
    induction e with
    | zero => rfl
    | gen a b => cases a <;> cases b <;> rfl
    | add p q ih1 ih2 =>
      show countTrue1 (bar1Add (barD2 (Quot.mk _ p)) (barD2 (Quot.mk _ q))) =
        (countTT2 (Quot.mk _ p) + countTT2 (Quot.mk _ q)) +
        (countTT2 (Quot.mk _ p) + countTT2 (Quot.mk _ q))
      rw [countTrue1_add, ih1, ih2]
      omega
    | neg p ih =>
      show countTrue1 (bar1Neg (barD2 (Quot.mk _ p))) = -(countTT2 (Quot.mk _ p)) + -(countTT2 (Quot.mk _ p))
      rw [countTrue1_neg, ih]
      omega

private def intMod2 (n : Int) : Bool :=
  decide (n % 2 ≠ 0)

private theorem intMod2_add (m n : Int) :
    intMod2 (m + n) = xor (intMod2 m) (intMod2 n) := by
  unfold intMod2
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    (have hsum : (m + n) % 2 = (m % 2 + n % 2) % 2 := by omega) <;>
    rw [hsum, hm, hn] <;> decide

private theorem intMod2_neg (n : Int) :
    intMod2 (-n) = intMod2 n := by
  unfold intMod2
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with hn | hn <;>
    (have hneg : (-n) % 2 = (2 - n % 2) % 2 := by omega) <;>
    rw [hneg, hn] <;> decide

private theorem bar1Eval_eq_intMod2 (w : Bar1 z2Group) :
    bar1Eval w = intMod2 (countTrue1 w) := by
  induction w using Quot.ind with
  | _ e =>
    induction e with
    | zero => rfl
    | gen b => cases b <;> rfl
    | add p q ih1 ih2 =>
      show xor (bar1Eval (Quot.mk _ p)) (bar1Eval (Quot.mk _ q)) =
        intMod2 (countTrue1 (Quot.mk _ p) + countTrue1 (Quot.mk _ q))
      rw [intMod2_add, ih1, ih2]
    | neg p ih =>
      show bar1Eval (Quot.mk _ p) = intMod2 (-countTrue1 (Quot.mk _ p))
      rw [intMod2_neg, ih]

private def homI1 : AbHom z2Group v4Group where
  toFun b := (b, false)
  map_zero := rfl
  map_add a b := by cases a <;> cases b <;> rfl
  map_neg a := by cases a <;> rfl

private def homI2 : AbHom z2Group v4Group where
  toFun b := (false, b)
  map_zero := rfl
  map_add a b := by cases a <;> cases b <;> rfl
  map_neg a := by cases a <;> rfl

private def homDiag : AbHom z2Group v4Group where
  toFun b := (b, b)
  map_zero := rfl
  map_add a b := by cases a <;> cases b <;> rfl
  map_neg a := by cases a <;> rfl

private theorem v4Cocycle_h2Map_i1 (x : H2 z2Group 2) :
    v4Cocycle (h2Map homI1 x) = false := by
  induction x using Quot.ind with
  | _ c =>
    show v4CocycleBar2 (bar2Map homI1 c.1.1) = false
    generalize c.1.1 = z
    induction z using Quot.ind with
    | _ e =>
      induction e with
      | zero => rfl
      | gen a b => exact Bool.and_false a
      | add p q ih1 ih2 =>
        show xor (v4CocycleBar2 (bar2Map homI1 (Quot.mk _ p)))
                 (v4CocycleBar2 (bar2Map homI1 (Quot.mk _ q))) = false
        rw [ih1, ih2]; rfl
      | neg p ih => exact ih

private theorem v4Cocycle_h2Map_i2 (x : H2 z2Group 2) :
    v4Cocycle (h2Map homI2 x) = false := by
  induction x using Quot.ind with
  | _ c =>
    show v4CocycleBar2 (bar2Map homI2 c.1.1) = false
    generalize c.1.1 = z
    induction z using Quot.ind with
    | _ e =>
      induction e with
      | zero => rfl
      | gen a b => rfl
      | add p q ih1 ih2 =>
        show xor (v4CocycleBar2 (bar2Map homI2 (Quot.mk _ p)))
                 (v4CocycleBar2 (bar2Map homI2 (Quot.mk _ q))) = false
        rw [ih1, ih2]; rfl
      | neg p ih => exact ih

private theorem v4CocycleBar2_bar2Map_diag (z : Bar2 z2Group) :
    v4CocycleBar2 (bar2Map homDiag z) = intMod2 (countTT2 z) := by
  induction z using Quot.ind with
  | _ e =>
    induction e with
    | zero => rfl
    | gen a b => cases a <;> cases b <;> rfl
    | add p q ih1 ih2 =>
      show xor (v4CocycleBar2 (bar2Map homDiag (Quot.mk _ p)))
               (v4CocycleBar2 (bar2Map homDiag (Quot.mk _ q))) =
        intMod2 (countTT2 (Quot.mk _ p) + countTT2 (Quot.mk _ q))
      rw [intMod2_add, ih1, ih2]
    | neg p ih =>
      show v4CocycleBar2 (bar2Map homDiag (Quot.mk _ p)) = intMod2 (-countTT2 (Quot.mk _ p))
      rw [intMod2_neg, ih]

/-- Key identity: for every `x ∈ H₂(Z/2, Z/2)`, `ψ(H₂(Δ)(x)) = β(x)`. -/
private theorem v4Cocycle_h2Map_diag (x : H2 z2Group 2) :
    v4Cocycle (h2Map homDiag x) = (betaH2 z2Group 2 x).1 := by
  induction x using Quot.ind with
  | _ c =>
    show v4CocycleBar2 (bar2Map homDiag c.1.1) = bar1Eval c.1.2
    rw [v4CocycleBar2_bar2Map_diag, bar1Eval_eq_intMod2]
    have hcount : countTT2 c.1.1 = countTrue1 c.1.2 := by
      have h1 := countTrue1_barD2 c.1.1
      rw [c.2] at h1
      have h2 : countTrue1 (bar1Nsmul 2 c.1.2) = countTrue1 c.1.2 + countTrue1 c.1.2 := by
        show countTrue1 (bar1Add (bar1Add (bar1Zero z2Group) c.1.2) c.1.2) = _
        rw [bar1_zero_add, countTrue1_add]
      rw [h2] at h1
      omega
    rw [hcount]

/-- Every element of `Λ²(Z/2)` is zero. -/
private theorem ext2_z2_eq_zero (x : Ext2 z2Group 2) :
    x = ext2Zero z2Group 2 := by
  have hadd_zero : ∀ u : Ext2 z2Group 2, ext2Add u (ext2Zero z2Group 2) = u := by
    intro u
    induction u using Quot.ind with
    | _ a =>
      exact Eq.trans (Quot.sound (Ext2Rel.add_comm _ _)) (Quot.sound (Ext2Rel.zero_add _))
  have hneg_zero : ext2Neg (ext2Zero z2Group 2) = ext2Zero z2Group 2 := by
    have h : ext2Add (ext2Neg (ext2Zero z2Group 2)) (ext2Zero z2Group 2) = ext2Zero z2Group 2 :=
      Quot.sound (Ext2Rel.add_left_neg _)
    rw [hadd_zero] at h
    exact h
  have hwedge_false_left : ∀ b : Bool, ext2Wedge 2 (A := z2Group) false b = ext2Zero z2Group 2 := by
    intro b
    have h1 : ext2Wedge 2 (A := z2Group) false b =
        ext2Add (ext2Wedge 2 (A := z2Group) false b) (ext2Wedge 2 (A := z2Group) false b) :=
      Quot.sound (Ext2Rel.wedge_add_left (A := z2Group) (m := 2) false false b)
    have h2 : ext2Add (ext2Wedge 2 (A := z2Group) false b) (ext2Wedge 2 (A := z2Group) false b) =
        ext2Zero z2Group 2 := by
      have hn : ext2Add (ext2Add (ext2Zero z2Group 2) (ext2Wedge 2 (A := z2Group) false b))
          (ext2Wedge 2 (A := z2Group) false b) = ext2Zero z2Group 2 :=
        Quot.sound (Ext2Rel.nsmul_zero (A := z2Group) (m := 2) (Ext2Expr.wedge false b))
      have hz : ext2Add (ext2Zero z2Group 2) (ext2Wedge 2 (A := z2Group) false b) =
          ext2Wedge 2 (A := z2Group) false b := Quot.sound (Ext2Rel.zero_add _)
      rw [hz] at hn
      exact hn
    exact Eq.trans h1 h2
  have hwedge_false_right : ∀ a : Bool, ext2Wedge 2 (A := z2Group) a false = ext2Zero z2Group 2 := by
    intro a
    have h1 : ext2Wedge 2 (A := z2Group) a false =
        ext2Add (ext2Wedge 2 (A := z2Group) a false) (ext2Wedge 2 (A := z2Group) a false) :=
      Quot.sound (Ext2Rel.wedge_add_right (A := z2Group) (m := 2) a false false)
    have h2 : ext2Add (ext2Wedge 2 (A := z2Group) a false) (ext2Wedge 2 (A := z2Group) a false) =
        ext2Zero z2Group 2 := by
      have hn : ext2Add (ext2Add (ext2Zero z2Group 2) (ext2Wedge 2 (A := z2Group) a false))
          (ext2Wedge 2 (A := z2Group) a false) = ext2Zero z2Group 2 :=
        Quot.sound (Ext2Rel.nsmul_zero (A := z2Group) (m := 2) (Ext2Expr.wedge a false))
      have hz : ext2Add (ext2Zero z2Group 2) (ext2Wedge 2 (A := z2Group) a false) =
          ext2Wedge 2 (A := z2Group) a false := Quot.sound (Ext2Rel.zero_add _)
      rw [hz] at hn
      exact hn
    exact Eq.trans h1 h2
  induction x using Quot.ind with
  | _ e =>
    induction e with
    | zero => rfl
    | wedge a b =>
      cases a with
      | false => exact hwedge_false_left b
      | true =>
        cases b with
        | false => exact hwedge_false_right true
        | true => exact Quot.sound (Ext2Rel.wedge_diag (A := z2Group) (m := 2) true)
    | add p q ih1 ih2 =>
      show ext2Add (Quot.mk _ p) (Quot.mk _ q) = ext2Zero z2Group 2
      rw [ih1, ih2]
      exact Quot.sound (Ext2Rel.zero_add _)
    | neg p ih =>
      show ext2Neg (Quot.mk _ p) = ext2Zero z2Group 2
      rw [ih]
      exact hneg_zero

/-- Core contradiction from any natural additive map `s : ∀ A, _2 A -> H₂(A, Z/2)` with
`β(s Z/2 true) = true`. -/
private theorem no_natural_section_core
    (s : ∀ (A : AbGroup), TorSub A 2 → H2 A 2)
    (hadd : ∀ A a b, s A (torAdd a b) = h2Add (s A a) (s A b))
    (hnat : ∀ A B (f : AbHom A B) a, h2Map f (s A a) = s B (torMap f a))
    (hbeta : (betaH2 z2Group 2 (s z2Group ⟨true, rfl⟩)).1 = true) : False := by
  let t : TorSub z2Group 2 := ⟨true, rfl⟩
  let e1 : TorSub v4Group 2 := ⟨(true, false), rfl⟩
  let e2 : TorSub v4Group 2 := ⟨(false, true), rfl⟩
  let e12 : TorSub v4Group 2 := ⟨(true, true), rfl⟩
  have he12 : torAdd e1 e2 = e12 := Subtype.ext rfl
  have hi1 : torMap homI1 t = e1 := Subtype.ext rfl
  have hi2 : torMap homI2 t = e2 := Subtype.ext rfl
  have hdiag : torMap homDiag t = e12 := Subtype.ext rfl
  have hsum : h2Map homDiag (s z2Group t) =
      h2Add (h2Map homI1 (s z2Group t)) (h2Map homI2 (s z2Group t)) := by
    rw [hnat _ _ homDiag t, hnat _ _ homI1 t, hnat _ _ homI2 t, hi1, hi2, hdiag, ← he12]
    exact hadd v4Group e1 e2
  have hval := congrArg v4Cocycle hsum
  rw [v4Cocycle_h2Map_diag, hbeta, v4Cocycle_add, v4Cocycle_h2Map_i1, v4Cocycle_h2Map_i2] at hval
  cases hval

private theorem no_natural_splitting :
    ¬ ∃ s : ∀ (A : AbGroup), TorSub A 2 → H2 A 2,
      (∀ A a, betaH2 A 2 (s A a) = a) ∧
      (∀ A a b, s A (torAdd a b) = h2Add (s A a) (s A b)) ∧
      (∀ A B (f : AbHom A B) a, h2Map f (s A a) = s B (torMap f a)) := by
  rintro ⟨s, hsec, hadd, hnat⟩
  exact no_natural_section_core s hadd hnat (congrArg Subtype.val (hsec z2Group ⟨true, rfl⟩))

private theorem secH2_z2_ne_zero :
    secH2 z2Group 2 ⟨true, rfl⟩ ≠ h2Zero z2Group 2 := by
  intro h
  have h2 := congrArg (fun x => (betaH2 z2Group 2 x).1) h
  cases h2

private theorem no_natural_isomorphism :
    ¬ ∃ Φ : ∀ (A : AbGroup), H2 A 2 ≃ Ext2 A 2 × TorSub A 2,
      (∀ A x y, Φ A (h2Add x y) =
        (ext2Add (Φ A x).1 (Φ A y).1, torAdd (Φ A x).2 (Φ A y).2)) ∧
      (∀ A B (f : AbHom A B) x,
        Φ B (h2Map f x) = (ext2Map f (Φ A x).1, torMap f (Φ A x).2)) := by
  rintro ⟨Φ, hadd, hnat⟩
  let s : ∀ (A : AbGroup), TorSub A 2 → H2 A 2 :=
    fun A a => (Φ A).symm (ext2Zero A 2, a)
  have hs_add : ∀ A a b, s A (torAdd a b) = h2Add (s A a) (s A b) := by
    intro A a b
    apply (Φ A).injective
    rw [Equiv.apply_symm_apply, hadd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply Prod.ext
    · exact (Quot.sound (Ext2Rel.zero_add _)).symm
    · rfl
  have hs_nat : ∀ A B (f : AbHom A B) a, h2Map f (s A a) = s B (torMap f a) := by
    intro A B f a
    apply (Φ B).injective
    rw [hnat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  -- Show Φ z2Group (h2Zero z2Group 2) = (0, false)
  have hPhi_zero : Φ z2Group (h2Zero z2Group 2) = (ext2Zero z2Group 2, torZero z2Group 2) := by
    have hz := hadd z2Group (h2Zero z2Group 2) (h2Zero z2Group 2)
    rw [h2Zero_add] at hz
    apply Prod.ext
    · exact ext2_z2_eq_zero _
    · apply Subtype.ext
      have h2 : (Φ z2Group (h2Zero z2Group 2)).2.1 =
          xor (Φ z2Group (h2Zero z2Group 2)).2.1 (Φ z2Group (h2Zero z2Group 2)).2.1 :=
        congrArg (fun p => p.2.1) hz
      cases hb : (Φ z2Group (h2Zero z2Group 2)).2.1 with
      | false => rfl
      | true => rw [hb] at h2; cases h2
  -- Since Φ z2Group is a bijection into a 2-element set, s z2Group true = secH2 z2Group 2 true
  have hs_eq_sec : s z2Group ⟨true, rfl⟩ = secH2 z2Group 2 ⟨true, rfl⟩ := by
    apply (Φ z2Group).injective
    rw [Equiv.apply_symm_apply]
    have hext := ext2_z2_eq_zero (Φ z2Group (secH2 z2Group 2 ⟨true, rfl⟩)).1
    cases hval : (Φ z2Group (secH2 z2Group 2 ⟨true, rfl⟩)).2.1 with
    | false =>
      exfalso
      apply secH2_z2_ne_zero
      apply (Φ z2Group).injective
      rw [hPhi_zero]
      apply Prod.ext
      · exact hext
      · exact Subtype.ext hval
    | true =>
      apply Prod.ext
      · exact hext.symm
      · exact Subtype.ext hval.symm
  have hbeta : (betaH2 z2Group 2 (s z2Group ⟨true, rfl⟩)).1 = true := by
    rw [hs_eq_sec]
    rfl
  exact no_natural_section_core s hs_add hs_nat hbeta

/-! ## Section 5: Clause 3 — Sharp contrast at odd prime `p = 3` -/

/-- Exact 8-term 3-chain + `3 • ([a|b] - 2[b|a])` identity proving `secH2 A 3` is additive. -/
private theorem secH2_add_p3 (A : AbGroup) (a b : TorSub A 3) :
    secH2 A 3 (torAdd a b) = h2Add (secH2 A 3 a) (secH2 A 3 b) := by
  have ha3 : A.add (A.add a.1 a.1) a.1 = A.zero := by
    have h := a.2
    change A.add (A.add (A.add A.zero a.1) a.1) a.1 = A.zero at h
    rw [A.zero_add] at h
    exact h
  have hb3 : A.add (A.add b.1 b.1) b.1 = A.zero := by
    have h := b.2
    change A.add (A.add (A.add A.zero b.1) b.1) b.1 = A.zero at h
    rw [A.zero_add] at h
    exact h
  have htor3 : ∀ x : A.Carrier, torChain A 3 x = bar2Add (bar2Gen x x) (bar2Gen x (A.add x x)) := by
    intro x
    show bar2Add (bar2Add (bar2Add (bar2Zero A) (bar2Gen x A.zero)) (bar2Gen x (A.add A.zero x)))
        (bar2Gen x (A.add (A.add A.zero x) x)) = _
    rw [bar2_gen_zero_right, bar2_zero_add, bar2_zero_add, A.zero_add]
  apply h2_eq_of_sub_zero
  let a2 := A.add a.1 a.1
  let b2 := A.add b.1 b.1
  let ab := A.add a.1 b.1
  let a2b := A.add a2 b.1
  let a2b2 := A.add a2 b2
  -- Auxiliary arithmetic identities in A (since 3a = 0, 3b = 0)
  have h_b_plus_a : A.add b.1 a.1 = ab := A.add_comm b.1 a.1
  have h_a_plus_a2 : A.add a.1 a2 = A.zero := Eq.trans (A.add_comm a.1 a2) ha3
  have h_b_plus_b2 : A.add b.1 b2 = A.zero := Eq.trans (A.add_comm b.1 b2) hb3
  have h_a_plus_ab : A.add a.1 ab = a2b := (A.add_assoc a.1 a.1 b.1).symm
  have h_a_plus_a2b : A.add a.1 a2b = b.1 := by
    show A.add a.1 (A.add a2 b.1) = b.1
    rw [← A.add_assoc, h_a_plus_a2, A.zero_add]
  have h_a_plus_a2b2 : A.add a.1 a2b2 = b2 := by
    show A.add a.1 (A.add a2 b2) = b2
    rw [← A.add_assoc, h_a_plus_a2, A.zero_add]
  have h_b_plus_a2 : A.add b.1 a2 = a2b := A.add_comm b.1 a2
  have h_b_plus_a2b : A.add b.1 a2b = a2b2 := by
    show A.add b.1 (A.add a2 b.1) = A.add a2 (A.add b.1 b.1)
    rw [A.add_comm b.1, A.add_assoc]
  have h_ab_plus_ab : A.add ab ab = a2b2 := by
    show A.add (A.add a.1 b.1) (A.add a.1 b.1) = A.add (A.add a.1 a.1) (A.add b.1 b.1)
    rw [A.add_assoc a.1, ← A.add_assoc b.1 a.1, A.add_comm b.1 a.1, A.add_assoc a.1 b.1, ← A.add_assoc]
  -- Define the 2-chain u = [a|b] - 2[b|a] = [a|b] - [b|a] - [b|a]
  let u : Bar2 A := bar2Add (bar2Gen a.1 b.1) (bar2Add (bar2Neg (bar2Gen b.1 a.1)) (bar2Neg (bar2Gen b.1 a.1)))
  -- The 8-term 3-boundary cycle + modCycle 3 u
  let wZ2 : Z2Mod A 3 :=
    z2Add
      (z2Add
        (z2Add (z2Neg (d3Cycle 3 b.1 a.1 a.1)) (z2Neg (d3Cycle 3 b.1 a.1 ab)))
        (z2Add (z2Neg (d3Cycle 3 b.1 a.1 a2)) (z2Neg (d3Cycle 3 b.1 a.1 a2b))))
      (z2Add
        (z2Add (z2Neg (d3Cycle 3 b.1 a.1 a2b2)) (d3Cycle 3 a.1 b.1 a.1))
        (z2Add (d3Cycle 3 a.1 b.1 a2) (d3Cycle 3 a.1 b.1 a2b)))
  have hsec3_pf : ∀ x : TorSub A 3, barD2 (torChain A 3 x.1) = bar1Nsmul 3 (bar1Gen x.1) := by
    intro x
    have hx3 : A.add (A.add x.1 x.1) x.1 = A.zero := by
      have h := x.2
      change A.add (A.add (A.add A.zero x.1) x.1) x.1 = A.zero at h
      rw [A.zero_add] at h
      exact h
    have hd_add : ∀ p q : Bar2 A, barD2 (bar2Add p q) = bar1Add (barD2 p) (barD2 q) := (barD2Hom A).map_add
    rw [htor3, hd_add]
    show bar1Add
        (bar1Add (bar1Add (bar1Gen x.1) (bar1Neg (bar1Gen (A.add x.1 x.1)))) (bar1Gen x.1))
        (bar1Add (bar1Add (bar1Gen (A.add x.1 x.1)) (bar1Neg (bar1Gen (A.add x.1 (A.add x.1 x.1))))) (bar1Gen x.1)) =
      bar1Add (bar1Add (bar1Add (bar1Zero A) (bar1Gen x.1)) (bar1Gen x.1)) (bar1Gen x.1)
    have h0 : bar1Gen A.zero = bar1Zero A := Quot.sound Bar1Rel.gen_zero
    rw [A.add_comm x.1 (A.add x.1 x.1), hx3, h0, bar1_neg_zero, bar1_add_zero, bar1_zero_add]
    rw [bar1_add_assoc (bar1Gen x.1) (bar1Neg _), bar1_add_comm (bar1Neg _) (bar1Gen x.1),
        ← bar1_add_assoc (bar1Gen x.1) (bar1Gen x.1), bar1_add_assoc (bar1Add (bar1Gen x.1) (bar1Gen x.1)),
        ← bar1_add_assoc (bar1Neg (bar1Gen (A.add x.1 x.1))) (bar1Gen (A.add x.1 x.1)),
        bar1_add_left_neg, bar1_zero_add]
  let sc3 (x : TorSub A 3) : Z2Mod A 3 := ⟨(torChain A 3 x.1, bar1Gen x.1), hsec3_pf x⟩
  have hsc3_eq : ∀ x : TorSub A 3, secH2 A 3 x = Quot.mk (H2Rel A 3) (sc3 x) := by
    intro x; rfl
  -- Show (c₃(a+b), [a+b]) - ((c₃(a), [a]) + (c₃(b), [b])) = wZ2 + modCycle 3 u in Z2Mod A 3
  have hz : z2Add (sc3 (torAdd a b)) (z2Neg (z2Add (sc3 a) (sc3 b))) =
      z2Add wZ2 (modCycle 3 u) := by
    apply Subtype.ext; apply Prod.ext
    · -- First component (Bar2 A)
      show bar2Add (torChain A 3 ab) (bar2Neg (bar2Add (torChain A 3 a.1) (torChain A 3 b.1))) =
        bar2Add
          (bar2Add
            (bar2Add
              (bar2Add (bar2Neg (barD3 b.1 a.1 a.1)) (bar2Neg (barD3 b.1 a.1 ab)))
              (bar2Add (bar2Neg (barD3 b.1 a.1 a2)) (bar2Neg (barD3 b.1 a.1 a2b))))
            (bar2Add
              (bar2Add (bar2Neg (barD3 b.1 a.1 a2b2)) (barD3 a.1 b.1 a.1))
              (bar2Add (barD3 a.1 b.1 a2) (barD3 a.1 b.1 a2b))))
          (bar2Nsmul 3 u)
      rw [htor3, htor3, htor3, h_ab_plus_ab]
      -- Express LHS as bar2SignedSum (6 terms)
      have hlhs : bar2Add (bar2Add (bar2Gen ab ab) (bar2Gen ab a2b2))
            (bar2Neg (bar2Add (bar2Add (bar2Gen a.1 a.1) (bar2Gen a.1 a2))
              (bar2Add (bar2Gen b.1 b.1) (bar2Gen b.1 b2)))) =
          bar2SignedSum
            [(true, bar2Gen ab ab), (true, bar2Gen ab a2b2),
             (false, bar2Gen b.1 b2), (false, bar2Gen b.1 b.1),
             (false, bar2Gen a.1 a2), (false, bar2Gen a.1 a.1)] := by
        rw [bar2_neg_add, bar2_neg_add, bar2_neg_add]
        simp only [bar2SignedSum, bar2_add_zero, bar2_add_assoc]
      rw [hlhs]
      -- Expand 3 • u as bar2SignedSum (9 terms: 3 × [a|b] and 6 × -[b|a])
      have h3u : bar2Nsmul 3 u = bar2SignedSum
          [(true, bar2Gen a.1 b.1), (false, bar2Gen b.1 a.1), (false, bar2Gen b.1 a.1),
           (true, bar2Gen a.1 b.1), (false, bar2Gen b.1 a.1), (false, bar2Gen b.1 a.1),
           (true, bar2Gen a.1 b.1), (false, bar2Gen b.1 a.1), (false, bar2Gen b.1 a.1)] := by
        show bar2Add (bar2Add (bar2Add (bar2Zero A) u) u) u = _
        rw [bar2_zero_add]
        simp only [u, bar2SignedSum, bar2_add_zero, bar2_add_assoc]
      -- Expand each of the 8 d3 terms and combine into one bar2SignedSum
      rw [h3u,
          bar2_neg_d3_expand b.1 a.1 a.1, bar2_neg_d3_expand b.1 a.1 ab,
          bar2_neg_d3_expand b.1 a.1 a2, bar2_neg_d3_expand b.1 a.1 a2b,
          bar2_neg_d3_expand b.1 a.1 a2b2,
          bar2_d3_expand a.1 b.1 a.1, bar2_d3_expand a.1 b.1 a2, bar2_d3_expand a.1 b.1 a2b]
      simp only [← bar2SignedSum_append, List.cons_append, List.nil_append]
      -- Normalize all group sums inside generators
      rw [h_b_plus_a, h_a_plus_ab, h_a_plus_a2, h_a_plus_a2b, h_a_plus_a2b2,
          h_b_plus_a2, h_b_plus_a2b, bar2_gen_zero_right]
      -- Also simplify A.add b.1 a.1 = ab and A.add a.1 a.1 = a2 where present
      change _ = bar2SignedSum
        [(false, bar2Gen a.1 a.1), (true, bar2Gen ab a.1), (false, bar2Gen b.1 a2), (true, bar2Gen b.1 a.1),
         (false, bar2Gen a.1 ab), (true, bar2Gen ab ab), (false, bar2Gen b.1 a2b), (true, bar2Gen b.1 a.1),
         (false, bar2Gen a.1 a2), (true, bar2Gen ab a2), (false, bar2Zero A), (true, bar2Gen b.1 a.1),
         (false, bar2Gen a.1 a2b), (true, bar2Gen ab a2b), (false, bar2Gen b.1 b.1), (true, bar2Gen b.1 a.1),
         (false, bar2Gen a.1 a2b2), (true, bar2Gen ab a2b2), (false, bar2Gen b.1 b2), (true, bar2Gen b.1 a.1),
         (true, bar2Gen b.1 a.1), (false, bar2Gen ab a.1), (true, bar2Gen a.1 ab), (false, bar2Gen a.1 b.1),
         (true, bar2Gen b.1 a2), (false, bar2Gen ab a2), (true, bar2Gen a.1 a2b), (false, bar2Gen a.1 b.1),
         (true, bar2Gen b.1 a2b), (false, bar2Gen ab a2b), (true, bar2Gen a.1 a2b2), (false, bar2Gen a.1 b.1),
         (true, bar2Gen a.1 b.1), (false, bar2Gen b.1 a.1), (false, bar2Gen b.1 a.1),
         (true, bar2Gen a.1 b.1), (false, bar2Gen b.1 a.1), (false, bar2Gen b.1 a.1),
         (true, bar2Gen a.1 b.1), (false, bar2Gen b.1 a.1), (false, bar2Gen b.1 a.1)]
      -- Cancel pairs cleanly by grouping the 41 terms into cancelled pairs + 6 survivors!
      -- Instead of 18 move_to_front calls, just use a tiny helper showing RHS = LHS + 0!
      have hzero_pair : ∀ (x : Bar2 A) (l : List (Bool × Bar2 A)),
          bar2SignedSum ((true, x) :: (false, x) :: l) = bar2SignedSum l := bar2SignedSum_cancel_head
      apply Eq.symm
      rw [bar2SignedSum_moveAt 10 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      change bar2Add (bar2Neg (bar2Zero A)) _ = _
      rw [bar2_neg_zero, bar2_zero_add]
      rw [bar2SignedSum_moveAt 20 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 1 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 21 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 18 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 21 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 17 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 6 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 6 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 16 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 16 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 7 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 8 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 15 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 12 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 15 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 12 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 16 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 12 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 17 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 12 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 11 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 10 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 4 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 9 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 5 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 8 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 7 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 7 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [bar2SignedSum_moveAt 7 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      rw [hzero_pair]
      rw [bar2SignedSum_moveAt 1 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      apply congrArg (bar2Add _)
      rw [bar2SignedSum_moveAt 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      apply congrArg (bar2Add _)
      rw [bar2SignedSum_moveAt 3 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      apply congrArg (bar2Add (bar2Neg _))
      rw [bar2SignedSum_moveAt 2 _ (by simp)]; dsimp only [listGetAt, listRemoveAt]
      apply congrArg (bar2Add (bar2Neg _))
      rw [bar2SignedSum_moveAt 1 _ (by simp)]; rfl
    · -- Second component (Bar1 A): [a+b] - ([a] + [b]) = d₂([a|b] - [b|a] - [b|a])
      have hd_add : ∀ x y : Bar2 A, barD2 (bar2Add x y) = bar1Add (barD2 x) (barD2 y) :=
        (barD2Hom A).map_add
      have hd_neg : ∀ x : Bar2 A, barD2 (bar2Neg x) = bar1Neg (barD2 x) :=
        (barD2Hom A).map_neg
      show bar1Add (bar1Gen ab) (bar1Neg (bar1Add (bar1Gen a.1) (bar1Gen b.1))) =
        bar1Add
          (bar1Add
            (bar1Add
              (bar1Add (bar1Neg (bar1Zero A)) (bar1Neg (bar1Zero A)))
              (bar1Add (bar1Neg (bar1Zero A)) (bar1Neg (bar1Zero A))))
            (bar1Add
              (bar1Add (bar1Neg (bar1Zero A)) (bar1Zero A))
              (bar1Add (bar1Zero A) (bar1Zero A))))
          (barD2 u)
      simp only [bar1_neg_zero, bar1_zero_add]
      -- Compute barD2 u = barD2 [a|b] - barD2 [b|a] - barD2 [b|a] = -barD2 [b|a]
      -- since barD2 [a|b] = [b] - [a+b] + [a] = barD2 [b|a]
      have hd_comm : barD2 (bar2Gen a.1 b.1) = barD2 (bar2Gen b.1 a.1) := by
        show bar1Add (bar1Add (bar1Gen b.1) (bar1Neg (bar1Gen (A.add a.1 b.1)))) (bar1Gen a.1) =
          bar1Add (bar1Add (bar1Gen a.1) (bar1Neg (bar1Gen (A.add b.1 a.1)))) (bar1Gen b.1)
        rw [A.add_comm b.1 a.1, bar1_add_comm (bar1Gen b.1), bar1_add_assoc,
            bar1_add_comm (bar1Gen b.1), ← bar1_add_assoc, bar1_add_comm (bar1Neg _)]
      have hdu : barD2 u = bar1Neg (barD2 (bar2Gen b.1 a.1)) := by
        show barD2 (bar2Add (bar2Gen a.1 b.1) (bar2Add (bar2Neg (bar2Gen b.1 a.1)) (bar2Neg (bar2Gen b.1 a.1)))) = _
        rw [hd_add, hd_add, hd_neg, hd_comm, ← bar1_add_assoc, bar1_add_right_neg, bar1_zero_add]
      rw [hdu]
      show bar1Add (bar1Gen ab) (bar1Neg (bar1Add (bar1Gen a.1) (bar1Gen b.1))) =
        bar1Neg (bar1Add (bar1Add (bar1Gen a.1) (bar1Neg (bar1Gen (A.add b.1 a.1)))) (bar1Gen b.1))
      rw [h_b_plus_a, bar1_neg_add, bar1_neg_add, bar1_neg_add, bar1_neg_neg]
      rw [bar1_add_comm (bar1Neg (bar1Gen b.1)), bar1_add_comm (bar1Gen ab),
          bar1_add_assoc (bar1Neg (bar1Gen a.1)) (bar1Neg (bar1Gen b.1)),
          bar1_add_comm (bar1Neg (bar1Gen b.1)) (bar1Gen ab),
          ← bar1_add_assoc (bar1Neg (bar1Gen a.1)) (bar1Gen ab),
          bar1_add_comm (bar1Neg (bar1Gen a.1)) (bar1Gen ab)]
      exact bar1_add_comm _ _
  -- Finish in H2 A 3: every d3Cycle and modCycle vanishes!
  rw [hsc3_eq (torAdd a b), hsc3_eq a, hsc3_eq b]
  change Quot.mk (H2Rel A 3) (z2Add (sc3 (torAdd a b)) (z2Neg (z2Add (sc3 a) (sc3 b)))) = h2Zero A 3
  rw [hz]
  change h2Add
    (h2Add
      (h2Add
        (h2Add (h2Neg (Quot.mk _ (d3Cycle 3 b.1 a.1 a.1))) (h2Neg (Quot.mk _ (d3Cycle 3 b.1 a.1 ab))))
        (h2Add (h2Neg (Quot.mk _ (d3Cycle 3 b.1 a.1 a2))) (h2Neg (Quot.mk _ (d3Cycle 3 b.1 a.1 a2b)))))
      (h2Add
        (h2Add (h2Neg (Quot.mk _ (d3Cycle 3 b.1 a.1 a2b2))) (Quot.mk _ (d3Cycle 3 a.1 b.1 a.1)))
        (h2Add (Quot.mk _ (d3Cycle 3 a.1 b.1 a2)) (Quot.mk _ (d3Cycle 3 a.1 b.1 a2b)))))
    (Quot.mk _ (modCycle 3 u)) = h2Zero A 3
  rw [Quot.sound (H2Rel.d3_zero b.1 a.1 a.1),
      Quot.sound (H2Rel.d3_zero b.1 a.1 ab),
      Quot.sound (H2Rel.d3_zero b.1 a.1 a2),
      Quot.sound (H2Rel.d3_zero b.1 a.1 a2b),
      Quot.sound (H2Rel.d3_zero b.1 a.1 a2b2),
      Quot.sound (H2Rel.d3_zero a.1 b.1 a.1),
      Quot.sound (H2Rel.d3_zero a.1 b.1 a2),
      Quot.sound (H2Rel.d3_zero a.1 b.1 a2b),
      Quot.sound (H2Rel.mod_zero u)]
  change h2Add
    (h2Add
      (h2Add
        (h2Add (h2Neg (h2Zero A 3)) (h2Neg (h2Zero A 3)))
        (h2Add (h2Neg (h2Zero A 3)) (h2Neg (h2Zero A 3))))
      (h2Add
        (h2Add (h2Neg (h2Zero A 3)) (h2Zero A 3))
        (h2Add (h2Zero A 3) (h2Zero A 3))))
    (h2Zero A 3) = h2Zero A 3
  simp only [h2Neg_zero, h2Zero_add]

/-- Explicit mod-3 2-cocycle `ψ₃([x|y]) = (x.1 * y.2) mod 3` on `B̄₂(Z/3 × Z/3)`. -/
private def z3SqCocycleExpr : Bar2Expr z3SqGroup → Fin 3
  | .zero => ⟨0, by decide⟩
  | .gen x y => ⟨(x.1.1 * y.2.1) % 3, Nat.mod_lt _ (by decide)⟩
  | .add u v => z3Group.add (z3SqCocycleExpr u) (z3SqCocycleExpr v)
  | .neg u => z3Group.neg (z3SqCocycleExpr u)

private theorem z3_cocycle_d3_aux (a1 b1 b2 c2 : Fin 3) :
    z3Group.add
      (z3Group.add ⟨(b1.1 * c2.1) % 3, Nat.mod_lt _ (by decide)⟩
        (z3Group.neg ⟨(((a1.1 + b1.1) % 3) * c2.1) % 3, Nat.mod_lt _ (by decide)⟩))
      (z3Group.add ⟨(a1.1 * ((b2.1 + c2.1) % 3)) % 3, Nat.mod_lt _ (by decide)⟩
        (z3Group.neg ⟨(a1.1 * b2.1) % 3, Nat.mod_lt _ (by decide)⟩)) =
    ⟨0, by decide⟩ := by
  rcases a1 with ⟨a1, ha1⟩; rcases b1 with ⟨b1, hb1⟩; rcases b2 with ⟨b2, hb2⟩; rcases c2 with ⟨c2, hc2⟩
  apply Fin.ext
  change (((b1 * c2 % 3 + (3 - (a1 + b1) % 3 * c2 % 3) % 3) % 3) +
          ((a1 * ((b2 + c2) % 3) % 3 + (3 - a1 * b2 % 3) % 3) % 3)) % 3 = 0
  match a1, ha1, b1, hb1, b2, hb2, c2, hc2 with
  | 0, _, b1, hb1, _, _, c2, hc2 =>
    have hb1m : (0 + b1) % 3 = b1 := by omega
    rw [hb1m]
    simp only [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero]
    omega
  | 1, _, 0, _, 0, _, 0, _ | 1, _, 0, _, 0, _, 1, _ | 1, _, 0, _, 0, _, 2, _
  | 1, _, 0, _, 1, _, 0, _ | 1, _, 0, _, 1, _, 1, _ | 1, _, 0, _, 1, _, 2, _
  | 1, _, 0, _, 2, _, 0, _ | 1, _, 0, _, 2, _, 1, _ | 1, _, 0, _, 2, _, 2, _
  | 1, _, 1, _, 0, _, 0, _ | 1, _, 1, _, 0, _, 1, _ | 1, _, 1, _, 0, _, 2, _
  | 1, _, 1, _, 1, _, 0, _ | 1, _, 1, _, 1, _, 1, _ | 1, _, 1, _, 1, _, 2, _
  | 1, _, 1, _, 2, _, 0, _ | 1, _, 1, _, 2, _, 1, _ | 1, _, 1, _, 2, _, 2, _
  | 1, _, 2, _, 0, _, 0, _ | 1, _, 2, _, 0, _, 1, _ | 1, _, 2, _, 0, _, 2, _
  | 1, _, 2, _, 1, _, 0, _ | 1, _, 2, _, 1, _, 1, _ | 1, _, 2, _, 1, _, 2, _
  | 1, _, 2, _, 2, _, 0, _ | 1, _, 2, _, 2, _, 1, _ | 1, _, 2, _, 2, _, 2, _
  | 2, _, 0, _, 0, _, 0, _ | 2, _, 0, _, 0, _, 1, _ | 2, _, 0, _, 0, _, 2, _
  | 2, _, 0, _, 1, _, 0, _ | 2, _, 0, _, 1, _, 1, _ | 2, _, 0, _, 1, _, 2, _
  | 2, _, 0, _, 2, _, 0, _ | 2, _, 0, _, 2, _, 1, _ | 2, _, 0, _, 2, _, 2, _
  | 2, _, 1, _, 0, _, 0, _ | 2, _, 1, _, 0, _, 1, _ | 2, _, 1, _, 0, _, 2, _
  | 2, _, 1, _, 1, _, 0, _ | 2, _, 1, _, 1, _, 1, _ | 2, _, 1, _, 1, _, 2, _
  | 2, _, 1, _, 2, _, 0, _ | 2, _, 1, _, 2, _, 1, _ | 2, _, 1, _, 2, _, 2, _
  | 2, _, 2, _, 0, _, 0, _ | 2, _, 2, _, 0, _, 1, _ | 2, _, 2, _, 0, _, 2, _
  | 2, _, 2, _, 1, _, 0, _ | 2, _, 2, _, 1, _, 1, _ | 2, _, 2, _, 1, _, 2, _
  | 2, _, 2, _, 2, _, 0, _ | 2, _, 2, _, 2, _, 1, _ | 2, _, 2, _, 2, _, 2, _ => rfl

private def z3SqCocycleBar2 : Bar2 z3SqGroup → Fin 3 :=
  Quot.lift z3SqCocycleExpr (by
    intro x y h
    induction h with
    | add_assoc a b c => exact z3Group.add_assoc _ _ _
    | zero_add a => exact z3Group.zero_add _
    | add_comm a b => exact z3Group.add_comm _ _
    | add_left_neg a => exact z3Group.add_left_neg _
    | gen_zero_left b =>
      apply Fin.ext
      show (0 * b.2.1) % 3 = 0
      rw [Nat.zero_mul]
    | gen_zero_right a =>
      apply Fin.ext
      show (a.1.1 * 0) % 3 = 0
      rw [Nat.mul_zero]
    | add_cong _ _ ih1 ih2 => show z3Group.add _ _ = z3Group.add _ _; rw [ih1, ih2]
    | neg_cong _ ih => show z3Group.neg _ = z3Group.neg _; rw [ih]
    | refl _ => rfl)

private theorem z3SqCocycleBar2_add (x y : Bar2 z3SqGroup) :
    z3SqCocycleBar2 (bar2Add x y) = z3Group.add (z3SqCocycleBar2 x) (z3SqCocycleBar2 y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => rfl

private theorem z3SqCocycleBar2_neg (x : Bar2 z3SqGroup) :
    z3SqCocycleBar2 (bar2Neg x) = z3Group.neg (z3SqCocycleBar2 x) := by
  induction x using Quot.ind with
  | _ a => rfl

private def z3SqCocycle : H2 z3SqGroup 3 → Fin 3 :=
  Quot.lift (fun x => z3SqCocycleBar2 x.1.1) (by
    intro x y h
    induction h with
    | d3_zero a b c => exact z3_cocycle_d3_aux a.1 b.1 b.2 c.2
    | mod_zero u =>
      show z3SqCocycleBar2 (bar2Add (bar2Add (bar2Add (bar2Zero z3SqGroup) u) u) u) = ⟨0, by decide⟩
      rw [z3SqCocycleBar2_add, z3SqCocycleBar2_add, z3SqCocycleBar2_add]
      rcases z3SqCocycleBar2 u with ⟨v, hv⟩
      apply Fin.ext
      change (((0 + v) % 3 + v) % 3 + v) % 3 = 0
      omega
    | add_cong _ _ ih1 ih2 =>
      show z3SqCocycleBar2 (bar2Add _ _) = z3SqCocycleBar2 (bar2Add _ _)
      rw [z3SqCocycleBar2_add, z3SqCocycleBar2_add, ih1, ih2]
    | neg_cong _ ih =>
      show z3SqCocycleBar2 (bar2Neg _) = z3SqCocycleBar2 (bar2Neg _)
      rw [z3SqCocycleBar2_neg, z3SqCocycleBar2_neg, ih]
    | refl _ => rfl)

private theorem z3Sq_pontryagin_ne_zero :
    Quot.mk (H2Rel z3SqGroup 3)
      (pontryaginCycle 3 (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩)) ≠
    h2Zero z3SqGroup 3 := by
  intro h
  have h2 := congrArg z3SqCocycle h
  have hval : (⟨1, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := h2
  cases hval

/-! ## Section 6: Clause 4 — Cartan's functorial filtration in all degrees `n ≥ 0` + witnesses -/

private theorem foldl_add_shift (ds : List Nat) (acc : Nat) :
    ds.foldl (· + ·) acc = acc + ds.foldl (· + ·) 0 := by
  induction ds generalizing acc with
  | nil => simp only [List.foldl_nil]; omega
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + d), ih (0 + d)]
    omega

private theorem foldl_half_shift (ds : List Nat) (acc : Nat) :
    ds.foldl (fun a d => a + d / 2) acc = acc + ds.foldl (fun a d => a + d / 2) 0 := by
  induction ds generalizing acc with
  | nil => simp only [List.foldl_nil]; omega
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + d / 2), ih (0 + d / 2)]
    omega

private theorem two_mul_cartanWeight_le (ds : List Nat) :
    2 * cartanWeight ds ≤ ds.foldl (· + ·) 0 := by
  induction ds with
  | nil => exact Nat.zero_le 0
  | cons d ds ih =>
    unfold cartanWeight
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_half_shift, foldl_add_shift]
    unfold cartanWeight at ih
    omega

private theorem cartanWeight_le_div2 (L : List Nat) (n : Nat) (x : KunnethBasis L n) :
    cartanWeight x.1 ≤ n / 2 := by
  have h := two_mul_cartanWeight_le x.1
  rw [x.2.2.2] at h
  omega

private theorem cartanGr_empty (L : List Nat) (n k : Nat) (hlt : n < 2 * k)
    (x : CartanGr L n k) : False := by
  have h := two_mul_cartanWeight_le x.1.1
  rw [x.1.2.2.2, x.2] at h
  omega

/-- Extract mod-2 parity bits on `cycHasMod2` summands. -/
private def extractMod2 : List Nat → List Nat → List Bool
  | [], _ => []
  | m :: ms, d :: ds =>
      if cycHasMod2 m then (d % 2 == 1) :: extractMod2 ms ds
      else extractMod2 ms ds
  | _ :: _, [] => []

/-- Extract divided-power weights `⌊d/2⌋` on `cycHasTor2` summands. -/
private def extractTor2 : List Nat → List Nat → List Nat
  | [], _ => []
  | m :: ms, d :: ds =>
      if cycHasTor2 m then (d / 2) :: extractTor2 ms ds
      else extractTor2 ms ds
  | _ :: _, [] => []

/-- Reconstruct the Künneth multi-degree from `(bs, es)` along `L`. -/
private def rebuildDegs : List Nat → List Bool → List Nat → List Nat
  | [], _, _ => []
  | m :: ms, bs, es =>
      if cycHasMod2 m then
        if cycHasTor2 m then
          match bs, es with
          | b :: bs', e :: es' => (2 * e + if b then 1 else 0) :: rebuildDegs ms bs' es'
          | _, _ => 0 :: rebuildDegs ms bs es
        else
          match bs with
          | b :: bs' => (if b then 1 else 0) :: rebuildDegs ms bs' es
          | [] => 0 :: rebuildDegs ms bs es
      else
        0 :: rebuildDegs ms bs es

private theorem extractMod2_length (L ds : List Nat) (hlen : ds.length = L.length) :
    (extractMod2 L ds).length = dimMod2 L := by
  induction L generalizing ds with
  | nil => cases ds <;> rfl
  | cons m ms ih =>
    cases ds with
    | nil => cases hlen
    | cons d ds' =>
      simp only [extractMod2, dimMod2, List.filter_cons]
      have hlen' : ds'.length = ms.length := Nat.succ.inj hlen
      cases h : cycHasMod2 m
      · simp only [Bool.false_eq_true, ite_false]
        exact ih ds' hlen'
      · simp only [ite_true, List.length_cons]
        exact congrArg Nat.succ (ih ds' hlen')

private theorem extractTor2_length (L ds : List Nat) (hlen : ds.length = L.length) :
    (extractTor2 L ds).length = dimTor2 L := by
  induction L generalizing ds with
  | nil => cases ds <;> rfl
  | cons m ms ih =>
    cases ds with
    | nil => cases hlen
    | cons d ds' =>
      simp only [extractTor2, dimTor2, List.filter_cons]
      have hlen' : ds'.length = ms.length := Nat.succ.inj hlen
      cases h : cycHasTor2 m
      · simp only [Bool.false_eq_true, ite_false]
        exact ih ds' hlen'
      · simp only [ite_true, List.length_cons]
        exact congrArg Nat.succ (ih ds' hlen')

private theorem extractTor2_sum (L ds : List Nat) (hlen : ds.length = L.length)
    (hval : (List.zipWith cycDegValid L ds).all id = true) :
    (extractTor2 L ds).foldl (· + ·) 0 = cartanWeight ds := by
  induction L generalizing ds with
  | nil => cases ds with | nil => rfl | cons _ _ => cases hlen
  | cons m ms ih =>
    cases ds with
    | nil => cases hlen
    | cons d ds' =>
      have hlen' : ds'.length = ms.length := Nat.succ.inj hlen
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hval
      have ih' := ih ds' hlen' hval.2
      unfold cartanWeight at ih' ⊢
      simp only [extractTor2, List.foldl_cons, Nat.zero_add]
      rw [foldl_half_shift]
      rcases Decidable.em (m = 0) with hm0 | hm0
      · subst hm0
        have hd : d ≤ 1 := by have hv := hval.1; unfold cycDegValid at hv; exact decide_eq_true_eq.mp hv
        have hd2 : d / 2 = 0 := by omega
        simp only [cycHasTor2, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, hd2, Nat.zero_add, ih']
      · rcases Decidable.em (m % 2 = 0) with hme | hme
        · have ht : cycHasTor2 m = true := by unfold cycHasTor2; rw [bne_iff_ne.mpr hm0, beq_iff_eq.mpr hme]; rfl
          simp only [ht, ite_true, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift, ih']
        · have ht : cycHasTor2 m = false := by unfold cycHasTor2; rw [beq_eq_false_iff_ne.mpr hme, Bool.and_false]
          have hd : d = 0 := by
            have hv := hval.1
            unfold cycDegValid at hv
            rw [beq_eq_false_iff_ne.mpr hm0, beq_eq_false_iff_ne.mpr hme] at hv
            exact beq_iff_eq.mp hv
          simp only [ht, Bool.false_eq_true, ite_false, hd, Nat.zero_div, Nat.zero_add, ih']

private theorem extractMod2_weight_sum (L ds : List Nat) (hlen : ds.length = L.length)
    (hval : (List.zipWith cycDegValid L ds).all id = true) :
    ((extractMod2 L ds).filter id).length + 2 * cartanWeight ds = ds.foldl (· + ·) 0 := by
  induction L generalizing ds with
  | nil => cases ds with | nil => rfl | cons _ _ => cases hlen
  | cons m ms ih =>
    cases ds with
    | nil => cases hlen
    | cons d ds' =>
      have hlen' : ds'.length = ms.length := Nat.succ.inj hlen
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hval
      have ih' := ih ds' hlen' hval.2
      unfold cartanWeight at ih' ⊢
      simp only [extractMod2, List.foldl_cons, Nat.zero_add]
      rw [foldl_half_shift, foldl_add_shift]
      rcases Decidable.em (m = 0) with hm0 | hm0
      · subst hm0
        have hm2 : cycHasMod2 0 = true := rfl
        have hdm : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
        have hlt : d % 2 < 2 := Nat.mod_lt d (by decide)
        simp only [hm2, ite_true, List.filter_cons, id_eq]
        cases hodd : (d % 2 == 1)
        · simp only [Bool.false_eq_true, ite_false]
          have hne : d % 2 ≠ 1 := beq_eq_false_iff_ne.mp hodd
          have h0 : d % 2 = 0 := by omega
          omega
        · simp only [ite_true, List.length_cons]
          have h1 : d % 2 = 1 := beq_iff_eq.mp hodd
          omega
      · rcases Decidable.em (m % 2 = 0) with hme | hme
        · have hm2 : cycHasMod2 m = true := by unfold cycHasMod2; rw [beq_iff_eq.mpr hme, Bool.or_true]
          have hdm : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
          have hlt : d % 2 < 2 := Nat.mod_lt d (by decide)
          simp only [hm2, ite_true, List.filter_cons, id_eq]
          cases hodd : (d % 2 == 1)
          · simp only [Bool.false_eq_true, ite_false]
            have hne : d % 2 ≠ 1 := beq_eq_false_iff_ne.mp hodd
            have h0 : d % 2 = 0 := by omega
            omega
          · simp only [ite_true, List.length_cons]
            have h1 : d % 2 = 1 := beq_iff_eq.mp hodd
            omega
        · have hm2 : cycHasMod2 m = false := by unfold cycHasMod2; rw [beq_eq_false_iff_ne.mpr hm0, beq_eq_false_iff_ne.mpr hme]; rfl
          have hd : d = 0 := by
            have hv := hval.1
            unfold cycDegValid at hv
            rw [beq_eq_false_iff_ne.mpr hm0, beq_eq_false_iff_ne.mpr hme] at hv
            exact beq_iff_eq.mp hv
          simp only [hm2, Bool.false_eq_true, ite_false, hd]
          omega

private theorem rebuildDegs_spec (L : List Nat) (bs : List Bool) (es : List Nat)
    (hbs : bs.length = dimMod2 L) (hes : es.length = dimTor2 L) :
    (rebuildDegs L bs es).length = L.length ∧
    (List.zipWith cycDegValid L (rebuildDegs L bs es)).all id = true ∧
    cartanWeight (rebuildDegs L bs es) = es.foldl (· + ·) 0 ∧
    (rebuildDegs L bs es).foldl (· + ·) 0 = (bs.filter id).length + 2 * es.foldl (· + ·) 0 ∧
    extractMod2 L (rebuildDegs L bs es) = bs ∧
    extractTor2 L (rebuildDegs L bs es) = es := by
  induction L generalizing bs es with
  | nil =>
    cases bs with
    | cons _ _ => cases hbs
    | nil =>
      cases es with
      | cons _ _ => cases hes
      | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons m ms ih =>
    rcases Decidable.em (m = 0) with hm0 | hm0
    · subst hm0
      have hm2 : cycHasMod2 0 = true := rfl
      have ht2 : cycHasTor2 0 = false := rfl
      simp only [dimMod2, dimTor2, List.filter_cons, hm2, ht2, ite_true, Bool.false_eq_true, ite_false] at hbs hes
      cases bs with
      | nil => cases hbs
      | cons b bs' =>
        have hbs' : bs'.length = dimMod2 ms := Nat.succ.inj hbs
        rcases ih bs' es hbs' hes with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [rebuildDegs, hm2, ht2, ite_true, Bool.false_eq_true, ite_false]
        refine ⟨congrArg Nat.succ h1, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true]
          exact ⟨by cases b <;> rfl, h2⟩
        · unfold cartanWeight at h3 ⊢
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_half_shift, h3]
          cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
        · simp only [List.foldl_cons, Nat.zero_add, List.filter_cons, id_eq]
          rw [foldl_add_shift, h4]
          cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
        · simp only [extractMod2, hm2, ite_true, h5]
          cases b <;> rfl
        · simp only [extractTor2, ht2, Bool.false_eq_true, ite_false, h6]
    · rcases Decidable.em (m % 2 = 0) with hme | hme
      · have hm2 : cycHasMod2 m = true := by unfold cycHasMod2; rw [beq_iff_eq.mpr hme, Bool.or_true]
        have ht2 : cycHasTor2 m = true := by unfold cycHasTor2; rw [bne_iff_ne.mpr hm0, beq_iff_eq.mpr hme]; rfl
        simp only [dimMod2, dimTor2, List.filter_cons, hm2, ht2, ite_true] at hbs hes
        cases bs with
        | nil => cases hbs
        | cons b bs' =>
          cases es with
          | nil => cases hes
          | cons e es' =>
            have hbs' : bs'.length = dimMod2 ms := Nat.succ.inj hbs
            have hes' : es'.length = dimTor2 ms := Nat.succ.inj hes
            rcases ih bs' es' hbs' hes' with ⟨h1, h2, h3, h4, h5, h6⟩
            simp only [rebuildDegs, hm2, ht2, ite_true]
            refine ⟨congrArg Nat.succ h1, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true]
              exact ⟨by unfold cycDegValid; rw [beq_eq_false_iff_ne.mpr hm0, beq_iff_eq.mpr hme]; rfl, h2⟩
            · unfold cartanWeight at h3 ⊢
              simp only [List.foldl_cons, Nat.zero_add]
              rw [foldl_half_shift, foldl_add_shift, h3]
              cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
            · simp only [List.foldl_cons, Nat.zero_add, List.filter_cons, id_eq]
              rw [foldl_add_shift (rebuildDegs ms bs' es') _, foldl_add_shift es' e, h4]
              cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
            · simp only [extractMod2, hm2, ite_true, h5]
              cases b with
              | false =>
                simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
                have hmod : ((2 * e) % 2 == 1) = false := by
                  rw [beq_eq_false_iff_ne]; omega
                rw [hmod]
              | true =>
                simp only [ite_true]
                have hmod : ((2 * e + 1) % 2 == 1) = true := by
                  rw [beq_iff_eq]; omega
                rw [hmod]
            · simp only [extractTor2, ht2, ite_true, h6]
              cases b with
              | false =>
                simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
                have hdiv : (2 * e) / 2 = e := by omega
                rw [hdiv]
              | true =>
                simp only [ite_true]
                have hdiv : (2 * e + 1) / 2 = e := by omega
                rw [hdiv]
      · have hm2 : cycHasMod2 m = false := by unfold cycHasMod2; rw [beq_eq_false_iff_ne.mpr hm0, beq_eq_false_iff_ne.mpr hme]; rfl
        have ht2 : cycHasTor2 m = false := by unfold cycHasTor2; rw [beq_eq_false_iff_ne.mpr hme, Bool.and_false]
        simp only [dimMod2, dimTor2, List.filter_cons, hm2, ht2, Bool.false_eq_true, ite_false] at hbs hes
        rcases ih bs es hbs hes with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [rebuildDegs, hm2, Bool.false_eq_true, ite_false]
        refine ⟨congrArg Nat.succ h1, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true]
          exact ⟨by unfold cycDegValid; rw [beq_eq_false_iff_ne.mpr hm0, beq_eq_false_iff_ne.mpr hme]; rfl, h2⟩
        · unfold cartanWeight at h3 ⊢
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_half_shift, h3]
          omega
        · simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift, h4]
          omega
        · simp only [extractMod2, hm2, Bool.false_eq_true, ite_false, h5]
        · simp only [extractTor2, ht2, Bool.false_eq_true, ite_false, h6]

private theorem rebuild_extract_inv (L ds : List Nat) (hlen : ds.length = L.length)
    (hval : (List.zipWith cycDegValid L ds).all id = true) :
    rebuildDegs L (extractMod2 L ds) (extractTor2 L ds) = ds := by
  induction L generalizing ds with
  | nil => cases ds with | nil => rfl | cons _ _ => cases hlen
  | cons m ms ih =>
    cases ds with
    | nil => cases hlen
    | cons d ds' =>
      have hlen' : ds'.length = ms.length := Nat.succ.inj hlen
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hval
      have ih' := ih ds' hlen' hval.2
      rcases Decidable.em (m = 0) with hm0 | hm0
      · subst hm0
        have hd : d ≤ 1 := by have hv := hval.1; unfold cycDegValid at hv; exact decide_eq_true_eq.mp hv
        have hm2 : cycHasMod2 0 = true := rfl
        have ht2 : cycHasTor2 0 = false := rfl
        simp only [extractMod2, extractTor2, rebuildDegs, hm2, ht2, ite_true, Bool.false_eq_true, ite_false, ih']
        congr 1
        cases hd_cases : d with
        | zero => rfl
        | succ d' =>
          have : d' = 0 := by omega
          subst this; rfl
      · rcases Decidable.em (m % 2 = 0) with hme | hme
        · have hm2 : cycHasMod2 m = true := by unfold cycHasMod2; rw [beq_iff_eq.mpr hme, Bool.or_true]
          have ht2 : cycHasTor2 m = true := by unfold cycHasTor2; rw [bne_iff_ne.mpr hm0, beq_iff_eq.mpr hme]; rfl
          simp only [extractMod2, extractTor2, rebuildDegs, hm2, ht2, ite_true, ih']
          congr 1
          cases hodd : (d % 2 == 1)
          · have : d % 2 ≠ 1 := beq_eq_false_iff_ne.mp hodd
            simp only [Bool.false_eq_true, ite_false]; omega
          · have : d % 2 = 1 := beq_iff_eq.mp hodd
            simp only [ite_true]; omega
        · have hm2 : cycHasMod2 m = false := by unfold cycHasMod2; rw [beq_eq_false_iff_ne.mpr hm0, beq_eq_false_iff_ne.mpr hme]; rfl
          have ht2 : cycHasTor2 m = false := by unfold cycHasTor2; rw [beq_eq_false_iff_ne.mpr hme, Bool.and_false]
          have hd : d = 0 := by
            have hv := hval.1
            unfold cycDegValid at hv
            rw [beq_eq_false_iff_ne.mpr hm0, beq_eq_false_iff_ne.mpr hme] at hv
            exact beq_iff_eq.mp hv
          simp only [extractMod2, extractTor2, rebuildDegs, hm2, ht2, Bool.false_eq_true, ite_false, hd, ih']

private def cartanGrEquiv (L : List Nat) (n k : Nat) (hk : 2 * k ≤ n) :
    CartanGr L n k ≃ ExtBasis (dimMod2 L) (n - 2 * k) × GammaBasis (dimTor2 L) k where
  toFun x :=
    (⟨extractMod2 L x.1.1,
      extractMod2_length L x.1.1 x.1.2.1,
      by
        have h := extractMod2_weight_sum L x.1.1 x.1.2.1 x.1.2.2.1
        rw [x.1.2.2.2, x.2] at h
        omega⟩,
     ⟨extractTor2 L x.1.1,
      extractTor2_length L x.1.1 x.1.2.1,
      Eq.trans (extractTor2_sum L x.1.1 x.1.2.1 x.1.2.2.1) x.2⟩)
  invFun p :=
    let hspec := rebuildDegs_spec L p.1.1 p.2.1 p.1.2.1 p.2.2.1
    ⟨⟨rebuildDegs L p.1.1 p.2.1,
      hspec.1,
      hspec.2.1,
      by rw [hspec.2.2.2.1, p.1.2.2, p.2.2.2]; omega⟩,
     Eq.trans hspec.2.2.1 p.2.2.2⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact rebuild_extract_inv L x.1.1 x.1.2.1 x.1.2.2.1
  right_inv p := by
    let hspec := rebuildDegs_spec L p.1.1 p.2.1 p.1.2.1 p.2.2.1
    apply Prod.ext
    · exact Subtype.ext hspec.2.2.2.2.1
    · exact Subtype.ext hspec.2.2.2.2.2

private theorem torSub_z3_p2_zero (a : TorSub z3Group 2) : a.1 = z3Group.zero := by
  rcases a with ⟨⟨v, hv⟩, ha⟩
  have hv' : ((0 + v) % 3 + v) % 3 = 0 := congrArg Fin.val ha
  apply Fin.ext
  change v = 0
  omega

/-! ## Section 7: Assembly of `OMA.S_mo_259816.main` -/

theorem main_proof :
    -- (1) Universal natural maps, complex property, surjectivity, and quadratic Pontryagin law at p = 2
    (∃ iota : ∀ (A : AbGroup), Ext2 A 2 → H2 A 2,
      (∀ A a b, iota A (ext2Wedge 2 a b) = Quot.mk _ (pontryaginCycle 2 a b)) ∧
      (∀ A x y, iota A (ext2Add x y) = h2Add (iota A x) (iota A y)) ∧
      (∀ A B (f : AbHom A B) x, h2Map f (iota A x) = iota B (ext2Map f x)) ∧
      (∀ A B (f : AbHom A B) x, torMap f (betaH2 A 2 x) = betaH2 B 2 (h2Map f x)) ∧
      (∀ A x, betaH2 A 2 (iota A x) = torZero A 2) ∧
      (∀ A a, betaH2 A 2 (secH2 A 2 a) = a) ∧
      (∀ A (a b : TorSub A 2),
        secH2 A 2 (torAdd a b) =
          h2Add (h2Add (secH2 A 2 a) (secH2 A 2 b)) (iota A (ext2Wedge 2 a.1 b.1)))) ∧
    -- (2) Unconditional non-functoriality obstruction at p = 2
    ((¬ ∃ s : ∀ (A : AbGroup), TorSub A 2 → H2 A 2,
        (∀ A a, betaH2 A 2 (s A a) = a) ∧
        (∀ A a b, s A (torAdd a b) = h2Add (s A a) (s A b)) ∧
        (∀ A B (f : AbHom A B) a, h2Map f (s A a) = s B (torMap f a))) ∧
     (¬ ∃ Φ : ∀ (A : AbGroup), H2 A 2 ≃ Ext2 A 2 × TorSub A 2,
        (∀ A x y, Φ A (h2Add x y) =
          (ext2Add (Φ A x).1 (Φ A y).1, torAdd (Φ A x).2 (Φ A y).2)) ∧
        (∀ A B (f : AbHom A B) x,
          Φ B (h2Map f x) = (ext2Map f (Φ A x).1, torMap f (Φ A x).2)))) ∧
    -- (3) Sharp contrast at odd prime p = 3: natural additive splitting for all abelian groups
    ((∀ A a, betaH2 A 3 (secH2 A 3 a) = a) ∧
     (∀ A (a b : TorSub A 3),
       secH2 A 3 (torAdd a b) = h2Add (secH2 A 3 a) (secH2 A 3 b)) ∧
     (∀ A B (f : AbHom A B) a, h2Map f (secH2 A 3 a) = secH2 B 3 (torMap f a)) ∧
     (Quot.mk (H2Rel z3SqGroup 3)
        (pontryaginCycle 3 (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩)) ≠
      h2Zero z3SqGroup 3)) ∧
    -- (4) Cartan's functorial filtration in all degrees n ≥ 0 + non-degenerate witnesses
    ((∀ L n (x : KunnethBasis L n), cartanWeight x.1 ≤ n / 2) ∧
     (∀ L n k, 2 * k ≤ n →
       Nonempty (CartanGr L n k ≃
         ExtBasis (dimMod2 L) (n - 2 * k) × GammaBasis (dimTor2 L) k)) ∧
     (∀ L n k, n < 2 * k → CartanGr L n k → False) ∧
     (secH2 z2Group 2 ⟨true, rfl⟩ ≠ h2Zero z2Group 2) ∧
     (∀ x : Ext2 z2Group 2, x = ext2Zero z2Group 2) ∧
     (Quot.mk (H2Rel v4Group 2) (pontryaginCycle 2 (true, false) (false, true)) ≠
       h2Zero v4Group 2) ∧
     (∀ a : TorSub z3Group 2, a.1 = z3Group.zero)) :=
  ⟨⟨iotaMap,
    fun _ _ _ => rfl,
    iotaMap_add,
    iotaMap_natural,
    fun _ _ f x => betaH2_natural f x,
    betaH2_iotaMap,
    fun A a => betaH2_secH2 A 2 a,
    secH2_quad_p2⟩,
   ⟨no_natural_splitting, no_natural_isomorphism⟩,
   ⟨fun A a => betaH2_secH2 A 3 a,
    secH2_add_p3,
    fun _ _ f a => h2Map_secH2 f a,
    z3Sq_pontryagin_ne_zero⟩,
   ⟨cartanWeight_le_div2,
    fun L n k hk => ⟨cartanGrEquiv L n k hk⟩,
    cartanGr_empty,
    secH2_z2_ne_zero,
    ext2_z2_eq_zero,
    v4_pontryagin_ne_zero,
    torSub_z3_p2_zero⟩⟩

end OMA.S_mo_259816.Proof

theorem OMA.solution : type_of% @OMA.S_mo_259816.main :=
  OMA.S_mo_259816.Proof.main_proof
