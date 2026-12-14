import OMAStatements.S_mo_489912

namespace OMA.P_mo_489912

open OMA.S_mo_489912

/-! ### Section 1: Elementary Ring, Algebra, and Derivation Lemmas -/

section AlgHelpers

variable {K : CharZeroCommRing}

private theorem cr_add_zero (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem cr_neg_add_cancel (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg_cancel]

private theorem cr_mul_one (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem cr_right_distrib (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem cr_add_left_cancel {a b c : K.Carrier} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, cr_neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

private theorem cr_mul_zero (a : K.Carrier) : K.mul a K.zero = K.zero := by
  apply cr_add_left_cancel (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, cr_add_zero]

private theorem cr_zero_mul (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, cr_mul_zero]

private theorem alg_add_zero (R : KAlg K) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem alg_neg_add_cancel (R : KAlg K) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

private theorem alg_add_left_cancel (R : KAlg K) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, alg_neg_add_cancel, R.zero_add, R.zero_add] at h1
  exact h1

private theorem alg_add_right_cancel (R : KAlg K) {a b c : R.Carrier}
    (h : R.add a c = R.add b c) : a = b := by
  rw [R.add_comm a c, R.add_comm b c] at h
  exact alg_add_left_cancel R h

private theorem alg_neg_unique (R : KAlg K) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply alg_add_left_cancel R (a := a)
  rw [h, R.add_neg_cancel]

private theorem alg_neg_zero (R : KAlg K) : R.neg R.zero = R.zero :=
  (alg_neg_unique R (R.zero_add R.zero)).symm

private theorem alg_neg_neg (R : KAlg K) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (alg_neg_unique R (alg_neg_add_cancel R a)).symm

private theorem alg_neg_add (R : KAlg K) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply alg_neg_unique R
  rw [R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
      R.add_assoc (R.neg a) b (R.neg b), R.add_neg_cancel, alg_add_zero, R.add_neg_cancel]

private theorem alg_sub_self (R : KAlg K) (a : R.Carrier) : R.sub a a = R.zero :=
  R.add_neg_cancel a

private theorem alg_sub_zero (R : KAlg K) (a : R.Carrier) : R.sub a R.zero = a := by
  unfold KAlg.sub; rw [alg_neg_zero, alg_add_zero]

private theorem alg_zero_sub (R : KAlg K) (a : R.Carrier) : R.sub R.zero a = R.neg a := by
  unfold KAlg.sub; exact R.zero_add (R.neg a)

private theorem alg_sub_add_cancel (R : KAlg K) (a b : R.Carrier) :
    R.add (R.sub a b) b = a := by
  unfold KAlg.sub; rw [R.add_assoc, alg_neg_add_cancel, alg_add_zero]

private theorem alg_add_sub_cancel (R : KAlg K) (a b : R.Carrier) :
    R.sub (R.add a b) b = a := by
  unfold KAlg.sub; rw [R.add_assoc, R.add_neg_cancel, alg_add_zero]

private theorem alg_eq_of_sub_eq_zero (R : KAlg K) {a b : R.Carrier}
    (h : R.sub a b = R.zero) : a = b := by
  have h1 := congrArg (fun x => R.add x b) h
  rw [alg_sub_add_cancel, R.zero_add] at h1
  exact h1

private theorem alg_sub_eq_iff (R : KAlg K) {a b c : R.Carrier} :
    R.sub a b = c ↔ a = R.add c b := by
  constructor
  · intro h; rw [← h, alg_sub_add_cancel]
  · intro h; rw [h, alg_add_sub_cancel]

private theorem alg_mul_zero (R : KAlg K) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply alg_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, alg_add_zero]

private theorem alg_zero_mul (R : KAlg K) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  apply alg_add_left_cancel R (a := R.mul R.zero a)
  rw [← R.right_distrib, R.zero_add, alg_add_zero]

private theorem alg_mul_neg (R : KAlg K) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply alg_neg_unique R
  rw [← R.left_distrib, R.add_neg_cancel, alg_mul_zero]

private theorem alg_neg_mul (R : KAlg K) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply alg_neg_unique R
  rw [← R.right_distrib, R.add_neg_cancel, alg_zero_mul]

private theorem alg_smul_zero (R : KAlg K) (k : K.Carrier) : R.smul k R.zero = R.zero := by
  apply alg_add_left_cancel R (a := R.smul k R.zero)
  rw [← R.smul_add, R.zero_add, alg_add_zero]

private theorem alg_zero_smul (R : KAlg K) (a : R.Carrier) : R.smul K.zero a = R.zero := by
  apply alg_add_left_cancel R (a := R.smul K.zero a)
  rw [← R.add_smul, K.zero_add, alg_add_zero]

private theorem alg_smul_neg (R : KAlg K) (k : K.Carrier) (a : R.Carrier) :
    R.smul k (R.neg a) = R.neg (R.smul k a) := by
  apply alg_neg_unique R
  rw [← R.smul_add, R.add_neg_cancel, alg_smul_zero]

private theorem alg_neg_smul (R : KAlg K) (k : K.Carrier) (a : R.Carrier) :
    R.smul (K.neg k) a = R.neg (R.smul k a) := by
  apply alg_neg_unique R
  rw [← R.add_smul, K.add_neg_cancel, alg_zero_smul]

private theorem alg_smul_sub (R : KAlg K) (k : K.Carrier) (a b : R.Carrier) :
    R.smul k (R.sub a b) = R.sub (R.smul k a) (R.smul k b) := by
  unfold KAlg.sub; rw [R.smul_add, alg_smul_neg]

private theorem alg_add_four (R : KAlg K) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem alg_sub_add_sub (R : KAlg K) (a b c d : R.Carrier) :
    R.add (R.sub a b) (R.sub c d) = R.sub (R.add a c) (R.add b d) := by
  unfold KAlg.sub; rw [alg_neg_add, alg_add_four]

private theorem alg_neg_sub (R : KAlg K) (a b : R.Carrier) :
    R.neg (R.sub a b) = R.sub b a := by
  unfold KAlg.sub; rw [alg_neg_add, alg_neg_neg, R.add_comm]

private theorem alg_sub_sub_cancel (R : KAlg K) (a b c : R.Carrier) :
    R.add (R.sub a b) (R.sub b c) = R.sub a c := by
  unfold KAlg.sub
  rw [R.add_assoc, ← R.add_assoc (R.neg b) b (R.neg c), alg_neg_add_cancel, R.zero_add]

private def natSmul (R : KAlg K) (m : Nat) (x : R.Carrier) : R.Carrier :=
  R.smul (natCastRaw K.zero K.one K.add m) x

private theorem natSmul_zero (R : KAlg K) (x : R.Carrier) : natSmul R 0 x = R.zero :=
  alg_zero_smul R x

private theorem natSmul_succ (R : KAlg K) (m : Nat) (x : R.Carrier) :
    natSmul R (m + 1) x = R.add (natSmul R m x) x := by
  change R.smul (K.add (natCastRaw K.zero K.one K.add m) K.one) x = R.add (natSmul R m x) x
  rw [R.add_smul, R.one_smul]
  rfl

private theorem natSmul_invNat (R : KAlg K) (m : Nat) (x : R.Carrier) :
    natSmul R (m + 1) (R.smul (K.invNat m) x) = x := by
  unfold natSmul
  rw [← R.mul_smul, K.mul_invNat, R.one_smul]

private theorem invNat_natSmul (R : KAlg K) (m : Nat) (x : R.Carrier) :
    R.smul (K.invNat m) (natSmul R (m + 1) x) = x := by
  unfold natSmul
  rw [← R.mul_smul, K.mul_comm, K.mul_invNat, R.one_smul]

private theorem natSmul_eq_zero_imp (R : KAlg K) (m : Nat) {x : R.Carrier}
    (h : natSmul R (m + 1) x = R.zero) : x = R.zero := by
  have h1 := congrArg (R.smul (K.invNat m)) h
  rw [invNat_natSmul, alg_smul_zero] at h1
  exact h1

private theorem comm_self (R : KAlg K) (a : R.Carrier) : R.comm a a = R.zero :=
  alg_sub_self R (R.mul a a)

private theorem comm_antisymm (R : KAlg K) (a b : R.Carrier) :
    R.comm a b = R.neg (R.comm b a) := by
  unfold KAlg.comm; rw [alg_neg_sub]

private theorem comm_zero_left (R : KAlg K) (a : R.Carrier) : R.comm R.zero a = R.zero := by
  unfold KAlg.comm; rw [alg_zero_mul, alg_mul_zero, alg_sub_self]

private theorem comm_zero_right (R : KAlg K) (a : R.Carrier) : R.comm a R.zero = R.zero := by
  unfold KAlg.comm; rw [alg_mul_zero, alg_zero_mul, alg_sub_self]

private theorem comm_one_right (R : KAlg K) (a : R.Carrier) : R.comm a R.one = R.zero := by
  unfold KAlg.comm; rw [R.mul_one, R.one_mul, alg_sub_self]

private theorem comm_add_left (R : KAlg K) (a b c : R.Carrier) :
    R.comm (R.add a b) c = R.add (R.comm a c) (R.comm b c) := by
  unfold KAlg.comm; rw [R.right_distrib, R.left_distrib, alg_sub_add_sub]

private theorem comm_add_right (R : KAlg K) (a b c : R.Carrier) :
    R.comm a (R.add b c) = R.add (R.comm a b) (R.comm a c) := by
  unfold KAlg.comm; rw [R.left_distrib, R.right_distrib, alg_sub_add_sub]

private theorem comm_neg_left (R : KAlg K) (a b : R.Carrier) :
    R.comm (R.neg a) b = R.neg (R.comm a b) := by
  unfold KAlg.comm KAlg.sub
  rw [alg_neg_mul, alg_mul_neg, alg_neg_add]

private theorem comm_smul_left (R : KAlg K) (k : K.Carrier) (a b : R.Carrier) :
    R.comm (R.smul k a) b = R.smul k (R.comm a b) := by
  unfold KAlg.comm; rw [R.smul_mul_left, R.smul_mul_right, alg_smul_sub]

private theorem comm_smul_right (R : KAlg K) (k : K.Carrier) (a b : R.Carrier) :
    R.comm a (R.smul k b) = R.smul k (R.comm a b) := by
  unfold KAlg.comm; rw [R.smul_mul_right, R.smul_mul_left, alg_smul_sub]

private theorem comm_mul_right (R : KAlg K) (p a b : R.Carrier) :
    R.comm p (R.mul a b) = R.add (R.mul (R.comm p a) b) (R.mul a (R.comm p b)) := by
  unfold KAlg.comm KAlg.sub
  rw [R.right_distrib, R.left_distrib, alg_neg_mul, alg_mul_neg,
      R.mul_assoc, R.mul_assoc, R.mul_assoc]
  rw [R.add_assoc, ← R.add_assoc (R.neg (R.mul a (R.mul p b))) (R.mul a (R.mul p b)),
      alg_neg_add_cancel, R.zero_add]

private theorem comm_mul_left (R : KAlg K) (a b p : R.Carrier) :
    R.comm (R.mul a b) p = R.add (R.mul a (R.comm b p)) (R.mul (R.comm a p) b) := by
  rw [comm_antisymm R (R.mul a b) p, comm_mul_right R p a b, alg_neg_add,
      R.add_comm, ← alg_mul_neg, ← alg_neg_mul, ← comm_antisymm, ← comm_antisymm]

private theorem der_zero (R : KAlg K) (δ : KDer R) : δ.fn R.zero = R.zero := by
  apply alg_add_left_cancel R (a := δ.fn R.zero)
  rw [← δ.map_add, R.zero_add, alg_add_zero]

private theorem der_one (R : KAlg K) (δ : KDer R) : δ.fn R.one = R.zero := by
  apply alg_add_left_cancel R (a := δ.fn R.one)
  have h := δ.map_mul R.one R.one
  rw [R.one_mul, R.mul_one, R.one_mul] at h
  rw [← h, alg_add_zero]

private theorem der_neg (R : KAlg K) (δ : KDer R) (a : R.Carrier) :
    δ.fn (R.neg a) = R.neg (δ.fn a) := by
  apply alg_neg_unique R
  rw [← δ.map_add, R.add_neg_cancel, der_zero]

private theorem der_sub (R : KAlg K) (δ : KDer R) (a b : R.Carrier) :
    δ.fn (R.sub a b) = R.sub (δ.fn a) (δ.fn b) := by
  unfold KAlg.sub; rw [δ.map_add, der_neg]

private theorem der_comm (R : KAlg K) (δ : KDer R) (a b : R.Carrier) :
    δ.fn (R.comm a b) = R.add (R.comm (δ.fn a) b) (R.comm a (δ.fn b)) := by
  unfold KAlg.comm
  rw [der_sub, δ.map_mul, δ.map_mul, alg_sub_add_sub]
  unfold KAlg.sub
  rw [alg_neg_add, alg_neg_add, alg_add_four, alg_add_four]
  have h : R.add (R.neg (R.mul (δ.fn b) a)) (R.neg (R.mul b (δ.fn a))) =
           R.add (R.neg (R.mul b (δ.fn a))) (R.neg (R.mul (δ.fn b) a)) := R.add_comm _ _
  rw [← alg_neg_add, ← alg_neg_add, R.add_comm (R.mul (δ.fn b) a)]

private def zeroDer (R : KAlg K) : KDer R where
  fn := fun _ => R.zero
  map_add := fun _ _ => (R.zero_add R.zero).symm
  map_smul := fun k _ => (alg_smul_zero R k).symm
  map_mul := fun a b => by rw [alg_zero_mul, alg_mul_zero, R.zero_add]

private def addDer (R : KAlg K) (δ₁ δ₂ : KDer R) : KDer R where
  fn := fun x => R.add (δ₁.fn x) (δ₂.fn x)
  map_add := fun a b => by rw [δ₁.map_add, δ₂.map_add, alg_add_four]
  map_smul := fun k a => by rw [δ₁.map_smul, δ₂.map_smul, R.smul_add]
  map_mul := fun a b => by
    rw [δ₁.map_mul, δ₂.map_mul, R.right_distrib, R.left_distrib, alg_add_four]

private def negDer (R : KAlg K) (δ : KDer R) : KDer R where
  fn := fun x => R.neg (δ.fn x)
  map_add := fun a b => by rw [δ.map_add, alg_neg_add]
  map_smul := fun k a => by rw [δ.map_smul, alg_smul_neg]
  map_mul := fun a b => by rw [δ.map_mul, alg_neg_add, alg_neg_mul, alg_mul_neg]

private def subDer (R : KAlg K) (δ₁ δ₂ : KDer R) : KDer R :=
  addDer R δ₁ (negDer R δ₂)

private def innerDer (R : KAlg K) (P : R.Carrier) : KDer R where
  fn := fun x => R.comm P x
  map_add := fun a b => comm_add_right R P a b
  map_smul := fun k a => comm_smul_right R k P a
  map_mul := fun a b => comm_mul_right R P a b

private theorem der_ext_evalPolyList {R : Type} (D : KAlg K)
    (ev : R → D.Carrier) (t : D.Carrier) (δ₁ δ₂ : KDer D)
    (hev : ∀ r, δ₁.fn (ev r) = δ₂.fn (ev r)) (ht : δ₁.fn t = δ₂.fn t) :
    ∀ ps : List R, δ₁.fn (evalPolyList D ev t ps) = δ₂.fn (evalPolyList D ev t ps)
  | [] => by simp only [evalPolyList]; rw [der_zero, der_zero]
  | a :: ps => by
      simp only [evalPolyList]
      rw [δ₁.map_add, δ₂.map_add, δ₁.map_mul, δ₂.map_mul, hev a, ht,
          der_ext_evalPolyList D ev t δ₁ δ₂ hev ht ps]

private theorem der_ext_evalIter {A : Type} (D : KAlg K) (embed : A → D.Carrier)
    {n : Nat} (ops : Fin n → D.Carrier) (δ₁ δ₂ : KDer D)
    (hA : ∀ a, δ₁.fn (embed a) = δ₂.fn (embed a))
    (hP : ∀ i : Fin n, δ₁.fn (ops i) = δ₂.fn (ops i)) :
    ∀ p : IterList A n, δ₁.fn (evalIter D embed ops p) = δ₂.fn (evalIter D embed ops p) := by
  induction n with
  | zero => intro a; exact hA a
  | succ n ih =>
      intro ps
      exact der_ext_evalPolyList D _ _ δ₁ δ₂
        (fun r => ih (fun i => ops i.castSucc) (fun i => hP i.castSucc) r)
        (hP ⟨n, Nat.lt_succ_self n⟩) ps

private theorem der_ext_diffOp {n : Nat} {A : SmoothEtaleAlg K n} (D : DiffOpAlg A)
    (δ₁ δ₂ : KDer D.alg)
    (hA : ∀ a, δ₁.fn (D.embed a) = δ₂.fn (D.embed a))
    (hP : ∀ i : Fin n, δ₁.fn (D.partialOp i) = δ₂.fn (D.partialOp i)) :
    ∀ Q : D.alg.Carrier, δ₁.fn Q = δ₂.fn Q := by
  intro Q
  have hQ : Q = D.pbw.symm (D.pbw Q) := (D.pbw.symm_apply_apply Q).symm
  rw [hQ]
  refine Quot.inductionOn (D.pbw Q) (fun p => ?_)
  rw [D.pbw_symm_eval p]
  exact der_ext_evalIter D.alg D.embed D.partialOp δ₁ δ₂ hA hP p

end AlgHelpers

/-! ### Section 2: One-Step Ore Extension `R[t; d]` -/

section OreStep

variable {K : CharZeroCommRing} (R : KAlg K)

private def listEq (p q : List R.Carrier) : Prop :=
  ∀ k : Nat, p.getD k R.zero = q.getD k R.zero

private theorem listEq_refl (p : List R.Carrier) : listEq R p p := fun _ => rfl

private theorem listEq_symm {p q : List R.Carrier} (h : listEq R p q) : listEq R q p :=
  fun k => (h k).symm

private theorem listEq_trans {p q s : List R.Carrier}
    (h1 : listEq R p q) (h2 : listEq R q s) : listEq R p s :=
  fun k => (h1 k).trans (h2 k)

private theorem getD_nil (k : Nat) : ([] : List R.Carrier).getD k R.zero = R.zero := by
  cases k <;> rfl

private theorem getD_cons_zero (a : R.Carrier) (p : List R.Carrier) :
    (a :: p).getD 0 R.zero = a := rfl

private theorem getD_cons_succ (a : R.Carrier) (p : List R.Carrier) (k : Nat) :
    (a :: p).getD (k + 1) R.zero = p.getD k R.zero := rfl

private theorem getD_map {f : R.Carrier → R.Carrier} (hf : f R.zero = R.zero)
    (p : List R.Carrier) (k : Nat) :
    (p.map f).getD k R.zero = f (p.getD k R.zero) := by
  induction p generalizing k with
  | nil => rw [List.map_nil, getD_nil, hf]
  | cons a p ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k

private def oreAddList : List R.Carrier → List R.Carrier → List R.Carrier
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => R.add a b :: oreAddList p q

private theorem getD_oreAddList (p q : List R.Carrier) (k : Nat) :
    (oreAddList R p q).getD k R.zero = R.add (p.getD k R.zero) (q.getD k R.zero) := by
  induction p generalizing q k with
  | nil => rw [oreAddList, getD_nil, R.zero_add]
  | cons a p ih =>
      cases q with
      | nil => rw [oreAddList, getD_nil, alg_add_zero]
      | cons b q =>
          cases k with
          | zero => rfl
          | succ k => exact ih q k

private def oreNegList (p : List R.Carrier) : List R.Carrier :=
  p.map R.neg

private theorem getD_oreNegList (p : List R.Carrier) (k : Nat) :
    (oreNegList R p).getD k R.zero = R.neg (p.getD k R.zero) :=
  getD_map R (alg_neg_zero R) p k

private def oreSmulList (c : K.Carrier) (p : List R.Carrier) : List R.Carrier :=
  p.map (R.smul c)

private theorem getD_oreSmulList (c : K.Carrier) (p : List R.Carrier) (k : Nat) :
    (oreSmulList R c p).getD k R.zero = R.smul c (p.getD k R.zero) :=
  getD_map R (alg_smul_zero R c) p k

private def oreScaleLeft (r : R.Carrier) (p : List R.Carrier) : List R.Carrier :=
  p.map (R.mul r)

private theorem getD_oreScaleLeft (r : R.Carrier) (p : List R.Carrier) (k : Nat) :
    (oreScaleLeft R r p).getD k R.zero = R.mul r (p.getD k R.zero) :=
  getD_map R (alg_mul_zero R r) p k

private def oreMulTLeft (d : KDer R) (p : List R.Carrier) : List R.Carrier :=
  oreAddList R (p.map d.fn) (R.zero :: p)

private theorem getD_oreMulTLeft_zero (d : KDer R) (p : List R.Carrier) :
    (oreMulTLeft R d p).getD 0 R.zero = d.fn (p.getD 0 R.zero) := by
  unfold oreMulTLeft
  rw [getD_oreAddList, getD_map R (der_zero R d), getD_cons_zero, alg_add_zero]

private theorem getD_oreMulTLeft_succ (d : KDer R) (p : List R.Carrier) (k : Nat) :
    (oreMulTLeft R d p).getD (k + 1) R.zero =
      R.add (d.fn (p.getD (k + 1) R.zero)) (p.getD k R.zero) := by
  unfold oreMulTLeft
  rw [getD_oreAddList, getD_map R (der_zero R d), getD_cons_succ]

private theorem oreMulTLeft_congr (d : KDer R) {p q : List R.Carrier} (h : listEq R p q) :
    listEq R (oreMulTLeft R d p) (oreMulTLeft R d q) := by
  intro k
  cases k with
  | zero => rw [getD_oreMulTLeft_zero, getD_oreMulTLeft_zero, h 0]
  | succ k => rw [getD_oreMulTLeft_succ, getD_oreMulTLeft_succ, h (k + 1), h k]

private theorem oreMulTLeft_nil (d : KDer R) : listEq R (oreMulTLeft R d []) [] := by
  intro k
  cases k with
  | zero => rw [getD_oreMulTLeft_zero, getD_nil, der_zero]
  | succ k => rw [getD_oreMulTLeft_succ, getD_nil, getD_nil, der_zero, R.zero_add]

private theorem oreMulTLeft_add (d : KDer R) (p q : List R.Carrier) :
    listEq R (oreMulTLeft R d (oreAddList R p q))
      (oreAddList R (oreMulTLeft R d p) (oreMulTLeft R d q)) := by
  intro k
  cases k with
  | zero =>
      rw [getD_oreMulTLeft_zero, getD_oreAddList, d.map_add,
          getD_oreAddList, getD_oreMulTLeft_zero, getD_oreMulTLeft_zero]
  | succ k =>
      rw [getD_oreMulTLeft_succ, getD_oreAddList, getD_oreAddList, d.map_add,
          getD_oreAddList, getD_oreMulTLeft_succ, getD_oreMulTLeft_succ, alg_add_four]

private theorem oreMulTLeft_scaleLeft (d : KDer R) (r : R.Carrier) (p : List R.Carrier) :
    listEq R (oreMulTLeft R d (oreScaleLeft R r p))
      (oreAddList R (oreScaleLeft R (d.fn r) p) (oreScaleLeft R r (oreMulTLeft R d p))) := by
  intro k
  cases k with
  | zero =>
      rw [getD_oreMulTLeft_zero, getD_oreScaleLeft, d.map_mul,
          getD_oreAddList, getD_oreScaleLeft, getD_oreScaleLeft, getD_oreMulTLeft_zero]
  | succ k =>
      rw [getD_oreMulTLeft_succ, getD_oreScaleLeft, getD_oreScaleLeft, d.map_mul,
          getD_oreAddList, getD_oreScaleLeft, getD_oreScaleLeft, getD_oreMulTLeft_succ,
          R.left_distrib, R.add_assoc]

private def oreMulList (d : KDer R) : List R.Carrier → List R.Carrier → List R.Carrier
  | [], _ => []
  | a :: p, q => oreAddList R (oreScaleLeft R a q) (oreMulList d p (oreMulTLeft R d q))

private theorem oreMulList_congr_right (d : KDer R) (p : List R.Carrier)
    {q₁ q₂ : List R.Carrier} (hq : listEq R q₁ q₂) :
    listEq R (oreMulList R d p q₁) (oreMulList R d p q₂) := by
  induction p generalizing q₁ q₂ with
  | nil => exact listEq_refl R []
  | cons a p ih =>
      intro k
      unfold oreMulList
      rw [getD_oreAddList, getD_oreAddList, getD_oreScaleLeft, getD_oreScaleLeft, hq k,
          ih (oreMulTLeft_congr R d hq) k]

private theorem oreMulList_nil_right (d : KDer R) (p : List R.Carrier) :
    listEq R (oreMulList R d p []) [] := by
  induction p with
  | nil => exact listEq_refl R []
  | cons a p ih =>
      intro k
      unfold oreMulList
      rw [getD_oreAddList, getD_oreScaleLeft, getD_nil, alg_mul_zero, R.zero_add]
      exact listEq_trans R (oreMulList_congr_right R d p (oreMulTLeft_nil R d)) ih k

private theorem oreMulList_add_left (d : KDer R) (p₁ p₂ q : List R.Carrier) :
    listEq R (oreMulList R d (oreAddList R p₁ p₂) q)
      (oreAddList R (oreMulList R d p₁ q) (oreMulList R d p₂ q)) := by
  induction p₁ generalizing p₂ q with
  | nil =>
      intro k
      change (oreMulList R d p₂ q).getD k R.zero = (oreAddList R [] (oreMulList R d p₂ q)).getD k R.zero
      rw [getD_oreAddList, getD_nil, R.zero_add]
  | cons a p₁ ih =>
      cases p₂ with
      | nil =>
          intro k
          change (oreMulList R d (a :: p₁) q).getD k R.zero =
            (oreAddList R (oreMulList R d (a :: p₁) q) []).getD k R.zero
          rw [getD_oreAddList, getD_nil, alg_add_zero]
      | cons b p₂ =>
          intro k
          change (oreAddList R (oreScaleLeft R (R.add a b) q) (oreMulList R d (oreAddList R p₁ p₂) (oreMulTLeft R d q))).getD k R.zero =
            (oreAddList R (oreAddList R (oreScaleLeft R a q) (oreMulList R d p₁ (oreMulTLeft R d q)))
              (oreAddList R (oreScaleLeft R b q) (oreMulList R d p₂ (oreMulTLeft R d q)))).getD k R.zero
          rw [getD_oreAddList, getD_oreAddList, getD_oreAddList, getD_oreAddList,
              getD_oreScaleLeft, getD_oreScaleLeft, getD_oreScaleLeft, R.right_distrib,
              ih p₂ (oreMulTLeft R d q) k, getD_oreAddList, alg_add_four]

private theorem oreMulList_add_right (d : KDer R) (p q₁ q₂ : List R.Carrier) :
    listEq R (oreMulList R d p (oreAddList R q₁ q₂))
      (oreAddList R (oreMulList R d p q₁) (oreMulList R d p q₂)) := by
  induction p generalizing q₁ q₂ with
  | nil =>
      intro k; unfold oreMulList; rw [getD_oreAddList, getD_nil, R.zero_add]
  | cons a p ih =>
      intro k; unfold oreMulList
      rw [getD_oreAddList, getD_oreAddList, getD_oreAddList, getD_oreAddList,
          getD_oreScaleLeft, getD_oreScaleLeft, getD_oreScaleLeft, getD_oreAddList, R.left_distrib]
      have h1 := oreMulList_congr_right R d p (oreMulTLeft_add R d q₁ q₂) k
      rw [h1, ih (oreMulTLeft R d q₁) (oreMulTLeft R d q₂) k, getD_oreAddList, alg_add_four]

private theorem oreMulList_congr_left (d : KDer R) {p₁ p₂ : List R.Carrier}
    (hp : listEq R p₁ p₂) (q : List R.Carrier) :
    listEq R (oreMulList R d p₁ q) (oreMulList R d p₂ q) := by
  induction p₁ generalizing p₂ q with
  | nil =>
      induction p₂ generalizing q with
      | nil => exact listEq_refl R []
      | cons b p₂ ih2 =>
          intro k; unfold oreMulList
          have hb : b = R.zero := (hp 0).symm
          have hp2 : listEq R [] p₂ := fun j => hp (j + 1)
          rw [getD_oreAddList, getD_oreScaleLeft, hb, alg_zero_mul, R.zero_add,
              ← ih2 hp2 (oreMulTLeft R d q) k]
          rfl
  | cons a p₁ ih =>
      cases p₂ with
      | nil =>
          intro k; unfold oreMulList
          have ha : a = R.zero := hp 0
          have hp1 : listEq R p₁ [] := fun j => hp (j + 1)
          rw [getD_oreAddList, getD_oreScaleLeft, ha, alg_zero_mul, R.zero_add]
          exact ih hp1 (oreMulTLeft R d q) k
      | cons b p₂ =>
          intro k; unfold oreMulList
          have hab : a = b := hp 0
          have hp' : listEq R p₁ p₂ := fun j => hp (j + 1)
          rw [getD_oreAddList, getD_oreAddList, getD_oreScaleLeft, getD_oreScaleLeft, hab,
              ih hp' (oreMulTLeft R d q) k]

private theorem oreMulList_scaleLeft (d : KDer R) (r : R.Carrier) (p q : List R.Carrier) :
    listEq R (oreMulList R d (oreScaleLeft R r p) q)
      (oreScaleLeft R r (oreMulList R d p q)) := by
  induction p generalizing q with
  | nil =>
      intro k; unfold oreScaleLeft oreMulList; rw [List.map_nil, getD_nil]
  | cons a p ih =>
      intro k
      change (oreAddList R (oreScaleLeft R (R.mul r a) q) (oreMulList R d (oreScaleLeft R r p) (oreMulTLeft R d q))).getD k R.zero =
        (oreScaleLeft R r (oreAddList R (oreScaleLeft R a q) (oreMulList R d p (oreMulTLeft R d q)))).getD k R.zero
      rw [getD_oreAddList, getD_oreScaleLeft, getD_oreScaleLeft, getD_oreAddList,
          getD_oreScaleLeft, R.left_distrib, R.mul_assoc, ih (oreMulTLeft R d q) k, getD_oreScaleLeft]

private theorem oreMulTLeft_mulList (d : KDer R) (q s : List R.Carrier) :
    listEq R (oreMulTLeft R d (oreMulList R d q s))
      (oreMulList R d (oreMulTLeft R d q) s) := by
  induction q generalizing s with
  | nil =>
      intro k; unfold oreMulList
      exact listEq_trans R (oreMulTLeft_nil R d)
        (listEq_symm R (oreMulList_congr_left R d (oreMulTLeft_nil R d) s)) k
  | cons a q ih =>
      have h1 : listEq R (oreMulTLeft R d (oreMulList R d (a :: q) s))
          (oreAddList R (oreMulTLeft R d (oreScaleLeft R a s))
            (oreMulTLeft R d (oreMulList R d q (oreMulTLeft R d s)))) :=
        oreMulTLeft_add R d (oreScaleLeft R a s) (oreMulList R d q (oreMulTLeft R d s))
      have h2 : listEq R (oreMulTLeft R d (oreScaleLeft R a s))
          (oreAddList R (oreScaleLeft R (d.fn a) s) (oreScaleLeft R a (oreMulTLeft R d s))) :=
        oreMulTLeft_scaleLeft R d a s
      have h3 : listEq R (oreMulTLeft R d (oreMulList R d q (oreMulTLeft R d s)))
          (oreMulList R d (oreMulTLeft R d q) (oreMulTLeft R d s)) :=
        ih (oreMulTLeft R d s)
      have hrhs : listEq R (oreMulTLeft R d (a :: q))
          (d.fn a :: oreAddList R (q.map d.fn) (a :: q)) := by
        intro k
        cases k with
        | zero =>
            rw [getD_oreMulTLeft_zero, getD_cons_zero, getD_cons_zero]
        | succ k =>
            rw [getD_oreMulTLeft_succ, getD_cons_succ, getD_cons_succ,
                getD_oreAddList, getD_map R (der_zero R d)]
      intro k
      have hqt : listEq R (oreMulList R d (oreMulTLeft R d q) (oreMulTLeft R d s))
          (oreAddList R (oreMulList R d (q.map d.fn) (oreMulTLeft R d s))
            (oreMulList R d (R.zero :: q) (oreMulTLeft R d s))) :=
        oreMulList_add_left R d (q.map d.fn) (R.zero :: q) (oreMulTLeft R d s)
      have h0q : listEq R (oreMulList R d (R.zero :: q) (oreMulTLeft R d s))
          (oreMulList R d q (oreMulTLeft R d (oreMulTLeft R d s))) := by
        intro j
        change (oreAddList R (oreScaleLeft R R.zero (oreMulTLeft R d s))
          (oreMulList R d q (oreMulTLeft R d (oreMulTLeft R d s)))).getD j R.zero = _
        rw [getD_oreAddList, getD_oreScaleLeft, alg_zero_mul, R.zero_add]
      rw [h1 k, getD_oreAddList, h2 k, h3 k, getD_oreAddList, hqt k, getD_oreAddList, h0q k,
          oreMulList_congr_left R d hrhs s k]
      change _ = (oreAddList R (oreScaleLeft R (d.fn a) s)
        (oreMulList R d (oreAddList R (q.map d.fn) (a :: q)) (oreMulTLeft R d s))).getD k R.zero
      rw [getD_oreAddList, oreMulList_add_left R d (q.map d.fn) (a :: q) (oreMulTLeft R d s) k,
          getD_oreAddList]
      change _ = R.add _ (R.add _ ((oreAddList R (oreScaleLeft R a (oreMulTLeft R d s))
        (oreMulList R d q (oreMulTLeft R d (oreMulTLeft R d s)))).getD k R.zero))
      rw [getD_oreAddList]
      rw [R.add_assoc]
      congr 1
      rw [← R.add_assoc, R.add_comm ((oreScaleLeft R a (oreMulTLeft R d s)).getD k R.zero), R.add_assoc]

private theorem oreMulList_assoc (d : KDer R) (p q s : List R.Carrier) :
    listEq R (oreMulList R d (oreMulList R d p q) s)
      (oreMulList R d p (oreMulList R d q s)) := by
  induction p generalizing q s with
  | nil => exact listEq_refl R []
  | cons a p ih =>
      intro k
      change (oreMulList R d (oreAddList R (oreScaleLeft R a q) (oreMulList R d p (oreMulTLeft R d q))) s).getD k R.zero =
        (oreAddList R (oreScaleLeft R a (oreMulList R d q s)) (oreMulList R d p (oreMulTLeft R d (oreMulList R d q s)))).getD k R.zero
      rw [oreMulList_add_left R d _ _ s k, getD_oreAddList, getD_oreAddList,
          oreMulList_scaleLeft R d a q s k, ih (oreMulTLeft R d q) s k,
          oreMulList_congr_right R d p (oreMulTLeft_mulList R d q s) k]

private theorem oreMulList_one_left (d : KDer R) (q : List R.Carrier) :
    listEq R (oreMulList R d [R.one] q) q := by
  intro k
  change (oreAddList R (oreScaleLeft R R.one q) []).getD k R.zero = q.getD k R.zero
  rw [getD_oreAddList, getD_oreScaleLeft, R.one_mul, getD_nil, alg_add_zero]

private def orePowT : Nat → List R.Carrier
  | 0 => [R.one]
  | m + 1 => R.zero :: orePowT m

private theorem getD_orePowT (m k : Nat) :
    (orePowT R m).getD k R.zero = if k = m then R.one else R.zero := by
  induction m generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k => simp [orePowT]
  | succ m ih =>
      cases k with
      | zero => simp [orePowT]
      | succ k =>
          rw [orePowT, getD_cons_succ, ih k]
          rcases Decidable.em (k = m) with h | h
          · subst h; simp
          · have h' : k + 1 ≠ m + 1 := fun hc => h (Nat.succ.inj hc)
            rw [if_neg h, if_neg h']

private theorem oreMulTLeft_orePowT (d : KDer R) (m : Nat) :
    listEq R (oreMulTLeft R d (orePowT R m)) (orePowT R (m + 1)) := by
  have hd_pow : ∀ j, d.fn ((orePowT R m).getD j R.zero) = R.zero := by
    intro j; rw [getD_orePowT]
    rcases Decidable.em (j = m) with h | h
    · rw [if_pos h]; exact der_one R d
    · rw [if_neg h]; exact der_zero R d
  intro k
  cases k with
  | zero =>
      rw [getD_oreMulTLeft_zero, hd_pow 0, orePowT, getD_cons_zero]
  | succ k =>
      rw [getD_oreMulTLeft_succ, hd_pow (k + 1), R.zero_add, orePowT, getD_cons_succ]

private def shiftZero : Nat → List R.Carrier → List R.Carrier
  | 0, p => p
  | m + 1, p => R.zero :: shiftZero m p

private theorem getD_shiftZero (m : Nat) (p : List R.Carrier) (k : Nat) :
    (shiftZero R m p).getD k R.zero = if k < m then R.zero else p.getD (k - m) R.zero := by
  induction m generalizing k with
  | zero => simp [shiftZero]
  | succ m ih =>
      cases k with
      | zero => simp [shiftZero]
      | succ k =>
          rw [shiftZero, getD_cons_succ, ih k]
          rcases Decidable.em (k < m) with h | h
          · have h1 : k + 1 < m + 1 := Nat.succ_lt_succ h
            simp [h, h1]
          · have h1 : ¬ (k + 1 < m + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
            have hsub : k + 1 - (m + 1) = k - m := Nat.succ_sub_succ k m
            simp [h, h1, hsub]

private theorem oreMulList_orePowT (d : KDer R) (p : List R.Carrier) (m : Nat) :
    listEq R (oreMulList R d p (orePowT R m)) (shiftZero R m p) := by
  induction p generalizing m with
  | nil =>
      intro k; unfold oreMulList
      rw [getD_nil, getD_shiftZero]
      rcases Decidable.em (k < m) with h | h <;> simp [h]
  | cons a p ih =>
      intro k; unfold oreMulList
      rw [getD_oreAddList, getD_oreScaleLeft, getD_orePowT,
          oreMulList_congr_right R d p (oreMulTLeft_orePowT R d m) k,
          ih (m + 1) k, getD_shiftZero, getD_shiftZero]
      rcases Decidable.em (k < m) with hlt | hlt
      · have hne : k ≠ m := Nat.ne_of_lt hlt
        have hlt1 : k < m + 1 := Nat.lt_succ_of_lt hlt
        simp only [hne, hlt, hlt1, ↓reduceIte, alg_mul_zero, R.zero_add]
      · rcases Decidable.em (k = m) with heq | heq
        · subst heq
          have hlt1 : k < k + 1 := Nat.lt_succ_self k
          simp only [hlt, hlt1, ↓reduceIte, R.mul_one, alg_add_zero, Nat.sub_self, getD_cons_zero]
        · have hgt : m < k := by omega
          have hlt1 : ¬ (k < m + 1) := by omega
          have hsub : k - m = (k - (m + 1)) + 1 := by omega
          simp only [heq, hlt, hlt1, ↓reduceIte, alg_mul_zero, R.zero_add, hsub, getD_cons_succ]

private theorem oreMulList_one_right (d : KDer R) (p : List R.Carrier) :
    listEq R (oreMulList R d p [R.one]) p :=
  oreMulList_orePowT R d p 0

private theorem oreMulList_t_right (d : KDer R) (p : List R.Carrier) :
    listEq R (oreMulList R d p [R.zero, R.one]) (R.zero :: p) :=
  oreMulList_orePowT R d p 1

private theorem oreMulList_smul_left (d : KDer R) (c : K.Carrier) (p q : List R.Carrier) :
    listEq R (oreMulList R d (oreSmulList R c p) q) (oreSmulList R c (oreMulList R d p q)) := by
  induction p generalizing q with
  | nil => intro k; simp only [oreSmulList, List.map_nil, oreMulList]
  | cons a p ih =>
      intro k
      change (oreAddList R (oreScaleLeft R (R.smul c a) q) (oreMulList R d (oreSmulList R c p) (oreMulTLeft R d q))).getD k R.zero =
        (oreSmulList R c (oreAddList R (oreScaleLeft R a q) (oreMulList R d p (oreMulTLeft R d q)))).getD k R.zero
      rw [getD_oreAddList, getD_oreScaleLeft, getD_oreSmulList, getD_oreAddList,
          getD_oreScaleLeft, R.smul_add, R.smul_mul_left, ih (oreMulTLeft R d q) k,
          getD_oreSmulList]

private theorem oreMulTLeft_smul (d : KDer R) (c : K.Carrier) (p : List R.Carrier) :
    listEq R (oreMulTLeft R d (oreSmulList R c p)) (oreSmulList R c (oreMulTLeft R d p)) := by
  intro k
  cases k with
  | zero =>
      rw [getD_oreMulTLeft_zero, getD_oreSmulList, d.map_smul,
          getD_oreSmulList, getD_oreMulTLeft_zero]
  | succ k =>
      rw [getD_oreMulTLeft_succ, getD_oreSmulList, getD_oreSmulList, d.map_smul,
          getD_oreSmulList, getD_oreMulTLeft_succ, R.smul_add]

private theorem oreMulList_smul_right (d : KDer R) (c : K.Carrier) (p q : List R.Carrier) :
    listEq R (oreMulList R d p (oreSmulList R c q)) (oreSmulList R c (oreMulList R d p q)) := by
  induction p generalizing q with
  | nil => intro k; simp only [oreSmulList, List.map_nil, oreMulList]
  | cons a p ih =>
      intro k; simp only [oreMulList]
      rw [getD_oreAddList, getD_oreScaleLeft, getD_oreSmulList, getD_oreSmulList,
          getD_oreAddList, getD_oreScaleLeft, R.smul_add, R.smul_mul_right,
          oreMulList_congr_right R d p (oreMulTLeft_smul R d c q) k,
          ih (oreMulTLeft R d q) k, getD_oreSmulList]

private abbrev OreExt : Type := Quot (listEq R)

private theorem oreExt_sound {p q : List R.Carrier} (h : listEq R p q) :
    (Quot.mk (listEq R) p : OreExt R) = Quot.mk (listEq R) q :=
  Quot.sound h

private def oreCoeff (x : OreExt R) (k : Nat) : R.Carrier :=
  Quot.lift (fun p => p.getD k R.zero) (fun _ _ h => h k) x

private theorem oreExt_eq_iff {x y : OreExt R} :
    x = y ↔ ∀ k : Nat, oreCoeff R x k = oreCoeff R y k := by
  constructor
  · intro h k; rw [h]
  · refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q h => oreExt_sound R h))

private def oreAdd : OreExt R → OreExt R → OreExt R :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk (listEq R) (oreAddList R p q))
      (fun q₁ q₂ hq => oreExt_sound R (fun k => by
        rw [getD_oreAddList, getD_oreAddList, hq k])))
    (fun p₁ p₂ hp => funext fun y => Quot.inductionOn y fun q =>
      oreExt_sound R (fun k => by rw [getD_oreAddList, getD_oreAddList, hp k]))

private def oreNeg : OreExt R → OreExt R :=
  Quot.lift (fun p => Quot.mk (listEq R) (oreNegList R p))
    (fun _ _ hp => oreExt_sound R (fun k => by rw [getD_oreNegList, getD_oreNegList, hp k]))

private def oreSmul (c : K.Carrier) : OreExt R → OreExt R :=
  Quot.lift (fun p => Quot.mk (listEq R) (oreSmulList R c p))
    (fun _ _ hp => oreExt_sound R (fun k => by rw [getD_oreSmulList, getD_oreSmulList, hp k]))

private def oreMul (d : KDer R) : OreExt R → OreExt R → OreExt R :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk (listEq R) (oreMulList R d p q))
      (fun _ _ hq => oreExt_sound R (oreMulList_congr_right R d p hq)))
    (fun _ _ hp => funext fun y => Quot.inductionOn y fun q =>
      oreExt_sound R (oreMulList_congr_left R d hp q))

private abbrev oreAlg (d : KDer R) : KAlg K where
  Carrier := OreExt R
  zero := Quot.mk (listEq R) []
  one := Quot.mk (listEq R) [R.one]
  add := oreAdd R
  neg := oreNeg R
  mul := oreMul R d
  smul := oreSmul R
  add_assoc := fun x y z =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun s =>
      oreExt_sound R (fun k => by
        rw [getD_oreAddList, getD_oreAddList, getD_oreAddList, getD_oreAddList, R.add_assoc])
  add_comm := fun x y =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
      oreExt_sound R (fun k => by rw [getD_oreAddList, getD_oreAddList, R.add_comm])
  zero_add := fun x =>
    Quot.inductionOn x fun p =>
      oreExt_sound R (fun k => by rw [getD_oreAddList, getD_nil, R.zero_add])
  add_neg_cancel := fun x =>
    Quot.inductionOn x fun p =>
      oreExt_sound R (fun k => by rw [getD_oreAddList, getD_oreNegList, R.add_neg_cancel, getD_nil])
  mul_assoc := fun x y z =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun s =>
      oreExt_sound R (oreMulList_assoc R d p q s)
  one_mul := fun x =>
    Quot.inductionOn x fun p => oreExt_sound R (oreMulList_one_left R d p)
  mul_one := fun x =>
    Quot.inductionOn x fun p => oreExt_sound R (oreMulList_one_right R d p)
  left_distrib := fun x y z =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun s =>
      oreExt_sound R (oreMulList_add_right R d p q s)
  right_distrib := fun x y z =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun s =>
      oreExt_sound R (oreMulList_add_left R d p q s)
  smul_add := fun c x y =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
      oreExt_sound R (fun k => by
        rw [getD_oreSmulList, getD_oreAddList, getD_oreAddList, getD_oreSmulList,
            getD_oreSmulList, R.smul_add])
  add_smul := fun c₁ c₂ x =>
    Quot.inductionOn x fun p =>
      oreExt_sound R (fun k => by
        rw [getD_oreSmulList, getD_oreAddList, getD_oreSmulList, getD_oreSmulList, R.add_smul])
  mul_smul := fun c₁ c₂ x =>
    Quot.inductionOn x fun p =>
      oreExt_sound R (fun k => by
        rw [getD_oreSmulList, getD_oreSmulList, getD_oreSmulList, R.mul_smul])
  one_smul := fun x =>
    Quot.inductionOn x fun p =>
      oreExt_sound R (fun k => by rw [getD_oreSmulList, R.one_smul])
  smul_mul_left := fun c x y =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
      oreExt_sound R (oreMulList_smul_left R d c p q)
  smul_mul_right := fun c x y =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
      oreExt_sound R (oreMulList_smul_right R d c p q)

private def oreC (r : R.Carrier) : OreExt R := Quot.mk (listEq R) [r]

private def oreT : OreExt R := Quot.mk (listEq R) [R.zero, R.one]

private theorem oreC_add (d : KDer R) (a b : R.Carrier) :
    oreC R (R.add a b) = (oreAlg R d).add (oreC R a) (oreC R b) :=
  oreExt_sound R (fun k => by cases k <;> simp [oreAddList])

private theorem oreC_mul (d : KDer R) (a b : R.Carrier) :
    oreC R (R.mul a b) = (oreAlg R d).mul (oreC R a) (oreC R b) :=
  oreExt_sound R (fun k => by
    cases k with
    | zero =>
        change R.mul a b = (oreMulList R d [a] [b]).getD 0 R.zero
        simp only [oreMulList, getD_oreAddList, getD_oreScaleLeft, getD_cons_zero, getD_nil, alg_add_zero]
    | succ k =>
        change ([] : List R.Carrier).getD k R.zero = (oreMulList R d [a] [b]).getD (k + 1) R.zero
        simp only [oreMulList, getD_oreAddList, getD_oreScaleLeft, getD_cons_succ, getD_nil,
                   alg_mul_zero, R.zero_add])

private theorem oreC_one (d : KDer R) : oreC R R.one = (oreAlg R d).one := rfl

private theorem oreC_smul (d : KDer R) (c : K.Carrier) (a : R.Carrier) :
    oreC R (R.smul c a) = (oreAlg R d).smul c (oreC R a) :=
  oreExt_sound R (fun k => by cases k <;> simp [oreSmulList])

private theorem oreC_inj {a b : R.Carrier} (h : oreC R a = oreC R b) : a = b :=
  congrArg (fun x => oreCoeff R x 0) h

private theorem ore_comm_T_C (d : KDer R) (r : R.Carrier) :
    (oreAlg R d).comm (oreT R) (oreC R r) = oreC R (d.fn r) := by
  have hTr : (oreAlg R d).mul (oreT R) (oreC R r) = Quot.mk (listEq R) [d.fn r, r] := by
    apply oreExt_sound R
    intro k
    change (oreAddList R (oreScaleLeft R R.zero [r]) (oreMulList R d [R.one] (oreMulTLeft R d [r]))).getD k R.zero = _
    rw [getD_oreAddList, getD_oreScaleLeft, alg_zero_mul, R.zero_add,
        oreMulList_one_left R d _ k]
    cases k with
    | zero => rw [getD_oreMulTLeft_zero, getD_cons_zero, getD_cons_zero]
    | succ k =>
        cases k with
        | zero =>
            rw [getD_oreMulTLeft_succ, getD_cons_succ, getD_nil, der_zero, R.zero_add,
                getD_cons_zero, getD_cons_succ, getD_cons_zero]
        | succ k =>
            rw [getD_oreMulTLeft_succ, getD_cons_succ, getD_cons_succ, getD_nil, getD_nil,
                der_zero, R.zero_add, getD_cons_succ, getD_cons_succ, getD_nil]
  have hrT : (oreAlg R d).mul (oreC R r) (oreT R) = Quot.mk (listEq R) [R.zero, r] := by
    apply oreExt_sound R
    intro k
    exact oreMulList_t_right R d [r] k
  unfold KAlg.comm KAlg.sub
  rw [hTr, hrT]
  apply oreExt_sound R
  intro k
  rw [getD_oreAddList, getD_oreNegList]
  cases k with
  | zero =>
      rw [getD_cons_zero, getD_cons_zero, getD_cons_zero, alg_neg_zero, alg_add_zero]
  | succ k =>
      cases k with
      | zero =>
          rw [getD_cons_succ, getD_cons_succ, getD_cons_zero, R.add_neg_cancel]; rfl
      | succ k =>
          rw [getD_cons_succ, getD_cons_succ, getD_cons_succ, getD_cons_succ,
              getD_nil, alg_neg_zero, R.zero_add]; rfl

private theorem evalPolyList_oreAlg (d : KDer R) (p : List R.Carrier) :
    evalPolyList (oreAlg R d) (oreC R) (oreT R) p = Quot.mk (listEq R) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      simp only [evalPolyList]
      rw [ih]
      apply oreExt_sound R
      intro k
      rw [getD_oreAddList, oreMulList_t_right R d p k]
      cases k with
      | zero => rw [getD_cons_zero, getD_cons_zero, alg_add_zero, getD_cons_zero]
      | succ k => rw [getD_cons_succ, getD_nil, R.zero_add, getD_cons_succ, getD_cons_succ]

-- Lifting a commuting derivation d' : KDer R coefficientwise to oreAlg R d
private def liftDer (d d' : KDer R) (hcomm : ∀ r, d'.fn (d.fn r) = d.fn (d'.fn r)) :
    KDer (oreAlg R d) where
  fn := Quot.lift (fun p => Quot.mk (listEq R) (p.map d'.fn))
    (fun _ _ hp => oreExt_sound R (fun k => by
      rw [getD_map R (der_zero R d'), getD_map R (der_zero R d'), hp k]))
  map_add := fun x y =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
      oreExt_sound R (fun k => by
        rw [getD_map R (der_zero R d'), getD_oreAddList, d'.map_add, getD_oreAddList,
            getD_map R (der_zero R d'), getD_map R (der_zero R d')])
  map_smul := fun c x =>
    Quot.inductionOn x fun p =>
      oreExt_sound R (fun k => by
        rw [getD_map R (der_zero R d'), getD_oreSmulList, d'.map_smul, getD_oreSmulList,
            getD_map R (der_zero R d')])
  map_mul := fun x y =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
      have ht : ∀ s : List R.Carrier,
          listEq R ((oreMulTLeft R d s).map d'.fn) (oreMulTLeft R d (s.map d'.fn)) := by
        intro s k
        cases k with
        | zero =>
            rw [getD_map R (der_zero R d'), getD_oreMulTLeft_zero, getD_oreMulTLeft_zero,
                getD_map R (der_zero R d'), hcomm]
        | succ k =>
            rw [getD_map R (der_zero R d'), getD_oreMulTLeft_succ, d'.map_add,
                getD_oreMulTLeft_succ, getD_map R (der_zero R d'), getD_map R (der_zero R d'), hcomm]
      have hm : ∀ (u v : List R.Carrier),
          listEq R ((oreMulList R d u v).map d'.fn)
            (oreAddList R (oreMulList R d (u.map d'.fn) v) (oreMulList R d u (v.map d'.fn))) := by
        intro u
        induction u with
        | nil =>
            intro v k; simp only [oreMulList, List.map_nil, oreAddList, getD_nil]
        | cons a u ih =>
            intro v k
            change ((oreAddList R (oreScaleLeft R a v) (oreMulList R d u (oreMulTLeft R d v))).map d'.fn).getD k R.zero =
              (oreAddList R (oreAddList R (oreScaleLeft R (d'.fn a) v) (oreMulList R d (u.map d'.fn) (oreMulTLeft R d v)))
                (oreAddList R (oreScaleLeft R a (v.map d'.fn)) (oreMulList R d u (oreMulTLeft R d (v.map d'.fn))))).getD k R.zero
            rw [getD_map R (der_zero R d'), getD_oreAddList, d'.map_add,
                getD_oreScaleLeft, d'.map_mul,
                ← getD_map R (der_zero R d') (oreMulList R d u (oreMulTLeft R d v)) k,
                ih (oreMulTLeft R d v) k, getD_oreAddList, getD_oreAddList, getD_oreAddList,
                getD_oreAddList, getD_oreScaleLeft, getD_oreScaleLeft,
                oreMulList_congr_right R d u (ht v) k, getD_map R (der_zero R d'), alg_add_four]
      exact oreExt_sound R (hm p q)

private theorem liftDer_oreC (d d' : KDer R) (hcomm : ∀ r, d'.fn (d.fn r) = d.fn (d'.fn r))
    (r : R.Carrier) :
    (liftDer R d d' hcomm).fn (oreC R r) = oreC R (d'.fn r) := rfl

private theorem liftDer_oreT (d d' : KDer R) (hcomm : ∀ r, d'.fn (d.fn r) = d.fn (d'.fn r)) :
    (liftDer R d d' hcomm).fn (oreT R) = (oreAlg R d).zero :=
  oreExt_sound R (fun k => by
    cases k with
    | zero => simp [der_zero]
    | succ k => cases k <;> simp [der_one])

-- Extending a derivation dR : KDer R with D(t) = w to oreAlg R d
private def oreDerList (d : KDer R) (dR : KDer R) (w : R.Carrier) :
    List R.Carrier → List R.Carrier
  | [] => []
  | a :: p => oreAddList R (dR.fn a :: oreDerList d dR w p) (oreMulList R d p [w])

private theorem oreDerList_congr (d dR : KDer R) (w : R.Carrier)
    {p q : List R.Carrier} (hp : listEq R p q) :
    listEq R (oreDerList R d dR w p) (oreDerList R d dR w q) := by
  induction p generalizing q with
  | nil =>
      induction q with
      | nil => exact listEq_refl R []
      | cons b q ihq =>
          intro k; unfold oreDerList
          have hb : b = R.zero := (hp 0).symm
          have hq : listEq R [] q := fun j => hp (j + 1)
          rw [getD_oreAddList, hb, der_zero, ← oreMulList_congr_left R d hq [w] k]
          change ([] : List R.Carrier).getD k R.zero = R.add ((R.zero :: oreDerList R d dR w q).getD k R.zero) (([] : List R.Carrier).getD k R.zero)
          rw [getD_nil, alg_add_zero]
          cases k with
          | zero => rfl
          | succ k => rw [getD_cons_succ, ← ihq hq k]; rfl
  | cons a p ih =>
      cases q with
      | nil =>
          intro k; unfold oreDerList
          have ha : a = R.zero := hp 0
          have hp' : listEq R p [] := fun j => hp (j + 1)
          rw [getD_oreAddList, ha, der_zero, oreMulList_congr_left R d hp' [w] k]
          change R.add ((R.zero :: oreDerList R d dR w p).getD k R.zero) (([] : List R.Carrier).getD k R.zero) = ([] : List R.Carrier).getD k R.zero
          rw [getD_nil, alg_add_zero]
          cases k with
          | zero => rfl
          | succ k => rw [getD_cons_succ, ih hp' k]; rfl
      | cons b q =>
          intro k; unfold oreDerList
          have hab : a = b := hp 0
          have hp' : listEq R p q := fun j => hp (j + 1)
          rw [getD_oreAddList, getD_oreAddList, oreMulList_congr_left R d hp' [w] k]
          cases k with
          | zero => rw [getD_cons_zero, getD_cons_zero, hab]
          | succ k => rw [getD_cons_succ, getD_cons_succ, ih hp' k]

private theorem oreDerList_add (d dR : KDer R) (w : R.Carrier) (p q : List R.Carrier) :
    listEq R (oreDerList R d dR w (oreAddList R p q))
      (oreAddList R (oreDerList R d dR w p) (oreDerList R d dR w q)) := by
  induction p generalizing q with
  | nil =>
      intro k
      change (oreDerList R d dR w q).getD k R.zero = (oreAddList R [] (oreDerList R d dR w q)).getD k R.zero
      rw [getD_oreAddList, getD_nil, R.zero_add]
  | cons a p ih =>
      cases q with
      | nil =>
          intro k
          change (oreDerList R d dR w (a :: p)).getD k R.zero = (oreAddList R (oreDerList R d dR w (a :: p)) []).getD k R.zero
          rw [getD_oreAddList, getD_nil, alg_add_zero]
      | cons b q =>
          intro k
          change (oreAddList R (dR.fn (R.add a b) :: oreDerList R d dR w (oreAddList R p q)) (oreMulList R d (oreAddList R p q) [w])).getD k R.zero =
            (oreAddList R (oreAddList R (dR.fn a :: oreDerList R d dR w p) (oreMulList R d p [w]))
              (oreAddList R (dR.fn b :: oreDerList R d dR w q) (oreMulList R d q [w]))).getD k R.zero
          rw [getD_oreAddList, getD_oreAddList, getD_oreAddList, getD_oreAddList,
              oreMulList_add_left R d p q [w] k, getD_oreAddList]
          cases k with
          | zero => rw [getD_cons_zero, getD_cons_zero, getD_cons_zero, dR.map_add, alg_add_four]
          | succ k =>
              rw [getD_cons_succ, getD_cons_succ, getD_cons_succ, ih q k, getD_oreAddList, alg_add_four]

private theorem oreDerList_smul (d dR : KDer R) (w : R.Carrier) (c : K.Carrier) (p : List R.Carrier) :
    listEq R (oreDerList R d dR w (oreSmulList R c p))
      (oreSmulList R c (oreDerList R d dR w p)) := by
  induction p with
  | nil => intro k; simp only [oreSmulList, List.map_nil, oreDerList]
  | cons a p ih =>
      intro k
      change (oreAddList R (dR.fn (R.smul c a) :: oreDerList R d dR w (oreSmulList R c p)) (oreMulList R d (oreSmulList R c p) [w])).getD k R.zero =
        (oreSmulList R c (oreAddList R (dR.fn a :: oreDerList R d dR w p) (oreMulList R d p [w]))).getD k R.zero
      rw [getD_oreAddList, getD_oreSmulList, getD_oreAddList, R.smul_add,
          oreMulList_smul_left R d c p [w] k, getD_oreSmulList]
      cases k with
      | zero => rw [getD_cons_zero, getD_cons_zero, dR.map_smul]
      | succ k => rw [getD_cons_succ, getD_cons_succ, ih k, getD_oreSmulList]

private theorem oreDerList_scaleLeft (d dR : KDer R) (w r : R.Carrier) (p : List R.Carrier) :
    listEq R (oreDerList R d dR w (oreScaleLeft R r p))
      (oreAddList R (oreScaleLeft R (dR.fn r) p) (oreScaleLeft R r (oreDerList R d dR w p))) := by
  induction p with
  | nil => intro k; simp only [oreScaleLeft, List.map_nil, oreDerList, oreAddList]
  | cons a p ih =>
      intro k
      change (oreAddList R (dR.fn (R.mul r a) :: oreDerList R d dR w (oreScaleLeft R r p)) (oreMulList R d (oreScaleLeft R r p) [w])).getD k R.zero =
        (oreAddList R (oreScaleLeft R (dR.fn r) (a :: p)) (oreScaleLeft R r (oreAddList R (dR.fn a :: oreDerList R d dR w p) (oreMulList R d p [w])))).getD k R.zero
      rw [getD_oreAddList, getD_oreAddList, getD_oreScaleLeft, getD_oreScaleLeft,
          getD_oreAddList, R.left_distrib, oreMulList_scaleLeft R d r p [w] k, getD_oreScaleLeft]
      cases k with
      | zero =>
          rw [getD_cons_zero, getD_cons_zero, getD_cons_zero, dR.map_mul, R.add_assoc]
      | succ k =>
          rw [getD_cons_succ, getD_cons_succ, getD_cons_succ, ih k,
              getD_oreAddList, getD_oreScaleLeft, getD_oreScaleLeft, R.add_assoc]

private theorem oreDerList_mulTLeft (d dR : KDer R) (w : R.Carrier)
    (hcomp : ∀ r, R.add (R.comm w r) (d.fn (dR.fn r)) = dR.fn (d.fn r))
    (p : List R.Carrier) :
    listEq R (oreDerList R d dR w (oreMulTLeft R d p))
      (oreAddList R (oreMulList R d [w] p) (oreMulTLeft R d (oreDerList R d dR w p))) := by
  induction p with
  | nil =>
      intro k
      rw [oreDerList_congr R d dR w (oreMulTLeft_nil R d) k]
      change ([] : List R.Carrier).getD k R.zero = (oreAddList R (oreMulList R d [w] []) (oreMulTLeft R d [])).getD k R.zero
      rw [getD_oreAddList, oreMulList_nil_right R d [w] k, oreMulTLeft_nil R d k, getD_nil, R.zero_add]
  | cons a p ih =>
      have hlhs : listEq R (oreMulTLeft R d (a :: p))
          (d.fn a :: oreAddList R (p.map d.fn) (a :: p)) := by
        intro k
        cases k with
        | zero => rw [getD_oreMulTLeft_zero, getD_cons_zero, getD_cons_zero]
        | succ k =>
            rw [getD_oreMulTLeft_succ, getD_cons_succ, getD_cons_succ,
                getD_oreAddList, getD_map R (der_zero R d)]
      have hmid : listEq R (oreAddList R (p.map d.fn) (a :: p))
          (oreAddList R (oreMulTLeft R d p) [a]) := by
        intro k
        cases k with
        | zero =>
            rw [getD_oreAddList, getD_map R (der_zero R d), getD_cons_zero,
                getD_oreAddList, getD_oreMulTLeft_zero, getD_cons_zero]
        | succ k =>
            rw [getD_oreAddList, getD_map R (der_zero R d), getD_cons_succ,
                getD_oreAddList, getD_oreMulTLeft_succ, getD_cons_succ, getD_nil, alg_add_zero]
      have hmul_w : ∀ q : List R.Carrier, listEq R (oreMulList R d [w] q) (oreScaleLeft R w q) := by
        intro q k
        change (oreAddList R (oreScaleLeft R w q) []).getD k R.zero = _
        rw [getD_oreAddList, getD_nil, alg_add_zero]
      have hmul_a : listEq R (oreMulList R d [a] [w]) [R.mul a w] := by
        intro k
        change (oreAddList R (oreScaleLeft R a [w]) []).getD k R.zero = _
        rw [getD_oreAddList, getD_oreScaleLeft, getD_nil, alg_add_zero]
        cases k with
        | zero => rfl
        | succ k => simp [alg_mul_zero]
      intro k
      rw [oreDerList_congr R d dR w hlhs k]
      change (oreAddList R (dR.fn (d.fn a) :: oreDerList R d dR w (oreAddList R (p.map d.fn) (a :: p)))
        (oreMulList R d (oreAddList R (p.map d.fn) (a :: p)) [w])).getD k R.zero = _
      rw [getD_oreAddList, oreMulList_congr_left R d hmid [w] k, oreMulList_add_left R d _ [a] [w] k,
          getD_oreAddList, hmul_a k]
      -- Simplify oreDerList on [a] = [dR a]
      have hder_a : listEq R (oreDerList R d dR w [a]) [dR.fn a] := by
        intro j; simp only [oreDerList, oreMulList, getD_oreAddList, getD_nil, alg_add_zero]
      -- Simplify RHS = w • (a :: p) + t * (dR a :: D p + p * w)
      rw [getD_oreAddList, hmul_w (a :: p) k]
      change _ = R.add ((oreScaleLeft R w (a :: p)).getD k R.zero)
        ((oreMulTLeft R d (oreAddList R (dR.fn a :: oreDerList R d dR w p) (oreMulList R d p [w]))).getD k R.zero)
      rw [oreMulTLeft_add R d _ (oreMulList R d p [w]) k,
          getD_oreAddList, oreMulTLeft_mulList R d p [w] k]
      -- Now match coefficient k = 0 and k + 1
      cases k with
      | zero =>
          rw [getD_cons_zero, getD_oreScaleLeft, getD_cons_zero,
              getD_oreMulTLeft_zero, getD_cons_zero, getD_cons_zero,
              ← hcomp a]
          unfold KAlg.comm KAlg.sub
          -- LHS: (w*a - a*w + d(dR a)) + (t*p * w)[0] + (a*w)
          -- RHS: w*a + (d(dR a) + (t*p * w)[0])
          rw [R.add_assoc (R.mul w a) (R.neg (R.mul a w)) (d.fn (dR.fn a)),
              R.add_assoc, R.add_comm ((oreMulList R d (oreMulTLeft R d p) [w]).getD 0 R.zero) (R.mul a w)]
          congr 1
          rw [R.add_comm (R.neg (R.mul a w)) (d.fn (dR.fn a)), R.add_assoc,
              ← R.add_assoc (R.neg (R.mul a w)), alg_neg_add_cancel, R.zero_add]
      | succ k =>
          rw [getD_cons_succ, oreDerList_congr R d dR w hmid k, oreDerList_add R d dR w _ [a] k,
              getD_oreAddList, ih k, getD_oreAddList, hder_a k,
              hmul_w p k, getD_oreScaleLeft, getD_cons_succ, getD_nil, alg_add_zero,
              getD_oreScaleLeft, getD_cons_succ, getD_oreMulTLeft_succ, getD_cons_succ]
          cases k with
          | zero =>
              rw [getD_cons_zero, getD_cons_zero, getD_oreMulTLeft_zero, R.add_assoc, R.add_assoc, ← R.add_assoc (d.fn _)]
          | succ k =>
              rw [getD_cons_succ, getD_nil, alg_add_zero, getD_cons_succ, getD_oreMulTLeft_succ, R.add_assoc]

private def oreDer (d dR : KDer R) (w : R.Carrier)
    (hcomp : ∀ r, R.add (R.comm w r) (d.fn (dR.fn r)) = dR.fn (d.fn r)) :
    KDer (oreAlg R d) where
  fn := Quot.lift (fun p => Quot.mk (listEq R) (oreDerList R d dR w p))
    (fun _ _ hp => oreExt_sound R (oreDerList_congr R d dR w hp))
  map_add := fun x y =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
      oreExt_sound R (oreDerList_add R d dR w p q)
  map_smul := fun c x =>
    Quot.inductionOn x fun p =>
      oreExt_sound R (oreDerList_smul R d dR w c p)
  map_mul := fun x y =>
    Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
      have hm : ∀ u v : List R.Carrier,
          listEq R (oreDerList R d dR w (oreMulList R d u v))
            (oreAddList R (oreMulList R d (oreDerList R d dR w u) v)
              (oreMulList R d u (oreDerList R d dR w v))) := by
        intro u
        induction u with
        | nil =>
            intro v k; simp only [oreMulList, oreDerList, oreAddList, getD_nil]
        | cons a u ih =>
            intro v k
            change (oreDerList R d dR w (oreAddList R (oreScaleLeft R a v) (oreMulList R d u (oreMulTLeft R d v)))).getD k R.zero =
              (oreAddList R (oreMulList R d (oreAddList R (dR.fn a :: oreDerList R d dR w u) (oreMulList R d u [w])) v)
                (oreAddList R (oreScaleLeft R a (oreDerList R d dR w v)) (oreMulList R d u (oreMulTLeft R d (oreDerList R d dR w v))))).getD k R.zero
            rw [oreDerList_add R d dR w _ _ k, getD_oreAddList,
                oreDerList_scaleLeft R d dR w a v k, getD_oreAddList,
                ih (oreMulTLeft R d v) k, getD_oreAddList,
                oreMulList_congr_right R d u (oreDerList_mulTLeft R d dR w hcomp v) k,
                oreMulList_add_right R d u _ _ k, getD_oreAddList,
                getD_oreAddList, oreMulList_add_left R d _ _ v k, getD_oreAddList]
            change R.add _ (R.add _ _) =
              R.add (R.add ((oreAddList R (oreScaleLeft R (dR.fn a) v) (oreMulList R d (oreDerList R d dR w u) (oreMulTLeft R d v))).getD k R.zero) _) _
            rw [getD_oreAddList, getD_oreAddList, oreMulList_assoc R d u [w] v k]
            rw [R.add_assoc, R.add_assoc, R.add_assoc]
            congr 1
            rw [← R.add_assoc, R.add_comm ((oreScaleLeft R a (oreDerList R d dR w v)).getD k R.zero), R.add_assoc]
            congr 1
            rw [← R.add_assoc, R.add_comm ((oreScaleLeft R a (oreDerList R d dR w v)).getD k R.zero), R.add_assoc]
      exact oreExt_sound R (hm p q)

private theorem oreDer_oreC (d dR : KDer R) (w : R.Carrier)
    (hcomp : ∀ r, R.add (R.comm w r) (d.fn (dR.fn r)) = dR.fn (d.fn r)) (r : R.Carrier) :
    (oreDer R d dR w hcomp).fn (oreC R r) = oreC R (dR.fn r) :=
  oreExt_sound R (fun k => by
    change (oreAddList R [dR.fn r] []).getD k R.zero = _
    rw [getD_oreAddList, getD_nil, alg_add_zero])

private theorem oreDer_oreT (d dR : KDer R) (w : R.Carrier)
    (hcomp : ∀ r, R.add (R.comm w r) (d.fn (dR.fn r)) = dR.fn (d.fn r)) :
    (oreDer R d dR w hcomp).fn (oreT R) = oreC R w :=
  oreExt_sound R (fun k => by
    change (oreAddList R (dR.fn R.zero :: oreAddList R [dR.fn R.one] []) (oreMulList R d [R.one] [w])).getD k R.zero = _
    rw [getD_oreAddList, oreMulList_one_left R d [w] k, der_zero, der_one]
    cases k with
    | zero => rw [getD_cons_zero, R.zero_add]
    | succ k =>
        rw [getD_cons_succ, getD_oreAddList, getD_nil, alg_add_zero]
        cases k with
        | zero => rw [getD_cons_zero, R.zero_add]
        | succ k => rw [getD_cons_succ, getD_nil, R.zero_add])

-- Commutator [p, x] and constructive Poincare antiderivative oreIntShift on OreExt R d
private theorem oreComm_x (d : KDer R) (x : R.Carrier)
    (hdx : d.fn x = R.one) (hcx : ∀ r : R.Carrier, R.comm r x = R.zero)
    (q : OreExt R) :
    ∀ k : Nat, oreCoeff R ((oreAlg R d).comm q (oreC R x)) k =
      natSmul R (k + 1) (oreCoeff R q (k + 1)) := by
  refine Quot.inductionOn q (fun p => ?_)
  induction p with
  | nil =>
      intro k
      have h0 : (oreAlg R d).comm (oreAlg R d).zero (oreC R x) = (oreAlg R d).zero :=
        comm_zero_left (oreAlg R d) (oreC R x)
      change oreCoeff R ((oreAlg R d).comm (oreAlg R d).zero (oreC R x)) k =
        natSmul R (k + 1) (([] : List R.Carrier).getD (k + 1) R.zero)
      rw [h0, getD_nil]
      exact (alg_smul_zero R _).symm
  | cons a p ih =>
      have hdecomp : (Quot.mk (listEq R) (a :: p) : OreExt R) =
          (oreAlg R d).add (oreC R a) ((oreAlg R d).mul (Quot.mk (listEq R) p) (oreT R)) := by
        rw [← evalPolyList_oreAlg R d (a :: p), ← evalPolyList_oreAlg R d p]; rfl
      have hca : (oreAlg R d).comm (oreC R a) (oreC R x) = (oreAlg R d).zero := by
        unfold KAlg.comm KAlg.sub
        rw [← oreC_mul R d a x, ← oreC_mul R d x a]
        have h0 : R.sub (R.mul a x) (R.mul x a) = R.zero := hcx a
        have h1 : R.mul a x = R.mul x a := alg_eq_of_sub_eq_zero R h0
        rw [h1]; exact (oreAlg R d).add_neg_cancel (oreC R (R.mul x a))
      have hstep : (oreAlg R d).comm (Quot.mk (listEq R) (a :: p)) (oreC R x) =
          (oreAlg R d).add (Quot.mk (listEq R) p)
            ((oreAlg R d).mul ((oreAlg R d).comm (Quot.mk (listEq R) p) (oreC R x)) (oreT R)) := by
        let qp : (oreAlg R d).Carrier := Quot.mk (listEq R) p
        let qa : (oreAlg R d).Carrier := oreC R a
        let qx : (oreAlg R d).Carrier := oreC R x
        let qt : (oreAlg R d).Carrier := oreT R
        change (oreAlg R d).comm (Quot.mk (listEq R) (a :: p)) qx =
          (oreAlg R d).add qp ((oreAlg R d).mul ((oreAlg R d).comm qp qx) qt)
        have hdecomp' : (Quot.mk (listEq R) (a :: p) : (oreAlg R d).Carrier) =
            (oreAlg R d).add qa ((oreAlg R d).mul qp qt) := hdecomp
        have hca' : (oreAlg R d).comm qa qx = (oreAlg R d).zero := hca
        have htx' : (oreAlg R d).comm qt qx = (oreAlg R d).one := by
          change (oreAlg R d).comm (oreT R) (oreC R x) = (oreAlg R d).one
          rw [ore_comm_T_C, hdx, oreC_one]
        rw [hdecomp', comm_add_left, hca', (oreAlg R d).zero_add,
            comm_mul_left, htx', (oreAlg R d).mul_one]
      have hmul_t : ∀ y : (oreAlg R d).Carrier, ∀ j : Nat,
          oreCoeff R ((oreAlg R d).mul y (oreT R)) j =
            match j with | 0 => R.zero | j + 1 => oreCoeff R y j := by
        intro y j
        refine Quot.inductionOn y (fun u => ?_)
        change (oreMulList R d u [R.zero, R.one]).getD j R.zero = _
        rw [oreMulList_t_right R d u j]
        cases j <;> rfl
      have hadd_c : ∀ y z : (oreAlg R d).Carrier, ∀ j : Nat,
          oreCoeff R ((oreAlg R d).add y z) j = R.add (oreCoeff R y j) (oreCoeff R z j) := by
        intro y z j
        refine Quot.inductionOn y (fun u => Quot.inductionOn z (fun v => ?_))
        exact getD_oreAddList R u v j
      intro k
      rw [hstep, hadd_c (Quot.mk (listEq R) p) _ k, hmul_t _ k]
      cases k with
      | zero =>
          rw [alg_add_zero, natSmul_succ, natSmul_zero, R.zero_add]; rfl
      | succ k =>
          change R.add (oreCoeff R (Quot.mk (listEq R) p) (k + 1))
            (oreCoeff R ((oreAlg R d).comm (Quot.mk (listEq R) p) (oreC R x)) k) =
            natSmul R (k + 1 + 1) (oreCoeff R (Quot.mk (listEq R) (a :: p)) (k + 1 + 1))
          rw [ih k, R.add_comm, ← natSmul_succ]; rfl

private theorem oreCentralizer_x (d : KDer R) (x : R.Carrier)
    (hdx : d.fn x = R.one) (hcx : ∀ r : R.Carrier, R.comm r x = R.zero)
    {q : OreExt R} (hq : (oreAlg R d).comm q (oreC R x) = (oreAlg R d).zero) :
    q = oreC R (oreCoeff R q 0) := by
  rw [oreExt_eq_iff]
  intro k
  cases k with
  | zero => rfl
  | succ k =>
      have h1 := oreComm_x R d x hdx hcx q k
      rw [hq] at h1
      have h2 : natSmul R (k + 1) (oreCoeff R q (k + 1)) = R.zero := by
        rw [← h1]; rfl
      have h3 := natSmul_eq_zero_imp R k h2
      rw [h3]; exact (getD_nil R k).symm

private def mapIdxShift (m : Nat) : List R.Carrier → List R.Carrier
  | [] => []
  | a :: p => R.smul (K.invNat m) a :: mapIdxShift (m + 1) p

private theorem getD_mapIdxShift (m : Nat) (p : List R.Carrier) (k : Nat) :
    (mapIdxShift R m p).getD k R.zero = R.smul (K.invNat (m + k)) (p.getD k R.zero) := by
  induction p generalizing m k with
  | nil => rw [mapIdxShift, getD_nil, alg_smul_zero]
  | cons a p ih =>
      cases k with
      | zero => simp [mapIdxShift]
      | succ k =>
          rw [mapIdxShift, getD_cons_succ, getD_cons_succ, ih (m + 1) k]
          have h : m + 1 + k = m + (k + 1) := by omega
          rw [h]

private def oreIntShift : OreExt R → OreExt R :=
  Quot.lift (fun p => Quot.mk (listEq R) (R.zero :: mapIdxShift R 0 p))
    (fun _ _ hp => oreExt_sound R (fun k => by
      cases k with
      | zero => rfl
      | succ k =>
          rw [getD_cons_succ, getD_cons_succ, getD_mapIdxShift, getD_mapIdxShift, hp k]))

private theorem oreComm_intShift (d : KDer R) (x : R.Carrier)
    (hdx : d.fn x = R.one) (hcx : ∀ r : R.Carrier, R.comm r x = R.zero)
    (q : OreExt R) :
    (oreAlg R d).comm (oreIntShift R q) (oreC R x) = q := by
  refine (oreExt_eq_iff R (x := (oreAlg R d).comm (oreIntShift R q) (oreC R x)) (y := q)).2 (fun k => ?_)
  rw [oreComm_x R d x hdx hcx (oreIntShift R q) k]
  refine Quot.inductionOn q (fun p => ?_)
  change natSmul R (k + 1) ((R.zero :: mapIdxShift R 0 p).getD (k + 1) R.zero) = p.getD k R.zero
  rw [getD_cons_succ, getD_mapIdxShift, Nat.zero_add, natSmul_invNat]

end OreStep

-- ============================================================================
-- Section 3: Iterated Ore Extensions and PBW DiffOpAlg Construction
-- ============================================================================

section IterOre

variable {K : CharZeroCommRing}

private theorem comm_comm_eq_of_comm_zero (R : KAlg K) (P a b : R.Carrier)
    (hab : R.comm a b = R.zero) :
    R.comm (R.comm P a) b = R.comm (R.comm P b) a := by
  have hj := der_comm R (innerDer R P) a b
  change R.comm P (R.comm a b) = R.add (R.comm (R.comm P a) b) (R.comm a (R.comm P b)) at hj
  rw [hab, comm_zero_right, comm_antisymm R a (R.comm P b)] at hj
  exact alg_eq_of_sub_eq_zero R hj.symm

private theorem comm_sub_left (R : KAlg K) (a b c : R.Carrier) :
    R.comm (R.sub a b) c = R.sub (R.comm a c) (R.comm b c) := by
  unfold KAlg.sub
  rw [comm_add_left, comm_neg_left]

private theorem oreC_sub (R : KAlg K) (d : KDer R) (a b : R.Carrier) :
    oreC R (R.sub a b) = (oreAlg R d).sub (oreC R a) (oreC R b) := by
  unfold KAlg.sub
  rw [oreC_add R d]
  rfl

private theorem oreC_comm (R : KAlg K) (d : KDer R) (a b : R.Carrier) :
    oreC R (R.comm a b) = (oreAlg R d).comm (oreC R a) (oreC R b) := by
  unfold KAlg.comm
  rw [oreC_sub R d, oreC_mul R d, oreC_mul R d]

private theorem oreComm_central (R : KAlg K) (d : KDer R) (z : R.Carrier)
    (hdz : d.fn z = R.zero) (hcz : ∀ r : R.Carrier, R.comm r z = R.zero)
    (x : (oreAlg R d).Carrier) :
    (oreAlg R d).comm x (oreC R z) = (oreAlg R d).zero := by
  refine Quot.inductionOn x (fun p => ?_)
  induction p with
  | nil => exact comm_zero_left (oreAlg R d) (oreC R z)
  | cons a p ih =>
      let qp : (oreAlg R d).Carrier := Quot.mk (listEq R) p
      let qa : (oreAlg R d).Carrier := oreC R a
      let qz : (oreAlg R d).Carrier := oreC R z
      let qt : (oreAlg R d).Carrier := oreT R
      have hdecomp : (Quot.mk (listEq R) (a :: p) : (oreAlg R d).Carrier) =
          (oreAlg R d).add qa ((oreAlg R d).mul qp qt) := by
        rw [← evalPolyList_oreAlg R d (a :: p)]
        simp only [evalPolyList]
        rw [evalPolyList_oreAlg R d p]
      have hca : (oreAlg R d).comm qa qz = (oreAlg R d).zero := by
        change (oreAlg R d).comm (oreC R a) (oreC R z) = (oreAlg R d).zero
        rw [← oreC_comm R d, hcz a]
        exact oreExt_sound R (fun k => by cases k <;> rfl)
      have hct : (oreAlg R d).comm qt qz = (oreAlg R d).zero := by
        change (oreAlg R d).comm (oreT R) (oreC R z) = (oreAlg R d).zero
        rw [ore_comm_T_C, hdz]
        exact oreExt_sound R (fun k => by cases k <;> rfl)
      change (oreAlg R d).comm (Quot.mk (listEq R) (a :: p)) qz = (oreAlg R d).zero
      rw [hdecomp, comm_add_left, hca, (oreAlg R d).zero_add,
          comm_mul_left, hct, alg_mul_zero, (oreAlg R d).zero_add, ih, alg_zero_mul]

private theorem iterEq_refl {α : Type} (z : α) : ∀ (n : Nat) (p : IterList α n), iterEq z n p p
  | 0, _ => rfl
  | n + 1, p => fun k => iterEq_refl z n (p.getD k (iterZero z n))

private theorem iterEq_symm {α : Type} (z : α) :
    ∀ (n : Nat) {p q : IterList α n}, iterEq z n p q → iterEq z n q p
  | 0, _, _, h => h.symm
  | n + 1, _, _, h => fun k => iterEq_symm z n (h k)

private theorem iterEq_trans {α : Type} (z : α) :
    ∀ (n : Nat) {p q r : IterList α n}, iterEq z n p q → iterEq z n q r → iterEq z n p r
  | 0, _, _, _, h1, h2 => h1.trans h2
  | n + 1, _, _, _, h1, h2 => fun k => iterEq_trans z n (h1 k) (h2 k)

private def iterQuotCons {α : Type} (z : α) (m : Nat) :
    Quot (iterEq z m) → Quot (iterEq z (m + 1)) → Quot (iterEq z (m + 1)) :=
  fun q qs =>
    Quot.lift (fun a =>
      Quot.lift (fun ps => Quot.mk (iterEq z (m + 1)) (a :: ps))
        (fun _ _ hps => Quot.sound (fun k => match k with
          | 0 => iterEq_refl z m a
          | k + 1 => hps k)) qs)
      (fun _ _ ha => Quot.inductionOn qs (fun ps => Quot.sound (fun k => match k with
        | 0 => ha
        | k + 1 => iterEq_refl z m (ps.getD k (iterZero z m))))) q

private def listQuotToIter {α : Type} (z : α) (m : Nat) :
    List (Quot (iterEq z m)) → Quot (iterEq z (m + 1))
  | [] => Quot.mk (iterEq z (m + 1)) []
  | q :: qs => iterQuotCons z m q (listQuotToIter z m qs)

private theorem listQuotToIter_map_mk {α : Type} (z : α) (m : Nat) (ps : List (IterList α m)) :
    listQuotToIter z m (ps.map (Quot.mk (iterEq z m))) = Quot.mk (iterEq z (m + 1)) ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
      simp only [List.map, listQuotToIter]
      rw [ih]; rfl

private theorem listQuotToIter_cons_zero {α : Type} (z : α) (m : Nat)
    (qs : List (Quot (iterEq z m))) (h : listQuotToIter z m qs = Quot.mk (iterEq z (m + 1)) []) :
    listQuotToIter z m (Quot.mk (iterEq z m) (iterZero z m) :: qs) = Quot.mk (iterEq z (m + 1)) [] := by
  simp only [listQuotToIter]
  rw [h]
  apply Quot.sound
  intro k
  cases k with
  | zero => exact iterEq_refl z m (iterZero z m)
  | succ k => exact iterEq_refl z m (iterZero z m)

private theorem listQuotToIter_congr {α : Type} (z : α) (m : Nat) :
    ∀ (ps qs : List (Quot (iterEq z m))),
      (∀ k : Nat, ps.getD k (Quot.mk (iterEq z m) (iterZero z m)) =
                  qs.getD k (Quot.mk (iterEq z m) (iterZero z m))) →
      listQuotToIter z m ps = listQuotToIter z m qs
  | [], [], _ => rfl
  | [], q :: qs, h => by
      have h0 : Quot.mk (iterEq z m) (iterZero z m) = q := h 0
      have htail : listQuotToIter z m [] = listQuotToIter z m qs :=
        listQuotToIter_congr z m [] qs (fun k => h (k + 1))
      rw [← h0]
      exact (listQuotToIter_cons_zero z m qs htail.symm).symm
  | p :: ps, [], h => by
      have h0 : p = Quot.mk (iterEq z m) (iterZero z m) := h 0
      have htail : listQuotToIter z m ps = listQuotToIter z m [] :=
        listQuotToIter_congr z m ps [] (fun k => h (k + 1))
      rw [h0]
      exact listQuotToIter_cons_zero z m ps htail
  | p :: ps, q :: qs, h => by
      have h0 : p = q := h 0
      have htail : listQuotToIter z m ps = listQuotToIter z m qs :=
        listQuotToIter_congr z m ps qs (fun k => h (k + 1))
      simp only [listQuotToIter]
      rw [h0, htail]

private def orePbwEquiv {R : KAlg K} {α : Type} {z : α} {m : Nat}
    (e : Equiv R.Carrier (Quot (iterEq z m)))
    (he0 : e R.zero = Quot.mk (iterEq z m) (iterZero z m)) :
    Equiv (OreExt R) (Quot (iterEq z (m + 1))) where
  toFun := Quot.lift (fun p => listQuotToIter z m (p.map e))
    (fun p q hp => listQuotToIter_congr z m (p.map e) (q.map e) (fun k => by
      have hmap : ∀ (u : List R.Carrier),
          (u.map e).getD k (Quot.mk (iterEq z m) (iterZero z m)) = e (u.getD k R.zero) := by
        intro u
        induction u generalizing k with
        | nil => simp [he0]
        | cons a u ih =>
            cases k with
            | zero => rfl
            | succ k => exact ih k
      rw [hmap p, hmap q, hp k]))
  invFun := Quot.lift (fun ps => Quot.mk (listEq R) (ps.map (fun a => e.symm (Quot.mk (iterEq z m) a))))
    (fun ps qs hp => oreExt_sound R (fun k => by
      have hmap : ∀ (u : List (IterList α m)),
          (u.map (fun a => e.symm (Quot.mk (iterEq z m) a))).getD k R.zero =
            e.symm (Quot.mk (iterEq z m) (u.getD k (iterZero z m))) := by
        intro u
        induction u generalizing k with
        | nil =>
            simp only [List.map_nil, List.getD_nil]
            rw [← he0]
            exact (e.left_inv R.zero).symm
        | cons a u ih =>
            cases k with
            | zero => rfl
            | succ k => exact ih k
      rw [hmap ps, hmap qs, Quot.sound (hp k)]))
  left_inv := fun x => Quot.inductionOn x (fun p => by
    have haux : ∀ (u : List R.Carrier),
        Quot.lift (fun ps => Quot.mk (listEq R) (ps.map (fun a => e.symm (Quot.mk (iterEq z m) a))))
          (fun ps qs hp => oreExt_sound R (fun k => by
            have hmap : ∀ (v : List (IterList α m)),
                (v.map (fun a => e.symm (Quot.mk (iterEq z m) a))).getD k R.zero =
                  e.symm (Quot.mk (iterEq z m) (v.getD k (iterZero z m))) := by
              intro v
              induction v generalizing k with
              | nil =>
                  simp only [List.map_nil, List.getD_nil]
                  rw [← he0]
                  exact (e.left_inv R.zero).symm
              | cons a v ih =>
                  cases k with
                  | zero => rfl
                  | succ k => exact ih k
            rw [hmap ps, hmap qs, Quot.sound (hp k)]))
          (listQuotToIter z m (u.map e)) = Quot.mk (listEq R) u := by
      intro u
      induction u with
      | nil => rfl
      | cons a u ih =>
          simp only [List.map, listQuotToIter]
          have hq : ∃ q0 : Quot (iterEq z m), q0 = e a := ⟨e a, rfl⟩
          have hqs : ∃ qs0 : Quot (iterEq z (m + 1)), qs0 = listQuotToIter z m (u.map e) :=
            ⟨listQuotToIter z m (u.map e), rfl⟩
          rcases hq with ⟨q0, hq0⟩
          rcases hqs with ⟨qs0, hqs0⟩
          rw [← hq0, ← hqs0]
          rw [← hqs0] at ih
          revert hq0 hqs0 ih
          refine Quot.inductionOn q0 (fun b => ?_)
          refine Quot.inductionOn qs0 (fun bs => ?_)
          intro hb ih' hbs
          have ha_eq : e.symm (Quot.mk (iterEq z m) b) = a := by
            rw [hb]; exact e.left_inv a
          have hbs_eq : listEq R (bs.map (fun c => e.symm (Quot.mk (iterEq z m) c))) u := by
            intro k
            exact congrArg (fun y => oreCoeff R y k) ih'
          apply oreExt_sound R
          intro k
          cases k with
          | zero => exact ha_eq
          | succ k => exact hbs_eq k
    exact haux p)
  right_inv := fun y => Quot.inductionOn y (fun ps => by
    change listQuotToIter z m ((ps.map (fun a => e.symm (Quot.mk (iterEq z m) a))).map e) =
      Quot.mk (iterEq z (m + 1)) ps
    have hmap : (ps.map (fun a => e.symm (Quot.mk (iterEq z m) a))).map e =
        ps.map (Quot.mk (iterEq z m)) := by
      induction ps with
      | nil => rfl
      | cons a ps ih =>
          simp only [List.map]
          rw [ih]
          exact congrArg (· :: _) (e.right_inv _)
    rw [hmap]
    exact listQuotToIter_map_mk z m ps)

-- Inductive bundle for stage m (0 <= m <= n) of the iterated Ore extension
private structure IterStage {n : Nat} (A : SmoothEtaleAlg K n) (m : Nat) (hm : m ≤ n) where
  alg : KAlg K
  embed : A.alg.Carrier → alg.Carrier
  embed_add : ∀ a b, embed (A.alg.add a b) = alg.add (embed a) (embed b)
  embed_mul : ∀ a b, embed (A.alg.mul a b) = alg.mul (embed a) (embed b)
  embed_one : embed A.alg.one = alg.one
  embed_smul : ∀ k a, embed (A.alg.smul k a) = alg.smul k (embed a)
  constCoeff : alg.Carrier → A.alg.Carrier
  constCoeff_embed : ∀ a, constCoeff (embed a) = a
  liftedDer : Fin n → KDer alg
  liftedDer_embed : ∀ i a, (liftedDer i).fn (embed a) = embed ((A.der i).fn a)
  liftedDer_comm : ∀ i j x, (liftedDer i).fn ((liftedDer j).fn x) = (liftedDer j).fn ((liftedDer i).fn x)
  partialOp : Fin m → alg.Carrier
  comm_partial_embed : ∀ (j : Fin m) (a : A.alg.Carrier),
    alg.comm (partialOp j) (embed a) = embed ((A.der ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).fn a)
  comm_partial_partial : ∀ j₁ j₂ : Fin m, alg.comm (partialOp j₁) (partialOp j₂) = alg.zero
  liftedDer_partial : ∀ (i : Fin n) (j : Fin m), (liftedDer i).fn (partialOp j) = alg.zero
  pbw : Equiv alg.Carrier (Quot (iterEq A.alg.zero m))
  pbw_zero : pbw alg.zero = Quot.mk (iterEq A.alg.zero m) (iterZero A.alg.zero m)
  pbw_symm_eval : ∀ p : IterList A.alg.Carrier m,
    pbw.symm (Quot.mk (iterEq A.alg.zero m) p) = evalIter alg embed partialOp p
  comm_high_coord : ∀ (i : Fin n), m ≤ i.val → ∀ x : alg.Carrier,
    alg.comm x (embed (A.coord i)) = alg.zero
  centralizer : ∀ x : alg.Carrier,
    (∀ j : Fin m, alg.comm x (embed (A.coord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)) = alg.zero) →
    x = embed (constCoeff x)
  killCoords : ∀ (v : Fin m → alg.Carrier),
    (∀ i j : Fin m,
      alg.comm (v i) (embed (A.coord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)) =
      alg.comm (v j) (embed (A.coord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩))) →
    { P : alg.Carrier //
      ∀ i : Fin m, alg.comm P (embed (A.coord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)) = v i }
  cMap : Closed1Form A → KDer alg
  cMap_embed : ∀ ω a, (cMap ω).fn (embed a) = alg.zero
  cMap_partial : ∀ ω (j : Fin m),
    (cMap ω).fn (partialOp j) = embed (ω.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)

private theorem embed_zero {n m : Nat} {A : SmoothEtaleAlg K n} {hm : m ≤ n}
    (S : IterStage A m hm) : S.embed A.alg.zero = S.alg.zero := by
  have h := S.embed_add A.alg.zero A.alg.zero
  rw [A.alg.zero_add] at h
  have h2 : S.alg.add (S.embed A.alg.zero) (S.embed A.alg.zero) =
            S.alg.add (S.embed A.alg.zero) S.alg.zero := by
    rw [← h, alg_add_zero]
  exact alg_add_left_cancel S.alg h2

private theorem embed_comm {n m : Nat} {A : SmoothEtaleAlg K n} {hm : m ≤ n}
    (S : IterStage A m hm) (a b : A.alg.Carrier) :
    S.alg.comm (S.embed a) (S.embed b) = S.alg.zero := by
  unfold KAlg.comm KAlg.sub
  rw [← S.embed_mul, ← S.embed_mul, A.mul_comm a b, S.alg.add_neg_cancel]

private theorem iterStage_der_ext {n m : Nat} {A : SmoothEtaleAlg K n} {hm : m ≤ n}
    (S : IterStage A m hm) (δ₁ δ₂ : KDer S.alg)
    (he : ∀ a, δ₁.fn (S.embed a) = δ₂.fn (S.embed a))
    (hp : ∀ j : Fin m, δ₁.fn (S.partialOp j) = δ₂.fn (S.partialOp j)) :
    ∀ x : S.alg.Carrier, δ₁.fn x = δ₂.fn x := by
  intro x
  have hx : x = S.pbw.symm (S.pbw x) := (S.pbw.left_inv x).symm
  rw [hx]
  refine Quot.inductionOn (S.pbw x) (fun p => ?_)
  rw [S.pbw_symm_eval p]
  exact der_ext_evalIter S.alg S.embed S.partialOp δ₁ δ₂ he hp p

private def iterStageZero {n : Nat} (A : SmoothEtaleAlg K n) :
    IterStage A 0 (Nat.zero_le n) where
  alg := A.alg
  embed := id
  embed_add := fun _ _ => rfl
  embed_mul := fun _ _ => rfl
  embed_one := rfl
  embed_smul := fun _ _ => rfl
  constCoeff := id
  constCoeff_embed := fun _ => rfl
  liftedDer := A.der
  liftedDer_embed := fun _ _ => rfl
  liftedDer_comm := A.der_comm
  partialOp := Fin.elim0
  comm_partial_embed := fun j => Fin.elim0 j
  comm_partial_partial := fun j => Fin.elim0 j
  liftedDer_partial := fun _ j => Fin.elim0 j
  pbw :=
    { toFun := Quot.mk (iterEq A.alg.zero 0)
      invFun := Quot.lift id (fun _ _ h => h)
      left_inv := fun _ => rfl
      right_inv := fun y => Quot.inductionOn y (fun _ => rfl) }
  pbw_zero := rfl
  pbw_symm_eval := fun _ => rfl
  comm_high_coord := fun i _ x => by
    change A.alg.add (A.alg.mul x (A.coord i)) (A.alg.neg (A.alg.mul (A.coord i) x)) = A.alg.zero
    rw [A.mul_comm x (A.coord i), A.alg.add_neg_cancel]
  centralizer := fun _ _ => rfl
  killCoords := fun _ _ => ⟨A.alg.zero, fun j => Fin.elim0 j⟩
  cMap := fun _ => zeroDer A.alg
  cMap_embed := fun _ _ => rfl
  cMap_partial := fun _ j => Fin.elim0 j

private def iterStageStep {n m : Nat} (A : SmoothEtaleAlg K n) (hm : m + 1 ≤ n)
    (S : IterStage A m (Nat.le_of_succ_le hm)) :
    IterStage A (m + 1) hm := by
  let dm : KDer S.alg := S.liftedDer ⟨m, hm⟩
  let R1 : KAlg K := oreAlg S.alg dm
  let xm : S.alg.Carrier := S.embed (A.coord ⟨m, hm⟩)
  have hdxm : dm.fn xm = S.alg.one := by
    change (S.liftedDer ⟨m, hm⟩).fn (S.embed (A.coord ⟨m, hm⟩)) = S.alg.one
    rw [S.liftedDer_embed, A.der_coord, if_pos rfl, S.embed_one]
  have hcxm : ∀ r : S.alg.Carrier, S.alg.comm r xm = S.alg.zero :=
    S.comm_high_coord ⟨m, hm⟩ (Nat.le_refl m)
  let emb1 : A.alg.Carrier → R1.Carrier := fun a => oreC S.alg (S.embed a)
  let part1 : Fin (m + 1) → R1.Carrier := fun j =>
    if hj : j.val < m then oreC S.alg (S.partialOp ⟨j.val, hj⟩) else oreT S.alg
  have hpart_cast : ∀ j : Fin m, part1 j.castSucc = oreC S.alg (S.partialOp j) := by
    intro j; dsimp only [part1]; simp [j.isLt]
  have hpart_last : part1 ⟨m, Nat.lt_succ_self m⟩ = oreT S.alg := by
    dsimp only [part1]; rw [dif_neg (Nat.lt_irrefl m)]
  -- Compatibility condition for oreDer S.alg dm (S.cMap ω) (S.embed (ω_m))
  have hcComp : ∀ (ω : Closed1Form A) (r : S.alg.Carrier),
      S.alg.add (S.alg.comm (S.embed (ω.val ⟨m, hm⟩)) r) (dm.fn ((S.cMap ω).fn r)) =
        (S.cMap ω).fn (dm.fn r) := by
    intro ω
    let lhsDer : KDer S.alg :=
      addDer S.alg (innerDer S.alg (S.embed (ω.val ⟨m, hm⟩)))
        { fn := fun r => S.alg.sub (dm.fn ((S.cMap ω).fn r)) ((S.cMap ω).fn (dm.fn r))
          map_add := fun a b => by
            rw [(S.cMap ω).map_add, dm.map_add, dm.map_add, (S.cMap ω).map_add, alg_sub_add_sub]
          map_smul := fun k a => by
            rw [(S.cMap ω).map_smul, dm.map_smul, dm.map_smul, (S.cMap ω).map_smul, alg_smul_sub]
          map_mul := fun a b => by
            rw [(S.cMap ω).map_mul, dm.map_add, dm.map_mul, dm.map_mul,
                dm.map_mul, (S.cMap ω).map_add, (S.cMap ω).map_mul, (S.cMap ω).map_mul]
            unfold KAlg.sub
            rw [S.alg.left_distrib, S.alg.right_distrib,
                alg_neg_add, alg_neg_add, alg_neg_add,
                alg_mul_neg, alg_neg_mul]
            -- Cancel the cross terms dm(a)*c(b) and c(a)*dm(b)
            have hcancel1 : S.alg.add
                (S.alg.add (S.alg.mul (dm.fn ((S.cMap ω).fn a)) b) (S.alg.mul ((S.cMap ω).fn a) (dm.fn b)))
                (S.alg.add (S.alg.mul (dm.fn a) ((S.cMap ω).fn b)) (S.alg.mul a (dm.fn ((S.cMap ω).fn b)))) =
                S.alg.add
                (S.alg.add (S.alg.mul (dm.fn ((S.cMap ω).fn a)) b) (S.alg.mul a (dm.fn ((S.cMap ω).fn b))))
                (S.alg.add (S.alg.mul ((S.cMap ω).fn a) (dm.fn b)) (S.alg.mul (dm.fn a) ((S.cMap ω).fn b))) := by
              rw [alg_add_four, S.alg.add_comm (S.alg.mul ((S.cMap ω).fn a) (dm.fn b)),
                  ← alg_add_four, S.alg.add_comm (S.alg.mul (dm.fn a) ((S.cMap ω).fn b))]
            have hcancel2 : S.alg.add
                (S.alg.add (S.alg.neg (S.alg.mul ((S.cMap ω).fn (dm.fn a)) b)) (S.alg.neg (S.alg.mul (dm.fn a) ((S.cMap ω).fn b))))
                (S.alg.add (S.alg.neg (S.alg.mul ((S.cMap ω).fn a) (dm.fn b))) (S.alg.neg (S.alg.mul a ((S.cMap ω).fn (dm.fn b))))) =
                S.alg.add
                (S.alg.add (S.alg.neg (S.alg.mul ((S.cMap ω).fn (dm.fn a)) b)) (S.alg.neg (S.alg.mul a ((S.cMap ω).fn (dm.fn b)))))
                (S.alg.add (S.alg.neg (S.alg.mul ((S.cMap ω).fn a) (dm.fn b))) (S.alg.neg (S.alg.mul (dm.fn a) ((S.cMap ω).fn b)))) := by
              rw [alg_add_four, S.alg.add_comm (S.alg.neg (S.alg.mul (dm.fn a) ((S.cMap ω).fn b))),
                  ← alg_add_four]
            rw [hcancel1, hcancel2, alg_add_four]
            have hzero : S.alg.add
                (S.alg.add (S.alg.mul ((S.cMap ω).fn a) (dm.fn b)) (S.alg.mul (dm.fn a) ((S.cMap ω).fn b)))
                (S.alg.add (S.alg.neg (S.alg.mul ((S.cMap ω).fn a) (dm.fn b))) (S.alg.neg (S.alg.mul (dm.fn a) ((S.cMap ω).fn b)))) =
                S.alg.zero := by
              rw [alg_add_four, S.alg.add_neg_cancel, S.alg.add_neg_cancel, S.alg.zero_add]
            rw [hzero, alg_add_zero, alg_add_four] }
    have hzero : ∀ r : S.alg.Carrier, lhsDer.fn r = (zeroDer S.alg).fn r :=
      iterStage_der_ext S lhsDer (zeroDer S.alg)
        (fun a => by
          change S.alg.add (S.alg.comm (S.embed (ω.val ⟨m, hm⟩)) (S.embed a))
            (S.alg.sub (dm.fn ((S.cMap ω).fn (S.embed a))) ((S.cMap ω).fn (dm.fn (S.embed a)))) = S.alg.zero
          rw [embed_comm S, S.alg.zero_add, S.cMap_embed, der_zero,
              S.liftedDer_embed, S.cMap_embed, alg_sub_self])
        (fun j => by
          change S.alg.add (S.alg.comm (S.embed (ω.val ⟨m, hm⟩)) (S.partialOp j))
            (S.alg.sub (dm.fn ((S.cMap ω).fn (S.partialOp j))) ((S.cMap ω).fn (dm.fn (S.partialOp j)))) = S.alg.zero
          rw [comm_antisymm S.alg (S.embed (ω.val ⟨m, hm⟩)) (S.partialOp j),
              S.comm_partial_embed j, S.cMap_partial, S.liftedDer_embed,
              S.liftedDer_partial, der_zero, alg_sub_zero,
              ω.property ⟨m, hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩,
              alg_neg_add_cancel])
    intro r
    have hr := hzero r
    change S.alg.add (S.alg.comm (S.embed (ω.val ⟨m, hm⟩)) r)
      (S.alg.sub (dm.fn ((S.cMap ω).fn r)) ((S.cMap ω).fn (dm.fn r))) = S.alg.zero at hr
    unfold KAlg.sub at hr
    rw [← S.alg.add_assoc] at hr
    exact alg_eq_of_sub_eq_zero S.alg hr
  -- Construct the stage-(m+1) IterStage
  refine
    { alg := R1
      embed := emb1
      embed_add := fun a b => by
        change oreC S.alg (S.embed (A.alg.add a b)) = R1.add (oreC S.alg (S.embed a)) (oreC S.alg (S.embed b))
        rw [S.embed_add, oreC_add S.alg dm]
      embed_mul := fun a b => by
        change oreC S.alg (S.embed (A.alg.mul a b)) = R1.mul (oreC S.alg (S.embed a)) (oreC S.alg (S.embed b))
        rw [S.embed_mul, oreC_mul S.alg dm]
      embed_one := by
        change oreC S.alg (S.embed A.alg.one) = R1.one
        rw [S.embed_one, oreC_one S.alg dm]
      embed_smul := fun k a => by
        change oreC S.alg (S.embed (A.alg.smul k a)) = R1.smul k (oreC S.alg (S.embed a))
        rw [S.embed_smul, oreC_smul S.alg dm]
      constCoeff := fun x => S.constCoeff (oreCoeff S.alg x 0)
      constCoeff_embed := fun a => S.constCoeff_embed a
      liftedDer := fun i => liftDer S.alg dm (S.liftedDer i) (S.liftedDer_comm i ⟨m, hm⟩)
      liftedDer_embed := fun i a => by
        change (liftDer S.alg dm (S.liftedDer i) _).fn (oreC S.alg (S.embed a)) = oreC S.alg (S.embed ((A.der i).fn a))
        rw [liftDer_oreC, S.liftedDer_embed]
      liftedDer_comm := fun i j x => Quot.inductionOn x (fun p => oreExt_sound S.alg (fun k => by
        rw [getD_map S.alg (der_zero S.alg (S.liftedDer i)),
            getD_map S.alg (der_zero S.alg (S.liftedDer j)),
            getD_map S.alg (der_zero S.alg (S.liftedDer j)),
            getD_map S.alg (der_zero S.alg (S.liftedDer i)),
            S.liftedDer_comm i j]))
      partialOp := part1
      comm_partial_embed := fun j a => by
        rcases Decidable.em (j.val < m) with hj | hj
        · have hjeq : part1 j = oreC S.alg (S.partialOp ⟨j.val, hj⟩) := by dsimp only [part1]; simp [hj]
          rw [hjeq]
          change (oreAlg S.alg dm).comm (oreC S.alg (S.partialOp ⟨j.val, hj⟩)) (oreC S.alg (S.embed a)) = _
          rw [← oreC_comm S.alg dm, S.comm_partial_embed ⟨j.val, hj⟩ a]
        · have hjm : j.val = m := by omega
          have hjeq : part1 j = oreT S.alg := by dsimp only [part1]; simp [hj]
          rw [hjeq]
          change (oreAlg S.alg dm).comm (oreT S.alg) (oreC S.alg (S.embed a)) = _
          rw [ore_comm_T_C, S.liftedDer_embed]
          have hfin : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext hjm
          rw [hfin]
      comm_partial_partial := fun j₁ j₂ => by
        rcases Decidable.em (j₁.val < m) with h1 | h1 <;> rcases Decidable.em (j₂.val < m) with h2 | h2
        · have he1 : part1 j₁ = oreC S.alg (S.partialOp ⟨j₁.val, h1⟩) := by dsimp only [part1]; simp [h1]
          have he2 : part1 j₂ = oreC S.alg (S.partialOp ⟨j₂.val, h2⟩) := by dsimp only [part1]; simp [h2]
          rw [he1, he2]
          change (oreAlg S.alg dm).comm (oreC S.alg (S.partialOp ⟨j₁.val, h1⟩)) (oreC S.alg (S.partialOp ⟨j₂.val, h2⟩)) = _
          rw [← oreC_comm S.alg dm, S.comm_partial_partial]
          exact oreExt_sound S.alg (fun k => by cases k <;> rfl)
        · have he1 : part1 j₁ = oreC S.alg (S.partialOp ⟨j₁.val, h1⟩) := by dsimp only [part1]; simp [h1]
          have he2 : part1 j₂ = oreT S.alg := by dsimp only [part1]; simp [h2]
          rw [he1, he2, comm_antisymm R1]
          change R1.neg ((oreAlg S.alg dm).comm (oreT S.alg) (oreC S.alg (S.partialOp ⟨j₁.val, h1⟩))) = R1.zero
          rw [ore_comm_T_C, S.liftedDer_partial]
          have h0 : oreC S.alg S.alg.zero = R1.zero := oreExt_sound S.alg (fun k => by cases k <;> rfl)
          rw [h0, alg_neg_zero]
        · have he1 : part1 j₁ = oreT S.alg := by dsimp only [part1]; simp [h1]
          have he2 : part1 j₂ = oreC S.alg (S.partialOp ⟨j₂.val, h2⟩) := by dsimp only [part1]; simp [h2]
          rw [he1, he2]
          change (oreAlg S.alg dm).comm (oreT S.alg) (oreC S.alg (S.partialOp ⟨j₂.val, h2⟩)) = R1.zero
          rw [ore_comm_T_C, S.liftedDer_partial]
          exact oreExt_sound S.alg (fun k => by cases k <;> rfl)
        · have he1 : part1 j₁ = oreT S.alg := by dsimp only [part1]; simp [h1]
          have he2 : part1 j₂ = oreT S.alg := by dsimp only [part1]; simp [h2]
          rw [he1, he2, comm_self]
      liftedDer_partial := fun i j => by
        rcases Decidable.em (j.val < m) with hj | hj
        · have hjeq : part1 j = oreC S.alg (S.partialOp ⟨j.val, hj⟩) := by dsimp only [part1]; simp [hj]
          rw [hjeq]
          change (liftDer S.alg dm (S.liftedDer i) _).fn (oreC S.alg (S.partialOp ⟨j.val, hj⟩)) = R1.zero
          rw [liftDer_oreC, S.liftedDer_partial]
          exact oreExt_sound S.alg (fun k => by cases k <;> rfl)
        · have hjeq : part1 j = oreT S.alg := by dsimp only [part1]; simp [hj]
          rw [hjeq]
          exact liftDer_oreT S.alg dm (S.liftedDer i) _
      pbw := orePbwEquiv S.pbw S.pbw_zero
      pbw_zero := rfl
      pbw_symm_eval := fun p => by
        change Quot.mk (listEq S.alg) (p.map (fun a => S.pbw.symm (Quot.mk (iterEq A.alg.zero m) a))) =
          evalPolyList R1 (evalIter R1 emb1 (fun j => part1 j.castSucc)) (part1 ⟨m, Nat.lt_succ_self m⟩) p
        rw [hpart_last]
        induction p with
        | nil => rfl
        | cons a ps ih =>
            simp only [List.map, evalPolyList]
            rw [← ih, ← evalPolyList_oreAlg S.alg dm]
            have ha_eq : oreC S.alg (S.pbw.symm (Quot.mk (iterEq A.alg.zero m) a)) =
                evalIter R1 emb1 (fun j => part1 j.castSucc) a := by
              rw [S.pbw_symm_eval a]
              -- Homomorphism oreC commutes with evalIter
              have hhom : ∀ {k : Nat} (ops0 : Fin k → S.alg.Carrier) (ops1 : Fin k → R1.Carrier),
                  (∀ j, oreC S.alg (ops0 j) = ops1 j) →
                  ∀ u : IterList A.alg.Carrier k,
                    oreC S.alg (evalIter S.alg S.embed ops0 u) = evalIter R1 emb1 ops1 u := by
                intro k
                induction k with
                | zero => intro _ _ _ u; rfl
                | succ k ihk =>
                    intro ops0 ops1 hops u
                    induction u with
                    | nil =>
                        exact oreExt_sound S.alg (fun j => by cases j <;> rfl)
                    | cons b bs ihb =>
                        simp only [evalIter, evalPolyList]
                        rw [oreC_add S.alg dm, oreC_mul S.alg dm,
                            ihk (fun j => ops0 j.castSucc) (fun j => ops1 j.castSucc) (fun j => hops j.castSucc) b]
                        congr 1
                        exact congrArg₂ R1.mul ihb (hops ⟨k, Nat.lt_succ_self k⟩)
              exact hhom S.partialOp (fun j => part1 j.castSucc) (fun j => (hpart_cast j).symm) a
            rw [← ha_eq]
            simp only [evalPolyList]
            rw [evalPolyList_oreAlg S.alg dm]
      comm_high_coord := fun i hi x => by
        have hdi : dm.fn (S.embed (A.coord i)) = S.alg.zero := by
          change (S.liftedDer ⟨m, hm⟩).fn (S.embed (A.coord i)) = S.alg.zero
          rw [S.liftedDer_embed, A.der_coord]
          have hne : (⟨m, hm⟩ : Fin n) ≠ i := fun h => by
            have hv : m = i.val := congrArg Fin.val h; omega
          rw [if_neg hne, embed_zero S]
        exact oreComm_central S.alg dm (S.embed (A.coord i)) hdi
          (S.comm_high_coord i (Nat.le_of_succ_le hi)) x
      centralizer := fun x hx => by
        have hxm : R1.comm x (oreC S.alg xm) = R1.zero := hx ⟨m, Nat.lt_succ_self m⟩
        have hx0 : x = oreC S.alg (oreCoeff S.alg x 0) :=
          oreCentralizer_x S.alg dm xm hdxm hcxm hxm
        have hlow : ∀ j : Fin m,
            S.alg.comm (oreCoeff S.alg x 0) (S.embed (A.coord ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩)) = S.alg.zero := by
          intro j
          have hj := hx j.castSucc
          rw [hx0] at hj
          change (oreAlg S.alg dm).comm (oreC S.alg (oreCoeff S.alg x 0)) (oreC S.alg (S.embed (A.coord ⟨j.val, _⟩))) = R1.zero at hj
          rw [← oreC_comm S.alg dm] at hj
          have h0 : oreC S.alg S.alg.zero = R1.zero := oreExt_sound S.alg (fun k => by cases k <;> rfl)
          rw [← h0] at hj
          exact oreC_inj S.alg hj
        have hbase := S.centralizer (oreCoeff S.alg x 0) hlow
        exact hx0.trans (congrArg (oreC S.alg) hbase)
      killCoords := fun v hv => by
        let Ptop : R1.Carrier := oreIntShift S.alg (v ⟨m, Nat.lt_succ_self m⟩)
        have hPtop_m : R1.comm Ptop (oreC S.alg xm) = v ⟨m, Nat.lt_succ_self m⟩ :=
          oreComm_intShift S.alg dm xm hdxm hcxm (v ⟨m, Nat.lt_succ_self m⟩)
        let w : Fin m → R1.Carrier := fun i =>
          R1.sub (v i.castSucc) (R1.comm Ptop (emb1 (A.coord ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)))
        have hw_central : ∀ i : Fin m, R1.comm (w i) (oreC S.alg xm) = R1.zero := by
          intro i
          change R1.comm (R1.sub (v i.castSucc) (R1.comm Ptop (emb1 (A.coord ⟨i.val, _⟩)))) (oreC S.alg xm) = R1.zero
          rw [comm_sub_left]
          have hcomm_xx : R1.comm (emb1 (A.coord ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)) (oreC S.alg xm) = R1.zero := by
            change (oreAlg S.alg dm).comm (oreC S.alg (S.embed _)) (oreC S.alg (S.embed _)) = R1.zero
            rw [← oreC_comm S.alg dm, embed_comm S]
            exact oreExt_sound S.alg (fun k => by cases k <;> rfl)
          rw [comm_comm_eq_of_comm_zero R1 Ptop _ (oreC S.alg xm) hcomm_xx, hPtop_m,
              hv i.castSucc ⟨m, Nat.lt_succ_self m⟩]
          simp only [Fin.val_castSucc]
          exact alg_sub_self R1 _
        let u : Fin m → S.alg.Carrier := fun i => oreCoeff S.alg (w i) 0
        have hu_eq : ∀ i : Fin m, w i = oreC S.alg (u i) := fun i =>
          oreCentralizer_x S.alg dm xm hdxm hcxm (hw_central i)
        have hu_sym : ∀ i j : Fin m,
            S.alg.comm (u i) (S.embed (A.coord ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩)) =
            S.alg.comm (u j) (S.embed (A.coord ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)) := by
          intro i j
          apply oreC_inj S.alg
          rw [oreC_comm S.alg dm, oreC_comm S.alg dm, ← hu_eq i, ← hu_eq j]
          change R1.comm (R1.sub (v i.castSucc) (R1.comm Ptop (emb1 (A.coord ⟨i.val, _⟩)))) (emb1 (A.coord ⟨j.val, _⟩)) =
            R1.comm (R1.sub (v j.castSucc) (R1.comm Ptop (emb1 (A.coord ⟨j.val, _⟩)))) (emb1 (A.coord ⟨i.val, _⟩))
          have hvij := hv i.castSucc j.castSucc
          simp only [Fin.val_castSucc] at hvij
          rw [comm_sub_left, comm_sub_left, hvij]
          have hxx : R1.comm (emb1 (A.coord ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩))
              (emb1 (A.coord ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩)) = R1.zero := by
            change (oreAlg S.alg dm).comm (oreC S.alg (S.embed _)) (oreC S.alg (S.embed _)) = R1.zero
            rw [← oreC_comm S.alg dm, embed_comm S]
            exact oreExt_sound S.alg (fun k => by cases k <;> rfl)
          rw [comm_comm_eq_of_comm_zero R1 Ptop _ _ hxx]
        let resLow := S.killCoords u hu_sym
        refine ⟨R1.add Ptop (oreC S.alg resLow.val), fun i => ?_⟩
        rcases Decidable.em (i.val < m) with hi | hi
        · let i' : Fin m := ⟨i.val, hi⟩
          have hieq : i = i'.castSucc := Fin.ext rfl
          rw [hieq]
          rw [comm_add_left]
          have hlow_comm : R1.comm (oreC S.alg resLow.val) (emb1 (A.coord ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_of_succ_le hm)⟩)) = w i' := by
            rw [hu_eq i']
            change (oreAlg S.alg dm).comm (oreC S.alg resLow.val) (oreC S.alg (S.embed _)) = oreC S.alg (u i')
            rw [← oreC_comm S.alg dm, resLow.property i']
          simp only [Fin.val_castSucc]
          rw [hlow_comm]
          change R1.add (R1.comm Ptop (emb1 (A.coord ⟨i'.val, _⟩)))
            (R1.sub (v i'.castSucc) (R1.comm Ptop (emb1 (A.coord ⟨i'.val, _⟩)))) = v i'.castSucc
          rw [R1.add_comm, alg_sub_add_cancel]
        · have him : i.val = m := by omega
          have hfin : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext him
          have hif : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
          rw [hfin, hif, comm_add_left, hPtop_m]
          have h0 : R1.comm (oreC S.alg resLow.val) (oreC S.alg xm) = R1.zero := by
            change (oreAlg S.alg dm).comm (oreC S.alg resLow.val) (oreC S.alg xm) = R1.zero
            rw [← oreC_comm S.alg dm, hcxm resLow.val]
            exact oreExt_sound S.alg (fun k => by cases k <;> rfl)
          change R1.add (v ⟨m, Nat.lt_succ_self m⟩) (R1.comm (oreC S.alg resLow.val) (oreC S.alg xm)) = _
          rw [h0, alg_add_zero]
      cMap := fun ω => oreDer S.alg dm (S.cMap ω) (S.embed (ω.val ⟨m, hm⟩)) (hcComp ω)
      cMap_embed := fun ω a => by
        change (oreDer S.alg dm (S.cMap ω) (S.embed (ω.val ⟨m, hm⟩)) _).fn (oreC S.alg (S.embed a)) = R1.zero
        rw [oreDer_oreC, S.cMap_embed]
        exact oreExt_sound S.alg (fun k => by cases k <;> rfl)
      cMap_partial := fun ω j => by
        rcases Decidable.em (j.val < m) with hj | hj
        · have hjeq : part1 j = oreC S.alg (S.partialOp ⟨j.val, hj⟩) := by dsimp only [part1]; simp [hj]
          rw [hjeq]
          change (oreDer S.alg dm (S.cMap ω) (S.embed (ω.val ⟨m, hm⟩)) _).fn (oreC S.alg (S.partialOp ⟨j.val, hj⟩)) = _
          rw [oreDer_oreC, S.cMap_partial]
        · have hjm : j.val = m := by omega
          have hjeq : part1 j = oreT S.alg := by dsimp only [part1]; simp [hj]
          have hfin : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext hjm
          rw [hjeq, hfin]
          exact oreDer_oreT S.alg dm (S.cMap ω) (S.embed (ω.val ⟨m, hm⟩)) _ }

private def buildIterStage {n : Nat} (A : SmoothEtaleAlg K n) :
    (m : Nat) → (hm : m ≤ n) → IterStage A m hm
  | 0, _ => iterStageZero A
  | m + 1, hm => iterStageStep A hm (buildIterStage A m (Nat.le_of_succ_le hm))

private def iterDiffOpAlg {n : Nat} (A : SmoothEtaleAlg K n) : DiffOpAlg A :=
  let S := buildIterStage A n (Nat.le_refl n)
  { alg := S.alg
    embed := S.embed
    embed_add := S.embed_add
    embed_mul := S.embed_mul
    embed_one := S.embed_one
    embed_smul := S.embed_smul
    partialOp := S.partialOp
    comm_partial_embed := S.comm_partial_embed
    comm_partial_partial := S.comm_partial_partial
    pbw := S.pbw
    pbw_symm_eval := S.pbw_symm_eval }

end IterOre

-- ============================================================================
-- Section 4: Universal Property of Ore Extensions, Transport, and Part 3
-- ============================================================================

section MainTheorem

variable {K : CharZeroCommRing}

private structure KAlgHom (R S : KAlg K) where
  fn : R.Carrier → S.Carrier
  map_add : ∀ a b, fn (R.add a b) = S.add (fn a) (fn b)
  map_mul : ∀ a b, fn (R.mul a b) = S.mul (fn a) (fn b)
  map_one : fn R.one = S.one
  map_smul : ∀ k a, fn (R.smul k a) = S.smul k (fn a)

private theorem hom_zero {R S : KAlg K} (f : KAlgHom R S) : f.fn R.zero = S.zero := by
  have h := f.map_add R.zero R.zero
  rw [R.zero_add] at h
  have h2 : S.add (f.fn R.zero) (f.fn R.zero) = S.add (f.fn R.zero) S.zero := by
    rw [← h, alg_add_zero]
  exact alg_add_left_cancel S h2

private theorem hom_neg {R S : KAlg K} (f : KAlgHom R S) (a : R.Carrier) :
    f.fn (R.neg a) = S.neg (f.fn a) := by
  apply alg_neg_unique S
  rw [← f.map_add, R.add_neg_cancel, hom_zero]

private theorem hom_sub {R S : KAlg K} (f : KAlgHom R S) (a b : R.Carrier) :
    f.fn (R.sub a b) = S.sub (f.fn a) (f.fn b) := by
  unfold KAlg.sub
  rw [f.map_add, hom_neg]

private theorem hom_comm {R S : KAlg K} (f : KAlgHom R S) (a b : R.Carrier) :
    f.fn (R.comm a b) = S.comm (f.fn a) (f.fn b) := by
  unfold KAlg.comm
  rw [hom_sub, f.map_mul, f.map_mul]

-- Universal property of oreAlg R d
private theorem evalPolyList_congr {R S : KAlg K} (f : KAlgHom R S) (t : S.Carrier)
    {p q : List R.Carrier} (hp : listEq R p q) :
    evalPolyList S f.fn t p = evalPolyList S f.fn t q := by
  induction p generalizing q with
  | nil =>
      induction q with
      | nil => rfl
      | cons b q ihq =>
          have hb : b = R.zero := (hp 0).symm
          have hq : listEq R [] q := fun k => hp (k + 1)
          simp only [evalPolyList]
          rw [hb, hom_zero, ← ihq hq]
          change S.zero = S.add S.zero (S.mul S.zero t)
          rw [alg_zero_mul, S.zero_add]
  | cons a p ih =>
      cases q with
      | nil =>
          have ha : a = R.zero := hp 0
          have hp' : listEq R p [] := fun k => hp (k + 1)
          simp only [evalPolyList]
          rw [ha, hom_zero, ih hp']
          change S.add S.zero (S.mul S.zero t) = S.zero
          rw [alg_zero_mul, S.zero_add]
      | cons b q =>
          have hab : a = b := hp 0
          have hp' : listEq R p q := fun k => hp (k + 1)
          simp only [evalPolyList]
          rw [hab, ih hp']

private theorem evalPolyList_add {R S : KAlg K} (f : KAlgHom R S) (t : S.Carrier)
    (p q : List R.Carrier) :
    evalPolyList S f.fn t (oreAddList R p q) =
      S.add (evalPolyList S f.fn t p) (evalPolyList S f.fn t q) := by
  induction p generalizing q with
  | nil => simp only [oreAddList, evalPolyList, S.zero_add]
  | cons a p ih =>
      cases q with
      | nil => simp only [oreAddList, evalPolyList, alg_add_zero]
      | cons b q =>
          simp only [oreAddList, evalPolyList]
          rw [f.map_add, ih q, S.right_distrib, alg_add_four]

private theorem evalPolyList_smul {R S : KAlg K} (f : KAlgHom R S) (t : S.Carrier)
    (c : K.Carrier) (p : List R.Carrier) :
    evalPolyList S f.fn t (oreSmulList R c p) =
      S.smul c (evalPolyList S f.fn t p) := by
  induction p with
  | nil => simp only [oreSmulList, List.map_nil, evalPolyList, alg_smul_zero]
  | cons a p ih =>
      change evalPolyList S f.fn t (R.smul c a :: oreSmulList R c p) = _
      simp only [evalPolyList]
      rw [f.map_smul, ih, S.smul_mul_left, S.smul_add]

private theorem evalPolyList_scaleLeft {R S : KAlg K} (f : KAlgHom R S) (t : S.Carrier)
    (r : R.Carrier) (p : List R.Carrier) :
    evalPolyList S f.fn t (oreScaleLeft R r p) =
      S.mul (f.fn r) (evalPolyList S f.fn t p) := by
  induction p with
  | nil => simp only [oreScaleLeft, List.map_nil, evalPolyList, alg_mul_zero]
  | cons a p ih =>
      change evalPolyList S f.fn t (R.mul r a :: oreScaleLeft R r p) = _
      simp only [evalPolyList]
      rw [f.map_mul, ih, S.mul_assoc, S.left_distrib]

private theorem evalPolyList_mulTLeft {R S : KAlg K} (d : KDer R) (f : KAlgHom R S) (t : S.Carrier)
    (ht : ∀ r, S.comm t (f.fn r) = f.fn (d.fn r)) (p : List R.Carrier) :
    evalPolyList S f.fn t (oreMulTLeft R d p) =
      S.mul t (evalPolyList S f.fn t p) := by
  have htf : ∀ r : R.Carrier, S.mul t (f.fn r) = S.add (f.fn (d.fn r)) (S.mul (f.fn r) t) := by
    intro r
    have h := ht r
    unfold KAlg.comm KAlg.sub at h
    have h2 := congrArg (fun x => S.add x (S.mul (f.fn r) t)) h
    rw [S.add_assoc, alg_neg_add_cancel, alg_add_zero] at h2
    exact h2
  induction p with
  | nil =>
      rw [evalPolyList_congr f t (oreMulTLeft_nil R d)]
      simp only [evalPolyList, alg_mul_zero]
  | cons a p ih =>
      have hlhs : listEq R (oreMulTLeft R d (a :: p))
          (oreAddList R [d.fn a] (R.zero :: oreAddList R (p.map d.fn) (a :: p))) := by
        intro k
        cases k with
        | zero =>
            rw [getD_oreMulTLeft_zero, getD_oreAddList, getD_cons_zero, getD_cons_zero, getD_cons_zero, alg_add_zero]
        | succ k =>
            rw [getD_oreMulTLeft_succ, getD_oreAddList, getD_cons_succ, getD_cons_succ, getD_nil, R.zero_add,
                getD_cons_succ, getD_oreAddList, getD_map R (der_zero R d)]
      have hmid : listEq R (oreAddList R (p.map d.fn) (a :: p))
          (oreAddList R [a] (oreMulTLeft R d p)) := by
        intro k
        cases k with
        | zero =>
            rw [getD_oreAddList, getD_map R (der_zero R d), getD_cons_zero,
                getD_oreAddList, getD_cons_zero, getD_oreMulTLeft_zero, R.add_comm]
        | succ k =>
            rw [getD_oreAddList, getD_map R (der_zero R d), getD_cons_succ,
                getD_oreAddList, getD_cons_succ, getD_nil, R.zero_add, getD_oreMulTLeft_succ]
      rw [evalPolyList_congr f t hlhs, evalPolyList_add f t]
      change S.add (S.add (f.fn (d.fn a)) (S.mul S.zero t))
        (S.add (f.fn R.zero) (S.mul (evalPolyList S f.fn t (oreAddList R (p.map d.fn) (a :: p))) t)) =
        S.mul t (S.add (f.fn a) (S.mul (evalPolyList S f.fn t p) t))
      rw [alg_zero_mul, alg_add_zero, hom_zero, S.zero_add,
          evalPolyList_congr f t hmid, evalPolyList_add f t, ih]
      change S.add (f.fn (d.fn a))
        (S.mul (S.add (S.add (f.fn a) (S.mul S.zero t)) (S.mul t (evalPolyList S f.fn t p))) t) =
        S.mul t (S.add (f.fn a) (S.mul (evalPolyList S f.fn t p) t))
      rw [alg_zero_mul, alg_add_zero, S.right_distrib, S.left_distrib, htf a, S.add_assoc, S.mul_assoc]

private theorem evalPolyList_mulList {R S : KAlg K} (d : KDer R) (f : KAlgHom R S) (t : S.Carrier)
    (ht : ∀ r, S.comm t (f.fn r) = f.fn (d.fn r)) (p q : List R.Carrier) :
    evalPolyList S f.fn t (oreMulList R d p q) =
      S.mul (evalPolyList S f.fn t p) (evalPolyList S f.fn t q) := by
  induction p generalizing q with
  | nil => simp only [oreMulList, evalPolyList, alg_zero_mul]
  | cons a p ih =>
      simp only [oreMulList, evalPolyList]
      rw [evalPolyList_add f t, evalPolyList_scaleLeft f t, ih (oreMulTLeft R d q),
          evalPolyList_mulTLeft d f t ht q, S.right_distrib, S.mul_assoc]

private def oreLiftHom {R S : KAlg K} (d : KDer R) (f : KAlgHom R S) (t : S.Carrier)
    (ht : ∀ r, S.comm t (f.fn r) = f.fn (d.fn r)) :
    KAlgHom (oreAlg R d) S where
  fn := Quot.lift (evalPolyList S f.fn t) (fun _ _ hp => evalPolyList_congr f t hp)
  map_add := fun x y => Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
    evalPolyList_add f t p q
  map_mul := fun x y => Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
    evalPolyList_mulList d f t ht p q
  map_one := by
    change S.add (f.fn R.one) (S.mul S.zero t) = S.one
    rw [f.map_one, alg_zero_mul, alg_add_zero]
  map_smul := fun c x => Quot.inductionOn x fun p =>
    evalPolyList_smul f t c p

private theorem oreLiftHom_oreC {R S : KAlg K} (d : KDer R) (f : KAlgHom R S) (t : S.Carrier)
    (ht : ∀ r, S.comm t (f.fn r) = f.fn (d.fn r)) (r : R.Carrier) :
    (oreLiftHom d f t ht).fn (oreC R r) = f.fn r := by
  change S.add (f.fn r) (S.mul S.zero t) = f.fn r
  rw [alg_zero_mul, alg_add_zero]

private theorem oreLiftHom_oreT {R S : KAlg K} (d : KDer R) (f : KAlgHom R S) (t : S.Carrier)
    (ht : ∀ r, S.comm t (f.fn r) = f.fn (d.fn r)) :
    (oreLiftHom d f t ht).fn (oreT R) = t := by
  change S.add (f.fn R.zero) (S.mul (S.add (f.fn R.one) (S.mul S.zero t)) t) = t
  rw [hom_zero, f.map_one, alg_zero_mul, alg_add_zero, S.one_mul, S.zero_add]

-- Build the K-algebra isomorphism (buildIterStage A n _).alg ≃ₐ D.alg for any D : DiffOpAlg A
private def stageLiftHom {n : Nat} {A : SmoothEtaleAlg K n} (D : DiffOpAlg A) :
    (m : Nat) → (hm : m ≤ n) →
    { f : KAlgHom (buildIterStage A m hm).alg D.alg //
      (∀ a, f.fn ((buildIterStage A m hm).embed a) = D.embed a) ∧
      (∀ j : Fin m, f.fn ((buildIterStage A m hm).partialOp j) = D.partialOp ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) }
  | 0, _ =>
      ⟨{ fn := D.embed
         map_add := D.embed_add
         map_mul := D.embed_mul
         map_one := D.embed_one
         map_smul := D.embed_smul },
       fun _ => rfl, fun j => Fin.elim0 j⟩
  | m + 1, hm => by
      let S := buildIterStage A m (Nat.le_of_succ_le hm)
      let prev := stageLiftHom D m (Nat.le_of_succ_le hm)
      let f0 : KAlgHom S.alg D.alg := prev.val
      have hf0_emb : ∀ a, f0.fn (S.embed a) = D.embed a := prev.property.1
      have hf0_part : ∀ j : Fin m, f0.fn (S.partialOp j) = D.partialOp ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ :=
        prev.property.2
      let tm : D.alg.Carrier := D.partialOp ⟨m, hm⟩
      let dm : KDer S.alg := S.liftedDer ⟨m, hm⟩
      have ht : ∀ r : S.alg.Carrier, D.alg.comm tm (f0.fn r) = f0.fn (dm.fn r) := by
        -- Both sides are derivations along f0; verify by PBW induction on S
        intro r
        have hr : r = S.pbw.symm (S.pbw r) := (S.pbw.left_inv r).symm
        rw [hr]
        refine Quot.inductionOn (S.pbw r) (fun p => ?_)
        rw [S.pbw_symm_eval p]
        have hstep : ∀ {k : Nat} (ops : Fin k → S.alg.Carrier)
            (hops : ∀ j, D.alg.comm tm (f0.fn (ops j)) = f0.fn (dm.fn (ops j)))
            (u : IterList A.alg.Carrier k),
            D.alg.comm tm (f0.fn (evalIter S.alg S.embed ops u)) =
              f0.fn (dm.fn (evalIter S.alg S.embed ops u)) := by
          intro k
          induction k with
          | zero =>
              intro _ _ a
              let a' : A.alg.Carrier := a
              change D.alg.comm tm (f0.fn (S.embed a')) = f0.fn (dm.fn (S.embed a'))
              rw [hf0_emb, S.liftedDer_embed, hf0_emb, D.comm_partial_embed]
          | succ k ihk =>
              intro ops hops u
              induction u with
              | nil =>
                  change D.alg.comm tm (f0.fn S.alg.zero) = f0.fn (dm.fn S.alg.zero)
                  rw [hom_zero, der_zero, hom_zero, comm_zero_right]
              | cons b bs ihb =>
                  simp only [evalIter, evalPolyList]
                  rw [f0.map_add, f0.map_mul, comm_add_right, comm_mul_right,
                      dm.map_add, dm.map_mul, f0.map_add, f0.map_add, f0.map_mul, f0.map_mul,
                      ihk (fun j => ops j.castSucc) (fun j => hops j.castSucc) b,
                      hops ⟨k, Nat.lt_succ_self k⟩]
                  congr 1
                  exact congrArg₂ D.alg.add (congrArg (fun x => D.alg.mul x (f0.fn (ops ⟨k, Nat.lt_succ_self k⟩))) ihb) rfl
        exact hstep S.partialOp (fun j => by
          rw [hf0_part j, S.liftedDer_partial, hom_zero, D.comm_partial_partial]) p
      let f1 := oreLiftHom dm f0 tm ht
      refine ⟨f1, fun a => ?_, fun j => ?_⟩
      · change (oreLiftHom dm f0 tm ht).fn (oreC S.alg (S.embed a)) = D.embed a
        rw [oreLiftHom_oreC, hf0_emb]
      · rcases Decidable.em (j.val < m) with hj | hj
        · have hpart : (buildIterStage A (m + 1) hm).partialOp j = oreC S.alg (S.partialOp ⟨j.val, hj⟩) := by
            change (if h : j.val < m then oreC S.alg (S.partialOp ⟨j.val, h⟩) else oreT S.alg) = _
            simp [hj]
          rw [hpart]
          change (oreLiftHom dm f0 tm ht).fn (oreC S.alg (S.partialOp ⟨j.val, hj⟩)) = _
          rw [oreLiftHom_oreC, hf0_part ⟨j.val, hj⟩]
        · have hjm : j.val = m := by omega
          have hpart : (buildIterStage A (m + 1) hm).partialOp j = oreT S.alg := by
            change (if h : j.val < m then oreC S.alg (S.partialOp ⟨j.val, h⟩) else oreT S.alg) = _
            simp [hj]
          rw [hpart]
          have hfin : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext hjm
          rw [hfin]
          exact oreLiftHom_oreT dm f0 tm ht

private theorem hom_evalIter {R S : KAlg K} {A : Type} (f : KAlgHom R S)
    (emb : A → R.Carrier) :
    ∀ {k : Nat} (ops : Fin k → R.Carrier) (p : IterList A k),
      f.fn (evalIter R emb ops p) = evalIter S (fun a => f.fn (emb a)) (fun j => f.fn (ops j)) p
  | 0, _, _ => rfl
  | k + 1, ops, ps => by
      induction ps with
      | nil => exact hom_zero f
      | cons a ps ih =>
          simp only [evalIter, evalPolyList]
          rw [f.map_add, f.map_mul, hom_evalIter f emb (fun j => ops j.castSucc) a]
          exact congrArg (S.add _) (congrArg (fun x => S.mul x _) ih)

private def diffOpIso {n : Nat} {A : SmoothEtaleAlg K n} (D : DiffOpAlg A) :
    { f : KAlgHom (buildIterStage A n (Nat.le_refl n)).alg D.alg //
      ∃ e : Equiv (buildIterStage A n (Nat.le_refl n)).alg.Carrier D.alg.Carrier,
        (∀ x, e x = f.fn x) ∧
        (∀ a, f.fn ((buildIterStage A n (Nat.le_refl n)).embed a) = D.embed a) ∧
        (∀ i : Fin n, f.fn ((buildIterStage A n (Nat.le_refl n)).partialOp i) = D.partialOp i) } := by
  let S := buildIterStage A n (Nat.le_refl n)
  let h := stageLiftHom D n (Nat.le_refl n)
  let e : Equiv S.alg.Carrier D.alg.Carrier := S.pbw.trans D.pbw.symm
  have heq : ∀ x : S.alg.Carrier, e x = h.val.fn x := by
    intro x
    have hstep : D.pbw.symm (S.pbw x) = h.val.fn (S.pbw.symm (S.pbw x)) := by
      refine Quot.inductionOn (S.pbw x) (fun p => ?_)
      rw [S.pbw_symm_eval p, D.pbw_symm_eval p, hom_evalIter h.val S.embed S.partialOp p]
      have hfun1 : (fun a => h.val.fn (S.embed a)) = D.embed := funext h.property.1
      have hfun2 : (fun i : Fin n => h.val.fn (S.partialOp i)) = D.partialOp :=
        funext (fun i => h.property.2 i)
      rw [hfun1, hfun2]
    exact hstep.trans (congrArg h.val.fn (S.pbw.left_inv x))
  exact ⟨h.val, e, heq, h.property.1, fun i => h.property.2 i⟩

private def isoInvHom {R S : KAlg K} (f : KAlgHom R S) (e : Equiv R.Carrier S.Carrier)
    (he : ∀ x, e x = f.fn x) : KAlgHom S R where
  fn := e.symm
  map_add := fun a b => by
    apply e.injective
    rw [e.apply_symm_apply, he, f.map_add, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
  map_mul := fun a b => by
    apply e.injective
    rw [e.apply_symm_apply, he, f.map_mul, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
  map_one := by
    apply e.injective
    rw [e.apply_symm_apply, he, f.map_one]
  map_smul := fun k a => by
    apply e.injective
    rw [e.apply_symm_apply, he, f.map_smul, ← he, e.apply_symm_apply]

private def conjDer {R S : KAlg K} (f : KAlgHom R S) (g : KAlgHom S R)
    (hfg : ∀ y, f.fn (g.fn y) = y) (δ : KDer R) : KDer S where
  fn := fun y => f.fn (δ.fn (g.fn y))
  map_add := fun a b => by rw [g.map_add, δ.map_add, f.map_add]
  map_smul := fun k a => by rw [g.map_smul, δ.map_smul, f.map_smul]
  map_mul := fun a b => by
    rw [g.map_mul, δ.map_mul, f.map_add, f.map_mul, f.map_mul, hfg a, hfg b]

-- Prove all 10 clauses of Part 3 for an arbitrary D : DiffOpAlg A
private theorem main_part3 (n : Nat) (A : SmoothEtaleAlg K n) (D : DiffOpAlg A) :
    ∃ c : Closed1Form A → KDer D.alg,
      (∀ ω f, (c ω).fn (D.embed f) = D.alg.zero) ∧
      (∀ ω i, (c ω).fn (D.partialOp i) = D.embed (ω.val i)) ∧
      (∀ ω₁ ω₂ ω₃ : Closed1Form A,
        (∀ i, ω₃.val i = A.alg.add (ω₁.val i) (ω₂.val i)) →
        ∀ Q, (c ω₃).fn Q = D.alg.add ((c ω₁).fn Q) ((c ω₂).fn Q)) ∧
      (∀ (k : K.Carrier) (ω₁ ω₂ : Closed1Form A),
        (∀ i, ω₂.val i = A.alg.smul k (ω₁.val i)) →
        ∀ Q, (c ω₂).fn Q = D.alg.smul k ((c ω₁).fn Q)) ∧
      (∀ (ω : Fin n → A.alg.Carrier) (δ : KDer D.alg),
        (∀ f, δ.fn (D.embed f) = D.alg.zero) →
        (∀ i, δ.fn (D.partialOp i) = D.embed (ω i)) →
        ∃ hcl : IsClosed1Form A ω, ∀ Q, δ.fn Q = (c ⟨ω, hcl⟩).fn Q) ∧
      (∀ Q : D.alg.Carrier,
        (∀ f : A.alg.Carrier, D.alg.comm Q (D.embed f) = D.alg.zero) →
        ∃ f : A.alg.Carrier, Q = D.embed f) ∧
      (∀ f : A.alg.Carrier, ∀ Q : D.alg.Carrier,
        (c ⟨fun i => (A.der i).fn f, fun i j => A.der_comm i j f⟩).fn Q =
          D.alg.comm (D.alg.neg (D.embed f)) Q) ∧
      (∀ ω : Closed1Form A, IsInnerDer D.alg (c ω) ↔ IsExact1Form A ω.val) ∧
      (∀ δ : KDer D.alg, ∃ (ω : Closed1Form A) (P : D.alg.Carrier),
        ∀ Q, δ.fn Q = D.alg.add ((c ω).fn Q) (D.alg.comm P Q)) ∧
      (∃ e : Equiv (HdR1 A) (HH1 D.alg),
        ∀ ω : Closed1Form A, e (Quot.mk (HdR1Rel A) ω) = Quot.mk (HH1Rel D.alg) (c ω)) := by
  let S := buildIterStage A n (Nat.le_refl n)
  let iso := diffOpIso D
  let φ : KAlgHom S.alg D.alg := iso.val
  rcases iso.property with ⟨eIso, heIso, hφ_emb, hφ_part⟩
  let ψ : KAlgHom D.alg S.alg := isoInvHom φ eIso heIso
  have hφψ : ∀ y, φ.fn (ψ.fn y) = y := fun y => by rw [← heIso]; exact eIso.apply_symm_apply y
  have hψφ : ∀ x, ψ.fn (φ.fn x) = x := fun x => by
    change eIso.symm (φ.fn x) = x
    rw [← heIso]; exact eIso.symm_apply_apply x
  have hψ_emb : ∀ a, ψ.fn (D.embed a) = S.embed a := fun a => by
    rw [← hφ_emb a, hψφ]
  have hψ_part : ∀ i : Fin n, ψ.fn (D.partialOp i) = S.partialOp i := fun i => by
    rw [← hφ_part i, hψφ]
  have hD_emb_inj : ∀ {a b : A.alg.Carrier}, D.embed a = D.embed b → a = b := fun {a b} h => by
    have h1 : S.embed a = S.embed b := by rw [← hψ_emb a, ← hψ_emb b, h]
    have h2 := congrArg S.constCoeff h1
    rw [S.constCoeff_embed, S.constCoeff_embed] at h2
    exact h2
  have hD_emb_zero : D.embed A.alg.zero = D.alg.zero := by
    rw [← hφ_emb, embed_zero S, hom_zero φ]
  have hD_emb_neg : ∀ a, D.embed (A.alg.neg a) = D.alg.neg (D.embed a) := fun a => by
    apply alg_neg_unique D.alg
    rw [← D.embed_add, A.alg.add_neg_cancel, hD_emb_zero]
  -- Define c : Closed1Form A → KDer D.alg
  let c : Closed1Form A → KDer D.alg := fun ω => conjDer φ ψ hφψ (S.cMap ω)
  have hc_emb : ∀ ω f, (c ω).fn (D.embed f) = D.alg.zero := fun ω f => by
    change φ.fn ((S.cMap ω).fn (ψ.fn (D.embed f))) = D.alg.zero
    rw [hψ_emb, S.cMap_embed, hom_zero φ]
  have hc_part : ∀ ω i, (c ω).fn (D.partialOp i) = D.embed (ω.val i) := fun ω i => by
    change φ.fn ((S.cMap ω).fn (ψ.fn (D.partialOp i))) = D.embed (ω.val i)
    rw [hψ_part, S.cMap_partial, hφ_emb]
  have hc_add : ∀ ω₁ ω₂ ω₃ : Closed1Form A,
      (∀ i, ω₃.val i = A.alg.add (ω₁.val i) (ω₂.val i)) →
      ∀ Q, (c ω₃).fn Q = D.alg.add ((c ω₁).fn Q) ((c ω₂).fn Q) := by
    intro ω₁ ω₂ ω₃ h3
    exact der_ext_diffOp D (c ω₃) (addDer D.alg (c ω₁) (c ω₂))
      (fun a => by
        change (c ω₃).fn (D.embed a) = D.alg.add ((c ω₁).fn (D.embed a)) ((c ω₂).fn (D.embed a))
        rw [hc_emb, hc_emb, hc_emb, D.alg.zero_add])
      (fun i => by
        change (c ω₃).fn (D.partialOp i) = D.alg.add ((c ω₁).fn (D.partialOp i)) ((c ω₂).fn (D.partialOp i))
        rw [hc_part, hc_part, hc_part, h3 i, D.embed_add])
  have hc_smul : ∀ (k : K.Carrier) (ω₁ ω₂ : Closed1Form A),
      (∀ i, ω₂.val i = A.alg.smul k (ω₁.val i)) →
      ∀ Q, (c ω₂).fn Q = D.alg.smul k ((c ω₁).fn Q) := by
    intro k ω₁ ω₂ h2
    let smulD : KDer D.alg :=
      { fn := fun Q => D.alg.smul k ((c ω₁).fn Q)
        map_add := fun a b => by rw [(c ω₁).map_add, D.alg.smul_add]
        map_smul := fun l a => by
          rw [(c ω₁).map_smul, ← D.alg.mul_smul, K.mul_comm, D.alg.mul_smul]
        map_mul := fun a b => by
          rw [(c ω₁).map_mul, D.alg.smul_add, D.alg.smul_mul_left, D.alg.smul_mul_right] }
    exact der_ext_diffOp D (c ω₂) smulD
      (fun a => by
        change (c ω₂).fn (D.embed a) = D.alg.smul k ((c ω₁).fn (D.embed a))
        rw [hc_emb, hc_emb, alg_smul_zero])
      (fun i => by
        change (c ω₂).fn (D.partialOp i) = D.alg.smul k ((c ω₁).fn (D.partialOp i))
        rw [hc_part, hc_part, h2 i, D.embed_smul])
  have hc_uniq : ∀ (ω : Fin n → A.alg.Carrier) (δ : KDer D.alg),
      (∀ f, δ.fn (D.embed f) = D.alg.zero) →
      (∀ i, δ.fn (D.partialOp i) = D.embed (ω i)) →
      ∃ hcl : IsClosed1Form A ω, ∀ Q, δ.fn Q = (c ⟨ω, hcl⟩).fn Q := by
    intro ω δ hde hdp
    have hcl : IsClosed1Form A ω := by
      intro i j
      have h0 := der_comm D.alg δ (D.partialOp i) (D.partialOp j)
      rw [D.comm_partial_partial, der_zero, hdp i, hdp j,
          comm_antisymm D.alg (D.embed (ω i)) (D.partialOp j),
          D.comm_partial_embed, D.comm_partial_embed, ← hD_emb_neg,
          ← D.embed_add] at h0
      have h1 : A.alg.add (A.alg.neg ((A.der j).fn (ω i))) ((A.der i).fn (ω j)) = A.alg.zero := by
        apply hD_emb_inj
        rw [hD_emb_zero]; exact h0.symm
      rw [A.alg.add_comm] at h1
      exact alg_eq_of_sub_eq_zero A.alg h1
    exact ⟨hcl, der_ext_diffOp D δ (c ⟨ω, hcl⟩)
      (fun a => by rw [hde a, hc_emb])
      (fun i => by rw [hdp i, hc_part])⟩
  have hcent : ∀ Q : D.alg.Carrier,
      (∀ f : A.alg.Carrier, D.alg.comm Q (D.embed f) = D.alg.zero) →
      ∃ f : A.alg.Carrier, Q = D.embed f := by
    intro Q hQ
    have hS : ∀ j : Fin n, S.alg.comm (ψ.fn Q) (S.embed (A.coord j)) = S.alg.zero := by
      intro j
      rw [← hψ_emb, ← hom_comm ψ, hQ (A.coord j), hom_zero ψ]
    have hSeq := S.centralizer (ψ.fn Q) hS
    refine ⟨S.constCoeff (ψ.fn Q), ?_⟩
    exact (hφψ Q).symm.trans ((congrArg φ.fn hSeq).trans (hφ_emb _))
  have hc_exact : ∀ f : A.alg.Carrier, ∀ Q : D.alg.Carrier,
      (c ⟨fun i => (A.der i).fn f, fun i j => A.der_comm i j f⟩).fn Q =
        D.alg.comm (D.alg.neg (D.embed f)) Q := by
    intro f
    exact der_ext_diffOp D (c ⟨fun i => (A.der i).fn f, fun i j => A.der_comm i j f⟩)
      (innerDer D.alg (D.alg.neg (D.embed f)))
      (fun a => by
        change (c _).fn (D.embed a) = D.alg.comm (D.alg.neg (D.embed f)) (D.embed a)
        rw [hc_emb, comm_neg_left]
        unfold KAlg.comm KAlg.sub
        rw [← D.embed_mul, ← D.embed_mul, A.mul_comm f a, D.alg.add_neg_cancel, alg_neg_zero])
      (fun i => by
        change (c _).fn (D.partialOp i) = D.alg.comm (D.alg.neg (D.embed f)) (D.partialOp i)
        rw [hc_part, comm_neg_left, comm_antisymm D.alg (D.embed f) (D.partialOp i),
            alg_neg_neg, D.comm_partial_embed])
  have hc_inner_iff : ∀ ω : Closed1Form A, IsInnerDer D.alg (c ω) ↔ IsExact1Form A ω.val := by
    intro ω
    constructor
    · rintro ⟨P, hP⟩
      have hcommP : ∀ f : A.alg.Carrier, D.alg.comm P (D.embed f) = D.alg.zero := by
        intro f
        rw [← hP (D.embed f), hc_emb]
      rcases hcent P hcommP with ⟨g, hg⟩
      refine ⟨A.alg.neg g, fun i => ?_⟩
      apply hD_emb_inj
      rw [← hc_part ω i, hP (D.partialOp i), hg,
          comm_antisymm D.alg (D.embed g) (D.partialOp i),
          D.comm_partial_embed, ← hD_emb_neg, ← der_neg A.alg (A.der i) g]
    · rintro ⟨f, hf⟩
      refine ⟨D.alg.neg (D.embed f), fun Q => ?_⟩
      have heq_ω : ω = ⟨fun i => (A.der i).fn f, fun i j => A.der_comm i j f⟩ :=
        Subtype.ext (funext hf)
      rw [heq_ω]
      exact hc_exact f Q
  -- Constructive surjectivity and extraction of (ω, P) from any δ : KDer D.alg
  let extractPair : (δ : KDer D.alg) →
      { p : Closed1Form A × D.alg.Carrier //
        ∀ Q, δ.fn Q = D.alg.add ((c p.1).fn Q) (D.alg.comm p.2 Q) } := fun δ => by
    let δ₀ : KDer S.alg := conjDer ψ φ hψφ δ
    let v : Fin n → S.alg.Carrier := fun i => δ₀.fn (S.embed (A.coord i))
    have hv : ∀ i j : Fin n,
        S.alg.comm (v i) (S.embed (A.coord j)) = S.alg.comm (v j) (S.embed (A.coord i)) := by
      intro i j
      have h0 := der_comm S.alg δ₀ (S.embed (A.coord i)) (S.embed (A.coord j))
      rw [embed_comm S, der_zero, comm_antisymm S.alg (S.embed (A.coord i)) (v j)] at h0
      exact alg_eq_of_sub_eq_zero S.alg h0.symm
    let P₀_res := S.killCoords v hv
    let P₀ : S.alg.Carrier := P₀_res.val
    let P : D.alg.Carrier := φ.fn P₀
    let δ' : KDer D.alg := subDer D.alg δ (innerDer D.alg P)
    have hδ'_coord : ∀ i : Fin n, δ'.fn (D.embed (A.coord i)) = D.alg.zero := by
      intro i
      change D.alg.sub (δ.fn (D.embed (A.coord i))) (D.alg.comm (φ.fn P₀) (D.embed (A.coord i))) = D.alg.zero
      rw [← hφ_emb (A.coord i), ← hom_comm φ, P₀_res.property i]
      change D.alg.sub (δ.fn (φ.fn (S.embed (A.coord i)))) (φ.fn (ψ.fn (δ.fn (φ.fn (S.embed (A.coord i)))))) = D.alg.zero
      rw [hφψ, alg_sub_self]
    have hδ'_emb : ∀ a : A.alg.Carrier, δ'.fn (D.embed a) = D.alg.zero :=
      A.etale_univ D.alg D.embed D.embed_add D.embed_mul D.embed_one D.embed_smul δ' hδ'_coord
    let ω_raw : Fin n → A.alg.Carrier := fun i => S.constCoeff (ψ.fn (δ'.fn (D.partialOp i)))
    have hδ'_part : ∀ i : Fin n, δ'.fn (D.partialOp i) = D.embed (ω_raw i) := by
      intro i
      have hcomm_i : ∀ j : Fin n, S.alg.comm (ψ.fn (δ'.fn (D.partialOp i))) (S.embed (A.coord j)) = S.alg.zero := by
        intro j
        rw [← hψ_emb, ← hom_comm ψ]
        have hd := der_comm D.alg δ' (D.partialOp i) (D.embed (A.coord j))
        rw [D.comm_partial_embed, hδ'_emb, hδ'_emb, comm_zero_right, alg_add_zero] at hd
        rw [← hd, hom_zero ψ]
      have hSeq := S.centralizer (ψ.fn (δ'.fn (D.partialOp i))) hcomm_i
      rw [← hφψ (δ'.fn (D.partialOp i)), hSeq, hφ_emb]
    have hcl : IsClosed1Form A ω_raw := (hc_uniq ω_raw δ' hδ'_emb hδ'_part).1
    have hδ'_eq : ∀ Q, δ'.fn Q = (c ⟨ω_raw, hcl⟩).fn Q := (hc_uniq ω_raw δ' hδ'_emb hδ'_part).2
    refine ⟨(⟨ω_raw, hcl⟩, P), fun Q => ?_⟩
    have hq := hδ'_eq Q
    change D.alg.sub (δ.fn Q) (D.alg.comm P Q) = (c ⟨ω_raw, hcl⟩).fn Q at hq
    rw [← hq, alg_sub_add_cancel]
  have hsurj : ∀ δ : KDer D.alg, ∃ (ω : Closed1Form A) (P : D.alg.Carrier),
      ∀ Q, δ.fn Q = D.alg.add ((c ω).fn Q) (D.alg.comm P Q) := fun δ =>
    let res := extractPair δ
    ⟨res.val.1, res.val.2, res.property⟩
  -- Constructive Equiv (HdR1 A) (HH1 D.alg)
  have hto_well : ∀ {ω₁ ω₂ : Closed1Form A}, HdR1Rel A ω₁ ω₂ →
      Quot.mk (HH1Rel D.alg) (c ω₁) = Quot.mk (HH1Rel D.alg) (c ω₂) := by
    intro ω₁ ω₂ ⟨f, hf⟩
    apply Quot.sound
    refine ⟨D.alg.neg (D.embed f), fun Q => ?_⟩
    let df : Closed1Form A := ⟨fun i => (A.der i).fn f, fun i j => A.der_comm i j f⟩
    have hsum : ∀ i, ω₁.val i = A.alg.add (ω₂.val i) (df.val i) := by
      intro i
      change ω₁.val i = A.alg.add (ω₂.val i) ((A.der i).fn f)
      rw [← hf i, A.alg.add_comm, alg_sub_add_cancel]
    have hadd := hc_add ω₂ df ω₁ hsum Q
    rw [hadd, D.alg.add_comm, alg_add_sub_cancel]
    exact hc_exact f Q
  have hinv_well : ∀ {δ₁ δ₂ : KDer D.alg}, HH1Rel D.alg δ₁ δ₂ →
      Quot.mk (HdR1Rel A) (extractPair δ₁).val.1 = Quot.mk (HdR1Rel A) (extractPair δ₂).val.1 := by
    intro δ₁ δ₂ ⟨R, hR⟩
    let r1 := extractPair δ₁
    let r2 := extractPair δ₂
    let ωdiff : Closed1Form A :=
      ⟨fun i => A.alg.sub (r1.val.1.val i) (r2.val.1.val i), fun i j => by
        rw [der_sub, der_sub, r1.val.1.property i j, r2.val.1.property i j]⟩
    have hsum : ∀ i, r1.val.1.val i = A.alg.add (r2.val.1.val i) (ωdiff.val i) := by
      intro i
      change r1.val.1.val i = A.alg.add (r2.val.1.val i) (A.alg.sub (r1.val.1.val i) (r2.val.1.val i))
      rw [A.alg.add_comm, alg_sub_add_cancel]
    have hinner : IsInnerDer D.alg (c ωdiff) := by
      refine ⟨D.alg.sub (D.alg.add R r2.val.2) r1.val.2, fun Q => ?_⟩
      have h1 := r1.property Q
      have h2 := r2.property Q
      have h3 := hR Q
      have h4 := hc_add r2.val.1 ωdiff r1.val.1 hsum Q
      have hc_diff : (c ωdiff).fn Q = D.alg.sub ((c r1.val.1).fn Q) ((c r2.val.1).fn Q) := by
        rw [h4, D.alg.add_comm, alg_add_sub_cancel]
      rw [hc_diff, comm_sub_left, comm_add_left]
      rw [← h3, h1, h2]
      -- Goal: (c r1 - c r2) = (((c r1 + [P1, Q]) - (c r2 + [P2, Q])) + [P2, Q]) - [P1, Q]
      have hsub1 : D.alg.sub (D.alg.add ((c r1.val.1).fn Q) (D.alg.comm r1.val.2 Q))
          (D.alg.add ((c r2.val.1).fn Q) (D.alg.comm r2.val.2 Q)) =
          D.alg.add (D.alg.sub ((c r1.val.1).fn Q) ((c r2.val.1).fn Q))
            (D.alg.sub (D.alg.comm r1.val.2 Q) (D.alg.comm r2.val.2 Q)) :=
        (alg_sub_add_sub D.alg _ _ _ _).symm
      rw [hsub1, D.alg.add_assoc, alg_sub_add_cancel, alg_add_sub_cancel]
    rcases (hc_inner_iff ωdiff).1 hinner with ⟨f, hf⟩
    exact Quot.sound ⟨f, hf⟩
  let eEquiv : Equiv (HdR1 A) (HH1 D.alg) :=
    { toFun := Quot.lift (fun ω => Quot.mk (HH1Rel D.alg) (c ω)) (fun _ _ h => hto_well h)
      invFun := Quot.lift (fun δ => Quot.mk (HdR1Rel A) (extractPair δ).val.1) (fun _ _ h => hinv_well h)
      left_inv := fun x => Quot.inductionOn x (fun ω => by
        let r := extractPair (c ω)
        let ωdiff : Closed1Form A :=
          ⟨fun i => A.alg.sub (r.val.1.val i) (ω.val i), fun i j => by
            rw [der_sub, der_sub, r.val.1.property i j, ω.property i j]⟩
        have hsum : ∀ i, r.val.1.val i = A.alg.add (ω.val i) (ωdiff.val i) := by
          intro i
          change r.val.1.val i = A.alg.add (ω.val i) (A.alg.sub (r.val.1.val i) (ω.val i))
          rw [A.alg.add_comm, alg_sub_add_cancel]
        have hinner : IsInnerDer D.alg (c ωdiff) := by
          refine ⟨D.alg.neg r.val.2, fun Q => ?_⟩
          have h1 := r.property Q
          have h2 := hc_add ω ωdiff r.val.1 hsum Q
          have hc_diff : (c ωdiff).fn Q = D.alg.sub ((c r.val.1).fn Q) ((c ω).fn Q) := by
            rw [h2, D.alg.add_comm, alg_add_sub_cancel]
          rw [hc_diff, comm_neg_left]
          -- From h1: c ω = c r1 + [P, Q], so c r1 - c ω = -[P, Q]
          rw [h1]
          unfold KAlg.sub
          rw [alg_neg_add, D.alg.add_comm (D.alg.neg ((c r.val.1).fn Q)), ← D.alg.add_assoc,
              D.alg.add_comm ((c r.val.1).fn Q), D.alg.add_assoc, D.alg.add_neg_cancel, alg_add_zero]
        rcases (hc_inner_iff ωdiff).1 hinner with ⟨f, hf⟩
        exact Quot.sound ⟨f, hf⟩)
      right_inv := fun y => Quot.inductionOn y (fun δ => by
        let r := extractPair δ
        apply Quot.sound
        refine ⟨D.alg.neg r.val.2, fun Q => ?_⟩
        rw [r.property Q, comm_neg_left]
        unfold KAlg.sub
        rw [alg_neg_add, D.alg.add_comm (D.alg.neg ((c r.val.1).fn Q)), ← D.alg.add_assoc,
            D.alg.add_comm ((c r.val.1).fn Q), D.alg.add_assoc, D.alg.add_neg_cancel, alg_add_zero]) }
  exact ⟨c, hc_emb, hc_part, hc_add, hc_smul, hc_uniq, hcent, hc_exact, hc_inner_iff, hsurj, eEquiv, fun _ => rfl⟩

end MainTheorem

-- ============================================================================
-- Section 5: Nontrivial Constructive Characteristic-Zero Base Ring (Q)
-- ============================================================================

section RatBase

private def qDen (n : Nat) : Int := (n : Int) + 1

private def qMulDen (m n : Nat) : Nat := m * n + m + n

private theorem qDen_mul (m n : Nat) : qDen (qMulDen m n) = qDen m * qDen n := by
  unfold qDen qMulDen
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private theorem qMulDen_comm (m n : Nat) : qMulDen m n = qMulDen n m := by
  unfold qMulDen
  rw [Nat.mul_comm m n]
  omega

private theorem qMulDen_assoc (l m n : Nat) :
    qMulDen (qMulDen l m) n = qMulDen l (qMulDen m n) := by
  unfold qMulDen
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
  omega

private theorem qMulDen_zero_left (n : Nat) : qMulDen 0 n = n := by
  unfold qMulDen
  omega

private theorem int_mul4 (p q r s : Int) : p * q * (r * s) = (p * r) * (q * s) := by
  rw [Int.mul_assoc, ← Int.mul_assoc q r s, Int.mul_comm q r, Int.mul_assoc r q s, ← Int.mul_assoc]

private theorem int_mul4_swap (p q r s : Int) : p * q * (r * s) = (p * s) * (q * r) := by
  rw [Int.mul_comm r s, int_mul4]

private theorem int_distrib_t1 (a b da db dc : Int) :
    (a * (b * dc)) * ((da * db) * (da * dc)) = (a * b * (da * dc)) * (da * (db * dc)) := by
  have h1 : (a * (b * dc)) * ((da * db) * (da * dc)) =
      (a * b) * (dc * ((da * db) * (da * dc))) := by
    rw [← Int.mul_assoc a b dc, Int.mul_assoc (a * b)]
  have h2 : (a * b * (da * dc)) * (da * (db * dc)) =
      (a * b) * ((da * dc) * (da * (db * dc))) := by
    rw [Int.mul_assoc (a * b)]
  rw [h1, h2]
  congr 1
  rw [Int.mul_comm (da * db) (da * dc), ← Int.mul_assoc dc (da * dc),
      Int.mul_comm dc (da * dc), Int.mul_assoc (da * dc)]
  congr 1
  rw [Int.mul_comm dc (da * db), Int.mul_assoc]

private theorem int_distrib_t2 (a c da db dc : Int) :
    (a * (c * db)) * ((da * db) * (da * dc)) = (a * c * (da * db)) * (da * (db * dc)) := by
  have h1 : (a * (c * db)) * ((da * db) * (da * dc)) =
      (a * c) * (db * ((da * db) * (da * dc))) := by
    rw [← Int.mul_assoc a c db, Int.mul_assoc (a * c)]
  have h2 : (a * c * (da * db)) * (da * (db * dc)) =
      (a * c) * ((da * db) * (da * (db * dc))) := by
    rw [Int.mul_assoc (a * c)]
  rw [h1, h2]
  congr 1
  rw [Int.mul_comm db, Int.mul_assoc (da * db), Int.mul_assoc da dc db, Int.mul_comm dc db]

private def qRel (a b : Int × Nat) : Prop :=
  a.1 * qDen b.2 = b.1 * qDen a.2

private abbrev QFrac : Type := Quot qRel

private def qAdd : QFrac → QFrac → QFrac :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk qRel (a.1 * qDen b.2 + b.1 * qDen a.2, qMulDen a.2 b.2))
      (fun b₁ b₂ hb => Quot.sound (by
        change (a.1 * qDen b₁.2 + b₁.1 * qDen a.2) * qDen (qMulDen a.2 b₂.2) =
          (a.1 * qDen b₂.2 + b₂.1 * qDen a.2) * qDen (qMulDen a.2 b₁.2)
        rw [qDen_mul, qDen_mul, Int.add_mul, Int.add_mul]
        congr 1
        · rw [int_mul4 a.1 (qDen b₁.2) (qDen a.2) (qDen b₂.2),
              int_mul4 a.1 (qDen b₂.2) (qDen a.2) (qDen b₁.2),
              Int.mul_comm (qDen b₁.2) (qDen b₂.2)]
        · have hb' : b₁.1 * qDen b₂.2 = b₂.1 * qDen b₁.2 := hb
          rw [int_mul4_swap b₁.1 (qDen a.2) (qDen a.2) (qDen b₂.2),
              int_mul4_swap b₂.1 (qDen a.2) (qDen a.2) (qDen b₁.2), hb'])))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y (fun b => Quot.sound (by
      change (a₁.1 * qDen b.2 + b.1 * qDen a₁.2) * qDen (qMulDen a₂.2 b.2) =
        (a₂.1 * qDen b.2 + b.1 * qDen a₂.2) * qDen (qMulDen a₁.2 b.2)
      rw [qDen_mul, qDen_mul, Int.add_mul, Int.add_mul]
      congr 1
      · have ha' : a₁.1 * qDen a₂.2 = a₂.1 * qDen a₁.2 := ha
        rw [int_mul4 a₁.1 (qDen b.2) (qDen a₂.2) (qDen b.2),
            int_mul4 a₂.1 (qDen b.2) (qDen a₁.2) (qDen b.2), ha']
      · rw [int_mul4_swap b.1 (qDen a₁.2) (qDen a₂.2) (qDen b.2),
            int_mul4_swap b.1 (qDen a₂.2) (qDen a₁.2) (qDen b.2),
            Int.mul_comm (qDen a₁.2) (qDen a₂.2)])))

private def qNeg : QFrac → QFrac :=
  Quot.lift (fun a => Quot.mk qRel (-a.1, a.2))
    (fun _ _ ha => Quot.sound (by
      change (-_) * _ = (-_) * _
      rw [Int.neg_mul, Int.neg_mul, ha]))

private def qMul : QFrac → QFrac → QFrac :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk qRel (a.1 * b.1, qMulDen a.2 b.2))
      (fun b₁ b₂ hb => Quot.sound (by
        change (a.1 * b₁.1) * qDen (qMulDen a.2 b₂.2) =
          (a.1 * b₂.1) * qDen (qMulDen a.2 b₁.2)
        have hb' : b₁.1 * qDen b₂.2 = b₂.1 * qDen b₁.2 := hb
        rw [qDen_mul, qDen_mul,
            int_mul4 a.1 b₁.1 (qDen a.2) (qDen b₂.2),
            int_mul4 a.1 b₂.1 (qDen a.2) (qDen b₁.2), hb'])))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y (fun b => Quot.sound (by
      change (a₁.1 * b.1) * qDen (qMulDen a₂.2 b.2) =
        (a₂.1 * b.1) * qDen (qMulDen a₁.2 b.2)
      have ha' : a₁.1 * qDen a₂.2 = a₂.1 * qDen a₁.2 := ha
      rw [qDen_mul, qDen_mul,
          int_mul4 a₁.1 b.1 (qDen a₂.2) (qDen b.2),
          int_mul4 a₂.1 b.1 (qDen a₁.2) (qDen b.2), ha'])))

private theorem q_natCastRaw_eq (m : Nat) :
    natCastRaw (Quot.mk qRel (0, 0)) (Quot.mk qRel (1, 0)) qAdd m = Quot.mk qRel (m, 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [natCastRaw]
      rw [ih]
      apply Quot.sound
      change ((m : Int) * qDen 0 + 1 * qDen 0) * qDen 0 = ((m + 1 : Nat) : Int) * qDen (qMulDen 0 0)
      unfold qDen qMulDen
      omega

private def ratRing : CharZeroCommRing where
  Carrier := QFrac
  zero := Quot.mk qRel (0, 0)
  one := Quot.mk qRel (1, 0)
  add := qAdd
  neg := qNeg
  mul := qMul
  invNat := fun m => Quot.mk qRel (1, m)
  add_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change ((a.1 * qDen b.2 + b.1 * qDen a.2) * qDen c.2 + c.1 * qDen (qMulDen a.2 b.2)) *
          qDen (qMulDen a.2 (qMulDen b.2 c.2)) =
        (a.1 * qDen (qMulDen b.2 c.2) + (b.1 * qDen c.2 + c.1 * qDen b.2) * qDen a.2) *
          qDen (qMulDen (qMulDen a.2 b.2) c.2)
      rw [qMulDen_assoc]
      congr 1
      rw [qDen_mul, qDen_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
      congr 1
      · rw [Int.mul_assoc]
      · congr 1
        · rw [Int.mul_assoc, Int.mul_comm (qDen a.2) (qDen c.2), ← Int.mul_assoc]
        · rw [Int.mul_assoc, Int.mul_comm (qDen a.2) (qDen b.2), ← Int.mul_assoc])
  add_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change (a.1 * qDen b.2 + b.1 * qDen a.2) * qDen (qMulDen b.2 a.2) =
        (b.1 * qDen a.2 + a.1 * qDen b.2) * qDen (qMulDen a.2 b.2)
      rw [Int.add_comm, qMulDen_comm b.2 a.2])
  zero_add := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change (0 * qDen a.2 + a.1 * qDen 0) * qDen a.2 = a.1 * qDen (qMulDen 0 a.2)
      rw [qMulDen_zero_left, Int.zero_mul, Int.zero_add]
      have h0 : qDen 0 = 1 := rfl
      rw [h0, Int.mul_one])
  add_neg_cancel := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change (a.1 * qDen a.2 + (-a.1) * qDen a.2) * qDen 0 = 0 * qDen (qMulDen a.2 a.2)
      rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul])
  mul_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change (a.1 * b.1 * c.1) * qDen (qMulDen a.2 (qMulDen b.2 c.2)) =
        (a.1 * (b.1 * c.1)) * qDen (qMulDen (qMulDen a.2 b.2) c.2)
      rw [Int.mul_assoc a.1 b.1 c.1, qMulDen_assoc])
  mul_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change (a.1 * b.1) * qDen (qMulDen b.2 a.2) = (b.1 * a.1) * qDen (qMulDen a.2 b.2)
      rw [Int.mul_comm a.1 b.1, qMulDen_comm b.2 a.2])
  one_mul := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change (1 * a.1) * qDen a.2 = a.1 * qDen (qMulDen 0 a.2)
      rw [Int.one_mul, qMulDen_zero_left])
  left_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change (a.1 * (b.1 * qDen c.2 + c.1 * qDen b.2)) *
          qDen (qMulDen (qMulDen a.2 b.2) (qMulDen a.2 c.2)) =
        (a.1 * b.1 * qDen (qMulDen a.2 c.2) + a.1 * c.1 * qDen (qMulDen a.2 b.2)) *
          qDen (qMulDen a.2 (qMulDen b.2 c.2))
      rw [qDen_mul, qDen_mul, qDen_mul, qDen_mul, qDen_mul,
          Int.mul_add, Int.add_mul, Int.add_mul]
      congr 1
      · exact int_distrib_t1 a.1 b.1 (qDen a.2) (qDen b.2) (qDen c.2)
      · exact int_distrib_t2 a.1 c.1 (qDen a.2) (qDen b.2) (qDen c.2))
  mul_invNat := fun m => by
    rw [q_natCastRaw_eq (m + 1)]
    apply Quot.sound
    change (((m + 1 : Nat) : Int) * 1) * qDen 0 = (1 : Int) * qDen (qMulDen 0 m)
    rw [qMulDen_zero_left, Int.mul_one, Int.one_mul]
    unfold qDen
    omega

private theorem ratRing_one_ne_zero : ratRing.one ≠ ratRing.zero := by
  intro h
  let hfn : QFrac → Prop :=
    Quot.lift (fun a => a.1 = 0) (fun a b hab => propext ⟨
      fun ha => by
        have h0 : b.1 * qDen a.2 = 0 := by rw [← hab, ha, Int.zero_mul]
        have hpos : qDen a.2 ≠ 0 := by unfold qDen; omega
        exact (Int.mul_eq_zero.mp h0).resolve_right hpos,
      fun hb => by
        have h0 : a.1 * qDen b.2 = 0 := by rw [hab, hb, Int.zero_mul]
        have hpos : qDen b.2 ≠ 0 := by unfold qDen; omega
        exact (Int.mul_eq_zero.mp h0).resolve_right hpos⟩)
  have h1 : hfn ratRing.one = hfn ratRing.zero := congrArg hfn h
  have h2 : (1 : Int) = 0 := by
    change hfn ratRing.one
    rw [h1]
    exact (rfl : (0 : Int) = 0)
  exact absurd h2 (by decide)

end RatBase

-- ============================================================================
-- Section 6: Concrete Non-Degenerate Witnesses (A^1, A^2, G_m) over any K
-- ============================================================================

section Witnesses

variable (K : CharZeroCommRing)

-- K as a K-algebra over itself
private abbrev baseAlg : KAlg K where
  Carrier := K.Carrier
  zero := K.zero
  one := K.one
  add := K.add
  neg := K.neg
  mul := K.mul
  smul := K.mul
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_neg_cancel := K.add_neg_cancel
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := cr_mul_one
  left_distrib := K.left_distrib
  right_distrib := cr_right_distrib
  smul_add := K.left_distrib
  add_smul := cr_right_distrib
  mul_smul := K.mul_assoc
  one_smul := K.one_mul
  smul_mul_left := K.mul_assoc
  smul_mul_right := fun k a b => by
    rw [← K.mul_assoc, K.mul_comm a k, K.mul_assoc]

-- General commutativity of oreAlg R (zeroDer R) when R is commutative
private theorem oreAlg_zeroDer_comm {K : CharZeroCommRing} (R : KAlg K)
    (hcomm : ∀ a b : R.Carrier, R.mul a b = R.mul b a)
    (x y : (oreAlg R (zeroDer R)).Carrier) :
    (oreAlg R (zeroDer R)).mul x y = (oreAlg R (zeroDer R)).mul y x := by
  let R1 := oreAlg R (zeroDer R)
  have hct : ∀ r : R.Carrier, R1.mul (oreT R) (oreC R r) = R1.mul (oreC R r) (oreT R) := by
    intro r
    have h0 : R1.comm (oreT R) (oreC R r) = R1.zero := by
      rw [ore_comm_T_C]
      exact oreExt_sound R (fun k => by cases k <;> rfl)
    exact alg_eq_of_sub_eq_zero R1 h0
  have htx : ∀ z : R1.Carrier, R1.mul (oreT R) z = R1.mul z (oreT R) := by
    intro z
    refine Quot.inductionOn z (fun q => ?_)
    induction q with
    | nil =>
        change R1.mul (oreT R) R1.zero = R1.mul R1.zero (oreT R)
        rw [alg_mul_zero, alg_zero_mul]
    | cons b q ih =>
        have hdecomp : (Quot.mk (listEq R) (b :: q) : R1.Carrier) =
            R1.add (oreC R b) (R1.mul (Quot.mk (listEq R) q) (oreT R)) := by
          rw [← evalPolyList_oreAlg R (zeroDer R) (b :: q)]
          simp only [evalPolyList]
          rw [evalPolyList_oreAlg R (zeroDer R) q]
        rw [hdecomp, R1.left_distrib, R1.right_distrib, hct b, ← R1.mul_assoc, ih, R1.mul_assoc]
  have hcx : ∀ (a : R.Carrier) (z : R1.Carrier), R1.mul (oreC R a) z = R1.mul z (oreC R a) := by
    intro a z
    refine Quot.inductionOn z (fun q => ?_)
    induction q with
    | nil =>
        change R1.mul (oreC R a) R1.zero = R1.mul R1.zero (oreC R a)
        rw [alg_mul_zero, alg_zero_mul]
    | cons b q ih =>
        have hdecomp : (Quot.mk (listEq R) (b :: q) : R1.Carrier) =
            R1.add (oreC R b) (R1.mul (Quot.mk (listEq R) q) (oreT R)) := by
          rw [← evalPolyList_oreAlg R (zeroDer R) (b :: q)]
          simp only [evalPolyList]
          rw [evalPolyList_oreAlg R (zeroDer R) q]
        rw [hdecomp, R1.left_distrib, R1.right_distrib,
            ← oreC_mul R (zeroDer R), ← oreC_mul R (zeroDer R), hcomm a b,
            ← R1.mul_assoc, ih, R1.mul_assoc, ← hct a, ← R1.mul_assoc]
  refine Quot.inductionOn x (fun p => ?_)
  induction p with
  | nil =>
      change R1.mul R1.zero y = R1.mul y R1.zero
      rw [alg_zero_mul, alg_mul_zero]
  | cons a p ih =>
      have hdecomp : (Quot.mk (listEq R) (a :: p) : R1.Carrier) =
          R1.add (oreC R a) (R1.mul (Quot.mk (listEq R) p) (oreT R)) := by
        rw [← evalPolyList_oreAlg R (zeroDer R) (a :: p)]
        simp only [evalPolyList]
        rw [evalPolyList_oreAlg R (zeroDer R) p]
      rw [hdecomp, R1.right_distrib, R1.left_distrib, hcx a y,
          R1.mul_assoc, htx y, ← R1.mul_assoc, ih, R1.mul_assoc]

-- Helper: derivation vanishing on oreAlg R (zeroDer R) when it vanishes on R and on oreT R
private theorem oreAlg_der_vanish {K : CharZeroCommRing} (R : KAlg K) (d : KDer R)
    (S : KAlg K) (ι : (oreAlg R d).Carrier → S.Carrier)
    (hadd : ∀ a b, ι ((oreAlg R d).add a b) = S.add (ι a) (ι b))
    (hmul : ∀ a b, ι ((oreAlg R d).mul a b) = S.mul (ι a) (ι b))
    (δ : KDer S)
    (hR : ∀ r : R.Carrier, δ.fn (ι (oreC R r)) = S.zero)
    (hT : δ.fn (ι (oreT R)) = S.zero) :
    ∀ x : (oreAlg R d).Carrier, δ.fn (ι x) = S.zero := by
  intro x
  refine Quot.inductionOn x (fun p => ?_)
  induction p with
  | nil =>
      have h0 : ι (oreAlg R d).zero = S.zero := by
        have h := hadd (oreAlg R d).zero (oreAlg R d).zero
        rw [(oreAlg R d).zero_add] at h
        have h2 : S.add (ι (oreAlg R d).zero) (ι (oreAlg R d).zero) = S.add (ι (oreAlg R d).zero) S.zero := by
          rw [← h, alg_add_zero]
        exact alg_add_left_cancel S h2
      change δ.fn (ι (oreAlg R d).zero) = S.zero
      rw [h0, der_zero]
  | cons a p ih =>
      have hdecomp : (Quot.mk (listEq R) (a :: p) : (oreAlg R d).Carrier) =
          (oreAlg R d).add (oreC R a) ((oreAlg R d).mul (Quot.mk (listEq R) p) (oreT R)) := by
        rw [← evalPolyList_oreAlg R d (a :: p)]
        simp only [evalPolyList]
        rw [evalPolyList_oreAlg R d p]
      rw [hdecomp, hadd, hmul, δ.map_add, δ.map_mul, hR a, ih, hT,
          alg_zero_mul, alg_mul_zero, S.zero_add, S.zero_add]

-- Standard polynomial derivative d/dt on oreAlg R (zeroDer R)
private def polyDer {K : CharZeroCommRing} (R : KAlg K) : KDer (oreAlg R (zeroDer R)) :=
  oreDer R (zeroDer R) (zeroDer R) R.one (fun r => by
    change R.add (R.comm R.one r) R.zero = R.zero
    rw [alg_add_zero]
    unfold KAlg.comm KAlg.sub
    rw [R.one_mul, R.mul_one, R.add_neg_cancel])

private theorem polyDer_coeff {K : CharZeroCommRing} (R : KAlg K)
    (q : (oreAlg R (zeroDer R)).Carrier) (k : Nat) :
    oreCoeff R ((polyDer R).fn q) k = natSmul R (k + 1) (oreCoeff R q (k + 1)) := by
  refine Quot.inductionOn q (fun p => ?_)
  induction p generalizing k with
  | nil =>
      change ([] : List R.Carrier).getD k R.zero = natSmul R (k + 1) (([] : List R.Carrier).getD (k + 1) R.zero)
      rw [getD_nil, getD_nil]
      exact (alg_smul_zero R _).symm
  | cons a p ih =>
      have hmul1 : ∀ (u : List R.Carrier) (j : Nat),
          (oreMulList R (zeroDer R) u [R.one]).getD j R.zero = u.getD j R.zero := by
        intro u
        induction u with
        | nil => intro j; rfl
        | cons b u ihu =>
            intro j
            change (oreAddList R (oreScaleLeft R b [R.one]) (oreMulList R (zeroDer R) u (oreMulTLeft R (zeroDer R) [R.one]))).getD j R.zero = _
            have hmt : listEq R (oreMulTLeft R (zeroDer R) [R.one]) [R.zero, R.one] := by
              intro i
              cases i with
              | zero => rw [getD_oreMulTLeft_zero]; rfl
              | succ i =>
                  cases i with
                  | zero =>
                      rw [getD_oreMulTLeft_succ, getD_cons_succ, getD_nil, getD_cons_zero]
                      change R.add R.zero R.one = R.one
                      exact R.zero_add R.one
                  | succ i =>
                      rw [getD_oreMulTLeft_succ, getD_cons_succ, getD_cons_succ, getD_nil]
                      change R.add R.zero R.zero = R.zero
                      exact R.zero_add R.zero
            rw [getD_oreAddList, getD_oreScaleLeft,
                oreMulList_congr_right R (zeroDer R) u hmt j,
                oreMulList_t_right R (zeroDer R) u j]
            cases j with
            | zero => rw [getD_cons_zero, R.mul_one, getD_cons_zero, alg_add_zero, getD_cons_zero]
            | succ j => rw [getD_cons_succ, getD_nil, alg_mul_zero, R.zero_add, getD_cons_succ, getD_cons_succ]
      change (oreAddList R (R.zero :: oreDerList R (zeroDer R) (zeroDer R) R.one p)
        (oreMulList R (zeroDer R) p [R.one])).getD k R.zero = _
      rw [getD_oreAddList, hmul1 p k]
      cases k with
      | zero =>
          rw [getD_cons_zero, R.zero_add, natSmul_succ, natSmul_zero, R.zero_add]; rfl
      | succ k =>
          rw [getD_cons_succ]
          change R.add (oreCoeff R ((polyDer R).fn (Quot.mk (listEq R) p)) k) (oreCoeff R (Quot.mk (listEq R) p) (k + 1)) =
            natSmul R (k + 1 + 1) (oreCoeff R (Quot.mk (listEq R) (a :: p)) (k + 1 + 1))
          rw [ih k, ← natSmul_succ]; rfl

private theorem polyDer_oreT {K : CharZeroCommRing} (R : KAlg K) :
    (polyDer R).fn (oreT R) = (oreAlg R (zeroDer R)).one :=
  oreDer_oreT R (zeroDer R) (zeroDer R) R.one _

private theorem polyDer_intShift {K : CharZeroCommRing} (R : KAlg K)
    (q : (oreAlg R (zeroDer R)).Carrier) :
    (polyDer R).fn (oreIntShift R q) = q := by
  refine (oreExt_eq_iff R (x := (polyDer R).fn (oreIntShift R q)) (y := q)).2 (fun k => ?_)
  rw [polyDer_coeff R (oreIntShift R q) k]
  refine Quot.inductionOn q (fun p => ?_)
  change natSmul R (k + 1) ((R.zero :: mapIdxShift R 0 p).getD (k + 1) R.zero) = p.getD k R.zero
  rw [getD_cons_succ, getD_mapIdxShift, Nat.zero_add, natSmul_invNat]

-- Witness 1: A^1 = Spec K[x]
private abbrev poly1Alg : KAlg K := oreAlg (baseAlg K) (zeroDer (baseAlg K))

private abbrev poly1Smooth : SmoothEtaleAlg K 1 where
  alg := poly1Alg K
  mul_comm := oreAlg_zeroDer_comm (baseAlg K) K.mul_comm
  coord := fun _ => oreT (baseAlg K)
  der := fun _ => polyDer (baseAlg K)
  der_coord := fun i j => by
    have hij : i = j := Subsingleton.elim i j
    rw [if_pos hij]
    exact oreDer_oreT (baseAlg K) (zeroDer (baseAlg K)) (zeroDer (baseAlg K)) K.one _
  der_comm := fun _ _ _ => rfl
  etale_univ := fun S ι hadd hmul hone hsmul δ hcoord =>
    oreAlg_der_vanish (baseAlg K) (zeroDer (baseAlg K)) S ι hadd hmul δ
      (fun r => by
        have h1 : oreC (baseAlg K) r = (poly1Alg K).smul r (poly1Alg K).one := by
          rw [← oreC_one (baseAlg K) (zeroDer (baseAlg K)), ← oreC_smul (baseAlg K) (zeroDer (baseAlg K))]
          exact congrArg (oreC (baseAlg K)) (cr_mul_one r).symm
        rw [h1, hsmul, hone, δ.map_smul, der_one, alg_smul_zero])
      (hcoord ⟨0, Nat.zero_lt_one⟩)

private theorem poly1_all_exact (ω : Closed1Form (poly1Smooth K)) :
    IsExact1Form (poly1Smooth K) ω.val := by
  refine ⟨oreIntShift (baseAlg K) (ω.val ⟨0, Nat.zero_lt_one⟩), fun i => ?_⟩
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim i _
  rw [hi]
  exact (polyDer_intShift (baseAlg K) (ω.val ⟨0, Nat.zero_lt_one⟩)).symm

private theorem poly1_all_inner (D : DiffOpAlg (poly1Smooth K)) (δ : KDer D.alg) :
    IsInnerDer D.alg δ := by
  rcases main_part3 1 (poly1Smooth K) D with ⟨c, _, _, _, _, _, _, _, hc_inner, hsurj, _⟩
  rcases hsurj δ with ⟨ω, P, hδ⟩
  rcases (hc_inner ω).2 (poly1_all_exact K ω) with ⟨Q, hQ⟩
  refine ⟨D.alg.add Q P, fun x => ?_⟩
  rw [hδ x, hQ x, comm_add_left]

-- Witness 2: A^2 = Spec K[x, y]
private abbrev poly2Alg : KAlg K := oreAlg (poly1Alg K) (zeroDer (poly1Alg K))

private def poly2Dx : KDer (poly2Alg K) :=
  liftDer (poly1Alg K) (zeroDer (poly1Alg K)) (polyDer (baseAlg K)) (fun _ => by
    change (polyDer (baseAlg K)).fn (poly1Alg K).zero = (poly1Alg K).zero
    exact der_zero _ _)

private def poly2Dy : KDer (poly2Alg K) := polyDer (poly1Alg K)

private def poly2Smooth : SmoothEtaleAlg K 2 where
  alg := poly2Alg K
  mul_comm := oreAlg_zeroDer_comm (poly1Alg K) (poly1Smooth K).mul_comm
  coord := fun i => match i.val with
    | 0 => oreC (poly1Alg K) (oreT (baseAlg K))
    | _ => oreT (poly1Alg K)
  der := fun i => match i.val with
    | 0 => poly2Dx K
    | _ => poly2Dy K
  der_coord := fun i j => by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
        rw [if_pos rfl]
        change (poly2Dx K).fn (oreC (poly1Alg K) (oreT (baseAlg K))) = (poly2Alg K).one
        rw [poly2Dx, liftDer_oreC, polyDer_oreT, oreC_one]
    | 0, 1 =>
        rw [if_neg (fun h => Nat.noConfusion (congrArg Fin.val h))]
        change (poly2Dx K).fn (oreT (poly1Alg K)) = (poly2Alg K).zero
        exact liftDer_oreT (poly1Alg K) (zeroDer (poly1Alg K)) (polyDer (baseAlg K)) _
    | 1, 0 =>
        rw [if_neg (fun h => Nat.noConfusion (congrArg Fin.val h))]
        change (poly2Dy K).fn (oreC (poly1Alg K) (oreT (baseAlg K))) = (poly2Alg K).zero
        rw [poly2Dy, polyDer, oreDer_oreC]
        exact oreExt_sound (poly1Alg K) (fun k => by cases k <;> rfl)
    | 1, 1 =>
        rw [if_pos rfl]
        exact polyDer_oreT (poly1Alg K)
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  der_comm := fun i j x => by
    have hxy : ∀ z : (poly2Alg K).Carrier, (poly2Dx K).fn ((poly2Dy K).fn z) = (poly2Dy K).fn ((poly2Dx K).fn z) := by
      intro z
      refine (oreExt_eq_iff (poly1Alg K) (x := (poly2Dx K).fn ((poly2Dy K).fn z)) (y := (poly2Dy K).fn ((poly2Dx K).fn z))).2 (fun k => ?_)
      have hl : ∀ u : (poly2Alg K).Carrier, ∀ j : Nat,
          oreCoeff (poly1Alg K) ((poly2Dx K).fn u) j = (polyDer (baseAlg K)).fn (oreCoeff (poly1Alg K) u j) := by
        intro u j
        refine Quot.inductionOn u (fun p => ?_)
        exact getD_map (poly1Alg K) (der_zero (poly1Alg K) (polyDer (baseAlg K))) p j
      rw [hl ((poly2Dy K).fn z) k]
      unfold poly2Dy
      rw [polyDer_coeff (poly1Alg K) z k, polyDer_coeff (poly1Alg K) ((poly2Dx K).fn z) k, hl z (k + 1)]
      unfold natSmul
      exact (polyDer (baseAlg K)).map_smul _ _
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact hxy x
    | 1, 0 => exact (hxy x).symm
    | 1, 1 => rfl
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  etale_univ := fun S ι hadd hmul hone hsmul δ hcoord =>
    oreAlg_der_vanish (poly1Alg K) (zeroDer (poly1Alg K)) S ι hadd hmul δ
      (fun r => (poly1Smooth K).etale_univ S (fun u => ι (oreC (poly1Alg K) u))
        (fun a b => by rw [oreC_add (poly1Alg K) (zeroDer (poly1Alg K)), hadd])
        (fun a b => by rw [oreC_mul (poly1Alg K) (zeroDer (poly1Alg K)), hmul])
        (by rw [oreC_one (poly1Alg K) (zeroDer (poly1Alg K)), hone])
        (fun k a => by rw [oreC_smul (poly1Alg K) (zeroDer (poly1Alg K)), hsmul])
        δ (fun i => by
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim i _
          rw [hi]; exact hcoord ⟨0, by decide⟩) r)
      (hcoord ⟨1, by decide⟩)

private theorem poly2_witness (hK : K.one ≠ K.zero) :
    ∃ A : SmoothEtaleAlg K 2,
      ∃ ω : Fin 2 → A.alg.Carrier,
        ¬ IsClosed1Form A ω ∧
        ∀ (D : DiffOpAlg A) (δ : KDer D.alg),
          (∀ f, δ.fn (D.embed f) = D.alg.zero) →
          (∀ i, δ.fn (D.partialOp i) = D.embed (ω i)) → False := by
  let A := poly2Smooth K
  let ω : Fin 2 → A.alg.Carrier := fun i => match i.val with
    | 0 => oreT (poly1Alg K)
    | _ => (poly2Alg K).zero
  have hnot : ¬ IsClosed1Form A ω := by
    intro hcl
    have h01 := hcl ⟨1, by decide⟩ ⟨0, by decide⟩
    change (poly2Dy K).fn (oreT (poly1Alg K)) = (poly2Dx K).fn (poly2Alg K).zero at h01
    have h1 : (poly2Dy K).fn (oreT (poly1Alg K)) = (poly2Alg K).one := polyDer_oreT (poly1Alg K)
    rw [h1, der_zero] at h01
    have hc0 := congrArg (fun z => oreCoeff (baseAlg K) (oreCoeff (poly1Alg K) z 0) 0) h01
    exact hK hc0
  refine ⟨A, ω, hnot, fun D δ hde hdp => ?_⟩
  rcases main_part3 2 A D with ⟨_, _, _, _, _, hc_uniq, _⟩
  exact hnot (hc_uniq ω δ hde hdp).1

-- Witness 3: G_m = Spec K[x, x^{-1}] via localization (m : Nat, p : Poly1 K) representing x^{-m} * p
private def mulX : (poly1Alg K).Carrier → (poly1Alg K).Carrier :=
  Quot.lift (fun p => Quot.mk (listEq (baseAlg K)) (K.zero :: p))
    (fun _ _ hp => oreExt_sound (baseAlg K) (fun k => match k with
      | 0 => rfl
      | k + 1 => hp k))

private theorem mulX_eq_mul_T (p : (poly1Alg K).Carrier) :
    mulX K p = (poly1Alg K).mul p (oreT (baseAlg K)) := by
  refine Quot.inductionOn p (fun u => oreExt_sound (baseAlg K) (fun k => ?_))
  change (K.zero :: u).getD k K.zero = (oreMulList (baseAlg K) (zeroDer (baseAlg K)) u [K.zero, K.one]).getD k K.zero
  rw [oreMulList_t_right (baseAlg K) (zeroDer (baseAlg K)) u k]

private theorem mulX_coeff_zero (p : (poly1Alg K).Carrier) :
    oreCoeff (baseAlg K) (mulX K p) 0 = K.zero :=
  Quot.inductionOn p (fun _ => rfl)

private theorem mulX_coeff_succ (p : (poly1Alg K).Carrier) (k : Nat) :
    oreCoeff (baseAlg K) (mulX K p) (k + 1) = oreCoeff (baseAlg K) p k :=
  Quot.inductionOn p (fun _ => rfl)

private theorem mulX_inj {p q : (poly1Alg K).Carrier} (h : mulX K p = mulX K q) : p = q :=
  (oreExt_eq_iff (baseAlg K)).2 (fun k => by
    rw [← mulX_coeff_succ K p k, ← mulX_coeff_succ K q k, h])

private def mulXPow : Nat → (poly1Alg K).Carrier → (poly1Alg K).Carrier
  | 0, p => p
  | m + 1, p => mulX K (mulXPow m p)

private theorem mulXPow_add (m n : Nat) (p : (poly1Alg K).Carrier) :
    mulXPow K (m + n) p = mulXPow K m (mulXPow K n p) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
      rw [Nat.succ_add]
      change mulX K (mulXPow K (m + n) p) = mulX K (mulXPow K m (mulXPow K n p))
      rw [ih]

private theorem mulXPow_comm (m n : Nat) (p : (poly1Alg K).Carrier) :
    mulXPow K m (mulXPow K n p) = mulXPow K n (mulXPow K m p) := by
  rw [← mulXPow_add, ← mulXPow_add, Nat.add_comm]

private theorem mulXPow_inj (m : Nat) {p q : (poly1Alg K).Carrier}
    (h : mulXPow K m p = mulXPow K m q) : p = q := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih (mulX_inj K h)

private theorem mulXPow_zero (m : Nat) : mulXPow K m (poly1Alg K).zero = (poly1Alg K).zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change mulX K (mulXPow K m (poly1Alg K).zero) = (poly1Alg K).zero
      rw [ih, mulX_eq_mul_T, alg_zero_mul]

private theorem mulX_add (p q : (poly1Alg K).Carrier) :
    mulX K ((poly1Alg K).add p q) = (poly1Alg K).add (mulX K p) (mulX K q) := by
  rw [mulX_eq_mul_T, mulX_eq_mul_T, mulX_eq_mul_T, (poly1Alg K).right_distrib]

private theorem mulX_neg (p : (poly1Alg K).Carrier) :
    mulX K ((poly1Alg K).neg p) = (poly1Alg K).neg (mulX K p) := by
  rw [mulX_eq_mul_T, mulX_eq_mul_T, alg_neg_mul]

private theorem mulX_sub (p q : (poly1Alg K).Carrier) :
    mulX K ((poly1Alg K).sub p q) = (poly1Alg K).sub (mulX K p) (mulX K q) := by
  unfold KAlg.sub; rw [mulX_add, mulX_neg]

private theorem mulX_smul (c : K.Carrier) (p : (poly1Alg K).Carrier) :
    mulX K ((poly1Alg K).smul c p) = (poly1Alg K).smul c (mulX K p) := by
  rw [mulX_eq_mul_T, mulX_eq_mul_T, (poly1Alg K).smul_mul_left]

private theorem mulX_mul_left (p q : (poly1Alg K).Carrier) :
    mulX K ((poly1Alg K).mul p q) = (poly1Alg K).mul (mulX K p) q := by
  rw [mulX_eq_mul_T, mulX_eq_mul_T, (poly1Alg K).mul_assoc,
      oreAlg_zeroDer_comm (baseAlg K) K.mul_comm q (oreT (baseAlg K)), ← (poly1Alg K).mul_assoc]

private theorem mulX_mul_right (p q : (poly1Alg K).Carrier) :
    mulX K ((poly1Alg K).mul p q) = (poly1Alg K).mul p (mulX K q) := by
  rw [oreAlg_zeroDer_comm (baseAlg K) K.mul_comm p q, mulX_mul_left,
      oreAlg_zeroDer_comm (baseAlg K) K.mul_comm]

private theorem mulXPow_add_poly (m : Nat) (p q : (poly1Alg K).Carrier) :
    mulXPow K m ((poly1Alg K).add p q) = (poly1Alg K).add (mulXPow K m p) (mulXPow K m q) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change mulX K (mulXPow K m ((poly1Alg K).add p q)) = (poly1Alg K).add (mulX K (mulXPow K m p)) (mulX K (mulXPow K m q))
      rw [ih, mulX_add]

private theorem mulXPow_neg_poly (m : Nat) (p : (poly1Alg K).Carrier) :
    mulXPow K m ((poly1Alg K).neg p) = (poly1Alg K).neg (mulXPow K m p) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change mulX K (mulXPow K m ((poly1Alg K).neg p)) = (poly1Alg K).neg (mulX K (mulXPow K m p))
      rw [ih, mulX_neg]

private theorem mulXPow_smul_poly (m : Nat) (c : K.Carrier) (p : (poly1Alg K).Carrier) :
    mulXPow K m ((poly1Alg K).smul c p) = (poly1Alg K).smul c (mulXPow K m p) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change mulX K (mulXPow K m ((poly1Alg K).smul c p)) = (poly1Alg K).smul c (mulX K (mulXPow K m p))
      rw [ih, mulX_smul]

private theorem mulXPow_mul_left (m : Nat) (p q : (poly1Alg K).Carrier) :
    mulXPow K m ((poly1Alg K).mul p q) = (poly1Alg K).mul (mulXPow K m p) q := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change mulX K (mulXPow K m ((poly1Alg K).mul p q)) = (poly1Alg K).mul (mulX K (mulXPow K m p)) q
      rw [ih, mulX_mul_left]

private theorem mulXPow_mul_right (m : Nat) (p q : (poly1Alg K).Carrier) :
    mulXPow K m ((poly1Alg K).mul p q) = (poly1Alg K).mul p (mulXPow K m q) := by
  rw [oreAlg_zeroDer_comm (baseAlg K) K.mul_comm p q, mulXPow_mul_left,
      oreAlg_zeroDer_comm (baseAlg K) K.mul_comm]

private theorem mulXPow_coeff_lt (m k : Nat) (h : k < m) (p : (poly1Alg K).Carrier) :
    oreCoeff (baseAlg K) (mulXPow K m p) k = K.zero := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
      cases k with
      | zero => exact mulX_coeff_zero K (mulXPow K m p)
      | succ k =>
          rw [mulXPow, mulX_coeff_succ]
          exact ih k (Nat.lt_of_succ_lt_succ h)

private theorem mulXPow_coeff_add (m k : Nat) (p : (poly1Alg K).Carrier) :
    oreCoeff (baseAlg K) (mulXPow K m p) (m + k) = oreCoeff (baseAlg K) p k := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
      rw [Nat.succ_add, mulXPow, mulX_coeff_succ, ih]

private theorem polyDer_mulX (p : (poly1Alg K).Carrier) :
    (polyDer (baseAlg K)).fn (mulX K p) = (poly1Alg K).add (mulX K ((polyDer (baseAlg K)).fn p)) p := by
  rw [mulX_eq_mul_T, (polyDer (baseAlg K)).map_mul]
  have h1 : (polyDer (baseAlg K)).fn (oreT (baseAlg K)) = (poly1Alg K).one :=
    oreDer_oreT (baseAlg K) (zeroDer (baseAlg K)) (zeroDer (baseAlg K)) K.one _
  rw [h1, (poly1Alg K).mul_one, ← mulX_eq_mul_T]

private theorem polyDer_mulXPow (m : Nat) (p : (poly1Alg K).Carrier) :
    mulX K ((polyDer (baseAlg K)).fn (mulXPow K m p)) =
      (poly1Alg K).add (mulXPow K m (mulX K ((polyDer (baseAlg K)).fn p)))
        (natSmul (poly1Alg K) m (mulXPow K m p)) := by
  induction m with
  | zero =>
      rw [natSmul_zero, alg_add_zero]; rfl
  | succ m ih =>
      change mulX K ((polyDer (baseAlg K)).fn (mulX K (mulXPow K m p))) = _
      rw [polyDer_mulX, mulX_add, ih, mulX_add, (poly1Alg K).add_assoc]
      congr 1
      change (poly1Alg K).add (mulX K (natSmul (poly1Alg K) m (mulXPow K m p))) (mulX K (mulXPow K m p)) =
        natSmul (poly1Alg K) (m + 1) (mulX K (mulXPow K m p))
      rw [natSmul_succ]
      congr 1
      unfold natSmul
      exact mulX_smul K _ _

-- Laurent polynomial ring K[x, x^{-1}] = Quot laurentRel
private def laurentRel (a b : Nat × (poly1Alg K).Carrier) : Prop :=
  mulXPow K b.1 a.2 = mulXPow K a.1 b.2

private abbrev Laurent1 : Type := Quot (laurentRel K)

private def laurentAdd : Laurent1 K → Laurent1 K → Laurent1 K :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk (laurentRel K) (a.1 + b.1, (poly1Alg K).add (mulXPow K b.1 a.2) (mulXPow K a.1 b.2)))
    (fun b₁ b₂ hb => Quot.sound (by
      change mulXPow K (a.1 + b₂.1) ((poly1Alg K).add (mulXPow K b₁.1 a.2) (mulXPow K a.1 b₁.2)) =
        mulXPow K (a.1 + b₁.1) ((poly1Alg K).add (mulXPow K b₂.1 a.2) (mulXPow K a.1 b₂.2))
      rw [mulXPow_add_poly, mulXPow_add_poly]
      congr 1
      · rw [← mulXPow_add, ← mulXPow_add]; congr 1; omega
      · rw [← mulXPow_add, ← mulXPow_add]
        have h1 : a.1 + b₂.1 + a.1 = (a.1 + a.1) + b₂.1 := by omega
        have h2 : a.1 + b₁.1 + a.1 = (a.1 + a.1) + b₁.1 := by omega
        rw [h1, h2, mulXPow_add, mulXPow_add, hb, ← mulXPow_add, ← mulXPow_add])))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y (fun b => Quot.sound (by
      change mulXPow K (a₂.1 + b.1) ((poly1Alg K).add (mulXPow K b.1 a₁.2) (mulXPow K a₁.1 b.2)) =
        mulXPow K (a₁.1 + b.1) ((poly1Alg K).add (mulXPow K b.1 a₂.2) (mulXPow K a₂.1 b.2))
      rw [mulXPow_add_poly, mulXPow_add_poly]
      congr 1
      · rw [← mulXPow_add, ← mulXPow_add]
        have h1 : a₂.1 + b.1 + b.1 = (b.1 + b.1) + a₂.1 := by omega
        have h2 : a₁.1 + b.1 + b.1 = (b.1 + b.1) + a₁.1 := by omega
        rw [h1, h2, mulXPow_add, mulXPow_add, ha, ← mulXPow_add, ← mulXPow_add]
      · rw [← mulXPow_add, ← mulXPow_add]; congr 1; omega)))

private def laurentNeg : Laurent1 K → Laurent1 K :=
  Quot.lift (fun a => Quot.mk (laurentRel K) (a.1, (poly1Alg K).neg a.2))
    (fun _ _ ha => Quot.sound (by
      change mulXPow K _ ((poly1Alg K).neg _) = mulXPow K _ ((poly1Alg K).neg _)
      rw [mulXPow_neg_poly, mulXPow_neg_poly, ha]))

private def laurentSmul (c : K.Carrier) : Laurent1 K → Laurent1 K :=
  Quot.lift (fun a => Quot.mk (laurentRel K) (a.1, (poly1Alg K).smul c a.2))
    (fun _ _ ha => Quot.sound (by
      change mulXPow K _ ((poly1Alg K).smul c _) = mulXPow K _ ((poly1Alg K).smul c _)
      rw [mulXPow_smul_poly, mulXPow_smul_poly, ha]))

private def laurentMul : Laurent1 K → Laurent1 K → Laurent1 K :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk (laurentRel K) (a.1 + b.1, (poly1Alg K).mul a.2 b.2))
    (fun b₁ b₂ hb => Quot.sound (by
      change mulXPow K (a.1 + b₂.1) ((poly1Alg K).mul a.2 b₁.2) =
        mulXPow K (a.1 + b₁.1) ((poly1Alg K).mul a.2 b₂.2)
      rw [mulXPow_add, mulXPow_add, mulXPow_mul_right, mulXPow_mul_right, mulXPow_mul_right, mulXPow_mul_right, hb])))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y (fun b => Quot.sound (by
      change mulXPow K (a₂.1 + b.1) ((poly1Alg K).mul a₁.2 b.2) =
        mulXPow K (a₁.1 + b.1) ((poly1Alg K).mul a₂.2 b.2)
      rw [Nat.add_comm a₂.1 b.1, Nat.add_comm a₁.1 b.1,
          mulXPow_add, mulXPow_add, mulXPow_mul_left, mulXPow_mul_left, mulXPow_mul_left, mulXPow_mul_left, ha])))

private abbrev laurent1Alg : KAlg K where
  Carrier := Laurent1 K
  zero := Quot.mk (laurentRel K) (0, (poly1Alg K).zero)
  one := Quot.mk (laurentRel K) (0, (poly1Alg K).one)
  add := laurentAdd K
  neg := laurentNeg K
  mul := laurentMul K
  smul := laurentSmul K
  add_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change mulXPow K (a.1 + (b.1 + c.1)) ((poly1Alg K).add (mulXPow K c.1 ((poly1Alg K).add (mulXPow K b.1 a.2) (mulXPow K a.1 b.2))) (mulXPow K (a.1 + b.1) c.2)) =
        mulXPow K (a.1 + b.1 + c.1) ((poly1Alg K).add (mulXPow K (b.1 + c.1) a.2) (mulXPow K a.1 ((poly1Alg K).add (mulXPow K c.1 b.2) (mulXPow K b.1 c.2))))
      rw [Nat.add_assoc a.1 b.1 c.1]
      apply congrArg (mulXPow K (a.1 + (b.1 + c.1)))
      rw [mulXPow_add_poly, mulXPow_add_poly, (poly1Alg K).add_assoc,
          ← mulXPow_add, ← mulXPow_add, ← mulXPow_add, ← mulXPow_add,
          Nat.add_comm c.1 b.1, Nat.add_comm c.1 a.1])
  add_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change mulXPow K (b.1 + a.1) ((poly1Alg K).add (mulXPow K b.1 a.2) (mulXPow K a.1 b.2)) =
        mulXPow K (a.1 + b.1) ((poly1Alg K).add (mulXPow K a.1 b.2) (mulXPow K b.1 a.2))
      rw [Nat.add_comm b.1 a.1, (poly1Alg K).add_comm])
  zero_add := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change mulXPow K a.1 ((poly1Alg K).add (mulXPow K a.1 (poly1Alg K).zero) (mulXPow K 0 a.2)) =
        mulXPow K (0 + a.1) a.2
      rw [mulXPow_zero, (poly1Alg K).zero_add, Nat.zero_add]; rfl)
  add_neg_cancel := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change mulXPow K 0 ((poly1Alg K).add (mulXPow K a.1 a.2) (mulXPow K a.1 ((poly1Alg K).neg a.2))) =
        mulXPow K (a.1 + a.1) (poly1Alg K).zero
      rw [mulXPow_neg_poly, (poly1Alg K).add_neg_cancel, mulXPow_zero]; exact (mulXPow_zero K _).symm)
  mul_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change mulXPow K (a.1 + (b.1 + c.1)) ((poly1Alg K).mul ((poly1Alg K).mul a.2 b.2) c.2) =
        mulXPow K (a.1 + b.1 + c.1) ((poly1Alg K).mul a.2 ((poly1Alg K).mul b.2 c.2))
      rw [Nat.add_assoc, (poly1Alg K).mul_assoc])
  one_mul := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change mulXPow K a.1 ((poly1Alg K).mul (poly1Alg K).one a.2) = mulXPow K (0 + a.1) a.2
      rw [(poly1Alg K).one_mul, Nat.zero_add])
  mul_one := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change mulXPow K a.1 ((poly1Alg K).mul a.2 (poly1Alg K).one) = mulXPow K (a.1 + 0) a.2
      rw [(poly1Alg K).mul_one, Nat.add_zero])
  left_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change mulXPow K (a.1 + b.1 + (a.1 + c.1)) ((poly1Alg K).mul a.2 ((poly1Alg K).add (mulXPow K c.1 b.2) (mulXPow K b.1 c.2))) =
        mulXPow K (a.1 + (b.1 + c.1)) ((poly1Alg K).add (mulXPow K (a.1 + c.1) ((poly1Alg K).mul a.2 b.2)) (mulXPow K (a.1 + b.1) ((poly1Alg K).mul a.2 c.2)))
      rw [(poly1Alg K).left_distrib, mulXPow_add_poly, mulXPow_add_poly,
          ← mulXPow_mul_right, ← mulXPow_mul_right,
          ← mulXPow_add, ← mulXPow_add, ← mulXPow_add, ← mulXPow_add]
      congr 1 <;> (congr 1; omega))
  right_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
    Quot.sound (by
      change mulXPow K (a.1 + c.1 + (b.1 + c.1)) ((poly1Alg K).mul ((poly1Alg K).add (mulXPow K b.1 a.2) (mulXPow K a.1 b.2)) c.2) =
        mulXPow K (a.1 + b.1 + c.1) ((poly1Alg K).add (mulXPow K (b.1 + c.1) ((poly1Alg K).mul a.2 c.2)) (mulXPow K (a.1 + c.1) ((poly1Alg K).mul b.2 c.2)))
      rw [(poly1Alg K).right_distrib, mulXPow_add_poly, mulXPow_add_poly,
          ← mulXPow_mul_left, ← mulXPow_mul_left,
          ← mulXPow_add, ← mulXPow_add, ← mulXPow_add, ← mulXPow_add]
      congr 1 <;> (congr 1; omega))
  smul_add := fun k x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change mulXPow K (a.1 + b.1) ((poly1Alg K).smul k ((poly1Alg K).add (mulXPow K b.1 a.2) (mulXPow K a.1 b.2))) =
        mulXPow K (a.1 + b.1) ((poly1Alg K).add (mulXPow K b.1 ((poly1Alg K).smul k a.2)) (mulXPow K a.1 ((poly1Alg K).smul k b.2)))
      rw [(poly1Alg K).smul_add, mulXPow_smul_poly, mulXPow_smul_poly])
  add_smul := fun k l x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change mulXPow K (a.1 + a.1) ((poly1Alg K).smul (K.add k l) a.2) =
        mulXPow K a.1 ((poly1Alg K).add (mulXPow K a.1 ((poly1Alg K).smul k a.2)) (mulXPow K a.1 ((poly1Alg K).smul l a.2)))
      rw [(poly1Alg K).add_smul, mulXPow_add, mulXPow_add_poly, mulXPow_add_poly,
          mulXPow_smul_poly, mulXPow_smul_poly])
  mul_smul := fun k l x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change mulXPow K a.1 ((poly1Alg K).smul (K.mul k l) a.2) =
        mulXPow K a.1 ((poly1Alg K).smul k ((poly1Alg K).smul l a.2))
      rw [(poly1Alg K).mul_smul])
  one_smul := fun x => Quot.inductionOn x fun a =>
    Quot.sound (by
      change mulXPow K a.1 ((poly1Alg K).smul K.one a.2) = mulXPow K a.1 a.2
      rw [(poly1Alg K).one_smul])
  smul_mul_left := fun k x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change mulXPow K (a.1 + b.1) ((poly1Alg K).mul ((poly1Alg K).smul k a.2) b.2) =
        mulXPow K (a.1 + b.1) ((poly1Alg K).smul k ((poly1Alg K).mul a.2 b.2))
      rw [(poly1Alg K).smul_mul_left])
  smul_mul_right := fun k x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change mulXPow K (a.1 + b.1) ((poly1Alg K).mul a.2 ((poly1Alg K).smul k b.2)) =
        mulXPow K (a.1 + b.1) ((poly1Alg K).smul k ((poly1Alg K).mul a.2 b.2))
      rw [(poly1Alg K).smul_mul_right])

private theorem laurent1_mul_comm (x y : (laurent1Alg K).Carrier) :
    (laurent1Alg K).mul x y = (laurent1Alg K).mul y x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by
      change mulXPow K (b.1 + a.1) ((poly1Alg K).mul a.2 b.2) =
        mulXPow K (a.1 + b.1) ((poly1Alg K).mul b.2 a.2)
      rw [Nat.add_comm b.1 a.1, oreAlg_zeroDer_comm (baseAlg K) K.mul_comm])

private def laurentDer : KDer (laurent1Alg K) where
  fn := Quot.lift (fun a => Quot.mk (laurentRel K) (a.1 + 1,
      (poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn a.2)) (natSmul (poly1Alg K) a.1 a.2)))
    (fun a b hab => Quot.sound (by
      change mulXPow K (b.1 + 1) ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn a.2)) (natSmul (poly1Alg K) a.1 a.2)) =
        mulXPow K (a.1 + 1) ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn b.2)) (natSmul (poly1Alg K) b.1 b.2))
      -- Differentiate mulXPow b.1 a.2 = mulXPow a.1 b.2 and multiply by x
      have hd := congrArg (fun u => mulX K ((polyDer (baseAlg K)).fn u)) hab
      rw [polyDer_mulXPow, polyDer_mulXPow] at hd
      -- Rearrange: x^{b.1} (x a') + b.1 x^{b.1} a = x^{a.1} (x b') + a.1 x^{a.1} b
      -- Multiply both sides by x:
      have hdx := congrArg (mulX K) hd
      have hmul_sub : ∀ (m : Nat) (u v : (poly1Alg K).Carrier),
          mulXPow K m ((poly1Alg K).sub u v) = (poly1Alg K).sub (mulXPow K m u) (mulXPow K m v) := fun m u v => by
        unfold KAlg.sub; rw [mulXPow_add_poly, mulXPow_neg_poly]
      have hsub_eq : (poly1Alg K).sub (mulXPow K b.1 (mulX K ((polyDer (baseAlg K)).fn a.2)))
          (mulXPow K b.1 (natSmul (poly1Alg K) a.1 a.2)) =
          (poly1Alg K).sub (mulXPow K a.1 (mulX K ((polyDer (baseAlg K)).fn b.2)))
          (mulXPow K a.1 (natSmul (poly1Alg K) b.1 b.2)) := by
        -- From hd: A + b*X = C + a*X (where X = mulXPow b.1 a.2 = mulXPow a.1 b.2)
        have hnat : ∀ (m k : Nat) (u : (poly1Alg K).Carrier),
            mulXPow K m (natSmul (poly1Alg K) k u) = natSmul (poly1Alg K) k (mulXPow K m u) := fun m k u => by
          unfold natSmul; exact mulXPow_smul_poly K m _ u
        rw [hnat, hnat, ← hab]
        rw [← hab] at hd
        -- Goal: A - a*X = C - b*X from A + b*X = C + a*X
        have h1 := congrArg (fun u => (poly1Alg K).sub ((poly1Alg K).sub u (natSmul (poly1Alg K) b.1 (mulXPow K b.1 a.2)))
          (natSmul (poly1Alg K) a.1 (mulXPow K b.1 a.2))) hd
        rw [alg_add_sub_cancel] at h1
        rw [h1]
        unfold KAlg.sub
        rw [(poly1Alg K).add_assoc ((poly1Alg K).add (mulXPow K a.1 (mulX K ((polyDer (baseAlg K)).fn b.2))) _),
            alg_add_four, (poly1Alg K).add_neg_cancel, alg_add_zero]
      rw [hmul_sub, hmul_sub]
      have hstep : ∀ (m : Nat) (u : (poly1Alg K).Carrier), mulXPow K (m + 1) u = mulX K (mulXPow K m u) := fun _ _ => rfl
      rw [hstep, hstep, hstep, hstep, ← mulX_sub, ← mulX_sub]
      exact congrArg (mulX K) hsub_eq))
  map_add := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    change mulXPow K (a.1 + 1 + (b.1 + 1)) ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn ((poly1Alg K).add (mulXPow K b.1 a.2) (mulXPow K a.1 b.2))))
      (natSmul (poly1Alg K) (a.1 + b.1) ((poly1Alg K).add (mulXPow K b.1 a.2) (mulXPow K a.1 b.2)))) =
      mulXPow K (a.1 + b.1 + 1) ((poly1Alg K).add
        (mulXPow K (b.1 + 1) ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn a.2)) (natSmul (poly1Alg K) a.1 a.2)))
        (mulXPow K (a.1 + 1) ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn b.2)) (natSmul (poly1Alg K) b.1 b.2))))
    rw [(polyDer (baseAlg K)).map_add, mulX_add, polyDer_mulXPow, polyDer_mulXPow]
    have hnat_add : ∀ (m1 m2 : Nat) (u : (poly1Alg K).Carrier),
        natSmul (poly1Alg K) (m1 + m2) u = (poly1Alg K).add (natSmul (poly1Alg K) m1 u) (natSmul (poly1Alg K) m2 u) := by
      intro m1 m2 u
      induction m2 with
      | zero => rw [Nat.add_zero, natSmul_zero, alg_add_zero]
      | succ m2 ih =>
          rw [Nat.add_succ, natSmul_succ, natSmul_succ, ih, (poly1Alg K).add_assoc]
    have hnat_dist : ∀ (m : Nat) (u v : (poly1Alg K).Carrier),
        natSmul (poly1Alg K) m ((poly1Alg K).add u v) = (poly1Alg K).add (natSmul (poly1Alg K) m u) (natSmul (poly1Alg K) m v) := by
      intro m u v; unfold natSmul; exact (poly1Alg K).smul_add _ u v
    have hmul_sub : ∀ (m : Nat) (u v : (poly1Alg K).Carrier),
        mulXPow K m ((poly1Alg K).sub u v) = (poly1Alg K).sub (mulXPow K m u) (mulXPow K m v) := fun m u v => by
      unfold KAlg.sub; rw [mulXPow_add_poly, mulXPow_neg_poly]
    have hnat_pow : ∀ (m k : Nat) (u : (poly1Alg K).Carrier),
        mulXPow K m (natSmul (poly1Alg K) k u) = natSmul (poly1Alg K) k (mulXPow K m u) := fun m k u => by
      unfold natSmul; exact mulXPow_smul_poly K m _ u
    -- First cancel common factor mulXPow (a.1 + b.1 + 1) on both sides (LHS has one extra x!)
    have hpow_l : a.1 + 1 + (b.1 + 1) = (a.1 + b.1 + 1) + 1 := by omega
    rw [hpow_l, mulXPow_add]
    apply congrArg (mulXPow K (a.1 + b.1 + 1))
    -- Now LHS = mulX ( (x^b (x a') + b x^b a) + (x^a (x b') + a x^a b) - (a + b) (x^b a + x^a b) )
    -- RHS = x^(b+1) (x a' - a a) + x^(a+1) (x b' - b b)
    have hsimp_lhs : (poly1Alg K).sub
        ((poly1Alg K).add
          ((poly1Alg K).add (mulXPow K b.1 (mulX K ((polyDer (baseAlg K)).fn a.2))) (natSmul (poly1Alg K) b.1 (mulXPow K b.1 a.2)))
          ((poly1Alg K).add (mulXPow K a.1 (mulX K ((polyDer (baseAlg K)).fn b.2))) (natSmul (poly1Alg K) a.1 (mulXPow K a.1 b.2))))
        (natSmul (poly1Alg K) (a.1 + b.1) ((poly1Alg K).add (mulXPow K b.1 a.2) (mulXPow K a.1 b.2))) =
        (poly1Alg K).add
          ((poly1Alg K).sub (mulXPow K b.1 (mulX K ((polyDer (baseAlg K)).fn a.2))) (natSmul (poly1Alg K) a.1 (mulXPow K b.1 a.2)))
          ((poly1Alg K).sub (mulXPow K a.1 (mulX K ((polyDer (baseAlg K)).fn b.2))) (natSmul (poly1Alg K) b.1 (mulXPow K a.1 b.2))) := by
      rw [hnat_dist, hnat_add, hnat_add, ← alg_sub_add_sub]
      congr 1
      · unfold KAlg.sub
        rw [alg_neg_add, (poly1Alg K).add_assoc,
            (poly1Alg K).add_comm ((poly1Alg K).neg (natSmul (poly1Alg K) a.1 _)),
            ← (poly1Alg K).add_assoc (natSmul (poly1Alg K) b.1 _),
            (poly1Alg K).add_neg_cancel, (poly1Alg K).zero_add]
      · unfold KAlg.sub
        rw [alg_neg_add, (poly1Alg K).add_assoc, ← (poly1Alg K).add_assoc (natSmul (poly1Alg K) a.1 _),
            (poly1Alg K).add_neg_cancel, (poly1Alg K).zero_add]
    rw [hsimp_lhs, mulXPow_add_poly K 1, hmul_sub, hmul_sub, hmul_sub, hmul_sub,
        hnat_pow, hnat_pow, hnat_pow, hnat_pow,
        ← mulXPow_add, ← mulXPow_add, ← mulXPow_add, ← mulXPow_add,
        Nat.add_comm 1 b.1, Nat.add_comm 1 a.1])
  map_smul := fun c x => Quot.inductionOn x fun a => Quot.sound (by
    change mulXPow K (a.1 + 1) ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn ((poly1Alg K).smul c a.2)))
      (natSmul (poly1Alg K) a.1 ((poly1Alg K).smul c a.2))) =
      mulXPow K (a.1 + 1) ((poly1Alg K).smul c ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn a.2)) (natSmul (poly1Alg K) a.1 a.2)))
    rw [(polyDer (baseAlg K)).map_smul, mulX_smul, alg_smul_sub]
    congr 2
    unfold natSmul
    rw [← (poly1Alg K).mul_smul, ← (poly1Alg K).mul_smul, K.mul_comm])
  map_mul := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    change mulXPow K (a.1 + 1 + b.1 + (a.1 + (b.1 + 1)))
      ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn ((poly1Alg K).mul a.2 b.2)))
        (natSmul (poly1Alg K) (a.1 + b.1) ((poly1Alg K).mul a.2 b.2))) =
      mulXPow K (a.1 + b.1 + 1)
        ((poly1Alg K).add
          (mulXPow K (a.1 + (b.1 + 1)) ((poly1Alg K).mul ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn a.2)) (natSmul (poly1Alg K) a.1 a.2)) b.2))
          (mulXPow K (a.1 + 1 + b.1) ((poly1Alg K).mul a.2 ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn b.2)) (natSmul (poly1Alg K) b.1 b.2)))))
    have hpow1 : a.1 + 1 + b.1 + (a.1 + (b.1 + 1)) = (a.1 + b.1 + 1) + (a.1 + b.1 + 1) := by omega
    have hpow2 : a.1 + (b.1 + 1) = a.1 + b.1 + 1 := by omega
    have hpow3 : a.1 + 1 + b.1 = a.1 + b.1 + 1 := by omega
    rw [hpow1, hpow2, hpow3, mulXPow_add, ← mulXPow_add_poly]
    apply congrArg (mulXPow K (a.1 + b.1 + 1))
    apply congrArg (mulXPow K (a.1 + b.1 + 1))
    rw [(polyDer (baseAlg K)).map_mul, mulX_add]
    have hnat_add : ∀ (m1 m2 : Nat) (u : (poly1Alg K).Carrier),
        natSmul (poly1Alg K) (m1 + m2) u = (poly1Alg K).add (natSmul (poly1Alg K) m1 u) (natSmul (poly1Alg K) m2 u) := by
      intro m1 m2 u
      induction m2 with
      | zero => rw [Nat.add_zero, natSmul_zero, alg_add_zero]
      | succ m2 ih => rw [Nat.add_succ, natSmul_succ, natSmul_succ, ih, (poly1Alg K).add_assoc]
    rw [hnat_add]
    unfold KAlg.sub
    rw [(poly1Alg K).right_distrib, (poly1Alg K).left_distrib, alg_neg_mul, alg_mul_neg,
        alg_neg_add, alg_add_four]
    congr 1
    · congr 1
      · exact mulX_mul_left K ((polyDer (baseAlg K)).fn a.2) b.2
      · congr 1; unfold natSmul; exact ((poly1Alg K).smul_mul_left _ a.2 b.2).symm
    · congr 1
      · exact mulX_mul_right K a.2 ((polyDer (baseAlg K)).fn b.2)
      · congr 1; unfold natSmul; exact ((poly1Alg K).smul_mul_right _ a.2 b.2).symm)

private def laurent1Smooth : SmoothEtaleAlg K 1 where
  alg := laurent1Alg K
  mul_comm := laurent1_mul_comm K
  coord := fun _ => Quot.mk (laurentRel K) (0, oreT (baseAlg K))
  der := fun _ => laurentDer K
  der_coord := fun i j => by
    have hij : i = j := Subsingleton.elim i j
    rw [if_pos hij]
    apply Quot.sound
    change mulXPow K 0 ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn (oreT (baseAlg K))))
      (natSmul (poly1Alg K) 0 (oreT (baseAlg K)))) = mulXPow K (0 + 1) (poly1Alg K).one
    have h1 : (polyDer (baseAlg K)).fn (oreT (baseAlg K)) = (poly1Alg K).one :=
      oreDer_oreT (baseAlg K) (zeroDer (baseAlg K)) (zeroDer (baseAlg K)) K.one _
    rw [h1, natSmul_zero, alg_sub_zero]; rfl
  der_comm := fun _ _ _ => rfl
  etale_univ := fun S ι hadd hmul hone hsmul δ hcoord => by
    let xL : (laurent1Alg K).Carrier := Quot.mk (laurentRel K) (0, oreT (baseAlg K))
    let xInv : (laurent1Alg K).Carrier := Quot.mk (laurentRel K) (1, (poly1Alg K).one)
    have hx_inv : (laurent1Alg K).mul xInv xL = (laurent1Alg K).one := by
      apply Quot.sound
      change mulXPow K 0 ((poly1Alg K).mul (poly1Alg K).one (oreT (baseAlg K))) =
        mulXPow K (1 + 0) (poly1Alg K).one
      rw [(poly1Alg K).one_mul, Nat.add_zero]
      change oreT (baseAlg K) = mulX K (poly1Alg K).one
      rw [mulX_eq_mul_T, (poly1Alg K).one_mul]
    have hδx : δ.fn (ι xL) = S.zero := hcoord ⟨0, Nat.zero_lt_one⟩
    have hδxInv : δ.fn (ι xInv) = S.zero := by
      have h0 : δ.fn (ι ((laurent1Alg K).mul xInv xL)) = S.zero := by
        rw [hx_inv, hone, der_one]
      rw [hmul, δ.map_mul, hδx, alg_mul_zero, alg_add_zero] at h0
      have h1 := congrArg (fun u => S.mul u (ι xInv)) h0
      rw [S.mul_assoc, ← hmul, laurent1_mul_comm K xL xInv, hx_inv, hone, S.mul_one, alg_zero_mul] at h1
      exact h1
    have hδpoly : ∀ p : (poly1Alg K).Carrier, δ.fn (ι (Quot.mk (laurentRel K) (0, p))) = S.zero :=
      (poly1Smooth K).etale_univ S (fun p => ι (Quot.mk (laurentRel K) (0, p)))
        (fun a b => hadd (Quot.mk (laurentRel K) (0, a)) (Quot.mk (laurentRel K) (0, b)))
        (fun a b => hmul (Quot.mk (laurentRel K) (0, a)) (Quot.mk (laurentRel K) (0, b)))
        hone
        (fun k a => hsmul k (Quot.mk (laurentRel K) (0, a)))
        δ (fun _ => hδx)
    intro a
    refine Quot.inductionOn a (fun pair => ?_)
    rcases pair with ⟨m, p⟩
    induction m with
    | zero => exact hδpoly p
    | succ m ih =>
        have hstep : (Quot.mk (laurentRel K) (m + 1, p) : Laurent1 K) =
            (laurent1Alg K).mul (Quot.mk (laurentRel K) (m, p)) xInv := by
          apply Quot.sound
          change mulXPow K (m + 1) p = mulXPow K (m + 1) ((poly1Alg K).mul p (poly1Alg K).one)
          rw [(poly1Alg K).mul_one]
        rw [hstep, hmul, δ.map_mul, ih, hδxInv, alg_zero_mul, alg_mul_zero, S.zero_add]

-- Residue functional Res : Laurent1 K → K.Carrier (coefficient of x^{-1})
private def laurentRes : Laurent1 K → K.Carrier :=
  Quot.lift (fun a => match a.1 with
      | 0 => K.zero
      | k + 1 => oreCoeff (baseAlg K) a.2 k)
    (fun a b hab => by
      rcases a with ⟨m₁, p₁⟩
      rcases b with ⟨m₂, p₂⟩
      change mulXPow K m₂ p₁ = mulXPow K m₁ p₂ at hab
      cases m₁ with
      | zero =>
          cases m₂ with
          | zero => rfl
          | succ k₂ =>
              change K.zero = oreCoeff (baseAlg K) p₂ k₂
              have h1 : p₂ = mulXPow K (k₂ + 1) p₁ := hab.symm
              rw [h1]
              exact (mulXPow_coeff_lt K (k₂ + 1) k₂ (Nat.lt_succ_self k₂) p₁).symm
      | succ k₁ =>
          cases m₂ with
          | zero =>
              change oreCoeff (baseAlg K) p₁ k₁ = K.zero
              have h1 : p₁ = mulXPow K (k₁ + 1) p₂ := hab
              rw [h1]
              exact mulXPow_coeff_lt K (k₁ + 1) k₁ (Nat.lt_succ_self k₁) p₂
          | succ k₂ =>
              change oreCoeff (baseAlg K) p₁ k₁ = oreCoeff (baseAlg K) p₂ k₂
              have hc := congrArg (fun u => oreCoeff (baseAlg K) u (k₁ + k₂ + 1)) hab
              have h1 : k₁ + k₂ + 1 = (k₂ + 1) + k₁ := by omega
              have h2 : (k₂ + 1) + k₁ = (k₁ + 1) + k₂ := by omega
              rw [h1, mulXPow_coeff_add] at hc
              rw [h2, mulXPow_coeff_add] at hc
              exact hc)

private theorem laurentRes_der (f : Laurent1 K) :
    laurentRes K ((laurentDer K).fn f) = K.zero := by
  refine Quot.inductionOn f (fun a => ?_)
  rcases a with ⟨m, p⟩
  change oreCoeff (baseAlg K) ((poly1Alg K).sub (mulX K ((polyDer (baseAlg K)).fn p)) (natSmul (poly1Alg K) m p)) m = K.zero
  have hsub_c : ∀ (u v : (poly1Alg K).Carrier) (j : Nat),
      oreCoeff (baseAlg K) ((poly1Alg K).sub u v) j = K.add (oreCoeff (baseAlg K) u j) (K.neg (oreCoeff (baseAlg K) v j)) := by
    intro u v j
    refine Quot.inductionOn u (fun lu => Quot.inductionOn v (fun lv => ?_))
    change (oreAddList (baseAlg K) lu (oreNegList (baseAlg K) lv)).getD j K.zero = _
    rw [getD_oreAddList, getD_oreNegList]; rfl
  have hnat_c : ∀ (k : Nat) (u : (poly1Alg K).Carrier) (j : Nat),
      oreCoeff (baseAlg K) (natSmul (poly1Alg K) k u) j = natSmul (baseAlg K) k (oreCoeff (baseAlg K) u j) := by
    intro k u j
    refine Quot.inductionOn u (fun lu => ?_)
    unfold natSmul
    exact getD_oreSmulList (baseAlg K) _ lu j
  rw [hsub_c, hnat_c]
  cases m with
  | zero =>
      rw [mulX_coeff_zero, natSmul_zero]
      change K.add K.zero (K.neg K.zero) = K.zero
      rw [K.zero_add]; exact alg_neg_zero (baseAlg K)
  | succ k =>
      rw [mulX_coeff_succ, polyDer_coeff]
      exact K.add_neg_cancel _

private theorem laurent1_witness (hK : K.one ≠ K.zero) :
    ∃ A : SmoothEtaleAlg K 1,
      (∃ ω : Closed1Form A, ¬ IsExact1Form A ω.val) ∧
      (∀ (D : DiffOpAlg A) (c : Closed1Form A → KDer D.alg),
        (∀ ω f, (c ω).fn (D.embed f) = D.alg.zero) →
        (∀ ω i, (c ω).fn (D.partialOp i) = D.embed (ω.val i)) →
        ∃ ω : Closed1Form A, ¬ IsInnerDer D.alg (c ω)) := by
  let A := laurent1Smooth K
  let ω₀ : Closed1Form A :=
    ⟨fun _ => Quot.mk (laurentRel K) (1, (poly1Alg K).one), fun i j => by
      have hij : i = j := Subsingleton.elim i j; rw [hij]⟩
  have hnot_exact : ¬ IsExact1Form A ω₀.val := by
    rintro ⟨f, hf⟩
    have h0 := hf ⟨0, Nat.zero_lt_one⟩
    have hres : K.one = laurentRes K ((laurentDer K).fn f) := congrArg (laurentRes K) h0
    rw [laurentRes_der K f] at hres
    exact hK hres
  refine ⟨A, ⟨ω₀, hnot_exact⟩, fun D c hc_emb hc_part => ?_⟩
  rcases main_part3 1 A D with ⟨c₀, _, _, _, _, hc_uniq, _, _, hc_inner, _, _⟩
  refine ⟨ω₀, fun hinner => ?_⟩
  have hceq : ∀ Q, (c ω₀).fn Q = (c₀ ω₀).fn Q := by
    rcases hc_uniq ω₀.val (c ω₀) (hc_emb ω₀) (hc_part ω₀) with ⟨hcl, hq⟩
    have heq : (⟨ω₀.val, hcl⟩ : Closed1Form A) = ω₀ := Subtype.ext rfl
    rw [heq] at hq
    exact hq
  have hinner0 : IsInnerDer D.alg (c₀ ω₀) := by
    rcases hinner with ⟨P, hP⟩
    exact ⟨P, fun Q => by rw [← hceq Q]; exact hP Q⟩
  exact hnot_exact ((hc_inner ω₀).1 hinner0)

end Witnesses

end OMA.P_mo_489912

-- ============================================================================
-- Section 7: Final Solution Theorem
-- ============================================================================

open OMA.S_mo_489912 OMA.P_mo_489912 in
theorem OMA.solution : type_of% @OMA.S_mo_489912.main :=
  ⟨⟨ratRing, ratRing_one_ne_zero⟩,
   fun _ _ A => ⟨iterDiffOpAlg A⟩,
   fun _ n A D => main_part3 n A D,
   fun K hK =>
     ⟨laurent1_witness K hK,
      ⟨poly1Smooth K, poly1_all_exact K, poly1_all_inner K⟩,
      poly2_witness K hK⟩⟩
