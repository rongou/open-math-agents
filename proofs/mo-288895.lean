import OMAStatements.S_mo_288895

namespace OMA.S_mo_288895.Proof

open OMA.S_mo_288895

/-! ## 1. Basic ring, DGA, and finite-sum algebra -/

private theorem r_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_right_neg (R : CommRingData) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a := by
  have h := congrArg (R.add (R.neg (R.neg a))) (R.add_left_neg a)
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, r_add_zero] at h
  exact h.symm

private theorem r_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h1
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

private theorem r_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have hsum : R.add (R.mul a b) (R.mul a (R.neg b)) = R.zero := by
    rw [← R.left_distrib, r_add_right_neg, r_mul_zero]
  have h := congrArg (R.add (R.neg (R.mul a b))) hsum
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, r_add_zero] at h
  exact h

private theorem r_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem signR_sq (R : CommRingData) (k : Int) :
    R.mul (signR R k) (signR R k) = R.one := by
  unfold signR
  split
  · exact R.one_mul R.one
  · rw [r_neg_mul, r_mul_neg, r_neg_neg, R.one_mul]

private theorem a_add_zero {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem a_add_right_neg {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem a_neg_zero {R : CommRingData} (A : DGAlg R) :
    A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [a_add_zero] at h
  exact h

private theorem a_neg_neg {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    A.neg (A.neg a) = a := by
  have h := congrArg (A.add (A.neg (A.neg a))) (A.add_left_neg a)
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, a_add_zero] at h
  exact h.symm

private theorem a_add_add_add_comm {R : CommRingData} (A : DGAlg R) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc a b, ← A.add_assoc b c, A.add_comm b c, A.add_assoc c b, ← A.add_assoc a c]

private theorem a_neg_add {R : CommRingData} (A : DGAlg R) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hsum : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [a_add_add_add_comm, a_add_right_neg, a_add_right_neg, A.zero_add]
  have h := congrArg (A.add (A.neg (A.add a b))) hsum
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, a_add_zero] at h
  exact h.symm

private theorem a_zero_smul {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    A.smul R.zero a = A.zero := by
  have h1 := A.add_smul R.zero R.zero a
  rw [R.zero_add] at h1
  have h2 := congrArg (A.add (A.neg (A.smul R.zero a))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem a_smul_zero {R : CommRingData} (A : DGAlg R) (r : R.Carrier) :
    A.smul r A.zero = A.zero := by
  have h1 := A.smul_add r A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (A.add (A.neg (A.smul r A.zero))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem a_neg_smul {R : CommRingData} (A : DGAlg R) (r : R.Carrier) (a : A.Carrier) :
    A.smul (R.neg r) a = A.neg (A.smul r a) := by
  have hsum : A.add (A.smul r a) (A.smul (R.neg r) a) = A.zero := by
    rw [← A.add_smul, r_add_right_neg, a_zero_smul]
  have h := congrArg (A.add (A.neg (A.smul r a))) hsum
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, a_add_zero] at h
  exact h

private theorem a_smul_neg {R : CommRingData} (A : DGAlg R) (r : R.Carrier) (a : A.Carrier) :
    A.smul r (A.neg a) = A.neg (A.smul r a) := by
  have hsum : A.add (A.smul r a) (A.smul r (A.neg a)) = A.zero := by
    rw [← A.smul_add, a_add_right_neg, a_smul_zero]
  have h := congrArg (A.add (A.neg (A.smul r a))) hsum
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, a_add_zero] at h
  exact h

private theorem a_zero_mul {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    A.mul A.zero a = A.zero := by
  have h1 := A.right_distrib A.zero A.zero a
  rw [A.zero_add] at h1
  have h2 := congrArg (A.add (A.neg (A.mul A.zero a))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem a_mul_zero {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    A.mul a A.zero = A.zero := by
  have h1 := A.left_distrib a A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (A.add (A.neg (A.mul a A.zero))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem a_neg_mul {R : CommRingData} (A : DGAlg R) (a b : A.Carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  have hsum : A.add (A.mul a b) (A.mul (A.neg a) b) = A.zero := by
    rw [← A.right_distrib, a_add_right_neg, a_zero_mul]
  have h := congrArg (A.add (A.neg (A.mul a b))) hsum
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, a_add_zero] at h
  exact h

private theorem a_mul_neg {R : CommRingData} (A : DGAlg R) (a b : A.Carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  have hsum : A.add (A.mul a b) (A.mul a (A.neg b)) = A.zero := by
    rw [← A.left_distrib, a_add_right_neg, a_mul_zero]
  have h := congrArg (A.add (A.neg (A.mul a b))) hsum
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, a_add_zero] at h
  exact h

private theorem a_d_zero {R : CommRingData} (A : DGAlg R) : A.d A.zero = A.zero := by
  have h1 := A.d_add A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (A.add (A.neg (A.d A.zero))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem a_d_neg {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    A.d (A.neg a) = A.neg (A.d a) := by
  have hsum : A.add (A.d a) (A.d (A.neg a)) = A.zero := by
    rw [← A.d_add, a_add_right_neg, a_d_zero]
  have h := congrArg (A.add (A.neg (A.d a))) hsum
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, a_add_zero] at h
  exact h

private theorem a_d_one {R : CommRingData} (A : DGAlg R) : A.d A.one = A.zero := by
  have h1 := A.d_mul A.one A.one
  rw [A.one_mul, A.mul_one, A.parity_one, A.one_mul] at h1
  have h2 := congrArg (A.add (A.neg (A.d A.one))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem a_parity_zero {R : CommRingData} (A : DGAlg R) :
    A.parity A.zero = A.zero := by
  have h1 := A.parity_add A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (A.add (A.neg (A.parity A.zero))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem a_parity_neg {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    A.parity (A.neg a) = A.neg (A.parity a) := by
  have hsum : A.add (A.parity a) (A.parity (A.neg a)) = A.zero := by
    rw [← A.parity_add, a_add_right_neg, a_parity_zero]
  have h := congrArg (A.add (A.neg (A.parity a))) hsum
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, a_add_zero] at h
  exact h

private theorem hom_map_zero {R : CommRingData} {A B : DGAlg R} (φ : DGAlgHom A B) :
    φ.toFun A.zero = B.zero := by
  have h1 := φ.map_add A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (B.add (B.neg (φ.toFun A.zero))) h1
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2.symm

private theorem hom_map_neg {R : CommRingData} {A B : DGAlg R} (φ : DGAlgHom A B) (x : A.Carrier) :
    φ.toFun (A.neg x) = B.neg (φ.toFun x) := by
  have hsum : B.add (φ.toFun x) (φ.toFun (A.neg x)) = B.zero := by
    rw [← φ.map_add, a_add_right_neg, hom_map_zero]
  have h := congrArg (B.add (B.neg (φ.toFun x))) hsum
  rw [← B.add_assoc, B.add_left_neg, B.zero_add, a_add_zero] at h
  exact h

/-! ## 2. Finite-sum lemmas over Fin n -/

private theorem sumFinA_zero {R : CommRingData} (A : DGAlg R) :
    ∀ {n : Nat}, sumFinA A (fun _ : Fin n => A.zero) = A.zero
  | 0 => rfl
  | _ + 1 => by
    change A.add (sumFinA A (fun _ => A.zero)) A.zero = A.zero
    rw [sumFinA_zero, A.zero_add]

private theorem sumFinA_congr {R : CommRingData} (A : DGAlg R) :
    ∀ {n : Nat} {f g : Fin n → A.Carrier}, (∀ i, f i = g i) → sumFinA A f = sumFinA A g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    change A.add (sumFinA A (fun i => _)) _ = A.add (sumFinA A (fun i => _)) _
    rw [sumFinA_congr A (fun i => h i.castSucc), h (Fin.last _)]

private theorem sumFinA_add {R : CommRingData} (A : DGAlg R) :
    ∀ {n : Nat} (f g : Fin n → A.Carrier),
      sumFinA A (fun i => A.add (f i) (g i)) = A.add (sumFinA A f) (sumFinA A g)
  | 0, _, _ => (A.zero_add A.zero).symm
  | _ + 1, f, g => by
    change A.add (sumFinA A (fun i => A.add (f i.castSucc) (g i.castSucc)))
        (A.add (f (Fin.last _)) (g (Fin.last _))) =
      A.add (A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _)))
        (A.add (sumFinA A (fun i => g i.castSucc)) (g (Fin.last _)))
    rw [sumFinA_add A, a_add_add_add_comm]

private theorem sumFinA_neg {R : CommRingData} (A : DGAlg R) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      sumFinA A (fun i => A.neg (f i)) = A.neg (sumFinA A f)
  | 0, _ => (a_neg_zero A).symm
  | _ + 1, f => by
    change A.add (sumFinA A (fun i => A.neg (f i.castSucc))) (A.neg (f (Fin.last _))) =
      A.neg (A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _)))
    rw [sumFinA_neg A, a_neg_add]

private theorem sumFinA_smul {R : CommRingData} (A : DGAlg R) (r : R.Carrier) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      sumFinA A (fun i => A.smul r (f i)) = A.smul r (sumFinA A f)
  | 0, _ => (a_smul_zero A r).symm
  | _ + 1, f => by
    change A.add (sumFinA A (fun i => A.smul r (f i.castSucc))) (A.smul r (f (Fin.last _))) =
      A.smul r (A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _)))
    rw [sumFinA_smul A r, A.smul_add]

private theorem sumFinA_mul_right {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      sumFinA A (fun i => A.mul (f i) a) = A.mul (sumFinA A f) a
  | 0, _ => (a_zero_mul A a).symm
  | _ + 1, f => by
    change A.add (sumFinA A (fun i => A.mul (f i.castSucc) a)) (A.mul (f (Fin.last _)) a) =
      A.mul (A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _))) a
    rw [sumFinA_mul_right A a, A.right_distrib]

private theorem sumFinA_mul_left {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      sumFinA A (fun i => A.mul a (f i)) = A.mul a (sumFinA A f)
  | 0, _ => (a_mul_zero A a).symm
  | _ + 1, f => by
    change A.add (sumFinA A (fun i => A.mul a (f i.castSucc))) (A.mul a (f (Fin.last _))) =
      A.mul a (A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _)))
    rw [sumFinA_mul_left A a, A.left_distrib]

private theorem sumFinA_d {R : CommRingData} (A : DGAlg R) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      A.d (sumFinA A f) = sumFinA A (fun i => A.d (f i))
  | 0, _ => a_d_zero A
  | _ + 1, f => by
    change A.d (A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _))) =
      A.add (sumFinA A (fun i => A.d (f i.castSucc))) (A.d (f (Fin.last _)))
    rw [A.d_add, sumFinA_d A]

private theorem sumFinA_parity {R : CommRingData} (A : DGAlg R) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      A.parity (sumFinA A f) = sumFinA A (fun i => A.parity (f i))
  | 0, _ => a_parity_zero A
  | _ + 1, f => by
    change A.parity (A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _))) =
      A.add (sumFinA A (fun i => A.parity (f i.castSucc))) (A.parity (f (Fin.last _)))
    rw [A.parity_add, sumFinA_parity A]

private theorem sumFinA_comm {R : CommRingData} (A : DGAlg R) :
    ∀ {m n : Nat} (f : Fin m → Fin n → A.Carrier),
      sumFinA A (fun i => sumFinA A (fun j => f i j)) =
        sumFinA A (fun j => sumFinA A (fun i => f i j))
  | 0, _, _ => (sumFinA_zero A).symm
  | _ + 1, _, f => by
    change A.add (sumFinA A (fun i => sumFinA A (fun j => f i.castSucc j)))
        (sumFinA A (fun j => f (Fin.last _) j)) =
      sumFinA A (fun j => A.add (sumFinA A (fun i => f i.castSucc j)) (f (Fin.last _) j))
    rw [sumFinA_comm A, ← sumFinA_add A]

private theorem sumFinR_smul {R : CommRingData} (A : DGAlg R) (a : A.Carrier) :
    ∀ {n : Nat} (c : Fin n → R.Carrier),
      A.smul (sumFinR R c) a = sumFinA A (fun i => A.smul (c i) a)
  | 0, _ => a_zero_smul A a
  | _ + 1, c => by
    change A.smul (R.add (sumFinR R (fun i => c i.castSucc)) (c (Fin.last _))) a =
      A.add (sumFinA A (fun i => A.smul (c i.castSucc) a)) (A.smul (c (Fin.last _)) a)
    rw [A.add_smul, sumFinR_smul A a]

private theorem sumFinA_hom {R : CommRingData} {A B : DGAlg R} (φ : DGAlgHom A B) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      φ.toFun (sumFinA A f) = sumFinA B (fun i => φ.toFun (f i))
  | 0, _ => hom_map_zero φ
  | _ + 1, f => by
    change φ.toFun (A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _))) =
      B.add (sumFinA B (fun i => φ.toFun (f i.castSucc))) (φ.toFun (f (Fin.last _)))
    rw [φ.map_add, sumFinA_hom φ]

private theorem sumFinA_ite_eq {R : CommRingData} (A : DGAlg R) :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → A.Carrier),
      sumFinA A (fun i => if i = k then f i else A.zero) = f k
  | 0, k, _ => Fin.elim0 k
  | m + 1, k, f => by
    refine Fin.lastCases ?_ ?_ k
    · change A.add (sumFinA A (fun i : Fin m => if i.castSucc = Fin.last m then f i.castSucc else A.zero))
          (if Fin.last m = Fin.last m then f (Fin.last m) else A.zero) = f (Fin.last m)
      have hzero : sumFinA A (fun i : Fin m =>
          if i.castSucc = Fin.last m then f i.castSucc else A.zero) = A.zero := by
        rw [sumFinA_congr A (g := fun _ => A.zero) (fun i => by
          have hne : i.castSucc ≠ Fin.last m := fun heq => Nat.ne_of_lt i.2 (congrArg Fin.val heq)
          rw [if_neg hne]), sumFinA_zero]
      rw [hzero, if_pos rfl, A.zero_add]
    · intro j
      change A.add (sumFinA A (fun i : Fin m => if i.castSucc = j.castSucc then f i.castSucc else A.zero))
          (if Fin.last m = j.castSucc then f (Fin.last m) else A.zero) = f j.castSucc
      have hne : Fin.last m ≠ j.castSucc := fun heq => Nat.ne_of_lt j.2 (congrArg Fin.val heq.symm)
      rw [if_neg hne, a_add_zero]
      have hcongr : sumFinA A (fun i : Fin m => if i.castSucc = j.castSucc then f i.castSucc else A.zero) =
          sumFinA A (fun i : Fin m => if i = j then f i.castSucc else A.zero) := by
        apply sumFinA_congr
        intro i
        by_cases h : i = j
        · subst h; rw [if_pos rfl, if_pos rfl]
        · have h' : i.castSucc ≠ j.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          rw [if_neg h', if_neg h]
      rw [hcongr]
      exact sumFinA_ite_eq A j (fun i => f i.castSucc)

private theorem sumFinA_ite_eq_symm {R : CommRingData} (A : DGAlg R) {n : Nat}
    (k : Fin n) (f : Fin n → A.Carrier) :
    sumFinA A (fun i => if k = i then f i else A.zero) = f k := by
  rw [sumFinA_congr A (g := fun i => if i = k then f i else A.zero) (fun i => by
    by_cases h : i = k
    · subst h; rw [if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h])]
  exact sumFinA_ite_eq A k f

private theorem sumFinA_counit_left {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (i : Fin C.rank) (f : Fin C.rank → A.Carrier) :
    sumFinA A (fun j => A.smul (C.ε j) (sumFinA A (fun k => A.smul (C.Δ i j k) (f k)))) = f i := by
  have h1 : sumFinA A (fun j => A.smul (C.ε j) (sumFinA A (fun k => A.smul (C.Δ i j k) (f k)))) =
      sumFinA A (fun j => sumFinA A (fun k => A.smul (R.mul (C.ε j) (C.Δ i j k)) (f k))) := by
    apply sumFinA_congr; intro j
    rw [← sumFinA_smul A (C.ε j)]
    apply sumFinA_congr; intro k
    rw [← A.mul_smul]
  rw [h1, sumFinA_comm A]
  have h2 : sumFinA A (fun k => sumFinA A (fun j => A.smul (R.mul (C.ε j) (C.Δ i j k)) (f k))) =
      sumFinA A (fun k => if i = k then f k else A.zero) := by
    apply sumFinA_congr; intro k
    rw [← sumFinR_smul A (f k), C.counit_left i k]
    by_cases h : i = k
    · subst h; rw [if_pos rfl, if_pos rfl, A.one_smul]
    · rw [if_neg h, if_neg h, a_zero_smul]
  rw [h2]
  exact sumFinA_ite_eq_symm A i f

private theorem sumFinA_counit_right {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (j : Fin C.rank) (f : Fin C.rank → A.Carrier) :
    sumFinA A (fun k => A.smul (C.ε k) (sumFinA A (fun i => A.smul (C.Δ i j k) (f i)))) = f j := by
  have h1 : sumFinA A (fun k => A.smul (C.ε k) (sumFinA A (fun i => A.smul (C.Δ i j k) (f i)))) =
      sumFinA A (fun k => sumFinA A (fun i => A.smul (R.mul (C.Δ i j k) (C.ε k)) (f i))) := by
    apply sumFinA_congr; intro k
    rw [← sumFinA_smul A (C.ε k)]
    apply sumFinA_congr; intro i
    rw [← A.mul_smul, R.mul_comm (C.ε k) (C.Δ i j k)]
  rw [h1, sumFinA_comm A]
  have h2 : sumFinA A (fun i => sumFinA A (fun k => A.smul (R.mul (C.Δ i j k) (C.ε k)) (f i))) =
      sumFinA A (fun i => if i = j then f i else A.zero) := by
    apply sumFinA_congr; intro i
    rw [← sumFinR_smul A (f i), C.counit_right i j]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl, A.one_smul]
    · rw [if_neg h, if_neg h, a_zero_smul]
  rw [h2]
  exact sumFinA_ite_eq A j f

/-- Expanding any additive functional `L : (Fin n → A.Carrier) → A.Carrier` on basis tensors. -/
private theorem lin_expand_aux {R : CommRingData} (A : DGAlg R) {n : Nat}
    (L : (Fin n → A.Carrier) → A.Carrier)
    (hL_add : ∀ f g, L (fun i => A.add (f i) (g i)) = A.add (L f) (L g))
    (f : Fin n → A.Carrier) :
    ∀ (m : Nat) (hm : m ≤ n),
      L (fun i => if i.1 < m then f i else A.zero) =
        sumFinA A (fun k : Fin m =>
          L (fun i => if i = ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ then f i else A.zero))
  | 0, _ => by
    have hzero : L (fun _ => A.zero) = A.zero := by
      have h1 := hL_add (fun _ => A.zero) (fun _ => A.zero)
      have heq : (fun _ : Fin n => A.add A.zero A.zero) = (fun _ : Fin n => A.zero) :=
        funext fun _ => A.zero_add A.zero
      rw [heq] at h1
      have h2 := congrArg (A.add (A.neg (L (fun _ => A.zero)))) h1
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
      exact h2.symm
    have hcongr : (fun i : Fin n => if i.1 < 0 then f i else A.zero) = (fun _ => A.zero) :=
      funext fun i => if_neg (Nat.not_lt_zero i.1)
    rw [hcongr]
    exact hzero
  | m + 1, hm => by
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    have hsplit : (fun i : Fin n => if i.1 < m + 1 then f i else A.zero) =
        (fun i : Fin n => A.add (if i.1 < m then f i else A.zero)
          (if i = ⟨m, hm⟩ then f i else A.zero)) := by
      funext i
      by_cases hlt : i.1 < m
      · have hlt' : i.1 < m + 1 := Nat.lt_succ_of_lt hlt
        have hne : i ≠ ⟨m, hm⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        rw [if_pos hlt', if_pos hlt, if_neg hne, a_add_zero]
      · by_cases heq : i.1 = m
        · have hlt' : i.1 < m + 1 := by rw [heq]; exact Nat.lt_succ_self m
          have hfin : i = ⟨m, hm⟩ := Fin.ext heq
          rw [if_pos hlt', if_neg hlt, if_pos hfin, A.zero_add]
        · have hnot : ¬ (i.1 < m + 1) := fun h =>
            heq (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_lt hlt))
          have hne : i ≠ ⟨m, hm⟩ := fun h => heq (congrArg Fin.val h)
          rw [if_neg hnot, if_neg hlt, if_neg hne, A.zero_add]
    rw [hsplit, hL_add, lin_expand_aux A L hL_add f m hm']
    rfl

private theorem lin_expand {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (L : TensorCarr C A → A.Carrier)
    (hL_add : ∀ f g, L (fun i => A.add (f i) (g i)) = A.add (L f) (L g))
    (f : TensorCarr C A) :
    L f = sumFinA A (fun i => L (basisTensor i (f i))) := by
  have h1 := lin_expand_aux A L hL_add f C.rank (Nat.le_refl _)
  have hf : (fun i : Fin C.rank => if i.1 < C.rank then f i else A.zero) = f :=
    funext fun i => if_pos i.2
  rw [hf] at h1
  rw [h1]
  apply sumFinA_congr
  intro k
  have hk : (fun i : Fin C.rank => if i = ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_refl _)⟩ then f i else A.zero) =
      basisTensor k (f k) := by
    funext i
    by_cases h : i = k
    · subst h; rw [if_pos rfl]; exact (if_pos rfl).symm
    · rw [if_neg h]; exact (if_neg h).symm
  rw [hk]

/-! ## 3. Properties of the untwisted differential d_0 -/

private theorem d0_add {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (f g : TensorCarr C A) (j : Fin C.rank) :
    tensorDiff0 C A (fun i => A.add (f i) (g i)) j =
      A.add (tensorDiff0 C A f j) (tensorDiff0 C A g j) := by
  unfold tensorDiff0
  rw [sumFinA_congr A (fun i => A.smul_add (C.dC i j) (f i) (g i)), sumFinA_add A,
      A.d_add, A.smul_add, a_add_add_add_comm]

private theorem d0_smul {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (r : R.Carrier) (f : TensorCarr C A) (j : Fin C.rank) :
    tensorDiff0 C A (fun i => A.smul r (f i)) j = A.smul r (tensorDiff0 C A f j) := by
  unfold tensorDiff0
  rw [A.smul_add, ← sumFinA_smul A r, A.d_smul, ← A.mul_smul, R.mul_comm (signR R (C.deg j)) r,
      A.mul_smul]
  congr 1
  apply sumFinA_congr
  intro i
  rw [← A.mul_smul, ← A.mul_smul, R.mul_comm (C.dC i j) r]

private theorem d0_parity {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (f : TensorCarr C A) (j : Fin C.rank) :
    parityTensor (tensorDiff0 C A f) j = A.neg (tensorDiff0 C A (parityTensor f) j) := by
  unfold parityTensor tensorDiff0
  rw [A.parity_add, A.smul_add, sumFinA_parity, ← sumFinA_smul, A.parity_smul, A.parity_d,
      a_smul_neg, a_smul_neg, ← A.mul_smul, signR_sq, A.one_smul, a_neg_add]
  congr 1
  · rw [← sumFinA_neg]
    apply sumFinA_congr
    intro i
    rw [A.parity_smul, ← A.mul_smul, C.dC_sign i j, a_neg_smul, A.mul_smul,
        ← A.mul_smul (C.dC i j), R.mul_comm (C.dC i j), A.mul_smul]
  · rw [A.d_smul, ← A.mul_smul, signR_sq, A.one_smul]

private theorem d0_right_deriv {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (f : TensorCarr C A) (a : A.Carrier) (j : Fin C.rank) :
    tensorDiff0 C A (rAct f a) j =
      A.add (rAct (tensorDiff0 C A f) a j) (rAct (parityTensor f) (A.d a) j) := by
  unfold tensorDiff0 rAct parityTensor
  rw [A.d_mul, A.smul_add, A.right_distrib, A.add_assoc]
  congr 1
  · rw [← sumFinA_mul_right]
    apply sumFinA_congr
    intro i
    exact (A.smul_mul_assoc (C.dC i j) (f i) a).symm
  · rw [A.smul_mul_assoc, A.smul_mul_assoc]

private theorem d0_left_coderiv {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (f : TensorCarr C A) (j k : Fin C.rank) :
    sumFinA A (fun i => A.smul (C.Δ i j k) (tensorDiff0 C A f i)) =
      A.add
        (sumFinA A (fun p => A.smul (C.dC p j) (sumFinA A (fun i => A.smul (C.Δ i p k) (f i)))))
        (A.smul (signR R (C.deg j))
          (tensorDiff0 C A (fun m => sumFinA A (fun i => A.smul (C.Δ i j m) (f i))) k)) := by
  unfold tensorDiff0
  rw [sumFinA_congr A (fun i => A.smul_add (C.Δ i j k) _ _), sumFinA_add A]
  rw [A.smul_add, ← A.add_assoc]
  congr 1
  · -- First part: dC terms via C.Δ_chain
    have hs1 : sumFinA A (fun i => A.smul (C.Δ i j k) (sumFinA A (fun m => A.smul (C.dC m i) (f m)))) =
        sumFinA A (fun i => sumFinA A (fun m => A.smul (R.mul (C.dC m i) (C.Δ i j k)) (f m))) := by
      apply sumFinA_congr; intro i
      rw [← sumFinA_smul A (C.Δ i j k)]
      apply sumFinA_congr; intro m
      rw [← A.mul_smul, R.mul_comm (C.Δ i j k) (C.dC m i)]
    rw [hs1, sumFinA_comm A]
    have hs2 : sumFinA A (fun m => sumFinA A (fun i => A.smul (R.mul (C.dC m i) (C.Δ i j k)) (f m))) =
        sumFinA A (fun m => A.add
          (sumFinA A (fun p => A.smul (R.mul (C.Δ m p k) (C.dC p j)) (f m)))
          (sumFinA A (fun r => A.smul (R.mul (signR R (C.deg j)) (R.mul (C.Δ m j r) (C.dC r k))) (f m)))) := by
      apply sumFinA_congr; intro m
      rw [← sumFinR_smul A (f m), C.Δ_chain m j k, A.add_smul, sumFinR_smul A (f m), sumFinR_smul A (f m)]
    rw [hs2, sumFinA_add A]
    congr 1
    · rw [sumFinA_comm A]
      apply sumFinA_congr; intro p
      rw [← sumFinA_smul A (C.dC p j)]
      apply sumFinA_congr; intro m
      rw [← A.mul_smul, R.mul_comm (C.dC p j) (C.Δ m p k)]
    · rw [sumFinA_comm A, ← sumFinA_smul A (signR R (C.deg j))]
      apply sumFinA_congr; intro r
      rw [← sumFinA_smul A (C.dC r k), ← sumFinA_smul A (signR R (C.deg j))]
      apply sumFinA_congr; intro m
      rw [← A.mul_smul, ← A.mul_smul, R.mul_assoc, R.mul_comm (C.dC r k) (C.Δ m j r)]
  · -- Second part: dA terms via C.Δ_sign
    rw [sumFinA_d A, ← sumFinA_smul A (signR R (C.deg k)), ← sumFinA_smul A (signR R (C.deg j))]
    apply sumFinA_congr; intro i
    rw [A.d_smul, ← A.mul_smul, ← A.mul_smul, ← A.mul_smul,
        R.mul_comm (C.Δ i j k) (signR R (C.deg i)), ← C.Δ_sign i j k, R.mul_assoc]

private theorem d0_sq {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (f : TensorCarr C A) (l : Fin C.rank) :
    tensorDiff0 C A (tensorDiff0 C A f) l = A.zero := by
  unfold tensorDiff0
  rw [sumFinA_congr A (fun j => A.smul_add (C.dC j l) _ _), sumFinA_add A,
      A.d_add, A.smul_add, sumFinA_d A, A.d_smul, A.d_d, a_smul_zero, a_smul_zero, a_add_zero]
  have h1 : sumFinA A (fun j => A.smul (C.dC j l) (sumFinA A (fun i => A.smul (C.dC i j) (f i)))) =
      A.zero := by
    have hs1 : sumFinA A (fun j => A.smul (C.dC j l) (sumFinA A (fun i => A.smul (C.dC i j) (f i)))) =
        sumFinA A (fun j => sumFinA A (fun i => A.smul (R.mul (C.dC i j) (C.dC j l)) (f i))) := by
      apply sumFinA_congr; intro j
      rw [← sumFinA_smul A (C.dC j l)]
      apply sumFinA_congr; intro i
      rw [← A.mul_smul, R.mul_comm (C.dC j l) (C.dC i j)]
    rw [hs1, sumFinA_comm A]
    rw [sumFinA_congr A (g := fun _ => A.zero) (fun i => by
      rw [← sumFinR_smul A (f i), C.dC_sq i l, a_zero_smul])]
    exact sumFinA_zero A
  rw [h1, A.zero_add, ← sumFinA_smul A (signR R (C.deg l)), ← sumFinA_add A]
  rw [sumFinA_congr A (g := fun _ => A.zero) (fun j => by
    rw [A.d_smul, ← A.mul_smul, ← A.mul_smul, C.dC_sign j l, a_neg_smul,
        R.mul_comm (C.dC j l) (signR R (C.deg j)), a_add_right_neg])]
  exact sumFinA_zero A

/-! ## 4. Properties of capPerturb and the master twisted-square identity -/

private theorem cap_add {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier) (f g : TensorCarr C A) (j : Fin C.rank) :
    capPerturb τ (fun i => A.add (f i) (g i)) j =
      A.add (capPerturb τ f j) (capPerturb τ g j) := by
  unfold capPerturb
  rw [sumFinA_congr A (fun i => by
    rw [sumFinA_congr A (fun k => by rw [A.left_distrib, A.smul_add]), sumFinA_add A])]
  exact sumFinA_add A _ _

private theorem cap_smul {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier) (r : R.Carrier) (f : TensorCarr C A) (j : Fin C.rank) :
    capPerturb τ (fun i => A.smul r (f i)) j = A.smul r (capPerturb τ f j) := by
  unfold capPerturb
  rw [← sumFinA_smul A r]
  apply sumFinA_congr
  intro i
  rw [← sumFinA_smul A r]
  apply sumFinA_congr
  intro k
  rw [A.mul_smul_comm, ← A.mul_smul, ← A.mul_smul, R.mul_comm r]

private theorem cap_right_lin {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier) (f : TensorCarr C A) (a : A.Carrier) (j : Fin C.rank) :
    capPerturb τ (rAct f a) j = rAct (capPerturb τ f) a j := by
  unfold capPerturb rAct
  rw [← sumFinA_mul_right A a]
  apply sumFinA_congr
  intro i
  rw [← sumFinA_mul_right A a]
  apply sumFinA_congr
  intro k
  rw [A.smul_mul_assoc, A.mul_assoc]

private theorem cap_parity {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier)
    (hτ : ∀ k, A.parity (τ k) = A.neg (A.smul (signR R (C.deg k)) (τ k)))
    (f : TensorCarr C A) (j : Fin C.rank) :
    parityTensor (capPerturb τ f) j = A.neg (capPerturb τ (parityTensor f) j) := by
  unfold parityTensor capPerturb
  rw [sumFinA_parity, ← sumFinA_smul, ← sumFinA_neg]
  apply sumFinA_congr
  intro i
  rw [sumFinA_parity, ← sumFinA_smul, ← sumFinA_neg]
  apply sumFinA_congr
  intro k
  rw [A.parity_smul, A.parity_mul, hτ k, a_neg_mul, a_smul_neg, a_smul_neg,
      A.smul_mul_assoc, A.mul_smul_comm, ← A.mul_smul, ← A.mul_smul, ← A.mul_smul]
  congr 1
  have hsign : R.mul (R.mul (signR R (C.deg j)) (R.mul (signR R (C.deg j)) (C.Δ i j k))) (signR R (C.deg k)) =
      R.mul (R.mul (signR R (C.deg j)) (C.Δ i j k)) (signR R (C.deg i)) := by
    rw [← R.mul_assoc (signR R (C.deg j)) (signR R (C.deg j)), signR_sq, R.one_mul]
    rw [R.mul_assoc (signR R (C.deg j)), R.mul_comm (C.Δ i j k) (signR R (C.deg i)),
        ← C.Δ_sign i j k, ← R.mul_assoc (signR R (C.deg j)) (signR R (C.deg j)),
        signR_sq, R.one_mul, R.mul_comm]
  rw [hsign]

private theorem cap_left_colin {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier) (f : TensorCarr C A) (p q : Fin C.rank) :
    sumFinA A (fun j => A.smul (C.Δ j p q) (capPerturb τ f j)) =
      A.smul (signR R (C.deg p))
        (capPerturb τ (fun m => sumFinA A (fun i => A.smul (C.Δ i p m) (f i))) q) := by
  unfold capPerturb
  have hL : sumFinA A (fun j => A.smul (C.Δ j p q)
      (sumFinA A (fun i => sumFinA A (fun k => A.smul (R.mul (signR R (C.deg j)) (C.Δ i j k)) (A.mul (τ k) (f i)))))) =
      sumFinA A (fun j => sumFinA A (fun i => sumFinA A (fun k =>
        A.smul (R.mul (C.Δ j p q) (R.mul (signR R (C.deg j)) (C.Δ i j k))) (A.mul (τ k) (f i))))) := by
    apply sumFinA_congr; intro j
    rw [← sumFinA_smul A (C.Δ j p q)]
    apply sumFinA_congr; intro i
    rw [← sumFinA_smul A (C.Δ j p q)]
    apply sumFinA_congr; intro k
    rw [← A.mul_smul]
  rw [hL, sumFinA_comm A]
  rw [sumFinA_congr A (fun i => sumFinA_comm A _)]
  have hR : A.smul (signR R (C.deg p))
      (sumFinA A (fun m => sumFinA A (fun k =>
        A.smul (R.mul (signR R (C.deg q)) (C.Δ m q k))
          (A.mul (τ k) (sumFinA A (fun i => A.smul (C.Δ i p m) (f i))))))) =
      sumFinA A (fun i => sumFinA A (fun k => sumFinA A (fun m =>
        A.smul (R.mul (signR R (C.deg p)) (R.mul (R.mul (signR R (C.deg q)) (C.Δ m q k)) (C.Δ i p m)))
          (A.mul (τ k) (f i))))) := by
    have hR1 : A.smul (signR R (C.deg p))
        (sumFinA A (fun m => sumFinA A (fun k =>
          A.smul (R.mul (signR R (C.deg q)) (C.Δ m q k))
            (A.mul (τ k) (sumFinA A (fun i => A.smul (C.Δ i p m) (f i))))))) =
        sumFinA A (fun m => sumFinA A (fun k => sumFinA A (fun i =>
          A.smul (R.mul (signR R (C.deg p)) (R.mul (R.mul (signR R (C.deg q)) (C.Δ m q k)) (C.Δ i p m)))
            (A.mul (τ k) (f i))))) := by
      rw [← sumFinA_smul A (signR R (C.deg p))]
      apply sumFinA_congr; intro m
      rw [← sumFinA_smul A (signR R (C.deg p))]
      apply sumFinA_congr; intro k
      rw [← sumFinA_mul_left A (τ k), ← sumFinA_smul A (R.mul (signR R (C.deg q)) (C.Δ m q k)),
          ← sumFinA_smul A (signR R (C.deg p))]
      apply sumFinA_congr; intro i
      rw [A.mul_smul_comm, ← A.mul_smul, ← A.mul_smul, R.mul_assoc]
    rw [hR1, sumFinA_comm A]
    rw [sumFinA_congr A (fun k => sumFinA_comm A _)]
    rw [sumFinA_comm A]
  rw [hR]
  -- Both sides are now ∑_i ∑_k (...) • (τ k * f i)
  apply sumFinA_congr; intro i
  apply sumFinA_congr; intro k
  rw [← sumFinR_smul A (A.mul (τ k) (f i)), ← sumFinR_smul A (A.mul (τ k) (f i))]
  congr 1
  -- Goal in R: ∑_j Δ j p q * (sign j * Δ i j k) = ∑_m sign p * ((sign q * Δ m q k) * Δ i p m)
  have hlhs : sumFinR R (fun j => R.mul (C.Δ j p q) (R.mul (signR R (C.deg j)) (C.Δ i j k))) =
      R.mul (R.mul (signR R (C.deg p)) (signR R (C.deg q)))
        (sumFinR R (fun j => R.mul (C.Δ i j k) (C.Δ j p q))) := by
    have hmulR : ∀ {n : Nat} (r : R.Carrier) (g : Fin n → R.Carrier),
        R.mul r (sumFinR R g) = sumFinR R (fun j => R.mul r (g j)) := by
      intro n r g
      induction n with
      | zero => exact r_mul_zero R r
      | succ m ih =>
        change R.mul r (R.add (sumFinR R (fun j => g j.castSucc)) (g (Fin.last m))) =
          R.add (sumFinR R (fun j => R.mul r (g j.castSucc))) (R.mul r (g (Fin.last m)))
        rw [R.left_distrib, ih]
    rw [hmulR]
    have hcongrR : ∀ {n : Nat} {g₁ g₂ : Fin n → R.Carrier},
        (∀ j, g₁ j = g₂ j) → sumFinR R g₁ = sumFinR R g₂ := by
      intro n g₁ g₂ h
      induction n with
      | zero => rfl
      | succ m ih =>
        change R.add (sumFinR R (fun j => g₁ j.castSucc)) (g₁ (Fin.last m)) =
          R.add (sumFinR R (fun j => g₂ j.castSucc)) (g₂ (Fin.last m))
        rw [ih (fun j => h j.castSucc), h (Fin.last m)]
    apply hcongrR
    intro j
    rw [R.mul_comm (C.Δ i j k) (C.Δ j p q), ← R.mul_assoc,
        R.mul_comm (C.Δ j p q) (signR R (C.deg j)), ← C.Δ_sign j p q, R.mul_assoc,
        R.mul_assoc (signR R (C.deg q)), ← R.mul_assoc (signR R (C.deg p)) (signR R (C.deg q))]
  have hrhs : sumFinR R (fun m => R.mul (signR R (C.deg p))
      (R.mul (R.mul (signR R (C.deg q)) (C.Δ m q k)) (C.Δ i p m))) =
      R.mul (R.mul (signR R (C.deg p)) (signR R (C.deg q)))
        (sumFinR R (fun m => R.mul (C.Δ i p m) (C.Δ m q k))) := by
    have hmulR : ∀ {n : Nat} (r : R.Carrier) (g : Fin n → R.Carrier),
        R.mul r (sumFinR R g) = sumFinR R (fun j => R.mul r (g j)) := by
      intro n r g
      induction n with
      | zero => exact r_mul_zero R r
      | succ m ih =>
        change R.mul r (R.add (sumFinR R (fun j => g j.castSucc)) (g (Fin.last m))) =
          R.add (sumFinR R (fun j => R.mul r (g j.castSucc))) (R.mul r (g (Fin.last m)))
        rw [R.left_distrib, ih]
    rw [hmulR]
    have hcongrR : ∀ {n : Nat} {g₁ g₂ : Fin n → R.Carrier},
        (∀ j, g₁ j = g₂ j) → sumFinR R g₁ = sumFinR R g₂ := by
      intro n g₁ g₂ h
      induction n with
      | zero => rfl
      | succ m ih =>
        change R.add (sumFinR R (fun j => g₁ j.castSucc)) (g₁ (Fin.last m)) =
          R.add (sumFinR R (fun j => g₂ j.castSucc)) (g₂ (Fin.last m))
        rw [ih (fun j => h j.castSucc), h (Fin.last m)]
    apply hcongrR
    intro m
    rw [R.mul_assoc (signR R (C.deg p)), R.mul_assoc (signR R (C.deg q)),
        R.mul_comm (C.Δ m q k) (C.Δ i p m)]
  rw [hlhs, hrhs, C.coassoc i p q k]

/-- Master identity: for any parity-reversing `τ : Fin C.rank → A.Carrier`,
`(d_0 + ∂_τ)²(f)_l = ∑_{i, r} Δ(i, l, r) • (MC(τ)(r) * f(i))`. -/
private theorem twistedDiff_sq_eq {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier)
    (hτ : ∀ k, A.parity (τ k) = A.neg (A.smul (signR R (C.deg k)) (τ k)))
    (f : TensorCarr C A) (l : Fin C.rank) :
    twistedDiff τ (twistedDiff τ f) l =
      sumFinA A (fun i => sumFinA A (fun r => A.smul (C.Δ i l r) (A.mul (mcExpr τ r) (f i)))) := by
  -- Expand twistedDiff (twistedDiff f) = d0(d0 f) + d0(cap f) + cap(d0 f) + cap(cap f)
  have hexp : twistedDiff τ (twistedDiff τ f) l =
      A.add
        (A.add (tensorDiff0 C A (capPerturb τ f) l) (capPerturb τ (tensorDiff0 C A f) l))
        (capPerturb τ (capPerturb τ f) l) := by
    unfold twistedDiff
    rw [d0_add, cap_add, d0_sq, A.zero_add, A.add_assoc]
  rw [hexp]
  -- Unfold RHS into the 3 parts of mcExpr: dA(τ), τ∘dC, and τ⋆τ
  have hrhs_split :
      sumFinA A (fun i => sumFinA A (fun r => A.smul (C.Δ i l r) (A.mul (mcExpr τ r) (f i)))) =
      A.add
        (A.add
          (sumFinA A (fun i => sumFinA A (fun r => A.smul (C.Δ i l r) (A.mul (A.d (τ r)) (f i)))))
          (sumFinA A (fun i => sumFinA A (fun r =>
            A.smul (C.Δ i l r) (A.mul (sumFinA A (fun k => A.smul (C.dC r k) (τ k))) (f i))))))
        (sumFinA A (fun i => sumFinA A (fun r =>
          A.smul (C.Δ i l r)
            (A.mul (sumFinA A (fun q => sumFinA A (fun k =>
              A.smul (R.mul (signR R (C.deg q)) (C.Δ r q k)) (A.mul (τ q) (τ k))))) (f i))))) := by
    unfold mcExpr
    rw [sumFinA_congr A (fun i => by
      rw [sumFinA_congr A (fun r => by rw [A.right_distrib, A.right_distrib, A.smul_add, A.smul_add]),
          sumFinA_add A, sumFinA_add A]),
        sumFinA_add A, sumFinA_add A]
  rw [hrhs_split]
  congr 1
  · -- Part A: d0(cap f) + cap(d0 f) = dA(τ) part + (τ ∘ dC) part
    -- Compute d0(cap f) l:
    have hd0cap : tensorDiff0 C A (capPerturb τ f) l =
        A.add
          (sumFinA A (fun i => sumFinA A (fun k =>
            A.smul (sumFinR R (fun j => R.mul (signR R (C.deg j)) (R.mul (C.Δ i j k) (C.dC j l))))
              (A.mul (τ k) (f i)))))
          (A.add
            (sumFinA A (fun i => sumFinA A (fun k =>
              A.smul (C.Δ i l k) (A.mul (A.d (τ k)) (f i)))))
            (sumFinA A (fun i => sumFinA A (fun k =>
              A.neg (A.smul (R.mul (signR R (C.deg k)) (C.Δ i l k))
                (A.mul (τ k) (A.d (f i)))))))) := by
      unfold tensorDiff0 capPerturb
      congr 1
      · have hs1 : sumFinA A (fun j => A.smul (C.dC j l)
            (sumFinA A (fun i => sumFinA A (fun k =>
              A.smul (R.mul (signR R (C.deg j)) (C.Δ i j k)) (A.mul (τ k) (f i)))))) =
            sumFinA A (fun j => sumFinA A (fun i => sumFinA A (fun k =>
              A.smul (R.mul (C.dC j l) (R.mul (signR R (C.deg j)) (C.Δ i j k))) (A.mul (τ k) (f i))))) := by
          apply sumFinA_congr; intro j
          rw [← sumFinA_smul A (C.dC j l)]
          apply sumFinA_congr; intro i
          rw [← sumFinA_smul A (C.dC j l)]
          apply sumFinA_congr; intro k
          rw [← A.mul_smul]
        rw [hs1, sumFinA_comm A]
        rw [sumFinA_congr A (fun i => sumFinA_comm A _)]
        apply sumFinA_congr; intro i
        apply sumFinA_congr; intro k
        rw [sumFinR_smul A]
        apply sumFinA_congr; intro j
        congr 1
        rw [R.mul_comm (C.dC j l), R.mul_assoc]
      · rw [sumFinA_d A, ← sumFinA_smul A (signR R (C.deg l))]
        have hs2 : sumFinA A (fun i => A.smul (signR R (C.deg l))
            (A.d (sumFinA A (fun k => A.smul (R.mul (signR R (C.deg l)) (C.Δ i l k)) (A.mul (τ k) (f i)))))) =
            sumFinA A (fun i => sumFinA A (fun k => A.add
              (A.smul (C.Δ i l k) (A.mul (A.d (τ k)) (f i)))
              (A.neg (A.smul (R.mul (signR R (C.deg k)) (C.Δ i l k)) (A.mul (τ k) (A.d (f i))))))) := by
          apply sumFinA_congr; intro i
          rw [sumFinA_d A, ← sumFinA_smul A (signR R (C.deg l))]
          apply sumFinA_congr; intro k
          rw [A.d_smul, ← A.mul_smul, ← R.mul_assoc, signR_sq, R.one_mul,
              A.d_mul, hτ k, a_neg_mul, A.smul_mul_assoc, A.smul_add, a_smul_neg,
              ← A.mul_smul, R.mul_comm (C.Δ i l k) (signR R (C.deg k))]
        rw [hs2, sumFinA_congr A (fun i => sumFinA_add A _ _), sumFinA_add A]
    -- Compute cap(d0 f) l:
    have hcapd0 : capPerturb τ (tensorDiff0 C A f) l =
        A.add
          (sumFinA A (fun i => sumFinA A (fun k =>
            A.smul (sumFinR R (fun m => R.mul (signR R (C.deg l)) (R.mul (C.dC i m) (C.Δ m l k))))
              (A.mul (τ k) (f i)))))
          (sumFinA A (fun i => sumFinA A (fun k =>
            A.smul (R.mul (signR R (C.deg k)) (C.Δ i l k))
              (A.mul (τ k) (A.d (f i)))))) := by
      unfold capPerturb tensorDiff0
      rw [sumFinA_congr A (fun m => by
        rw [sumFinA_congr A (fun k => by rw [A.left_distrib, A.smul_add]), sumFinA_add A]),
        sumFinA_add A]
      congr 1
      · have hs1 : sumFinA A (fun m => sumFinA A (fun k =>
            A.smul (R.mul (signR R (C.deg l)) (C.Δ m l k))
              (A.mul (τ k) (sumFinA A (fun i => A.smul (C.dC i m) (f i)))))) =
            sumFinA A (fun m => sumFinA A (fun k => sumFinA A (fun i =>
              A.smul (R.mul (R.mul (signR R (C.deg l)) (C.Δ m l k)) (C.dC i m)) (A.mul (τ k) (f i))))) := by
          apply sumFinA_congr; intro m
          apply sumFinA_congr; intro k
          rw [← sumFinA_mul_left A (τ k), ← sumFinA_smul A]
          apply sumFinA_congr; intro i
          rw [A.mul_smul_comm, ← A.mul_smul]
        rw [hs1, sumFinA_comm A]
        rw [sumFinA_congr A (fun k => sumFinA_comm A _)]
        rw [sumFinA_comm A]
        apply sumFinA_congr; intro i
        apply sumFinA_congr; intro k
        rw [sumFinR_smul A]
        apply sumFinA_congr; intro m
        congr 1
        rw [R.mul_assoc, R.mul_comm (C.Δ m l k) (C.dC i m)]
      · apply sumFinA_congr; intro i
        apply sumFinA_congr; intro k
        rw [A.mul_smul_comm, ← A.mul_smul]
        congr 1
        rw [R.mul_assoc (signR R (C.deg l)), R.mul_comm (C.Δ i l k) (signR R (C.deg i)),
            ← C.Δ_sign i l k, ← R.mul_assoc (signR R (C.deg l)), signR_sq, R.one_mul]
    rw [hd0cap, hcapd0]
    -- Cancel the ± (τ k * d(f i)) terms!
    let T1 := sumFinA A (fun i => sumFinA A (fun k =>
      A.smul (sumFinR R (fun j => R.mul (signR R (C.deg j)) (R.mul (C.Δ i j k) (C.dC j l))))
        (A.mul (τ k) (f i))))
    let T2 := sumFinA A (fun i => sumFinA A (fun k =>
      A.smul (C.Δ i l k) (A.mul (A.d (τ k)) (f i))))
    let T3 := sumFinA A (fun i => sumFinA A (fun k =>
      A.smul (R.mul (signR R (C.deg k)) (C.Δ i l k)) (A.mul (τ k) (A.d (f i)))))
    let T4 := sumFinA A (fun i => sumFinA A (fun k =>
      A.smul (sumFinR R (fun m => R.mul (signR R (C.deg l)) (R.mul (C.dC i m) (C.Δ m l k))))
        (A.mul (τ k) (f i))))
    have hnegT3 : sumFinA A (fun i => sumFinA A (fun k =>
        A.neg (A.smul (R.mul (signR R (C.deg k)) (C.Δ i l k)) (A.mul (τ k) (A.d (f i)))))) =
        A.neg T3 := by
      rw [sumFinA_congr A (fun i => sumFinA_neg A _), sumFinA_neg A]
    change A.add (A.add T1 (A.add T2 (sumFinA A (fun i => sumFinA A (fun k =>
        A.neg (A.smul (R.mul (signR R (C.deg k)) (C.Δ i l k)) (A.mul (τ k) (A.d (f i)))))))))
        (A.add T4 T3) = _
    rw [hnegT3]
    have hcancel : A.add (A.add T1 (A.add T2 (A.neg T3))) (A.add T4 T3) =
        A.add T2 (A.add T1 T4) := by
      rw [← A.add_assoc T1 T2 (A.neg T3), a_add_add_add_comm A (A.add T1 T2) (A.neg T3) T4 T3,
          A.add_left_neg, a_add_zero, A.add_comm T1 T2, A.add_assoc]
    rw [hcancel]
    congr 1
    -- Show T1 + T4 = (τ ∘ dC) part using C.Δ_chain and C.dC_sign!
    have hT14 : A.add T1 T4 = sumFinA A (fun i => sumFinA A (fun k =>
        A.smul (sumFinR R (fun r => R.mul (C.Δ i l r) (C.dC r k))) (A.mul (τ k) (f i)))) := by
      unfold T1 T4
      rw [← sumFinA_add A]
      apply sumFinA_congr; intro i
      rw [← sumFinA_add A]
      apply sumFinA_congr; intro k
      rw [← A.add_smul]
      congr 1
      have hmulR : ∀ {n : Nat} (r : R.Carrier) (g : Fin n → R.Carrier),
          R.mul r (sumFinR R g) = sumFinR R (fun j => R.mul r (g j)) := by
        intro n r g
        induction n with
        | zero => exact r_mul_zero R r
        | succ m ih =>
          change R.mul r (R.add (sumFinR R (fun j => g j.castSucc)) (g (Fin.last m))) =
            R.add (sumFinR R (fun j => R.mul r (g j.castSucc))) (R.mul r (g (Fin.last m)))
          rw [R.left_distrib, ih]
      have hcongrR : ∀ {n : Nat} {g₁ g₂ : Fin n → R.Carrier},
          (∀ j, g₁ j = g₂ j) → sumFinR R g₁ = sumFinR R g₂ := by
        intro n g₁ g₂ h
        induction n with
        | zero => rfl
        | succ m ih =>
          change R.add (sumFinR R (fun j => g₁ j.castSucc)) (g₁ (Fin.last m)) =
            R.add (sumFinR R (fun j => g₂ j.castSucc)) (g₂ (Fin.last m))
          rw [ih (fun j => h j.castSucc), h (Fin.last m)]
      have hT4_eq : sumFinR R (fun m => R.mul (signR R (C.deg l)) (R.mul (C.dC i m) (C.Δ m l k))) =
          R.add
            (sumFinR R (fun j => R.mul (signR R (C.deg l)) (R.mul (C.Δ i j k) (C.dC j l))))
            (sumFinR R (fun r => R.mul (C.Δ i l r) (C.dC r k))) := by
        rw [← hmulR, C.Δ_chain i l k, R.left_distrib, hmulR, hmulR]
        congr 1
        apply hcongrR; intro r
        rw [← R.mul_assoc, signR_sq, R.one_mul]
      rw [hT4_eq, ← R.add_assoc]
      have hT1_neg : R.add
          (sumFinR R (fun j => R.mul (signR R (C.deg j)) (R.mul (C.Δ i j k) (C.dC j l))))
          (sumFinR R (fun j => R.mul (signR R (C.deg l)) (R.mul (C.Δ i j k) (C.dC j l)))) =
          R.zero := by
        have haddR : ∀ {n : Nat} (g₁ g₂ : Fin n → R.Carrier),
            R.add (sumFinR R g₁) (sumFinR R g₂) = sumFinR R (fun j => R.add (g₁ j) (g₂ j)) := by
          intro n g₁ g₂
          induction n with
          | zero => exact R.zero_add R.zero
          | succ m ih =>
            change R.add (R.add (sumFinR R (fun j => g₁ j.castSucc)) (g₁ (Fin.last m)))
                (R.add (sumFinR R (fun j => g₂ j.castSucc)) (g₂ (Fin.last m))) =
              R.add (sumFinR R (fun j => R.add (g₁ j.castSucc) (g₂ j.castSucc)))
                (R.add (g₁ (Fin.last m)) (g₂ (Fin.last m)))
            rw [← ih, R.add_assoc (sumFinR R (fun j => g₁ j.castSucc)),
                ← R.add_assoc (g₁ (Fin.last m)), R.add_comm (g₁ (Fin.last m)),
                R.add_assoc (sumFinR R (fun j => g₂ j.castSucc)), ← R.add_assoc]
        have hzeroR : ∀ {n : Nat}, sumFinR R (fun _ : Fin n => R.zero) = R.zero := by
          intro n
          induction n with
          | zero => rfl
          | succ m ih =>
            change R.add (sumFinR R (fun _ : Fin m => R.zero)) R.zero = R.zero
            rw [ih, R.zero_add]
        rw [haddR]
        rw [hcongrR (g₂ := fun _ => R.zero) (fun j => by
          rw [R.mul_comm (C.Δ i j k) (C.dC j l), ← R.mul_assoc (signR R (C.deg j)),
              ← R.mul_assoc (signR R (C.deg l)), C.dC_sign j l, r_neg_mul, r_add_right_neg])]
        exact hzeroR
      rw [hT1_neg, R.zero_add]
    rw [hT14]
    apply sumFinA_congr; intro i
    rw [sumFinA_congr A (fun k => sumFinR_smul A (A.mul (τ k) (f i)) _), sumFinA_comm A]
    apply sumFinA_congr; intro r
    rw [← sumFinA_mul_right A (f i), ← sumFinA_smul A (C.Δ i l r)]
    apply sumFinA_congr; intro k
    rw [A.smul_mul_assoc, ← A.mul_smul]
  · -- Part B: cap(cap f) = (τ ⋆ τ) part via C.coassoc and C.Δ_sign!
    unfold capPerturb
    have hL : sumFinA A (fun j => sumFinA A (fun q =>
        A.smul (R.mul (signR R (C.deg l)) (C.Δ j l q))
          (A.mul (τ q) (sumFinA A (fun i => sumFinA A (fun k =>
            A.smul (R.mul (signR R (C.deg j)) (C.Δ i j k)) (A.mul (τ k) (f i)))))))) =
        sumFinA A (fun j => sumFinA A (fun q => sumFinA A (fun i => sumFinA A (fun k =>
          A.smul (R.mul (R.mul (signR R (C.deg l)) (C.Δ j l q)) (R.mul (signR R (C.deg j)) (C.Δ i j k)))
            (A.mul (A.mul (τ q) (τ k)) (f i)))))) := by
      apply sumFinA_congr; intro j
      apply sumFinA_congr; intro q
      rw [← sumFinA_mul_left A (τ q), ← sumFinA_smul A (R.mul (signR R (C.deg l)) (C.Δ j l q))]
      apply sumFinA_congr; intro i
      rw [← sumFinA_mul_left A (τ q), ← sumFinA_smul A (R.mul (signR R (C.deg l)) (C.Δ j l q))]
      apply sumFinA_congr; intro k
      rw [A.mul_smul_comm, ← A.mul_smul, ← A.mul_assoc]
    rw [hL]
    -- Reorder LHS sums from (j, q, i, k) -> (i, q, k, j)
    rw [sumFinA_congr A (fun j => sumFinA_comm A _)]
    rw [sumFinA_comm A]
    rw [sumFinA_congr A (fun i => sumFinA_comm A _)]
    rw [sumFinA_congr A (fun i => sumFinA_congr A (fun q => sumFinA_comm A _))]
    have hR : sumFinA A (fun i => sumFinA A (fun r =>
        A.smul (C.Δ i l r)
          (A.mul (sumFinA A (fun q => sumFinA A (fun k =>
            A.smul (R.mul (signR R (C.deg q)) (C.Δ r q k)) (A.mul (τ q) (τ k))))) (f i)))) =
        sumFinA A (fun i => sumFinA A (fun q => sumFinA A (fun k => sumFinA A (fun r =>
          A.smul (R.mul (C.Δ i l r) (R.mul (signR R (C.deg q)) (C.Δ r q k)))
            (A.mul (A.mul (τ q) (τ k)) (f i)))))) := by
      have hR1 : sumFinA A (fun i => sumFinA A (fun r =>
          A.smul (C.Δ i l r)
            (A.mul (sumFinA A (fun q => sumFinA A (fun k =>
              A.smul (R.mul (signR R (C.deg q)) (C.Δ r q k)) (A.mul (τ q) (τ k))))) (f i)))) =
          sumFinA A (fun i => sumFinA A (fun r => sumFinA A (fun q => sumFinA A (fun k =>
            A.smul (R.mul (C.Δ i l r) (R.mul (signR R (C.deg q)) (C.Δ r q k)))
              (A.mul (A.mul (τ q) (τ k)) (f i)))))) := by
        apply sumFinA_congr; intro i
        apply sumFinA_congr; intro r
        rw [← sumFinA_mul_right A (f i), ← sumFinA_smul A (C.Δ i l r)]
        apply sumFinA_congr; intro q
        rw [← sumFinA_mul_right A (f i), ← sumFinA_smul A (C.Δ i l r)]
        apply sumFinA_congr; intro k
        rw [A.smul_mul_assoc, ← A.mul_smul]
      rw [hR1]
      rw [sumFinA_congr A (fun i => sumFinA_comm A _)]
      rw [sumFinA_congr A (fun i => sumFinA_congr A (fun q => sumFinA_comm A _))]
    rw [hR]
    -- Match each (i, q, k) term!
    apply sumFinA_congr; intro i
    apply sumFinA_congr; intro q
    apply sumFinA_congr; intro k
    rw [← sumFinR_smul A (A.mul (A.mul (τ q) (τ k)) (f i)),
        ← sumFinR_smul A (A.mul (A.mul (τ q) (τ k)) (f i))]
    congr 1
    -- Goal in R: ∑_j (sign l * Δ j l q) * (sign j * Δ i j k) = ∑_r Δ i l r * (sign q * Δ r q k)
    have hmulR : ∀ {n : Nat} (r : R.Carrier) (g : Fin n → R.Carrier),
        R.mul r (sumFinR R g) = sumFinR R (fun j => R.mul r (g j)) := by
      intro n r g
      induction n with
      | zero => exact r_mul_zero R r
      | succ m ih =>
        change R.mul r (R.add (sumFinR R (fun j => g j.castSucc)) (g (Fin.last m))) =
          R.add (sumFinR R (fun j => R.mul r (g j.castSucc))) (R.mul r (g (Fin.last m)))
        rw [R.left_distrib, ih]
    have hcongrR : ∀ {n : Nat} {g₁ g₂ : Fin n → R.Carrier},
        (∀ j, g₁ j = g₂ j) → sumFinR R g₁ = sumFinR R g₂ := by
      intro n g₁ g₂ h
      induction n with
      | zero => rfl
      | succ m ih =>
        change R.add (sumFinR R (fun j => g₁ j.castSucc)) (g₁ (Fin.last m)) =
          R.add (sumFinR R (fun j => g₂ j.castSucc)) (g₂ (Fin.last m))
        rw [ih (fun j => h j.castSucc), h (Fin.last m)]
    have hlhs : sumFinR R (fun j =>
        R.mul (R.mul (signR R (C.deg l)) (C.Δ j l q)) (R.mul (signR R (C.deg j)) (C.Δ i j k))) =
        R.mul (signR R (C.deg q)) (sumFinR R (fun j => R.mul (C.Δ i j k) (C.Δ j l q))) := by
      rw [hmulR]
      apply hcongrR; intro j
      have hs : R.mul (signR R (C.deg l)) (R.mul (signR R (C.deg j)) (C.Δ j l q)) =
          R.mul (signR R (C.deg q)) (C.Δ j l q) := by
        rw [← C.Δ_sign j l q, ← R.mul_assoc (signR R (C.deg l)),
            signR_sq, R.one_mul]
      rw [R.mul_comm (C.Δ i j k) (C.Δ j l q), ← R.mul_assoc (signR R (C.deg q)),
          ← hs, R.mul_assoc (signR R (C.deg l)),
          ← R.mul_assoc (C.Δ j l q) (signR R (C.deg j)),
          R.mul_comm (C.Δ j l q) (signR R (C.deg j)),
          ← R.mul_assoc]
    have hrhs : sumFinR R (fun r => R.mul (C.Δ i l r) (R.mul (signR R (C.deg q)) (C.Δ r q k))) =
        R.mul (signR R (C.deg q)) (sumFinR R (fun r => R.mul (C.Δ i l r) (C.Δ r q k))) := by
      rw [hmulR]
      apply hcongrR; intro r
      rw [← R.mul_assoc, R.mul_comm (C.Δ i l r) (signR R (C.deg q)), R.mul_assoc]
    rw [hlhs, hrhs, C.coassoc i l q k]

/-! ## 5. Clause 1: Gugenheim's Theorem (ACBundle C A ≃ TwistingCochain C A) -/

private theorem bundle_reconstruct {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (B : ACBundle C A) (f : TensorCarr C A) (j : Fin C.rank) :
    B.D f j = twistedDiff (extractCochain B) f j := by
  let δ : TensorCarr C A → TensorCarr C A :=
    fun g i => A.add (B.D g i) (A.neg (tensorDiff0 C A g i))
  have hδ_add : ∀ g₁ g₂ i, δ (fun m => A.add (g₁ m) (g₂ m)) i = A.add (δ g₁ i) (δ g₂ i) := by
    intro g₁ g₂ i
    change A.add (B.D _ i) (A.neg (tensorDiff0 C A _ i)) = _
    rw [B.D_add, d0_add, a_neg_add, a_add_add_add_comm]
  have hδ_rlin : ∀ g a i, δ (rAct g a) i = A.mul (δ g i) a := by
    intro g a i
    change A.add (B.D (rAct g a) i) (A.neg (tensorDiff0 C A (rAct g a) i)) =
      A.mul (A.add (B.D g i) (A.neg (tensorDiff0 C A g i))) a
    rw [B.D_right_deriv, d0_right_deriv, a_neg_add,
        a_add_add_add_comm A (rAct (B.D g) a i) _ (A.neg (rAct (tensorDiff0 C A g) a i)) _,
        a_add_right_neg, a_add_zero, A.right_distrib, a_neg_mul]
    rfl
  have hδ_lcolin : ∀ g p k,
      sumFinA A (fun i => A.smul (C.Δ i p k) (δ g i)) =
        A.smul (signR R (C.deg p))
          (δ (fun m => sumFinA A (fun i => A.smul (C.Δ i p m) (g i))) k) := by
    intro g p k
    change sumFinA A (fun i => A.smul (C.Δ i p k)
        (A.add (B.D g i) (A.neg (tensorDiff0 C A g i)))) =
      A.smul (signR R (C.deg p))
        (A.add (B.D _ k) (A.neg (tensorDiff0 C A _ k)))
    rw [sumFinA_congr A (fun i => by rw [A.smul_add, a_smul_neg]), sumFinA_add A,
        sumFinA_neg A, B.D_left_coderiv, d0_left_coderiv, a_neg_add,
        a_add_add_add_comm, a_add_right_neg, A.zero_add, A.smul_add, a_smul_neg]
  -- Apply counit_right to δ f j
  have hδ_eq : δ f j = capPerturb (extractCochain B) f j := by
    have h1 := (sumFinA_counit_right (C := C) (A := A) j (δ f)).symm
    rw [h1]
    rw [sumFinA_congr A (fun k => by rw [hδ_lcolin f j k, ← A.mul_smul,
        R.mul_comm (C.ε k) (signR R (C.deg j)), A.mul_smul]), sumFinA_smul A (signR R (C.deg j))]
    let gslice : TensorCarr C A := fun m => sumFinA A (fun i => A.smul (C.Δ i j m) (f i))
    change A.smul (signR R (C.deg j)) (counitEval (δ gslice)) = capPerturb (extractCochain B) f j
    have hL_add : ∀ g₁ g₂, counitEval (δ (fun m => A.add (g₁ m) (g₂ m))) =
        A.add (counitEval (δ g₁)) (counitEval (δ g₂)) := by
      intro g₁ g₂
      unfold counitEval
      rw [sumFinA_congr A (fun k => by rw [hδ_add, A.smul_add]), sumFinA_add A]
    rw [lin_expand (fun g => counitEval (δ g)) hL_add gslice]
    have hbasis : ∀ m (a : A.Carrier), basisTensor (C := C) m a = rAct (basisTensor m A.one) a := by
      intro m a; funext i; unfold basisTensor rAct; dsimp only
      by_cases h : i = m
      · subst h; rw [if_pos rfl, if_pos rfl, A.one_mul]
      · rw [if_neg h, if_neg h, a_zero_mul]
    have hextract : sumFinA A (fun m => counitEval (δ (basisTensor m (gslice m)))) =
        sumFinA A (fun m => A.mul (extractCochain B m) (gslice m)) := by
      apply sumFinA_congr; intro m
      rw [hbasis m (gslice m)]
      unfold counitEval extractCochain
      rw [sumFinA_congr A (fun k => by rw [hδ_rlin, ← A.smul_mul_assoc]), sumFinA_mul_right A]
      rfl
    rw [hextract]
    change A.smul (signR R (C.deg j))
        (sumFinA A (fun m => A.mul (extractCochain B m) (sumFinA A (fun i => A.smul (C.Δ i j m) (f i))))) =
      capPerturb (extractCochain B) f j
    unfold capPerturb
    have hcap : A.smul (signR R (C.deg j))
        (sumFinA A (fun m => A.mul (extractCochain B m) (sumFinA A (fun i => A.smul (C.Δ i j m) (f i))))) =
        sumFinA A (fun m => sumFinA A (fun i =>
          A.smul (R.mul (signR R (C.deg j)) (C.Δ i j m)) (A.mul (extractCochain B m) (f i)))) := by
      rw [← sumFinA_smul A (signR R (C.deg j))]
      apply sumFinA_congr; intro m
      rw [← sumFinA_mul_left A (extractCochain B m), ← sumFinA_smul A (signR R (C.deg j))]
      apply sumFinA_congr; intro i
      rw [A.mul_smul_comm, ← A.mul_smul]
    rw [hcap]
    exact sumFinA_comm A _
  -- B.D f j = d0 f j + δ f j = d0 f j + capPerturb (extractCochain B) f j
  unfold twistedDiff
  rw [← hδ_eq]
  change B.D f j = A.add (tensorDiff0 C A f j) (A.add (B.D f j) (A.neg (tensorDiff0 C A f j)))
  rw [A.add_comm (B.D f j), ← A.add_assoc, a_add_right_neg, A.zero_add]

private theorem extractCochain_parity {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (B : ACBundle C A) (k : Fin C.rank) :
    A.parity (extractCochain B k) = A.neg (A.smul (signR R (C.deg k)) (extractCochain B k)) := by
  unfold extractCochain counitEval
  rw [sumFinA_parity A]
  have h1 : sumFinA A (fun j => A.parity (A.smul (C.ε j)
      (A.add (B.D (basisTensor k A.one) j) (A.neg (tensorDiff0 C A (basisTensor k A.one) j))))) =
      sumFinA A (fun j => A.smul (C.ε j)
        (A.add (parityTensor (B.D (basisTensor k A.one)) j)
          (A.neg (parityTensor (tensorDiff0 C A (basisTensor k A.one)) j)))) := by
    apply sumFinA_congr; intro j
    unfold parityTensor
    rw [A.parity_smul, A.parity_add, a_parity_neg, A.smul_add, A.smul_add, a_smul_neg, a_smul_neg,
        ← A.mul_smul, ← A.mul_smul, R.mul_comm (C.ε j) (signR R (C.deg j)), C.ε_sign j]
  rw [h1]
  have hpar_basis : parityTensor (basisTensor (C := C) (A := A) k A.one) =
      fun i => A.smul (signR R (C.deg k)) (basisTensor k A.one i) := by
    funext i
    unfold parityTensor basisTensor
    by_cases h : i = k
    · subst h; rw [if_pos rfl, A.parity_one]
    · rw [if_neg h, a_parity_zero, a_smul_zero, a_smul_zero]
  have h2 : sumFinA A (fun j => A.smul (C.ε j)
      (A.add (parityTensor (B.D (basisTensor k A.one)) j)
        (A.neg (parityTensor (tensorDiff0 C A (basisTensor k A.one)) j)))) =
      sumFinA A (fun j => A.smul (signR R (C.deg k)) (A.neg (A.smul (C.ε j)
        (A.add (B.D (basisTensor k A.one) j) (A.neg (tensorDiff0 C A (basisTensor k A.one) j)))))) := by
    apply sumFinA_congr; intro j
    rw [B.D_parity, d0_parity, hpar_basis, B.D_smul, d0_smul, a_neg_neg,
        ← a_smul_neg, ← A.smul_add, ← A.mul_smul, R.mul_comm (C.ε j) (signR R (C.deg k)),
        A.mul_smul, ← a_smul_neg, a_neg_add, a_neg_neg]
  rw [h2, sumFinA_smul A (signR R (C.deg k)), sumFinA_neg A, a_smul_neg]

private def bundleToTwisting {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (B : ACBundle C A) : TwistingCochain C A where
  τ := extractCochain B
  τ_parity := extractCochain_parity B
  mc i := by
    have hτpar := extractCochain_parity B
    have hD_eq : B.D = twistedDiff (extractCochain B) :=
      funext fun f => funext fun j => bundle_reconstruct B f j
    have hsq : ∀ j, twistedDiff (extractCochain B)
        (twistedDiff (extractCochain B) (basisTensor i A.one)) j = A.zero := by
      intro j
      rw [← hD_eq]
      exact B.D_sq (basisTensor i A.one) j
    have hmc0 : counitEval (twistedDiff (extractCochain B)
        (twistedDiff (extractCochain B) (basisTensor i A.one))) = A.zero := by
      unfold counitEval
      rw [sumFinA_congr A (g := fun _ => A.zero) (fun j => by rw [hsq j, a_smul_zero]),
          sumFinA_zero]
    rw [← hmc0]
    unfold counitEval
    have heval : sumFinA A (fun j => A.smul (C.ε j)
        (twistedDiff (extractCochain B) (twistedDiff (extractCochain B) (basisTensor i A.one)) j)) =
        sumFinA A (fun j => A.smul (C.ε j)
          (sumFinA A (fun r => A.smul (C.Δ i j r) (mcExpr (extractCochain B) r)))) := by
      apply sumFinA_congr; intro j
      rw [twistedDiff_sq_eq (extractCochain B) hτpar (basisTensor i A.one) j]
      congr 1
      have hbt : sumFinA A (fun m => sumFinA A (fun r =>
          A.smul (C.Δ m j r) (A.mul (mcExpr (extractCochain B) r) (basisTensor i A.one m)))) =
          sumFinA A (fun m => if m = i then sumFinA A (fun r => A.smul (C.Δ m j r) (mcExpr (extractCochain B) r)) else A.zero) := by
        apply sumFinA_congr; intro m
        unfold basisTensor
        by_cases h : m = i
        · subst h; rw [if_pos rfl, if_pos rfl]
          apply sumFinA_congr; intro r; rw [A.mul_one]
        · rw [if_neg h, if_neg h]
          rw [sumFinA_congr A (g := fun _ => A.zero) (fun r => by rw [a_mul_zero, a_smul_zero]),
              sumFinA_zero]
      rw [hbt]
      exact sumFinA_ite_eq A i (fun m => sumFinA A (fun r => A.smul (C.Δ m j r) (mcExpr (extractCochain B) r)))
    rw [heval]
    exact (sumFinA_counit_left (C := C) (A := A) i (mcExpr (extractCochain B))).symm

private def twistingToBundle {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (T : TwistingCochain C A) : ACBundle C A where
  D := twistedDiff T.τ
  D_add f g j := by
    unfold twistedDiff
    rw [d0_add, cap_add, a_add_add_add_comm]
  D_smul r f j := by
    unfold twistedDiff
    rw [d0_smul, cap_smul, A.smul_add]
  D_parity f j := by
    unfold parityTensor twistedDiff
    rw [A.parity_add, A.smul_add]
    change A.add (parityTensor (tensorDiff0 C A f) j) (parityTensor (capPerturb T.τ f) j) =
      A.neg (A.add (tensorDiff0 C A (parityTensor f) j) (capPerturb T.τ (parityTensor f) j))
    rw [d0_parity, cap_parity T.τ T.τ_parity, a_neg_add]
  D_right_deriv f a j := by
    unfold twistedDiff
    rw [d0_right_deriv, cap_right_lin]
    unfold rAct
    change A.add (A.add (A.mul (tensorDiff0 C A f j) a) (A.mul (parityTensor f j) (A.d a)))
        (A.mul (capPerturb T.τ f j) a) =
      A.add (A.mul (A.add (tensorDiff0 C A f j) (capPerturb T.τ f j)) a)
        (A.mul (parityTensor f j) (A.d a))
    rw [A.right_distrib, A.add_assoc, A.add_comm (A.mul (parityTensor f j) (A.d a)), ← A.add_assoc]
  D_left_coderiv f j k := by
    unfold twistedDiff
    rw [sumFinA_congr A (fun i => A.smul_add (C.Δ i j k) _ _), sumFinA_add A,
        d0_left_coderiv, cap_left_colin, A.smul_add, A.add_assoc]
  D_sq f l := by
    rw [twistedDiff_sq_eq T.τ T.τ_parity f l]
    rw [sumFinA_congr A (g := fun _ => A.zero) (fun i => by
      rw [sumFinA_congr A (g := fun _ => A.zero) (fun r => by
        rw [T.mc r, a_zero_mul, a_smul_zero]), sumFinA_zero]), sumFinA_zero]

private def gugenheimEquiv {R : CommRingData} (C : FinDGCoalg R) (A : DGAlg R) :
    ACBundle C A ≃ TwistingCochain C A where
  toFun := bundleToTwisting
  invFun := twistingToBundle
  left_inv B := by
    cases B with
    | mk D h1 h2 h3 h4 h5 h6 =>
      dsimp only [twistingToBundle, bundleToTwisting]
      congr
      exact funext fun f => funext fun j => (bundle_reconstruct ⟨D, h1, h2, h3, h4, h5, h6⟩ f j).symm
  right_inv T := by
    cases T with
    | mk τ hpar hmc =>
      dsimp only [bundleToTwisting, twistingToBundle]
      congr
      funext i
      unfold extractCochain counitEval twistedDiff
      have hs1 : sumFinA A (fun j => A.smul (C.ε j)
          (A.add (A.add (tensorDiff0 C A (basisTensor i A.one) j) (capPerturb τ (basisTensor i A.one) j))
            (A.neg (tensorDiff0 C A (basisTensor i A.one) j)))) =
          sumFinA A (fun j => A.smul (C.ε j) (sumFinA A (fun k => A.smul (C.Δ i j k) (τ k)))) := by
        apply sumFinA_congr; intro j
        rw [A.add_comm (tensorDiff0 C A _ j), A.add_assoc, a_add_right_neg, a_add_zero]
        unfold capPerturb
        have hbt : sumFinA A (fun m => sumFinA A (fun k =>
            A.smul (R.mul (signR R (C.deg j)) (C.Δ m j k)) (A.mul (τ k) (basisTensor i A.one m)))) =
            sumFinA A (fun m => if m = i then sumFinA A (fun k =>
              A.smul (R.mul (signR R (C.deg j)) (C.Δ m j k)) (τ k)) else A.zero) := by
          apply sumFinA_congr; intro m
          unfold basisTensor
          by_cases h : m = i
          · subst h; rw [if_pos rfl, if_pos rfl]
            apply sumFinA_congr; intro k; rw [A.mul_one]
          · rw [if_neg h, if_neg h]
            rw [sumFinA_congr A (g := fun _ => A.zero) (fun k => by rw [a_mul_zero, a_smul_zero]),
                sumFinA_zero]
        rw [hbt, sumFinA_ite_eq A i (fun m => sumFinA A (fun k =>
            A.smul (R.mul (signR R (C.deg j)) (C.Δ m j k)) (τ k)))]
        rw [← sumFinA_smul A (C.ε j), ← sumFinA_smul A (C.ε j)]
        apply sumFinA_congr; intro k
        rw [← A.mul_smul, ← A.mul_smul, ← R.mul_assoc, R.mul_comm (C.ε j) (signR R (C.deg j)), C.ε_sign j]
      rw [hs1]
      exact sumFinA_counit_left (C := C) (A := A) i τ

private theorem clause1 :
    ∀ (R : CommRingData) (C : FinDGCoalg R) (A : DGAlg R),
      ∃ e : ACBundle C A ≃ TwistingCochain C A,
        (∀ B i, (e B).τ i = extractCochain B i) ∧
        (∀ T f j, (e.symm T).D f j = twistedDiff T.τ f j) ∧
        (∀ (B : ACBundle C A) f j, B.D f j = twistedDiff (extractCochain B) f j) :=
  fun _ C A =>
    ⟨gugenheimEquiv C A, fun _ _ => rfl, fun _ _ _ => rfl, fun B f j => bundle_reconstruct B f j⟩

/-! ## 6. Clause 2: Functorial pushforward along DGA morphisms -/

private theorem clause2 :
    ∀ (R : CommRingData) (C : FinDGCoalg R) (A A' : DGAlg R) (φ : DGAlgHom A A')
      (T : TwistingCochain C A),
      ∃ T' : TwistingCochain C A',
        (∀ i, T'.τ i = φ.toFun (T.τ i)) ∧
        (∀ f j, φ.toFun (twistedDiff T.τ f j) = twistedDiff T'.τ (fun i => φ.toFun (f i)) j) := by
  intro R C A A' φ T
  let T' : TwistingCochain C A' :=
    { τ := fun i => φ.toFun (T.τ i)
      τ_parity := fun k => by
        rw [← φ.map_parity, T.τ_parity k, hom_map_neg, φ.map_smul]
      mc := fun i => by
        have h := congrArg φ.toFun (T.mc i)
        rw [hom_map_zero] at h
        rw [← h]
        unfold mcExpr
        rw [φ.map_add, φ.map_add, φ.map_d, sumFinA_hom φ, sumFinA_hom φ]
        congr 1
        · congr 1
          apply sumFinA_congr; intro k
          exact (φ.map_smul (C.dC i k) (T.τ k)).symm
        · apply sumFinA_congr; intro q
          rw [sumFinA_hom φ]
          apply sumFinA_congr; intro k
          rw [φ.map_smul, φ.map_mul] }
  refine ⟨T', fun _ => rfl, fun f j => ?_⟩
  unfold twistedDiff tensorDiff0 capPerturb
  rw [φ.map_add, φ.map_add, sumFinA_hom φ, φ.map_smul, φ.map_d, sumFinA_hom φ]
  congr 1
  · congr 1
    apply sumFinA_congr; intro i
    exact φ.map_smul (C.dC i j) (f i)
  · apply sumFinA_congr; intro i
    rw [sumFinA_hom φ]
    apply sumFinA_congr; intro k
    rw [φ.map_smul, φ.map_mul]

/-! ## 7. Clause 3: Non-degenerate positive and negative witnesses -/

private theorem sumFinA_gamma2 (g : Fin gamma2Coalg.rank → dualNumDGAlg.Carrier) :
    sumFinA dualNumDGAlg g =
      dualNumDGAlg.add (dualNumDGAlg.add (g ⟨0, by decide⟩) (g ⟨1, by decide⟩)) (g ⟨2, by decide⟩) := by
  change dualNumDGAlg.add (dualNumDGAlg.add (dualNumDGAlg.add dualNumDGAlg.zero (g ⟨0, by decide⟩))
      (g ⟨1, by decide⟩)) (g ⟨2, by decide⟩) = _
  rw [dualNumDGAlg.zero_add]

private def epsDual : dualNumDGAlg.Carrier := ((0 : Int), (1 : Int))

private def gamma2GoodTwisting : TwistingCochain gamma2Coalg dualNumDGAlg where
  τ i := if i.1 = 1 then epsDual else dualNumDGAlg.zero
  τ_parity k := by
    rcases k with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      have hne : (2 : Nat) ≠ 1 := by decide
      dsimp only
      rw [if_neg hne, a_parity_zero, a_smul_zero, a_neg_zero]
    | n + 3 => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  mc i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

private theorem witness_positive :
    ∃ T : TwistingCochain gamma2Coalg dualNumDGAlg,
      T.τ ⟨1, by decide⟩ ≠ dualNumDGAlg.zero ∧
      ∃ f j, twistedDiff T.τ f j ≠ tensorDiff0 gamma2Coalg dualNumDGAlg f j := by
  refine ⟨gamma2GoodTwisting, ?_, basisTensor ⟨1, by decide⟩ dualNumDGAlg.one, ⟨0, by decide⟩, ?_⟩
  · intro h
    have h2 : (1 : Int) = 0 := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · intro h
    have h2 : (1 : Int) = 0 := congrArg Prod.snd h
    exact absurd h2 (by decide)

private theorem witness_mc_obstruction :
    (∀ k, intDGAlg.parity (gamma2BadCochain k) =
      intDGAlg.neg (intDGAlg.smul (signR intRing (gamma2Coalg.deg k)) (gamma2BadCochain k))) ∧
    mcExpr gamma2BadCochain ⟨2, by decide⟩ ≠ intDGAlg.zero ∧
    ∃ f j, twistedDiff gamma2BadCochain (twistedDiff gamma2BadCochain f) j ≠ intDGAlg.zero := by
  refine ⟨?_, ?_, basisTensor ⟨2, by decide⟩ intDGAlg.one, ⟨0, by decide⟩, ?_⟩
  · intro k
    rcases k with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      have h0 : gamma2BadCochain ⟨2, hk⟩ = intDGAlg.zero := rfl
      rw [h0, a_parity_zero, a_smul_zero, a_neg_zero]
    | n + 3 => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  · intro h
    have hval : mcExpr gamma2BadCochain ⟨2, by decide⟩ = (-1 : Int) := rfl
    have h0 : (-1 : Int) = 0 := hval.symm.trans h
    exact absurd h0 (by decide)
  · intro h
    have hval : twistedDiff gamma2BadCochain
        (twistedDiff gamma2BadCochain (basisTensor ⟨2, by decide⟩ intDGAlg.one)) ⟨0, by decide⟩ =
        (-1 : Int) := rfl
    have h0 : (-1 : Int) = 0 := hval.symm.trans h
    exact absurd h0 (by decide)

private def badNonColinearDiff :
    TensorCarr gamma2Coalg dualNumDGAlg → TensorCarr gamma2Coalg dualNumDGAlg :=
  fun f j =>
    if j.1 = 1 then dualNumDGAlg.mul epsDual (f ⟨2, by decide⟩)
    else dualNumDGAlg.zero

private theorem witness_non_colinear :
    ∃ D : TensorCarr gamma2Coalg dualNumDGAlg → TensorCarr gamma2Coalg dualNumDGAlg,
      (∀ f g j, D (fun i => dualNumDGAlg.add (f i) (g i)) j = dualNumDGAlg.add (D f j) (D g j)) ∧
      (∀ r f j, D (fun i => dualNumDGAlg.smul r (f i)) j = dualNumDGAlg.smul r (D f j)) ∧
      (∀ f j, parityTensor (D f) j = dualNumDGAlg.neg (D (parityTensor f) j)) ∧
      (∀ f a j, D (rAct f a) j =
        dualNumDGAlg.add (rAct (D f) a j) (rAct (parityTensor f) (dualNumDGAlg.d a) j)) ∧
      (∀ f j, D (D f) j = dualNumDGAlg.zero) ∧
      (∀ τ : Fin gamma2Coalg.rank → dualNumDGAlg.Carrier,
        ∃ f j, D f j ≠ twistedDiff τ f j) := by
  refine ⟨badNonColinearDiff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g j
    unfold badNonColinearDiff; dsimp only
    by_cases h : j.1 = 1
    · rw [if_pos h, if_pos h, if_pos h, dualNumDGAlg.left_distrib]
    · rw [if_neg h, if_neg h, if_neg h, dualNumDGAlg.zero_add]
  · intro r f j
    unfold badNonColinearDiff; dsimp only
    by_cases h : j.1 = 1
    · rw [if_pos h, if_pos h, dualNumDGAlg.mul_smul_comm]
    · rw [if_neg h, if_neg h, a_smul_zero]
  · intro f j
    unfold badNonColinearDiff parityTensor; dsimp only
    by_cases h : j.1 = 1
    · rw [if_pos h, if_pos h]
      rcases j with ⟨j, hj⟩
      change j = 1 at h
      subst h
      have h2 : signR intRing (gamma2Coalg.deg ⟨2, by decide⟩) = (1 : Int) := rfl
      have h1 : signR intRing (gamma2Coalg.deg ⟨1, by decide⟩) = (-1 : Int) := rfl
      rw [h2, h1, dualNumDGAlg.one_smul]
      rcases f ⟨2, by decide⟩ with ⟨a, b⟩
      apply Prod.ext
      · change (-1 : Int) * (0 * a) = -(0 * a)
        rw [Int.zero_mul, Int.mul_zero]; rfl
      · change (-1 : Int) * (0 * b + 1 * a) = -(0 * b + 1 * a)
        rw [Int.zero_mul, Int.zero_add, Int.one_mul, Int.neg_mul, Int.one_mul]
    · rw [if_neg h, if_neg h, a_parity_zero, a_smul_zero, a_neg_zero]
  · intro f a j
    unfold badNonColinearDiff rAct; dsimp only
    have hd0 : dualNumDGAlg.d a = dualNumDGAlg.zero := rfl
    rw [hd0, a_mul_zero, a_add_zero]
    by_cases h : j.1 = 1
    · rw [if_pos h, if_pos h, dualNumDGAlg.mul_assoc]
    · rw [if_neg h, if_neg h, a_zero_mul]
  · intro f j
    unfold badNonColinearDiff; dsimp only
    by_cases h : j.1 = 1
    · rw [if_pos h]
      have hne : (2 : Nat) ≠ 1 := by decide
      rw [if_neg hne, a_mul_zero]
    · rw [if_neg h]
  · intro τ
    cases (instDecidableEqProd (τ ⟨1, by decide⟩) dualNumDGAlg.zero :
        Decidable (τ ⟨1, by decide⟩ = dualNumDGAlg.zero)) with
    | isTrue hτ1 =>
      refine ⟨basisTensor ⟨2, by decide⟩ dualNumDGAlg.one, ⟨1, by decide⟩, ?_⟩
      intro heq
      have hL : badNonColinearDiff (basisTensor ⟨2, by decide⟩ dualNumDGAlg.one) ⟨1, by decide⟩ =
          epsDual := rfl
      have hR : twistedDiff τ (basisTensor ⟨2, by decide⟩ dualNumDGAlg.one) ⟨1, by decide⟩ =
          dualNumDGAlg.zero := by
        unfold twistedDiff tensorDiff0 capPerturb
        rw [sumFinA_gamma2, sumFinA_gamma2]
        rw [sumFinA_gamma2, sumFinA_gamma2, sumFinA_gamma2]
        have hbt0 : basisTensor (C := gamma2Coalg) ⟨2, by decide⟩ dualNumDGAlg.one ⟨0, by decide⟩ = dualNumDGAlg.zero := rfl
        have hbt1 : basisTensor (C := gamma2Coalg) ⟨2, by decide⟩ dualNumDGAlg.one ⟨1, by decide⟩ = dualNumDGAlg.zero := rfl
        have hbt2 : basisTensor (C := gamma2Coalg) ⟨2, by decide⟩ dualNumDGAlg.one ⟨2, by decide⟩ = dualNumDGAlg.one := rfl
        rw [hbt0, hbt1, hbt2, hτ1]
        have hd0 : ∀ a : dualNumDGAlg.Carrier, dualNumDGAlg.d a = dualNumDGAlg.zero := fun _ => rfl
        rw [hd0]
        have hΔ210 : gamma2Coalg.Δ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = intRing.zero := rfl
        have hΔ212 : gamma2Coalg.Δ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ = intRing.zero := rfl
        have hdC21 : gamma2Coalg.dC ⟨2, by decide⟩ ⟨1, by decide⟩ = intRing.zero := rfl
        have h00 : intRing.mul (signR intRing (gamma2Coalg.deg ⟨1, by decide⟩)) intRing.zero = intRing.zero := rfl
        have hz : ∀ x : dualNumDGAlg.Carrier, dualNumDGAlg.smul intRing.zero x = dualNumDGAlg.zero :=
          fun x => a_zero_smul dualNumDGAlg x
        rw [hΔ210, hΔ212, hdC21, h00]
        simp only [hz, a_mul_zero, a_zero_mul, a_smul_zero, dualNumDGAlg.zero_add]
      rw [hL, hR] at heq
      have h2 : (1 : Int) = 0 := congrArg Prod.snd heq
      exact absurd h2 (by decide)
    | isFalse hτ1 =>
      refine ⟨basisTensor ⟨1, by decide⟩ dualNumDGAlg.one, ⟨0, by decide⟩, ?_⟩
      intro heq
      have hL : badNonColinearDiff (basisTensor ⟨1, by decide⟩ dualNumDGAlg.one) ⟨0, by decide⟩ =
          dualNumDGAlg.zero := rfl
      have hR : twistedDiff τ (basisTensor ⟨1, by decide⟩ dualNumDGAlg.one) ⟨0, by decide⟩ =
          τ ⟨1, by decide⟩ := by
        unfold twistedDiff tensorDiff0 capPerturb
        rw [sumFinA_gamma2, sumFinA_gamma2]
        rw [sumFinA_gamma2, sumFinA_gamma2, sumFinA_gamma2]
        have hbt0 : basisTensor (C := gamma2Coalg) ⟨1, by decide⟩ dualNumDGAlg.one ⟨0, by decide⟩ = dualNumDGAlg.zero := rfl
        have hbt1 : basisTensor (C := gamma2Coalg) ⟨1, by decide⟩ dualNumDGAlg.one ⟨1, by decide⟩ = dualNumDGAlg.one := rfl
        have hbt2 : basisTensor (C := gamma2Coalg) ⟨1, by decide⟩ dualNumDGAlg.one ⟨2, by decide⟩ = dualNumDGAlg.zero := rfl
        rw [hbt0, hbt1, hbt2]
        have hd0 : ∀ a : dualNumDGAlg.Carrier, dualNumDGAlg.d a = dualNumDGAlg.zero := fun _ => rfl
        rw [hd0]
        have hΔ100 : gamma2Coalg.Δ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = intRing.zero := rfl
        have hΔ101 : gamma2Coalg.Δ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = intRing.one := rfl
        have hΔ102 : gamma2Coalg.Δ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ = intRing.zero := rfl
        have hdC10 : gamma2Coalg.dC ⟨1, by decide⟩ ⟨0, by decide⟩ = intRing.zero := rfl
        have hs0 : signR intRing (gamma2Coalg.deg ⟨0, by decide⟩) = intRing.one := rfl
        rw [hΔ100, hΔ101, hΔ102, hdC10, hs0]
        have h10 : intRing.mul intRing.one intRing.zero = intRing.zero := rfl
        have h11 : intRing.mul intRing.one intRing.one = intRing.one := rfl
        have hz : ∀ x : dualNumDGAlg.Carrier, dualNumDGAlg.smul intRing.zero x = dualNumDGAlg.zero :=
          fun x => a_zero_smul dualNumDGAlg x
        rw [h10, h11]
        simp only [dualNumDGAlg.one_smul, dualNumDGAlg.mul_one, hz, a_mul_zero,
            a_smul_zero, dualNumDGAlg.zero_add, a_add_zero]
      rw [hL, hR] at heq
      exact hτ1 heq.symm

private theorem main_proof :
    (∀ (R : CommRingData) (C : FinDGCoalg R) (A : DGAlg R),
      ∃ e : ACBundle C A ≃ TwistingCochain C A,
        (∀ B i, (e B).τ i = extractCochain B i) ∧
        (∀ T f j, (e.symm T).D f j = twistedDiff T.τ f j) ∧
        (∀ (B : ACBundle C A) f j, B.D f j = twistedDiff (extractCochain B) f j)) ∧
    (∀ (R : CommRingData) (C : FinDGCoalg R) (A A' : DGAlg R) (φ : DGAlgHom A A')
        (T : TwistingCochain C A),
      ∃ T' : TwistingCochain C A',
        (∀ i, T'.τ i = φ.toFun (T.τ i)) ∧
        (∀ f j, φ.toFun (twistedDiff T.τ f j) = twistedDiff T'.τ (fun i => φ.toFun (f i)) j)) ∧
    ((∃ T : TwistingCochain gamma2Coalg dualNumDGAlg,
        T.τ ⟨1, by decide⟩ ≠ dualNumDGAlg.zero ∧
        ∃ f j, twistedDiff T.τ f j ≠ tensorDiff0 gamma2Coalg dualNumDGAlg f j) ∧
     ((∀ k, intDGAlg.parity (gamma2BadCochain k) =
          intDGAlg.neg (intDGAlg.smul (signR intRing (gamma2Coalg.deg k)) (gamma2BadCochain k))) ∧
      mcExpr gamma2BadCochain ⟨2, by decide⟩ ≠ intDGAlg.zero ∧
      ∃ f j,
        twistedDiff gamma2BadCochain (twistedDiff gamma2BadCochain f) j ≠ intDGAlg.zero) ∧
     (∃ D : TensorCarr gamma2Coalg dualNumDGAlg → TensorCarr gamma2Coalg dualNumDGAlg,
        (∀ f g j, D (fun i => dualNumDGAlg.add (f i) (g i)) j = dualNumDGAlg.add (D f j) (D g j)) ∧
        (∀ r f j, D (fun i => dualNumDGAlg.smul r (f i)) j = dualNumDGAlg.smul r (D f j)) ∧
        (∀ f j, parityTensor (D f) j = dualNumDGAlg.neg (D (parityTensor f) j)) ∧
        (∀ f a j, D (rAct f a) j =
          dualNumDGAlg.add (rAct (D f) a j) (rAct (parityTensor f) (dualNumDGAlg.d a) j)) ∧
        (∀ f j, D (D f) j = dualNumDGAlg.zero) ∧
        (∀ τ : Fin gamma2Coalg.rank → dualNumDGAlg.Carrier,
          ∃ f j, D f j ≠ twistedDiff τ f j))) :=
  ⟨clause1, clause2, ⟨witness_positive, witness_mc_obstruction, witness_non_colinear⟩⟩

end OMA.S_mo_288895.Proof

theorem OMA.solution : type_of% @OMA.S_mo_288895.main :=
  OMA.S_mo_288895.Proof.main_proof
