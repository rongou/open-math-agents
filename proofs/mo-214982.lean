import OMAStatements.S_mo_214982

namespace OMA.P_mo_214982

open OMA.S_mo_214982

/-! ### Part 0: Constructive Ring, Finite Sum, Matrix, GL, and K1 Helpers -/

private lemma ring_zero_mul (R : ARing) (x : R.Carrier) : R.mul R.zero x = R.zero := by
  have h1 := R.right_distrib R.zero R.zero x
  rw [R.zero_add] at h1
  have h2 := congrArg (R.add (R.neg (R.mul R.zero x))) h1
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

private lemma ring_mul_zero (R : ARing) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h1 := R.left_distrib x R.zero R.zero
  rw [R.zero_add] at h1
  have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

private lemma ring_add_right_neg (R : ARing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm]; exact R.add_left_neg a

private lemma hom_map_zero {R S : ARing} (phi : ARingHom R S) : phi.toFun R.zero = S.zero := by
  have h1 := phi.map_add R.zero R.zero
  rw [R.zero_add] at h1
  have h2 := congrArg (S.add (S.neg (phi.toFun R.zero))) h1
  rw [S.add_left_neg, ← S.add_assoc, S.add_left_neg, S.zero_add] at h2
  exact h2.symm

private lemma finSum_congr (R : ARing) {n : Nat} {f g : Fin n → R.Carrier}
    (h : ∀ i : Fin n, f i = g i) : finSum R f = finSum R g := by
  congr 1; funext i; exact h i

private lemma finSum_zero (R : ARing) (n : Nat) : finSum R (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [finSum]; rw [ih, R.add_zero]

private lemma finSum_add (R : ARing) {n : Nat} (f g : Fin n → R.Carrier) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction n with
  | zero => exact (R.zero_add R.zero).symm
  | succ n ih =>
    dsimp only [finSum]
    rw [ih]
    simp only [R.add_assoc]
    apply congrArg (R.add _)
    rw [← R.add_assoc (finSum R _), R.add_comm (finSum R _) (f ⟨n, _⟩), R.add_assoc]

private lemma finSum_lmul (R : ARing) {n : Nat} (c : R.Carrier) (f : Fin n → R.Carrier) :
    R.mul c (finSum R f) = finSum R (fun i => R.mul c (f i)) := by
  induction n with
  | zero => exact ring_mul_zero R c
  | succ n ih => dsimp only [finSum]; rw [R.left_distrib, ih]

private lemma finSum_rmul (R : ARing) {n : Nat} (f : Fin n → R.Carrier) (c : R.Carrier) :
    R.mul (finSum R f) c = finSum R (fun i => R.mul (f i) c) := by
  induction n with
  | zero => exact ring_zero_mul R c
  | succ n ih => dsimp only [finSum]; rw [R.right_distrib, ih]

private lemma finSum_comm (R : ARing) {m k : Nat} (f : Fin m → Fin k → R.Carrier) :
    finSum R (fun i => finSum R (fun j => f i j)) =
    finSum R (fun j => finSum R (fun i => f i j)) := by
  induction m with
  | zero =>
    induction k with
    | zero => rfl
    | succ k ihk =>
      have h0 := ihk (fun i j => f i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      dsimp only [finSum] at h0 ⊢
      rw [← h0, R.zero_add]
  | succ m ihm =>
    dsimp only [finSum]
    rw [ihm, ← finSum_add]

private lemma finSum_single_eq (R : ARing) {n : Nat} (k0 : Fin n) (v : Fin n → R.Carrier) :
    finSum R (fun k : Fin n => if k0.val = k.val then v k else R.zero) = v k0 := by
  have hsum : ∀ (m : Nat) (hm : m ≤ n),
      finSum R (fun k : Fin m =>
        if k0.val = k.val then v ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ else R.zero) =
      if k0.val < m then v k0 else R.zero := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only [finSum]
      rw [if_neg (Nat.not_lt_zero k0.val)]
    | succ m ih =>
      intro hm
      dsimp only [finSum]
      rw [ih (Nat.le_of_succ_le hm)]
      if hlt : k0.val < m then
        rw [if_pos hlt, if_neg (Nat.ne_of_lt hlt), R.add_zero, if_pos (Nat.lt_succ_of_lt hlt)]
      else
        rw [if_neg hlt]
        if him : k0.val = m then
          have hfin : (⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ : Fin n) = k0 :=
            Fin.ext him.symm
          rw [if_pos him, hfin, R.zero_add, if_pos (by rw [him]; exact Nat.lt_succ_self m)]
        else
          have hnotlt : ¬ (k0.val < m + 1) := by
            intro hlt1
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt1) with
            | inl h => exact hlt h
            | inr h => exact him h
          rw [if_neg him, R.add_zero, if_neg hnotlt]
  have h := hsum n (Nat.le_refl n)
  rw [if_pos k0.isLt] at h
  exact h

private lemma finSum_single_eq_symm (R : ARing) {n : Nat} (k0 : Fin n) (v : Fin n → R.Carrier) :
    finSum R (fun k : Fin n => if k.val = k0.val then v k else R.zero) = v k0 := by
  have h : (fun k : Fin n => if k.val = k0.val then v k else R.zero) =
           (fun k : Fin n => if k0.val = k.val then v k else R.zero) := by
    funext k
    if hk : k.val = k0.val then
      rw [if_pos hk, if_pos hk.symm]
    else
      rw [if_neg hk, if_neg (fun h => hk h.symm)]
  rw [h]
  exact finSum_single_eq R k0 v

private lemma matMul_assoc (R : ARing) {n : Nat} (X Y W : Mat n R) :
    matMul R (matMul R X Y) W = matMul R X (matMul R Y W) := by
  funext i j
  dsimp only [matMul]
  have h1 : finSum R (fun k : Fin n => R.mul (finSum R (fun l : Fin n => R.mul (X i l) (Y l k))) (W k j)) =
            finSum R (fun k : Fin n => finSum R (fun l : Fin n => R.mul (R.mul (X i l) (Y l k)) (W k j))) := by
    apply finSum_congr; intro k; exact finSum_rmul R _ _
  rw [h1, finSum_comm]
  apply finSum_congr; intro l
  rw [finSum_lmul]
  apply finSum_congr; intro k
  exact R.mul_assoc _ _ _

private lemma matMul_id_left (R : ARing) {n : Nat} (X : Mat n R) :
    matMul R (matId n R) X = X := by
  funext i j
  dsimp only [matMul, matId]
  have h : (fun k : Fin n => R.mul (if i.val = k.val then R.one else R.zero) (X k j)) =
           (fun k : Fin n => if i.val = k.val then X k j else R.zero) := by
    funext k
    if hk : i.val = k.val then
      rw [if_pos hk, if_pos hk, R.one_mul]
    else
      rw [if_neg hk, if_neg hk, ring_zero_mul]
  rw [h]
  exact finSum_single_eq R i (fun k => X k j)

private lemma matMul_id_right (R : ARing) {n : Nat} (X : Mat n R) :
    matMul R X (matId n R) = X := by
  funext i j
  dsimp only [matMul, matId]
  have h : (fun k : Fin n => R.mul (X i k) (if k.val = j.val then R.one else R.zero)) =
           (fun k : Fin n => if k.val = j.val then X i k else R.zero) := by
    funext k
    if hk : k.val = j.val then
      rw [if_pos hk, if_pos hk, R.mul_one]
    else
      rw [if_neg hk, if_neg hk, ring_mul_zero]
  rw [h]
  exact finSum_single_eq_symm R j (fun k => X i k)

private lemma gl_ext {n : Nat} {R : ARing} {A B : GL n R} (hmat : A.mat = B.mat) : A = B := by
  have hinv : A.inv = B.inv := by
    calc A.inv = matMul R (matId n R) A.inv := (matMul_id_left R A.inv).symm
      _ = matMul R (matMul R B.inv B.mat) A.inv := by rw [B.inv_mul]
      _ = matMul R B.inv (matMul R B.mat A.inv) := matMul_assoc R B.inv B.mat A.inv
      _ = matMul R B.inv (matMul R A.mat A.inv) := by rw [hmat]
      _ = matMul R B.inv (matId n R) := by rw [A.mul_inv]
      _ = B.inv := matMul_id_right R B.inv
  cases A; cases B
  dsimp only at hmat hinv
  subst hmat; subst hinv; rfl

private lemma glMul_assoc {n : Nat} {R : ARing} (A B C : GL n R) :
    glMul (glMul A B) C = glMul A (glMul B C) :=
  gl_ext (matMul_assoc R A.mat B.mat C.mat)

private lemma glMul_one {n : Nat} {R : ARing} (A : GL n R) :
    glMul A (glOne n R) = A :=
  gl_ext (matMul_id_right R A.mat)

private lemma glOne_mul {n : Nat} {R : ARing} (A : GL n R) :
    glMul (glOne n R) A = A :=
  gl_ext (matMul_id_left R A.mat)

private lemma glMul_inv {n : Nat} {R : ARing} (A : GL n R) :
    glMul A (glInv A) = glOne n R :=
  gl_ext A.mul_inv

private lemma glInv_mul {n : Nat} {R : ARing} (A : GL n R) :
    glMul (glInv A) A = glOne n R :=
  gl_ext A.inv_mul

private lemma k1Mul_comm {n : Nat} {R : ARing} (x y : K1 n R) :
    k1Mul x y = k1Mul y x :=
  Quotient.inductionOn₂ x y (fun A B => Quotient.sound (K1Rel.comm A B))

private lemma k1Mul_assoc {n : Nat} {R : ARing} (x y z : K1 n R) :
    k1Mul (k1Mul x y) z = k1Mul x (k1Mul y z) :=
  Quotient.inductionOn₃ x y z (fun A B C => by
    change k1Mk (glMul (glMul A B) C) = k1Mk (glMul A (glMul B C))
    rw [glMul_assoc])

private lemma k1One_mul {n : Nat} {R : ARing} (x : K1 n R) :
    k1Mul (k1One n R) x = x :=
  Quotient.inductionOn x (fun A => by
    change k1Mk (glMul (glOne n R) A) = k1Mk A
    rw [glOne_mul])

private lemma k1_conj_eq {n : Nat} {R : ARing} (P A : GL n R) :
    k1Mk (glMul (glMul P A) (glInv P)) = k1Mk A := by
  calc k1Mk (glMul (glMul P A) (glInv P))
      = k1Mul (k1Mk (glMul P A)) (k1Mk (glInv P)) := rfl
    _ = k1Mul (k1Mk (glInv P)) (k1Mk (glMul P A)) := k1Mul_comm _ _
    _ = k1Mk (glMul (glInv P) (glMul P A)) := rfl
    _ = k1Mk (glMul (glMul (glInv P) P) A) := by rw [glMul_assoc]
    _ = k1Mk (glMul (glOne n R) A) := by rw [glInv_mul]
    _ = k1Mk A := by rw [glOne_mul]

/-! ### Part 1: Projection Formula for U_* o F_* -/

private lemma coord_zero {Z : CommARing} {A : ZAlgebra Z} {r : Nat}
    (B : FreeZAlgBasis A r) (i : Fin r) : B.coord A.E.zero i = Z.zero := by
  have h1 := B.coord_add A.E.zero A.E.zero i
  rw [A.E.zero_add] at h1
  have h2 := congrArg (Z.add (Z.neg (B.coord A.E.zero i))) h1
  rw [Z.add_left_neg, ← Z.add_assoc, Z.add_left_neg, Z.zero_add] at h2
  exact h2.symm

private lemma coord_finSum {Z : CommARing} {A : ZAlgebra Z} {r m : Nat}
    (B : FreeZAlgBasis A r) (f : Fin m → A.E.Carrier) (i : Fin r) :
    B.coord (finSum A.E f) i = finSum Z.toARing (fun k => B.coord (f k) i) := by
  induction m with
  | zero => exact coord_zero B i
  | succ m ih =>
    dsimp only [finSum]
    rw [B.coord_add, ih]

private lemma regRepMat_one {Z : CommARing} {A : ZAlgebra Z} {r : Nat}
    (B : FreeZAlgBasis A r) : regRepMat B A.E.one = matId r Z.toARing := by
  funext i j
  dsimp only [regRepMat, matId]
  rw [A.E.one_mul, B.coord_basis]

private lemma regRepMat_mul {Z : CommARing} {A : ZAlgebra Z} {r : Nat}
    (B : FreeZAlgBasis A r) (e1 e2 : A.E.Carrier) :
    regRepMat B (A.E.mul e1 e2) = matMul Z.toARing (regRepMat B e1) (regRepMat B e2) := by
  funext i j
  dsimp only [regRepMat, matMul]
  rw [A.E.mul_assoc]
  have hexp := B.expand (A.E.mul e2 (B.basis j))
  rw [← hexp, finSum_lmul, coord_finSum]
  apply finSum_congr
  intro k
  rw [← A.E.mul_assoc e1 (A.algMap.toFun _) (B.basis k),
      ← A.central (B.coord (A.E.mul e2 (B.basis j)) k) e1,
      A.E.mul_assoc, B.coord_smul, Z.mul_comm, hexp]

private def regRepGL {Z : CommARing} {A : ZAlgebra Z} {r : Nat}
    (B : FreeZAlgBasis A (r + 1)) (e : GL 1 A.E) : GL (r + 1) Z.toARing where
  mat := regRepMat B (e.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
  inv := regRepMat B (e.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
  mul_inv := by
    have he : A.E.mul (e.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
                      (e.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) = A.E.one := by
      have h := congrFun (congrFun e.mul_inv ⟨0, Nat.lt_succ_self 0⟩) ⟨0, Nat.lt_succ_self 0⟩
      dsimp only [matMul, matId, finSum] at h
      rw [A.E.zero_add, if_pos rfl] at h
      exact h
    rw [← regRepMat_mul, he, regRepMat_one]
  inv_mul := by
    have he : A.E.mul (e.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
                      (e.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) = A.E.one := by
      have h := congrFun (congrFun e.inv_mul ⟨0, Nat.lt_succ_self 0⟩) ⟨0, Nat.lt_succ_self 0⟩
      dsimp only [matMul, matId, finSum] at h
      rw [A.E.zero_add, if_pos rfl] at h
      exact h
    rw [← regRepMat_mul, he, regRepMat_one]

private lemma regRepGL_mul {Z : CommARing} {A : ZAlgebra Z} {r : Nat}
    (B : FreeZAlgBasis A (r + 1)) (e1 e2 : GL 1 A.E) :
    regRepGL B (glMul e1 e2) = glMul (regRepGL B e1) (regRepGL B e2) := by
  apply gl_ext
  dsimp only [regRepGL, glMul, matMul, finSum]
  rw [A.E.zero_add]
  exact regRepMat_mul B _ _

private def k1Res {Z : CommARing} {A : ZAlgebra Z} {r : Nat}
    (B : FreeZAlgBasis A (r + 1)) : K1 1 A.E → K1 (r + 1) Z.toARing :=
  Quotient.lift (fun e => k1Mk (regRepGL B e)) (fun e1 e2 h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | mul_compat _ _ ih1 ih2 =>
      rw [regRepGL_mul, regRepGL_mul]
      exact Quotient.sound (K1Rel.mul_compat (Quotient.exact ih1) (Quotient.exact ih2))
    | comm X Y =>
      rw [regRepGL_mul, regRepGL_mul]
      exact Quotient.sound (K1Rel.comm _ _))

private lemma k1Res_mul {Z : CommARing} {A : ZAlgebra Z} {r : Nat}
    (B : FreeZAlgBasis A (r + 1)) (x y : K1 1 A.E) :
    k1Res B (k1Mul x y) = k1Mul (k1Res B x) (k1Res B y) :=
  Quotient.inductionOn₂ x y (fun e1 e2 => by
    change k1Mk (regRepGL B (glMul e1 e2)) = k1Mk (glMul (regRepGL B e1) (regRepGL B e2))
    rw [regRepGL_mul])

private lemma gl1_mul_inv {R : ARing} (u : GL 1 R) :
    R.mul (u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
          (u.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) = R.one := by
  have h := congrFun (congrFun u.mul_inv ⟨0, Nat.lt_succ_self 0⟩) ⟨0, Nat.lt_succ_self 0⟩
  dsimp only [matMul, matId, finSum] at h
  rw [R.zero_add, if_pos rfl] at h
  exact h

private lemma gl1_inv_mul {R : ARing} (u : GL 1 R) :
    R.mul (u.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
          (u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) = R.one := by
  have h := congrFun (congrFun u.inv_mul ⟨0, Nat.lt_succ_self 0⟩) ⟨0, Nat.lt_succ_self 0⟩
  dsimp only [matMul, matId, finSum] at h
  rw [R.zero_add, if_pos rfl] at h
  exact h

/-- Diagonal matrix with arbitrary diagonal entries d : Fin n -> R.Carrier. -/
private def diagMat {n : Nat} (R : ARing) (d : Fin n → R.Carrier) : Mat n R :=
  fun i j => if i.val = j.val then d i else R.zero

private lemma matMul_diag {n : Nat} (R : ARing) (d1 d2 : Fin n → R.Carrier) :
    matMul R (diagMat R d1) (diagMat R d2) = diagMat R (fun i => R.mul (d1 i) (d2 i)) := by
  funext i j
  dsimp only [matMul, diagMat]
  have h : (fun k : Fin n =>
              R.mul (if i.val = k.val then d1 i else R.zero)
                    (if k.val = j.val then d2 k else R.zero)) =
           (fun k : Fin n =>
              if i.val = k.val then (if k.val = j.val then R.mul (d1 i) (d2 k) else R.zero) else R.zero) := by
    funext k
    if hik : i.val = k.val then
      rw [if_pos hik, if_pos hik]
      if hkj : k.val = j.val then
        rw [if_pos hkj, if_pos hkj]
      else
        rw [if_neg hkj, if_neg hkj, ring_mul_zero]
    else
      rw [if_neg hik, if_neg hik, ring_zero_mul]
  rw [h, finSum_single_eq R i (fun k => if k.val = j.val then R.mul (d1 i) (d2 k) else R.zero)]

private def diagGL {n : Nat} (R : ARing) (d dInv : Fin n → R.Carrier)
    (h1 : ∀ i : Fin n, R.mul (d i) (dInv i) = R.one)
    (h2 : ∀ i : Fin n, R.mul (dInv i) (d i) = R.one) : GL n R where
  mat := diagMat R d
  inv := diagMat R dInv
  mul_inv := by
    rw [matMul_diag]
    funext i j
    dsimp only [diagMat, matId]
    if h : i.val = j.val then rw [if_pos h, if_pos h, h1 i]
    else rw [if_neg h, if_neg h]
  inv_mul := by
    rw [matMul_diag]
    funext i j
    dsimp only [diagMat, matId]
    if h : i.val = j.val then rw [if_pos h, if_pos h, h2 i]
    else rw [if_neg h, if_neg h]

private def prefixDiag (r k : Nat) {Z : CommARing} (u : GL 1 Z.toARing) : GL (r + 1) Z.toARing :=
  diagGL Z.toARing
    (fun i => if i.val < k then u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one)
    (fun i => if i.val < k then u.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one)
    (fun i => by
      if h : i.val < k then rw [if_pos h, if_pos h]; exact gl1_mul_inv u
      else rw [if_neg h, if_neg h]; exact Z.one_mul Z.one)
    (fun i => by
      if h : i.val < k then rw [if_pos h, if_pos h]; exact gl1_inv_mul u
      else rw [if_neg h, if_neg h]; exact Z.one_mul Z.one)

private def elemDiagAt (r : Nat) (p : Fin (r + 1)) {Z : CommARing} (u : GL 1 Z.toARing) : GL (r + 1) Z.toARing :=
  diagGL Z.toARing
    (fun i => if i.val = p.val then u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one)
    (fun i => if i.val = p.val then u.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one)
    (fun i => by
      if h : i.val = p.val then rw [if_pos h, if_pos h]; exact gl1_mul_inv u
      else rw [if_neg h, if_neg h]; exact Z.one_mul Z.one)
    (fun i => by
      if h : i.val = p.val then rw [if_pos h, if_pos h]; exact gl1_inv_mul u
      else rw [if_neg h, if_neg h]; exact Z.one_mul Z.one)

/-- Transposition swapping 0 and p in Fin (r + 1). -/
private def swapFin {r : Nat} (p i : Fin (r + 1)) : Fin (r + 1) :=
  if i.val = 0 then p
  else if i.val = p.val then ⟨0, Nat.zero_lt_succ r⟩
  else i

private lemma swapFin_invol {r : Nat} (p i : Fin (r + 1)) :
    swapFin p (swapFin p i) = i := by
  dsimp only [swapFin]
  if hi0 : i.val = 0 then
    rw [if_pos hi0]
    if hp0 : p.val = 0 then
      rw [if_pos hp0]
      exact Fin.ext (hp0.trans hi0.symm)
    else
      rw [if_neg hp0, if_pos rfl]
      exact Fin.ext hi0.symm
  else
    rw [if_neg hi0]
    if hip : i.val = p.val then
      rw [if_pos hip, if_pos rfl]
      exact Fin.ext hip.symm
    else
      rw [if_neg hip, if_neg hi0, if_neg hip]

private lemma swapFin_eq_zero_iff {r : Nat} (p i : Fin (r + 1)) :
    (swapFin p i).val = 0 ↔ i.val = p.val := by
  constructor
  · intro h
    have h1 := congrArg Fin.val (swapFin_invol p i)
    have h2 : swapFin p (swapFin p i) = p := if_pos h
    rw [h2] at h1
    exact h1.symm
  · intro h
    dsimp only [swapFin]
    if hi0 : i.val = 0 then
      rw [if_pos hi0]; exact h.symm.trans hi0
    else
      rw [if_neg hi0, if_pos h]

private lemma swapFin_inj_val {r : Nat} (p i j : Fin (r + 1)) :
    (swapFin p i).val = (swapFin p j).val ↔ i.val = j.val := by
  constructor
  · intro h
    have hfin : swapFin p i = swapFin p j := Fin.ext h
    have h2 := congrArg (swapFin p) hfin
    rw [swapFin_invol, swapFin_invol] at h2
    exact congrArg Fin.val h2
  · intro h
    have hfin : i = j := Fin.ext h
    rw [hfin]

private def swapMat (r : Nat) (p : Fin (r + 1)) (R : ARing) : Mat (r + 1) R :=
  fun i j => if (swapFin p i).val = j.val then R.one else R.zero

private lemma swapMat_sq (r : Nat) (p : Fin (r + 1)) (R : ARing) :
    matMul R (swapMat r p R) (swapMat r p R) = matId (r + 1) R := by
  funext i j
  dsimp only [matMul, swapMat, matId]
  have h : (fun k : Fin (r + 1) =>
              R.mul (if (swapFin p i).val = k.val then R.one else R.zero)
                    (if (swapFin p k).val = j.val then R.one else R.zero)) =
           (fun k : Fin (r + 1) =>
              if (swapFin p i).val = k.val then (if (swapFin p k).val = j.val then R.one else R.zero) else R.zero) := by
    funext k
    if hk : (swapFin p i).val = k.val then
      rw [if_pos hk, if_pos hk, R.one_mul]
    else
      rw [if_neg hk, if_neg hk, ring_zero_mul]
  rw [h, finSum_single_eq R (swapFin p i) (fun k => if (swapFin p k).val = j.val then R.one else R.zero),
      swapFin_invol]

private def swapGL (r : Nat) (p : Fin (r + 1)) (R : ARing) : GL (r + 1) R where
  mat := swapMat r p R
  inv := swapMat r p R
  mul_inv := swapMat_sq r p R
  inv_mul := swapMat_sq r p R

private lemma swap_conj_elemDiag0 (r : Nat) (p : Fin (r + 1)) {Z : CommARing} (u : GL 1 Z.toARing) :
    glMul (glMul (swapGL r p Z.toARing) (elemDiag0 r u)) (glInv (swapGL r p Z.toARing)) =
    elemDiagAt r p u := by
  apply gl_ext
  funext i j
  dsimp only [glMul, glInv, swapGL, elemDiag0, elemDiagAt, diagGL, diagMat, matMul, swapMat]
  -- First simplify the inner matrix product (swapMat * elemDiag0)
  have hinner : ∀ a b : Fin (r + 1),
      finSum Z.toARing (fun k : Fin (r + 1) =>
        Z.mul (if (swapFin p a).val = k.val then Z.one else Z.zero)
              (if k.val = b.val then (if k.val = 0 then u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one) else Z.zero)) =
      if (swapFin p a).val = b.val then
        (if (swapFin p a).val = 0 then u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one)
      else Z.zero := by
    intro a b
    have hf : (fun k : Fin (r + 1) =>
        Z.mul (if (swapFin p a).val = k.val then Z.one else Z.zero)
              (if k.val = b.val then (if k.val = 0 then u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one) else Z.zero)) =
      (fun k : Fin (r + 1) =>
        if (swapFin p a).val = k.val then
          (if k.val = b.val then (if k.val = 0 then u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one) else Z.zero)
        else Z.zero) := by
      funext k
      if hk : (swapFin p a).val = k.val then rw [if_pos hk, if_pos hk, Z.one_mul]
      else rw [if_neg hk, if_neg hk, ring_zero_mul]
    rw [hf]
    exact finSum_single_eq Z.toARing (swapFin p a) _
  have houter :
      (fun k : Fin (r + 1) =>
        Z.mul (finSum Z.toARing fun (k_1 : Fin (r + 1)) =>
                Z.mul (if (swapFin p i).val = k_1.val then Z.one else Z.zero)
                      (if k_1.val = k.val then (if k_1.val = 0 then u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one) else Z.zero))
              (if (swapFin p k).val = j.val then Z.one else Z.zero)) =
      (fun k : Fin (r + 1) =>
        if (swapFin p i).val = k.val then
          (if (swapFin p k).val = j.val then
            (if (swapFin p i).val = 0 then u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ else Z.one)
          else Z.zero)
        else Z.zero) := by
    funext k
    rw [hinner i k]
    if hk : (swapFin p i).val = k.val then
      rw [if_pos hk, if_pos hk]
      if hkj : (swapFin p k).val = j.val then
        rw [if_pos hkj, if_pos hkj, Z.mul_one]
      else
        rw [if_neg hkj, if_neg hkj, ring_mul_zero]
    else
      rw [if_neg hk, if_neg hk, ring_zero_mul]
  rw [houter, finSum_single_eq Z.toARing (swapFin p i) _, swapFin_invol]
  if hij : i.val = j.val then
    rw [if_pos hij, if_pos hij]
    if hip : i.val = p.val then
      rw [if_pos hip, if_pos ((swapFin_eq_zero_iff p i).mpr hip)]
    else
      rw [if_neg hip, if_neg (fun h => hip ((swapFin_eq_zero_iff p i).mp h))]
  else
    rw [if_neg hij, if_neg hij]

private lemma k1_elemDiagAt_eq (r : Nat) (p : Fin (r + 1)) {Z : CommARing} (u : GL 1 Z.toARing) :
    k1Mk (elemDiagAt r p u) = k1Mk (elemDiag0 r u) := by
  rw [← swap_conj_elemDiag0 r p u]
  exact k1_conj_eq (swapGL r p Z.toARing) (elemDiag0 r u)

private lemma prefixDiag_zero (r : Nat) {Z : CommARing} (u : GL 1 Z.toARing) :
    prefixDiag r 0 u = glOne (r + 1) Z.toARing := by
  apply gl_ext
  funext i j
  dsimp only [prefixDiag, diagGL, diagMat, glOne, matId]
  rw [if_neg (Nat.not_lt_zero i.val)]

private lemma prefixDiag_succ (r k : Nat) (hk : k < r + 1) {Z : CommARing} (u : GL 1 Z.toARing) :
    prefixDiag r (k + 1) u = glMul (prefixDiag r k u) (elemDiagAt r ⟨k, hk⟩ u) := by
  apply gl_ext
  dsimp only [prefixDiag, elemDiagAt, glMul, diagGL]
  rw [matMul_diag]
  funext i j
  dsimp only [diagMat]
  if hij : i.val = j.val then
    rw [if_pos hij, if_pos hij]
    if hlt : i.val < k then
      rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt, if_neg (Nat.ne_of_lt hlt), Z.mul_one]
    else
      rw [if_neg hlt]
      if hik : i.val = k then
        rw [if_pos (by rw [hik]; exact Nat.lt_succ_self k), if_pos hik, Z.one_mul]
      else
        have hnotlt : ¬ (i.val < k + 1) := by
          intro hlt1
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt1) with
          | inl h => exact hlt h
          | inr h => exact hik h
        rw [if_neg hnotlt, if_neg hik, Z.one_mul]
  else
    rw [if_neg hij, if_neg hij]

private lemma k1_prefixDiag (r k : Nat) (hk : k ≤ r + 1) {Z : CommARing} (u : GL 1 Z.toARing) :
    k1Mk (prefixDiag r k u) = k1Pow (k1Mk (elemDiag0 r u)) k := by
  induction k with
  | zero =>
    rw [prefixDiag_zero]; rfl
  | succ k ih =>
    have hlt : k < r + 1 := hk
    rw [prefixDiag_succ r k hlt u]
    change k1Mul (k1Mk (prefixDiag r k u)) (k1Mk (elemDiagAt r ⟨k, hlt⟩ u)) =
           k1Mul (k1Pow (k1Mk (elemDiag0 r u)) k) (k1Mk (elemDiag0 r u))
    rw [ih (Nat.le_of_succ_le hk), k1_elemDiagAt_eq r ⟨k, hlt⟩ u]

private lemma regRepGL_algMap {Z : CommARing} {A : ZAlgebra Z} {r : Nat}
    (B : FreeZAlgBasis A (r + 1)) (u : GL 1 Z.toARing) :
    regRepGL B (glMap 1 A.algMap u) = prefixDiag r (r + 1) u := by
  apply gl_ext
  funext i j
  dsimp only [regRepGL, regRepMat, glMap, prefixDiag, diagGL, diagMat]
  rw [B.coord_smul, B.coord_basis]
  if hij : i.val = j.val then
    rw [if_pos hij, if_pos hij, if_pos i.isLt, Z.mul_one]
  else
    rw [if_neg hij, if_neg hij, ring_mul_zero]

private lemma part1_projection :
    ∀ (Z : CommARing) (A : ZAlgebra Z) (r : Nat) (B : FreeZAlgBasis A (r + 1)),
      ∃ U : K1 1 A.E → K1 (r + 1) Z.toARing,
        (∀ x y : K1 1 A.E, U (k1Mul x y) = k1Mul (U x) (U y)) ∧
        (∀ (e : GL 1 A.E), ∃ (M : GL (r + 1) Z.toARing),
          M.mat = regRepMat B (e.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) ∧
          U (k1Mk e) = k1Mk M) ∧
        (∀ u : GL 1 Z.toARing,
          U (k1Ext A 1 (k1Mk u)) = k1Pow (k1Mk (elemDiag0 r u)) (r + 1)) := by
  intro Z A r B
  refine ⟨k1Res B, k1Res_mul B, ?_, ?_⟩
  · intro e
    exact ⟨regRepGL B e, rfl, rfl⟩
  · intro u
    change k1Mk (regRepGL B (glMap 1 A.algMap u)) = k1Pow (k1Mk (elemDiag0 r u)) (r + 1)
    rw [regRepGL_algMap, k1_prefixDiag r (r + 1) (Nat.le_refl (r + 1)) u]

/-! ### Part 2: Exact Integral Splitting for Augmented Z-Algebras -/

private lemma part2_augmented :
    ∀ (Z : CommARing) (A : ZAlgebra Z) (eps : ARingHom A.E Z.toARing),
      (∀ z : Z.Carrier, eps.toFun (A.algMap.toFun z) = z) →
      ∀ (n : Nat) (x : K1 n Z.toARing),
        k1Map n eps (k1Ext A n x) = x := by
  intro Z A eps heps n x
  refine Quotient.inductionOn x (fun M => ?_)
  change k1Mk (glMap n eps (glMap n A.algMap M)) = k1Mk M
  congr 1
  apply gl_ext
  funext i j
  dsimp only [glMap]
  exact heps (M.mat i j)

/-! ### Part 3 & 4 Shared Infrastructure: Matrix Rings M_n(R) and K_1^(1)(Int) -/

private def matRing (n : Nat) (R : ARing) : ARing where
  Carrier := Mat n R
  zero := fun _ _ => R.zero
  one := matId n R
  add := fun A B i j => R.add (A i j) (B i j)
  neg := fun A i j => R.neg (A i j)
  mul := matMul R
  add_assoc := fun A B C => by funext i j; exact R.add_assoc _ _ _
  zero_add := fun A => by funext i j; exact R.zero_add _
  add_zero := fun A => by funext i j; exact R.add_zero _
  add_left_neg := fun A => by funext i j; exact R.add_left_neg _
  add_comm := fun A B => by funext i j; exact R.add_comm _ _
  mul_assoc := fun A B C => matMul_assoc R A B C
  one_mul := fun A => matMul_id_left R A
  mul_one := fun A => matMul_id_right R A
  left_distrib := fun A B C => by
    funext i j
    dsimp only [matMul]
    rw [← finSum_add]
    apply finSum_congr; intro k; exact R.left_distrib _ _ _
  right_distrib := fun A B C => by
    funext i j
    dsimp only [matMul]
    rw [← finSum_add]
    apply finSum_congr; intro k; exact R.right_distrib _ _ _

private def matAlg (n : Nat) (Z : CommARing) : ZAlgebra Z where
  E := matRing n Z.toARing
  algMap :=
    { toFun := fun z i j => if i.val = j.val then z else Z.zero
      map_one := rfl
      map_add := fun a b => by
        funext i j
        dsimp only [matRing]
        if h : i.val = j.val then rw [if_pos h, if_pos h, if_pos h]
        else rw [if_neg h, if_neg h, if_neg h, Z.add_zero]
      map_mul := fun a b => by
        funext i j
        dsimp only [matRing, matMul]
        have hf : (fun k : Fin n =>
            Z.mul (if i.val = k.val then a else Z.zero)
                  (if k.val = j.val then b else Z.zero)) =
          (fun k : Fin n =>
            if i.val = k.val then (if k.val = j.val then Z.mul a b else Z.zero) else Z.zero) := by
          funext k
          if hik : i.val = k.val then
            rw [if_pos hik, if_pos hik]
            if hkj : k.val = j.val then rw [if_pos hkj, if_pos hkj]
            else rw [if_neg hkj, if_neg hkj, ring_mul_zero]
          else
            rw [if_neg hik, if_neg hik, ring_zero_mul]
        rw [hf, finSum_single_eq Z.toARing i (fun k => if k.val = j.val then Z.mul a b else Z.zero)] }
  central := fun z M => by
    funext i j
    dsimp only [matRing, matMul]
    have hl : (fun k : Fin n => Z.mul (if i.val = k.val then z else Z.zero) (M k j)) =
              (fun k : Fin n => if i.val = k.val then Z.mul z (M k j) else Z.zero) := by
      funext k
      if h : i.val = k.val then rw [if_pos h, if_pos h]
      else rw [if_neg h, if_neg h, ring_zero_mul]
    have hr : (fun k : Fin n => Z.mul (M i k) (if k.val = j.val then z else Z.zero)) =
              (fun k : Fin n => if k.val = j.val then Z.mul (M i k) z else Z.zero) := by
      funext k
      if h : k.val = j.val then rw [if_pos h, if_pos h]
      else rw [if_neg h, if_neg h, ring_mul_zero]
    rw [hl, hr, finSum_single_eq Z.toARing i _, finSum_single_eq_symm Z.toARing j _, Z.mul_comm]

private def glIntNegOne : GL 1 intCommRing.toARing where
  mat := fun _ _ => (-1 : Int)
  inv := fun _ _ => (-1 : Int)
  mul_inv := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
  inv_mul := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl

private def k1IntVal : K1 1 intCommRing.toARing → Int :=
  Quotient.lift (fun u => u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) (fun A B h => by
    have hmul : ∀ X Y : GL 1 intCommRing.toARing,
        (glMul X Y).mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ =
        Int.mul (X.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
                (Y.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) := by
      intro X Y
      dsimp only [glMul, matMul, finSum, intCommRing]
      exact Int.zero_add _
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | mul_compat _ _ ih1 ih2 =>
      rw [hmul, hmul, ih1, ih2]
    | comm X Y =>
      rw [hmul, hmul]; exact Int.mul_comm _ _)

private lemma k1Int_negOne_ne_one :
    k1Mk glIntNegOne ≠ k1One 1 intCommRing.toARing := by
  intro h
  have hv := congrArg k1IntVal h
  exact Int.noConfusion hv

/-! ### Part 3: Positive Witness E = M_3(Int) via 3x3 Determinant -/

private def f3_0 : Fin 3 := ⟨0, by decide⟩
private def f3_1 : Fin 3 := ⟨1, by decide⟩
private def f3_2 : Fin 3 := ⟨2, by decide⟩

private def det3Rows (r0 r1 r2 : Fin 3 → Int) : Int :=
  r0 f3_0 * (r1 f3_1 * r2 f3_2 - r1 f3_2 * r2 f3_1)
  - r0 f3_1 * (r1 f3_0 * r2 f3_2 - r1 f3_2 * r2 f3_0)
  + r0 f3_2 * (r1 f3_0 * r2 f3_1 - r1 f3_1 * r2 f3_0)

private def det3 (M : Mat 3 intCommRing.toARing) : Int :=
  det3Rows (M f3_0) (M f3_1) (M f3_2)

private lemma det3Rows_add0 (a b r1 r2 : Fin 3 → Int) :
    det3Rows (fun j => a j + b j) r1 r2 = det3Rows a r1 r2 + det3Rows b r1 r2 := by
  dsimp only [det3Rows]
  have h1 := Int.add_mul (a f3_0) (b f3_0) (r1 f3_1 * r2 f3_2 - r1 f3_2 * r2 f3_1)
  have h2 := Int.add_mul (a f3_1) (b f3_1) (r1 f3_0 * r2 f3_2 - r1 f3_2 * r2 f3_0)
  have h3 := Int.add_mul (a f3_2) (b f3_2) (r1 f3_0 * r2 f3_1 - r1 f3_1 * r2 f3_0)
  omega

private lemma det3Rows_smul0 (c : Int) (r0 r1 r2 : Fin 3 → Int) :
    det3Rows (fun j => c * r0 j) r1 r2 = c * det3Rows r0 r1 r2 := by
  dsimp only [det3Rows]
  rw [Int.mul_add c, Int.mul_sub c, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

private lemma det3Rows_add1 (r0 a b r2 : Fin 3 → Int) :
    det3Rows r0 (fun j => a j + b j) r2 = det3Rows r0 a r2 + det3Rows r0 b r2 := by
  dsimp only [det3Rows]
  have h01 := Int.add_mul (a f3_1) (b f3_1) (r2 f3_2)
  have h02 := Int.add_mul (a f3_2) (b f3_2) (r2 f3_1)
  have h10 := Int.add_mul (a f3_0) (b f3_0) (r2 f3_2)
  have h12 := Int.add_mul (a f3_2) (b f3_2) (r2 f3_0)
  have h20 := Int.add_mul (a f3_0) (b f3_0) (r2 f3_1)
  have h21 := Int.add_mul (a f3_1) (b f3_1) (r2 f3_0)
  have m0 := Int.mul_add (r0 f3_0) (a f3_1 * r2 f3_2 - a f3_2 * r2 f3_1) (b f3_1 * r2 f3_2 - b f3_2 * r2 f3_1)
  have m1 := Int.mul_add (r0 f3_1) (a f3_0 * r2 f3_2 - a f3_2 * r2 f3_0) (b f3_0 * r2 f3_2 - b f3_2 * r2 f3_0)
  have m2 := Int.mul_add (r0 f3_2) (a f3_0 * r2 f3_1 - a f3_1 * r2 f3_0) (b f3_0 * r2 f3_1 - b f3_1 * r2 f3_0)
  have s0 : (a f3_1 + b f3_1) * r2 f3_2 - (a f3_2 + b f3_2) * r2 f3_1 =
            (a f3_1 * r2 f3_2 - a f3_2 * r2 f3_1) + (b f3_1 * r2 f3_2 - b f3_2 * r2 f3_1) := by omega
  have s1 : (a f3_0 + b f3_0) * r2 f3_2 - (a f3_2 + b f3_2) * r2 f3_0 =
            (a f3_0 * r2 f3_2 - a f3_2 * r2 f3_0) + (b f3_0 * r2 f3_2 - b f3_2 * r2 f3_0) := by omega
  have s2 : (a f3_0 + b f3_0) * r2 f3_1 - (a f3_1 + b f3_1) * r2 f3_0 =
            (a f3_0 * r2 f3_1 - a f3_1 * r2 f3_0) + (b f3_0 * r2 f3_1 - b f3_1 * r2 f3_0) := by omega
  rw [s0, s1, s2, m0, m1, m2]
  omega

private lemma det3Rows_smul1 (c : Int) (r0 r1 r2 : Fin 3 → Int) :
    det3Rows r0 (fun j => c * r1 j) r2 = c * det3Rows r0 r1 r2 := by
  dsimp only [det3Rows]
  have s0 : c * r1 f3_1 * r2 f3_2 - c * r1 f3_2 * r2 f3_1 =
            c * (r1 f3_1 * r2 f3_2 - r1 f3_2 * r2 f3_1) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have s1 : c * r1 f3_0 * r2 f3_2 - c * r1 f3_2 * r2 f3_0 =
            c * (r1 f3_0 * r2 f3_2 - r1 f3_2 * r2 f3_0) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have s2 : c * r1 f3_0 * r2 f3_1 - c * r1 f3_1 * r2 f3_0 =
            c * (r1 f3_0 * r2 f3_1 - r1 f3_1 * r2 f3_0) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have t0 : r0 f3_0 * (c * (r1 f3_1 * r2 f3_2 - r1 f3_2 * r2 f3_1)) =
            c * (r0 f3_0 * (r1 f3_1 * r2 f3_2 - r1 f3_2 * r2 f3_1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (r0 f3_0) c, Int.mul_assoc]
  have t1 : r0 f3_1 * (c * (r1 f3_0 * r2 f3_2 - r1 f3_2 * r2 f3_0)) =
            c * (r0 f3_1 * (r1 f3_0 * r2 f3_2 - r1 f3_2 * r2 f3_0)) := by
    rw [← Int.mul_assoc, Int.mul_comm (r0 f3_1) c, Int.mul_assoc]
  have t2 : r0 f3_2 * (c * (r1 f3_0 * r2 f3_1 - r1 f3_1 * r2 f3_0)) =
            c * (r0 f3_2 * (r1 f3_0 * r2 f3_1 - r1 f3_1 * r2 f3_0)) := by
    rw [← Int.mul_assoc, Int.mul_comm (r0 f3_2) c, Int.mul_assoc]
  rw [s0, s1, s2, t0, t1, t2, ← Int.mul_sub, ← Int.mul_add]

private lemma det3Rows_add2 (r0 r1 a b : Fin 3 → Int) :
    det3Rows r0 r1 (fun j => a j + b j) = det3Rows r0 r1 a + det3Rows r0 r1 b := by
  dsimp only [det3Rows]
  have h01 := Int.mul_add (r1 f3_1) (a f3_2) (b f3_2)
  have h02 := Int.mul_add (r1 f3_2) (a f3_1) (b f3_1)
  have h10 := Int.mul_add (r1 f3_0) (a f3_2) (b f3_2)
  have h12 := Int.mul_add (r1 f3_2) (a f3_0) (b f3_0)
  have h20 := Int.mul_add (r1 f3_0) (a f3_1) (b f3_1)
  have h21 := Int.mul_add (r1 f3_1) (a f3_0) (b f3_0)
  have m0 := Int.mul_add (r0 f3_0) (r1 f3_1 * a f3_2 - r1 f3_2 * a f3_1) (r1 f3_1 * b f3_2 - r1 f3_2 * b f3_1)
  have m1 := Int.mul_add (r0 f3_1) (r1 f3_0 * a f3_2 - r1 f3_2 * a f3_0) (r1 f3_0 * b f3_2 - r1 f3_2 * b f3_0)
  have m2 := Int.mul_add (r0 f3_2) (r1 f3_0 * a f3_1 - r1 f3_1 * a f3_0) (r1 f3_0 * b f3_1 - r1 f3_1 * b f3_0)
  have s0 : r1 f3_1 * (a f3_2 + b f3_2) - r1 f3_2 * (a f3_1 + b f3_1) =
            (r1 f3_1 * a f3_2 - r1 f3_2 * a f3_1) + (r1 f3_1 * b f3_2 - r1 f3_2 * b f3_1) := by omega
  have s1 : r1 f3_0 * (a f3_2 + b f3_2) - r1 f3_2 * (a f3_0 + b f3_0) =
            (r1 f3_0 * a f3_2 - r1 f3_2 * a f3_0) + (r1 f3_0 * b f3_2 - r1 f3_2 * b f3_0) := by omega
  have s2 : r1 f3_0 * (a f3_1 + b f3_1) - r1 f3_1 * (a f3_0 + b f3_0) =
            (r1 f3_0 * a f3_1 - r1 f3_1 * a f3_0) + (r1 f3_0 * b f3_1 - r1 f3_1 * b f3_0) := by omega
  rw [s0, s1, s2, m0, m1, m2]
  omega

private lemma det3Rows_smul2 (c : Int) (r0 r1 r2 : Fin 3 → Int) :
    det3Rows r0 r1 (fun j => c * r2 j) = c * det3Rows r0 r1 r2 := by
  dsimp only [det3Rows]
  have p1 : ∀ x y : Int, x * (c * y) = c * (x * y) := by
    intro x y; rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
  rw [p1 (r1 f3_1) (r2 f3_2), p1 (r1 f3_2) (r2 f3_1),
      p1 (r1 f3_0) (r2 f3_2), p1 (r1 f3_2) (r2 f3_0),
      p1 (r1 f3_0) (r2 f3_1), p1 (r1 f3_1) (r2 f3_0),
      ← Int.mul_sub, ← Int.mul_sub, ← Int.mul_sub,
      p1 (r0 f3_0), p1 (r0 f3_1), p1 (r0 f3_2),
      ← Int.mul_sub, ← Int.mul_add]

private lemma det3Rows_swap12 (r0 r1 r2 : Fin 3 → Int) :
    det3Rows r0 r2 r1 = - det3Rows r0 r1 r2 := by
  dsimp only [det3Rows]
  rw [Int.mul_comm (r2 f3_1) (r1 f3_2), Int.mul_comm (r2 f3_2) (r1 f3_1),
      Int.mul_comm (r2 f3_0) (r1 f3_2), Int.mul_comm (r2 f3_2) (r1 f3_0),
      Int.mul_comm (r2 f3_0) (r1 f3_1), Int.mul_comm (r2 f3_1) (r1 f3_0)]
  have e1 : r0 f3_0 * (r1 f3_2 * r2 f3_1 - r1 f3_1 * r2 f3_2) =
            -(r0 f3_0 * (r1 f3_1 * r2 f3_2 - r1 f3_2 * r2 f3_1)) := by
    rw [← Int.mul_neg, Int.neg_sub]
  have e2 : r0 f3_1 * (r1 f3_2 * r2 f3_0 - r1 f3_0 * r2 f3_2) =
            -(r0 f3_1 * (r1 f3_0 * r2 f3_2 - r1 f3_2 * r2 f3_0)) := by
    rw [← Int.mul_neg, Int.neg_sub]
  have e3 : r0 f3_2 * (r1 f3_1 * r2 f3_0 - r1 f3_0 * r2 f3_1) =
            -(r0 f3_2 * (r1 f3_0 * r2 f3_1 - r1 f3_1 * r2 f3_0)) := by
    rw [← Int.mul_neg, Int.neg_sub]
  rw [e1, e2, e3]
  omega

private lemma det3Rows_swap01 (r0 r1 r2 : Fin 3 → Int) :
    det3Rows r1 r0 r2 = - det3Rows r0 r1 r2 := by
  dsimp only [det3Rows]
  have d0 := Int.mul_sub (r1 f3_0) (r0 f3_1 * r2 f3_2) (r0 f3_2 * r2 f3_1)
  have d1 := Int.mul_sub (r1 f3_1) (r0 f3_0 * r2 f3_2) (r0 f3_2 * r2 f3_0)
  have d2 := Int.mul_sub (r1 f3_2) (r0 f3_0 * r2 f3_1) (r0 f3_1 * r2 f3_0)
  have e0 := Int.mul_sub (r0 f3_0) (r1 f3_1 * r2 f3_2) (r1 f3_2 * r2 f3_1)
  have e1 := Int.mul_sub (r0 f3_1) (r1 f3_0 * r2 f3_2) (r1 f3_2 * r2 f3_0)
  have e2 := Int.mul_sub (r0 f3_2) (r1 f3_0 * r2 f3_1) (r1 f3_1 * r2 f3_0)
  have c1 : r1 f3_0 * (r0 f3_1 * r2 f3_2) = r0 f3_1 * (r1 f3_0 * r2 f3_2) := by
    rw [← Int.mul_assoc, Int.mul_comm (r1 f3_0) (r0 f3_1), Int.mul_assoc]
  have c2 : r1 f3_0 * (r0 f3_2 * r2 f3_1) = r0 f3_2 * (r1 f3_0 * r2 f3_1) := by
    rw [← Int.mul_assoc, Int.mul_comm (r1 f3_0) (r0 f3_2), Int.mul_assoc]
  have c3 : r1 f3_1 * (r0 f3_0 * r2 f3_2) = r0 f3_0 * (r1 f3_1 * r2 f3_2) := by
    rw [← Int.mul_assoc, Int.mul_comm (r1 f3_1) (r0 f3_0), Int.mul_assoc]
  have c4 : r1 f3_1 * (r0 f3_2 * r2 f3_0) = r0 f3_2 * (r1 f3_1 * r2 f3_0) := by
    rw [← Int.mul_assoc, Int.mul_comm (r1 f3_1) (r0 f3_2), Int.mul_assoc]
  have c5 : r1 f3_2 * (r0 f3_0 * r2 f3_1) = r0 f3_0 * (r1 f3_2 * r2 f3_1) := by
    rw [← Int.mul_assoc, Int.mul_comm (r1 f3_2) (r0 f3_0), Int.mul_assoc]
  have c6 : r1 f3_2 * (r0 f3_1 * r2 f3_0) = r0 f3_1 * (r1 f3_2 * r2 f3_0) := by
    rw [← Int.mul_assoc, Int.mul_comm (r1 f3_2) (r0 f3_1), Int.mul_assoc]
  omega

private lemma det3Rows_eq12 (r0 r : Fin 3 → Int) : det3Rows r0 r r = 0 := by
  have h := det3Rows_swap12 r0 r r
  omega

private lemma det3Rows_eq01 (r r2 : Fin 3 → Int) : det3Rows r r r2 = 0 := by
  have h := det3Rows_swap01 r r r2
  omega

private lemma det3Rows_eq02 (r r1 : Fin 3 → Int) : det3Rows r r1 r = 0 := by
  rw [det3Rows_swap12, det3Rows_eq01]; rfl

private lemma det3Rows_perm_120 (r0 r1 r2 : Fin 3 → Int) :
    det3Rows r1 r2 r0 = det3Rows r0 r1 r2 := by
  rw [det3Rows_swap12, det3Rows_swap01]; omega

private lemma det3Rows_perm_201 (r0 r1 r2 : Fin 3 → Int) :
    det3Rows r2 r0 r1 = det3Rows r0 r1 r2 := by
  rw [det3Rows_swap01, det3Rows_swap12]; omega

private lemma det3Rows_perm_210 (r0 r1 r2 : Fin 3 → Int) :
    det3Rows r2 r1 r0 = - det3Rows r0 r1 r2 := by
  rw [det3Rows_swap01, det3Rows_perm_120]

private lemma det3Rows_linComb0 (c0 c1 c2 : Int) (v0 v1 v2 r1 r2 : Fin 3 → Int) :
    det3Rows (fun j => (c0 * v0 j + c1 * v1 j) + c2 * v2 j) r1 r2 =
    c0 * det3Rows v0 r1 r2 + c1 * det3Rows v1 r1 r2 + c2 * det3Rows v2 r1 r2 := by
  rw [det3Rows_add0, det3Rows_add0, det3Rows_smul0, det3Rows_smul0, det3Rows_smul0]

private lemma det3Rows_linComb1 (c0 c1 c2 : Int) (r0 v0 v1 v2 r2 : Fin 3 → Int) :
    det3Rows r0 (fun j => (c0 * v0 j + c1 * v1 j) + c2 * v2 j) r2 =
    c0 * det3Rows r0 v0 r2 + c1 * det3Rows r0 v1 r2 + c2 * det3Rows r0 v2 r2 := by
  rw [det3Rows_add1, det3Rows_add1, det3Rows_smul1, det3Rows_smul1, det3Rows_smul1]

private lemma det3Rows_linComb2 (c0 c1 c2 : Int) (r0 r1 v0 v1 v2 : Fin 3 → Int) :
    det3Rows r0 r1 (fun j => (c0 * v0 j + c1 * v1 j) + c2 * v2 j) =
    c0 * det3Rows r0 r1 v0 + c1 * det3Rows r0 r1 v1 + c2 * det3Rows r0 r1 v2 := by
  rw [det3Rows_add2, det3Rows_add2, det3Rows_smul2, det3Rows_smul2, det3Rows_smul2]

private lemma matMul3_row (A B : Fin 3 → Fin 3 → Int) (i : Fin 3) :
    matMul intCommRing.toARing A B i =
    fun j => (A i f3_0 * B f3_0 j + A i f3_1 * B f3_1 j) + A i f3_2 * B f3_2 j := by
  funext j
  change (((0 : Int) + A i f3_0 * B f3_0 j) + A i f3_1 * B f3_1 j) + A i f3_2 * B f3_2 j = _
  rw [Int.zero_add]

private lemma det3_mul (A B : Fin 3 → Fin 3 → Int) :
    det3 (matMul intCommRing.toARing A B) = det3 A * det3 B := by
  dsimp only [det3]
  rw [matMul3_row A B f3_0, matMul3_row A B f3_1, matMul3_row A B f3_2]
  rw [det3Rows_linComb0]
  rw [det3Rows_linComb1, det3Rows_linComb1, det3Rows_linComb1]
  rw [det3Rows_linComb2, det3Rows_linComb2, det3Rows_linComb2,
      det3Rows_linComb2, det3Rows_linComb2, det3Rows_linComb2,
      det3Rows_linComb2, det3Rows_linComb2, det3Rows_linComb2]
  rw [det3Rows_eq01, det3Rows_eq02, det3Rows_eq12,
      det3Rows_eq01, det3Rows_eq02, det3Rows_eq12,
      det3Rows_eq01, det3Rows_eq02, det3Rows_eq12,
      det3Rows_eq01, det3Rows_eq02, det3Rows_eq12,
      det3Rows_eq01, det3Rows_eq02, det3Rows_eq12,
      det3Rows_eq01, det3Rows_eq02, det3Rows_eq12,
      det3Rows_eq01, det3Rows_eq02, det3Rows_eq12]
  rw [det3Rows_swap12 (B f3_0) (B f3_1) (B f3_2), det3Rows_swap01 (B f3_0) (B f3_1) (B f3_2),
      det3Rows_perm_120 (B f3_0) (B f3_1) (B f3_2), det3Rows_perm_201 (B f3_0) (B f3_1) (B f3_2),
      det3Rows_perm_210 (B f3_0) (B f3_1) (B f3_2)]
  generalize det3Rows (B f3_0) (B f3_1) (B f3_2) = D
  simp only [Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_neg]
  dsimp only [det3Rows]
  have h1 : A f3_0 f3_0 * (A f3_1 f3_1 * (A f3_2 f3_2 * D) + -(A f3_1 f3_2 * (A f3_2 f3_1 * D))) =
            A f3_0 f3_0 * (A f3_1 f3_1 * A f3_2 f3_2 - A f3_1 f3_2 * A f3_2 f3_1) * D := by
    rw [Int.mul_add, Int.mul_neg, Int.mul_assoc (A f3_0 f3_0), Int.sub_mul, Int.mul_sub,
        Int.mul_assoc (A f3_1 f3_1), Int.mul_assoc (A f3_1 f3_2)]
    omega
  have h2 : A f3_0 f3_1 * (-(A f3_1 f3_0 * (A f3_2 f3_2 * D)) + A f3_1 f3_2 * (A f3_2 f3_0 * D)) =
            -(A f3_0 f3_1 * (A f3_1 f3_0 * A f3_2 f3_2 - A f3_1 f3_2 * A f3_2 f3_0) * D) := by
    rw [Int.mul_add, Int.mul_neg, Int.mul_assoc (A f3_0 f3_1), Int.sub_mul, Int.mul_sub,
        Int.mul_assoc (A f3_1 f3_0), Int.mul_assoc (A f3_1 f3_2)]
    omega
  have h3 : A f3_0 f3_2 * (A f3_1 f3_0 * (A f3_2 f3_1 * D) + -(A f3_1 f3_1 * (A f3_2 f3_0 * D))) =
            A f3_0 f3_2 * (A f3_1 f3_0 * A f3_2 f3_1 - A f3_1 f3_1 * A f3_2 f3_0) * D := by
    rw [Int.mul_add, Int.mul_neg, Int.mul_assoc (A f3_0 f3_2), Int.sub_mul, Int.mul_sub,
        Int.mul_assoc (A f3_1 f3_0), Int.mul_assoc (A f3_1 f3_1)]
    omega
  rw [h1, h2, h3, Int.add_mul, Int.sub_mul]
  omega

private lemma det3_id : det3 (matId 3 intCommRing.toARing) = 1 := by
  rfl

private lemma int_unit_cube (u v : Int) (h : u * v = 1) : u * (u * u) = u := by
  cases u with
  | ofNat n =>
    cases n with
    | zero => change (0 : Int) * v = 1 at h; rw [Int.zero_mul] at h; exact absurd h (by decide)
    | succ n =>
      cases n with
      | zero => rfl
      | succ k =>
        cases v with
        | ofNat m =>
          cases m with
          | zero => change _ * (0 : Int) = 1 at h; rw [Int.mul_zero] at h; exact absurd h (by decide)
          | succ m =>
            have hnat : (k + 2) * (m + 1) = 1 := Int.ofNat.inj h
            have hge : (k + 2) * (m + 1) ≥ 2 := by
              rw [Nat.mul_succ]; omega
            omega
        | negSucc m =>
          have heq : Int.negOfNat ((k + 2) * (m + 1)) = Int.ofNat 1 := h
          have hpos : (k + 2) * (m + 1) = ((k + 2) * m + k + 1) + 1 := by
            rw [Nat.mul_succ]; omega
          rw [hpos] at heq
          exact Int.noConfusion heq
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ k =>
      cases v with
      | ofNat m =>
        cases m with
        | zero => change _ * (0 : Int) = 1 at h; rw [Int.mul_zero] at h; exact absurd h (by decide)
        | succ m =>
          have heq : Int.negOfNat ((k + 2) * (m + 1)) = Int.ofNat 1 := h
          have hpos : (k + 2) * (m + 1) = ((k + 2) * m + k + 1) + 1 := by
            rw [Nat.mul_succ]; omega
          rw [hpos] at heq
          exact Int.noConfusion heq
      | negSucc m =>
        have hnat : (k + 2) * (m + 1) = 1 := Int.ofNat.inj h
        have hge : (k + 2) * (m + 1) ≥ 2 := by
          rw [Nat.mul_succ]; omega
        omega

private def det3GL (M : GL 1 (matRing 3 intCommRing.toARing)) : GL 1 intCommRing.toARing where
  mat := fun _ _ => det3 (M.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
  inv := fun _ _ => det3 (M.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
  mul_inv := by
    have h1 := gl1_mul_inv M
    have hd : det3 (M.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) *
              det3 (M.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) = 1 :=
      (det3_mul _ _).symm.trans ((congrArg det3 h1).trans det3_id)
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp only [matMul, matId, finSum]
      rw [intCommRing.zero_add, if_pos rfl]
      exact hd
  inv_mul := by
    have h1 := gl1_inv_mul M
    have hd : det3 (M.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) *
              det3 (M.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) = 1 :=
      (det3_mul _ _).symm.trans ((congrArg det3 h1).trans det3_id)
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp only [matMul, matId, finSum]
      rw [intCommRing.zero_add, if_pos rfl]
      exact hd

private lemma det3GL_mul (M N : GL 1 (matRing 3 intCommRing.toARing)) :
    det3GL (glMul M N) = glMul (det3GL M) (det3GL N) := by
  apply gl_ext
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    have hL : (det3GL (glMul M N)).mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ =
              det3 (matMul intCommRing.toARing
                (M.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
                (N.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)) := by
      dsimp only [det3GL, glMul, matMul, finSum]
      rw [(matRing 3 intCommRing.toARing).zero_add]
      rfl
    have hR : (glMul (det3GL M) (det3GL N)).mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ =
              det3 (M.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) *
              det3 (N.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) := by
      dsimp only [det3GL, glMul, matMul, finSum]
      exact Int.zero_add _
    exact hL.trans ((det3_mul _ _).trans hR.symm)

private def k1Det3 : K1 1 (matRing 3 intCommRing.toARing) → K1 1 intCommRing.toARing :=
  Quotient.lift (fun M => k1Mk (det3GL M)) (fun A B h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | mul_compat _ _ ih1 ih2 =>
      rw [det3GL_mul, det3GL_mul]
      exact Quotient.sound (K1Rel.mul_compat (Quotient.exact ih1) (Quotient.exact ih2))
    | comm X Y =>
      rw [det3GL_mul, det3GL_mul]
      exact Quotient.sound (K1Rel.comm _ _))

private lemma part3_positive :
    ∃ (A : ZAlgebra intCommRing),
      (∃ a b : A.E.Carrier, A.E.mul a b ≠ A.E.mul b a) ∧
      (∃ x y : K1 1 intCommRing.toARing, x ≠ y) ∧
      (∃ s : K1 1 A.E → K1 1 intCommRing.toARing,
        (∀ u v : K1 1 A.E, s (k1Mul u v) = k1Mul (s u) (s v)) ∧
        (∀ x : K1 1 intCommRing.toARing, s (k1Ext A 1 x) = x)) := by
  refine ⟨matAlg 3 intCommRing, ?_, ?_, ?_⟩
  · -- Noncommutativity of M_3(Int): E_{0,1} * E_{1,0} != E_{1,0} * E_{0,1}
    let e01 : Mat 3 intCommRing.toARing := fun i j => if i.val = 0 ∧ j.val = 1 then (1 : Int) else (0 : Int)
    let e10 : Mat 3 intCommRing.toARing := fun i j => if i.val = 1 ∧ j.val = 0 then (1 : Int) else (0 : Int)
    refine ⟨e01, e10, fun h => ?_⟩
    have h00 : (1 : Int) = (0 : Int) := congrFun (congrFun h f3_0) f3_0
    exact absurd h00 (by decide)
  · exact ⟨k1Mk glIntNegOne, k1One 1 intCommRing.toARing, k1Int_negOne_ne_one⟩
  · refine ⟨k1Det3, ?_, ?_⟩
    · intro u v
      refine Quotient.inductionOn₂ u v (fun M N => ?_)
      change k1Mk (det3GL (glMul M N)) = k1Mk (glMul (det3GL M) (det3GL N))
      congr 1; exact det3GL_mul M N
    · intro x
      refine Quotient.inductionOn x (fun u => ?_)
      change k1Mk (det3GL (glMap 1 (matAlg 3 intCommRing).algMap u)) = k1Mk u
      congr 1
      apply gl_ext
      funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        have hu := gl1_mul_inv u
        have hcube := int_unit_cube
          (u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
          (u.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) hu
        simp [det3GL, glMap, matAlg, det3, det3Rows, f3_0, f3_1, f3_2, intCommRing]
        exact hcube

/-! ### Part 4: Negative Witness E = M_2(Int) (No Splitting) -/

private def f2_0 : Fin 2 := ⟨0, by decide⟩
private def f2_1 : Fin 2 := ⟨1, by decide⟩

private def mat2Basis : FreeZAlgBasis (matAlg 2 intCommRing) 4 where
  basis := fun k i j =>
    match k with
    | ⟨0, _⟩ => if i.val = 0 ∧ j.val = 0 then (1 : Int) else (0 : Int)
    | ⟨1, _⟩ => if i.val = 0 ∧ j.val = 1 then (1 : Int) else (0 : Int)
    | ⟨2, _⟩ => if i.val = 1 ∧ j.val = 0 then (1 : Int) else (0 : Int)
    | ⟨3, _⟩ => if i.val = 1 ∧ j.val = 1 then (1 : Int) else (0 : Int)
  coord := fun M k =>
    match k with
    | ⟨0, _⟩ => M f2_0 f2_0
    | ⟨1, _⟩ => M f2_0 f2_1
    | ⟨2, _⟩ => M f2_1 f2_0
    | ⟨3, _⟩ => M f2_1 f2_1
  coord_add := fun M N k => by
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  coord_smul := fun z M k => by
    match k with
    | ⟨0, _⟩ =>
      simp [matAlg, matRing, matMul, finSum, intCommRing, f2_0]
      exact (congrArg (fun t => Int.mul z (M f2_0 f2_0) + t) (Int.zero_mul _)).trans (Int.add_zero _)
    | ⟨1, _⟩ =>
      simp [matAlg, matRing, matMul, finSum, intCommRing, f2_0, f2_1]
      exact (congrArg (fun t => Int.mul z (M f2_0 f2_1) + t) (Int.zero_mul _)).trans (Int.add_zero _)
    | ⟨2, _⟩ =>
      simp [matAlg, matRing, matMul, finSum, intCommRing, f2_0, f2_1]
      exact (congrArg (fun t => t + Int.mul z (M f2_1 f2_0)) (Int.zero_mul _)).trans (Int.zero_add _)
    | ⟨3, _⟩ =>
      simp [matAlg, matRing, matMul, finSum, intCommRing, f2_1]
      exact (congrArg (fun t => t + Int.mul z (M f2_1 f2_1)) (Int.zero_mul _)).trans (Int.zero_add _)
  expand := fun M => by
    let a : Int := M f2_0 f2_0
    let b : Int := M f2_0 f2_1
    let c : Int := M f2_1 f2_0
    let d : Int := M f2_1 f2_1
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp [matAlg, matRing, matMul, finSum, intCommRing, f2_0, f2_1]
      change a * 1 + b * 0 + d * 0 = a
      omega
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp [matAlg, matRing, matMul, finSum, intCommRing, f2_0, f2_1]
      change a * 0 + b * 1 + d * 0 = b
      omega
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp [matAlg, matRing, matMul, finSum, intCommRing, f2_0, f2_1]
      change c * 1 + d * 0 = c
      omega
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp [matAlg, matRing, matMul, finSum, intCommRing, f2_0, f2_1]
      change c * 0 + d * 1 = d
      omega
  coord_basis := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨3, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨3, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨3, _⟩ => rfl
    | ⟨3, _⟩, ⟨0, _⟩ => rfl
    | ⟨3, _⟩, ⟨1, _⟩ => rfl
    | ⟨3, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl

private def gl2S : GL 1 (matRing 2 intCommRing.toARing) where
  mat := fun _ _ i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (0 : Int)
    | ⟨0, _⟩, ⟨1, _⟩ => (-1 : Int)
    | ⟨1, _⟩, ⟨0, _⟩ => (1 : Int)
    | ⟨1, _⟩, ⟨1, _⟩ => (0 : Int)
  inv := fun _ _ i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (0 : Int)
    | ⟨0, _⟩, ⟨1, _⟩ => (1 : Int)
    | ⟨1, _⟩, ⟨0, _⟩ => (-1 : Int)
    | ⟨1, _⟩, ⟨1, _⟩ => (0 : Int)
  mul_inv := by
    funext a b i j
    match a, b, i, j with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
  inv_mul := by
    funext a b i j
    match a, b, i, j with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl

private def gl2R : GL 1 (matRing 2 intCommRing.toARing) where
  mat := fun _ _ i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (1 : Int)
    | ⟨0, _⟩, ⟨1, _⟩ => (0 : Int)
    | ⟨1, _⟩, ⟨0, _⟩ => (0 : Int)
    | ⟨1, _⟩, ⟨1, _⟩ => (-1 : Int)
  inv := fun _ _ i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (1 : Int)
    | ⟨0, _⟩, ⟨1, _⟩ => (0 : Int)
    | ⟨1, _⟩, ⟨0, _⟩ => (0 : Int)
    | ⟨1, _⟩, ⟨1, _⟩ => (-1 : Int)
  mul_inv := by
    funext a b i j
    match a, b, i, j with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
  inv_mul := by
    funext a b i j
    match a, b, i, j with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl

private lemma negI2_eq_commutator :
    glMap 1 (matAlg 2 intCommRing).algMap glIntNegOne =
    glMul (glMul gl2S gl2R) (glMul (glInv gl2S) (glInv gl2R)) := by
  apply gl_ext
  funext a b i j
  match a, b, i, j with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl

private lemma part4_negative :
    ∃ (A : ZAlgebra intCommRing) (_ : FreeZAlgBasis A 4),
      (∃ a b : A.E.Carrier, A.E.mul a b ≠ A.E.mul b a) ∧
      (∃ x y : K1 1 intCommRing.toARing, x ≠ y ∧ k1Ext A 1 x = k1Ext A 1 y) ∧
      (¬ ∃ s : K1 1 A.E → K1 1 intCommRing.toARing,
        ∀ x : K1 1 intCommRing.toARing, s (k1Ext A 1 x) = x) := by
  refine ⟨matAlg 2 intCommRing, mat2Basis, ?_, ?_, ?_⟩
  · let e01 : Mat 2 intCommRing.toARing := fun i j => if i.val = 0 ∧ j.val = 1 then (1 : Int) else (0 : Int)
    let e10 : Mat 2 intCommRing.toARing := fun i j => if i.val = 1 ∧ j.val = 0 then (1 : Int) else (0 : Int)
    refine ⟨e01, e10, fun h => ?_⟩
    have h00 : (1 : Int) = (0 : Int) := congrFun (congrFun h f2_0) f2_0
    exact absurd h00 (by decide)
  · refine ⟨k1Mk glIntNegOne, k1One 1 intCommRing.toARing, k1Int_negOne_ne_one, ?_⟩
    have h1 : k1Ext (matAlg 2 intCommRing) 1 (k1Mk glIntNegOne) =
              k1One 1 (matRing 2 intCommRing.toARing) := by
      change k1Mk (glMap 1 (matAlg 2 intCommRing).algMap glIntNegOne) =
             k1One 1 (matRing 2 intCommRing.toARing)
      rw [negI2_eq_commutator]
      calc k1Mk (glMul (glMul gl2S gl2R) (glMul (glInv gl2S) (glInv gl2R)))
          = k1Mul (k1Mul (k1Mk gl2S) (k1Mk gl2R)) (k1Mul (k1Mk (glInv gl2S)) (k1Mk (glInv gl2R))) := rfl
        _ = k1Mul (k1Mk gl2S) (k1Mul (k1Mk gl2R) (k1Mul (k1Mk (glInv gl2S)) (k1Mk (glInv gl2R)))) :=
            k1Mul_assoc _ _ _
        _ = k1Mul (k1Mk gl2S) (k1Mul (k1Mul (k1Mk gl2R) (k1Mk (glInv gl2S))) (k1Mk (glInv gl2R))) := by
            rw [← k1Mul_assoc (k1Mk gl2R)]
        _ = k1Mul (k1Mk gl2S) (k1Mul (k1Mul (k1Mk (glInv gl2S)) (k1Mk gl2R)) (k1Mk (glInv gl2R))) := by
            rw [k1Mul_comm (k1Mk gl2R) (k1Mk (glInv gl2S))]
        _ = k1Mul (k1Mk gl2S) (k1Mul (k1Mk (glInv gl2S)) (k1Mul (k1Mk gl2R) (k1Mk (glInv gl2R)))) := by
            rw [k1Mul_assoc (k1Mk (glInv gl2S))]
        _ = k1Mul (k1Mul (k1Mk gl2S) (k1Mk (glInv gl2S))) (k1Mul (k1Mk gl2R) (k1Mk (glInv gl2R))) := by
            rw [← k1Mul_assoc (k1Mk gl2S)]
        _ = k1Mul (k1Mk (glMul gl2S (glInv gl2S))) (k1Mk (glMul gl2R (glInv gl2R))) := rfl
        _ = k1Mul (k1One 1 (matRing 2 intCommRing.toARing)) (k1One 1 (matRing 2 intCommRing.toARing)) := by
            rw [glMul_inv, glMul_inv]; rfl
        _ = k1One 1 (matRing 2 intCommRing.toARing) := k1One_mul _
    have h2 : k1Ext (matAlg 2 intCommRing) 1 (k1One 1 intCommRing.toARing) =
              k1One 1 (matRing 2 intCommRing.toARing) := by
      change k1Mk (glMap 1 (matAlg 2 intCommRing).algMap (glOne 1 intCommRing.toARing)) =
             k1Mk (glOne 1 (matRing 2 intCommRing.toARing))
      congr 1
      apply gl_ext
      funext a b i j
      match a, b, i, j with
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    exact h1.trans h2.symm
  · rintro ⟨s, hs⟩
    have h1 : k1Ext (matAlg 2 intCommRing) 1 (k1Mk glIntNegOne) =
              k1Ext (matAlg 2 intCommRing) 1 (k1One 1 intCommRing.toARing) := by
      have ha : k1Ext (matAlg 2 intCommRing) 1 (k1Mk glIntNegOne) =
                k1One 1 (matRing 2 intCommRing.toARing) := by
        change k1Mk (glMap 1 (matAlg 2 intCommRing).algMap glIntNegOne) =
               k1One 1 (matRing 2 intCommRing.toARing)
        rw [negI2_eq_commutator]
        calc k1Mk (glMul (glMul gl2S gl2R) (glMul (glInv gl2S) (glInv gl2R)))
            = k1Mul (k1Mul (k1Mk gl2S) (k1Mk gl2R)) (k1Mul (k1Mk (glInv gl2S)) (k1Mk (glInv gl2R))) := rfl
          _ = k1Mul (k1Mk gl2S) (k1Mul (k1Mk gl2R) (k1Mul (k1Mk (glInv gl2S)) (k1Mk (glInv gl2R)))) :=
              k1Mul_assoc _ _ _
          _ = k1Mul (k1Mk gl2S) (k1Mul (k1Mul (k1Mk gl2R) (k1Mk (glInv gl2S))) (k1Mk (glInv gl2R))) := by
              rw [← k1Mul_assoc (k1Mk gl2R)]
          _ = k1Mul (k1Mk gl2S) (k1Mul (k1Mul (k1Mk (glInv gl2S)) (k1Mk gl2R)) (k1Mk (glInv gl2R))) := by
              rw [k1Mul_comm (k1Mk gl2R) (k1Mk (glInv gl2S))]
          _ = k1Mul (k1Mk gl2S) (k1Mul (k1Mk (glInv gl2S)) (k1Mul (k1Mk gl2R) (k1Mk (glInv gl2R)))) := by
              rw [k1Mul_assoc (k1Mk (glInv gl2S))]
          _ = k1Mul (k1Mul (k1Mk gl2S) (k1Mk (glInv gl2S))) (k1Mul (k1Mk gl2R) (k1Mk (glInv gl2R))) := by
              rw [← k1Mul_assoc (k1Mk gl2S)]
          _ = k1Mul (k1Mk (glMul gl2S (glInv gl2S))) (k1Mk (glMul gl2R (glInv gl2R))) := rfl
          _ = k1Mul (k1One 1 (matRing 2 intCommRing.toARing)) (k1One 1 (matRing 2 intCommRing.toARing)) := by
              rw [glMul_inv, glMul_inv]; rfl
          _ = k1One 1 (matRing 2 intCommRing.toARing) := k1One_mul _
      have hb : k1Ext (matAlg 2 intCommRing) 1 (k1One 1 intCommRing.toARing) =
                k1One 1 (matRing 2 intCommRing.toARing) := by
        change k1Mk (glMap 1 (matAlg 2 intCommRing).algMap (glOne 1 intCommRing.toARing)) =
               k1Mk (glOne 1 (matRing 2 intCommRing.toARing))
        congr 1
        apply gl_ext
        funext a b i j
        match a, b, i, j with
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
      exact ha.trans hb.symm
    have heq : k1Mk glIntNegOne = k1One 1 intCommRing.toARing := by
      rw [← hs (k1Mk glIntNegOne), ← hs (k1One 1 intCommRing.toARing), h1]
    exact k1Int_negOne_ne_one heq

theorem main_proof :
    (∀ (Z : CommARing) (A : ZAlgebra Z) (r : Nat) (B : FreeZAlgBasis A (r + 1)),
      ∃ U : K1 1 A.E → K1 (r + 1) Z.toARing,
        (∀ x y : K1 1 A.E, U (k1Mul x y) = k1Mul (U x) (U y)) ∧
        (∀ (e : GL 1 A.E), ∃ (M : GL (r + 1) Z.toARing),
          M.mat = regRepMat B (e.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) ∧
          U (k1Mk e) = k1Mk M) ∧
        (∀ u : GL 1 Z.toARing,
          U (k1Ext A 1 (k1Mk u)) = k1Pow (k1Mk (elemDiag0 r u)) (r + 1))) ∧
    (∀ (Z : CommARing) (A : ZAlgebra Z) (eps : ARingHom A.E Z.toARing),
      (∀ z : Z.Carrier, eps.toFun (A.algMap.toFun z) = z) →
      ∀ (n : Nat) (x : K1 n Z.toARing),
        k1Map n eps (k1Ext A n x) = x) ∧
    (∃ (A : ZAlgebra intCommRing),
      (∃ a b : A.E.Carrier, A.E.mul a b ≠ A.E.mul b a) ∧
      (∃ x y : K1 1 intCommRing.toARing, x ≠ y) ∧
      (∃ s : K1 1 A.E → K1 1 intCommRing.toARing,
        (∀ u v : K1 1 A.E, s (k1Mul u v) = k1Mul (s u) (s v)) ∧
        (∀ x : K1 1 intCommRing.toARing, s (k1Ext A 1 x) = x))) ∧
    (∃ (A : ZAlgebra intCommRing) (_ : FreeZAlgBasis A 4),
      (∃ a b : A.E.Carrier, A.E.mul a b ≠ A.E.mul b a) ∧
      (∃ x y : K1 1 intCommRing.toARing, x ≠ y ∧ k1Ext A 1 x = k1Ext A 1 y) ∧
      (¬ ∃ s : K1 1 A.E → K1 1 intCommRing.toARing,
        ∀ x : K1 1 intCommRing.toARing, s (k1Ext A 1 x) = x)) :=
  ⟨part1_projection, part2_augmented, part3_positive, part4_negative⟩

end OMA.P_mo_214982

theorem OMA.solution : type_of% @OMA.S_mo_214982.main :=
  OMA.P_mo_214982.main_proof
