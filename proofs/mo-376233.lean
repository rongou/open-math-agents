import OMAStatements.S_mo_376233

open OMA.S_mo_376233

namespace OMA.P_mo_376233

/-! ### Section 1: Verified Multivariate Integer Polynomial Normalizer -/

private abbrev Monom := List Nat

private def monomMul : Monom → Monom → Monom
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: monomMul xs ys

private def allZero : Monom → Bool
  | [] => true
  | x :: xs => (x == 0) && allZero xs

private def monomCmp : Monom → Monom → Ordering
  | [], ys => if allZero ys then Ordering.eq else Ordering.lt
  | x :: xs, [] => if x == 0 && allZero xs then Ordering.eq else Ordering.gt
  | x :: xs, y :: ys =>
      if x < y then Ordering.lt
      else if x > y then Ordering.gt
      else monomCmp xs ys

private def monomEval (env : Nat → Int) : Monom → Nat → Int
  | [], _ => 1
  | e :: es, k => (env k) ^ e * monomEval env es (k + 1)

private abbrev Poly := List (Int × Monom)

private def polyEval (env : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: ts => c * monomEval env m 0 + polyEval env ts

private def polyInsert (c1 : Int) (m1 : Monom) : Poly → Poly
  | [] => if c1 == 0 then [] else [(c1, m1)]
  | (c2, m2) :: q1 =>
      match monomCmp m1 m2 with
      | Ordering.lt => if c1 == 0 then (c2, m2) :: q1 else (c1, m1) :: (c2, m2) :: q1
      | Ordering.gt => (c2, m2) :: polyInsert c1 m1 q1
      | Ordering.eq =>
          let c := c1 + c2
          if c == 0 then q1 else (c, m1) :: q1

private def polyAdd : Poly → Poly → Poly
  | [], q => q
  | (c1, m1) :: p1, q => polyInsert c1 m1 (polyAdd p1 q)

private def polyScale (k : Int) (m : Monom) : Poly → Poly
  | [] => []
  | (c, m') :: ts =>
      let c' := k * c
      if c' == 0 then polyScale k m ts else (c', monomMul m m') :: polyScale k m ts

private def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: ts, q => polyAdd (polyScale c m q) (polyMul ts q)

private inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr
  | pow : PExpr → Nat → PExpr

private def pexprEval (env : Nat → Int) : PExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => pexprEval env a + pexprEval env b
  | .sub a b => pexprEval env a - pexprEval env b
  | .neg a => -pexprEval env a
  | .mul a b => pexprEval env a * pexprEval env b
  | .pow a n => (pexprEval env a) ^ n

private def varMonom : Nat → Monom
  | 0 => [1]
  | k + 1 => 0 :: varMonom k

private def polyPow (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | n + 1 => polyMul (polyPow p n) p

private def normExpr : PExpr → Poly
  | .const c => if c == 0 then [] else [(c, [])]
  | .var i => [(1, varMonom i)]
  | .add a b => polyAdd (normExpr a) (normExpr b)
  | .sub a b => polyAdd (normExpr a) (polyScale (-1) [] (normExpr b))
  | .neg a => polyScale (-1) [] (normExpr a)
  | .mul a b => polyMul (normExpr a) (normExpr b)
  | .pow a n => polyPow (normExpr a) n

private theorem monomEval_of_allZero (env : Nat → Int) :
    ∀ (m : Monom) (k : Nat), allZero m = true → monomEval env m k = 1
  | [], _, _ => rfl
  | x :: xs, k, h => by
      simp only [allZero, Bool.and_eq_true] at h
      have hx0 : x = 0 := beq_iff_eq.mp h.1
      subst hx0
      simp only [monomEval, Int.pow_zero, Int.one_mul]
      exact monomEval_of_allZero env xs (k + 1) h.2

private theorem monomEval_of_cmp_eq (env : Nat → Int) :
    ∀ (m1 m2 : Monom) (k : Nat), monomCmp m1 m2 = Ordering.eq →
      monomEval env m1 k = monomEval env m2 k
  | [], [], _, _ => rfl
  | [], y :: ys, k, h => by
      simp only [monomCmp] at h
      by_cases hy : allZero (y :: ys)
      · exact (monomEval_of_allZero env (y :: ys) k hy).symm
      · simp [hy] at h
  | x :: xs, [], k, h => by
      simp only [monomCmp] at h
      by_cases hx : (x == 0 && allZero xs) = true
      · simp only [Bool.and_eq_true] at hx
        have hx0 : x = 0 := beq_iff_eq.mp hx.1
        subst hx0
        simp only [monomEval, Int.pow_zero, Int.one_mul]
        exact monomEval_of_allZero env xs (k + 1) hx.2
      · simp [hx] at h
  | x :: xs, y :: ys, k, h => by
      simp only [monomCmp] at h
      split at h
      · cases h
      · split at h
        · cases h
        · have hxy : x = y := by omega
          subst hxy
          simp only [monomEval]
          rw [monomEval_of_cmp_eq env xs ys (k + 1) h]

private theorem monomEval_mul (env : Nat → Int) :
    ∀ (m1 m2 : Monom) (k : Nat),
      monomEval env (monomMul m1 m2) k = monomEval env m1 k * monomEval env m2 k
  | [], m2, k => by simp [monomMul, monomEval]
  | x :: xs, [], k => by simp [monomMul, monomEval]
  | x :: xs, y :: ys, k => by
      simp only [monomMul, monomEval]
      rw [Int.pow_add, monomEval_mul env xs ys (k + 1)]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm ((env k) ^ y)]

private theorem polyEval_insert (env : Nat → Int) (c1 : Int) (m1 : Monom) :
    ∀ q : Poly, polyEval env (polyInsert c1 m1 q) = c1 * monomEval env m1 0 + polyEval env q
  | [] => by
      simp only [polyInsert]
      by_cases hc : (c1 == 0) = true
      · rw [if_pos hc]
        have h0 : c1 = 0 := beq_iff_eq.mp hc
        simp only [polyEval, h0, Int.zero_mul, Int.add_zero]
      · rw [if_neg hc]
        simp only [polyEval, Int.add_zero]
  | (c2, m2) :: q1 => by
      simp only [polyInsert]
      cases hcmp : monomCmp m1 m2
      · simp only
        by_cases hc : (c1 == 0) = true
        · rw [if_pos hc]
          have h0 : c1 = 0 := beq_iff_eq.mp hc
          simp only [polyEval, h0, Int.zero_mul, Int.zero_add]
        · rw [if_neg hc]
          simp only [polyEval]
      · simp only
        have hm := monomEval_of_cmp_eq env m1 m2 0 hcmp
        by_cases hc : (c1 + c2 == 0) = true
        · rw [if_pos hc]
          have hsum : c1 + c2 = 0 := beq_iff_eq.mp hc
          simp only [polyEval]
          rw [hm, ← Int.add_assoc, ← Int.add_mul, hsum, Int.zero_mul, Int.zero_add]
        · rw [if_neg hc]
          simp only [polyEval]
          rw [hm, ← Int.add_assoc, Int.add_mul]
      · simp only [polyEval]
        rw [polyEval_insert env c1 m1 q1]
        omega

private theorem polyEval_add (env : Nat → Int) :
    ∀ (p q : Poly), polyEval env (polyAdd p q) = polyEval env p + polyEval env q
  | [], q => by simp [polyAdd, polyEval]
  | (c1, m1) :: p1, q => by
      simp only [polyAdd, polyEval_insert, polyEval, Int.add_assoc]
      rw [polyEval_add env p1 q]

private theorem polyEval_scale (env : Nat → Int) (k : Int) (m : Monom) :
    ∀ p : Poly, polyEval env (polyScale k m p) = k * monomEval env m 0 * polyEval env p
  | [] => by simp [polyScale, polyEval]
  | (c, m') :: ts => by
      simp only [polyScale]
      by_cases hkc : (k * c == 0) = true
      · rw [if_pos hkc]
        rw [polyEval_scale env k m ts]
        simp only [polyEval]
        rw [Int.mul_add]
        have h0 : k * c = 0 := beq_iff_eq.mp hkc
        have hterm : k * monomEval env m 0 * (c * monomEval env m' 0) = 0 := by
          rw [Int.mul_assoc, Int.mul_left_comm (monomEval env m 0) c, ← Int.mul_assoc k c,
            h0, Int.zero_mul]
        omega
      · rw [if_neg hkc]
        simp only [polyEval]
        rw [polyEval_scale env k m ts, monomEval_mul, Int.mul_add]
        have hterm : k * c * (monomEval env m 0 * monomEval env m' 0) =
            k * monomEval env m 0 * (c * monomEval env m' 0) := by
          rw [Int.mul_assoc, Int.mul_left_comm c, ← Int.mul_assoc]
        omega

private theorem polyEval_mul (env : Nat → Int) :
    ∀ (p q : Poly), polyEval env (polyMul p q) = polyEval env p * polyEval env q
  | [], q => by simp [polyMul, polyEval]
  | (c, m) :: ts, q => by
      simp only [polyMul, polyEval_add, polyEval_scale, polyEval, Int.add_mul]
      rw [polyEval_mul env ts q, Int.mul_assoc, Int.mul_comm (monomEval env m 0) (polyEval env q),
        ← Int.mul_assoc]

private theorem monomEval_varMonom (env : Nat → Int) :
    ∀ (i k : Nat), monomEval env (varMonom i) k = env (k + i)
  | 0, k => by simp [varMonom, monomEval, Int.pow_one]
  | i + 1, k => by
      simp only [varMonom, monomEval, Int.pow_zero, Int.one_mul]
      rw [monomEval_varMonom env i (k + 1)]
      have : k + 1 + i = k + (i + 1) := by omega
      rw [this]

private theorem polyEval_pow (env : Nat → Int) (p : Poly) :
    ∀ n : Nat, polyEval env (polyPow p n) = (polyEval env p) ^ n
  | 0 => by simp [polyPow, polyEval, monomEval]
  | n + 1 => by
      simp only [polyPow, polyEval_mul, Int.pow_succ]
      rw [polyEval_pow env p n]

private theorem polyEval_normExpr (env : Nat → Int) :
    ∀ e : PExpr, polyEval env (normExpr e) = pexprEval env e
  | .const c => by
      simp only [normExpr, pexprEval]
      by_cases hc : (c == 0) = true
      · rw [if_pos hc]
        simp only [polyEval]
        exact (beq_iff_eq.mp hc).symm
      · rw [if_neg hc]
        simp only [polyEval, monomEval, Int.mul_one, Int.add_zero]
  | .var i => by
      simp only [normExpr, pexprEval, polyEval, Int.one_mul, Int.add_zero]
      rw [monomEval_varMonom env i 0, Nat.zero_add]
  | .add a b => by
      simp only [normExpr, pexprEval, polyEval_add]
      rw [polyEval_normExpr env a, polyEval_normExpr env b]
  | .sub a b => by
      simp only [normExpr, pexprEval, polyEval_add, polyEval_scale, monomEval]
      rw [polyEval_normExpr env a, polyEval_normExpr env b]
      omega
  | .neg a => by
      simp only [normExpr, pexprEval, polyEval_scale, monomEval]
      rw [polyEval_normExpr env a]
      omega
  | .mul a b => by
      simp only [normExpr, pexprEval, polyEval_mul]
      rw [polyEval_normExpr env a, polyEval_normExpr env b]
  | .pow a n => by
      simp only [normExpr, pexprEval, polyEval_pow]
      rw [polyEval_normExpr env a]

private def polyEq : Poly → Poly → Bool
  | [], [] => true
  | (c1, m1) :: p1, (c2, m2) :: p2 =>
      (c1 == c2) && (monomCmp m1 m2 == Ordering.eq) && polyEq p1 p2
  | _, _ => false

private theorem polyEval_of_polyEq (env : Nat → Int) :
    ∀ p q : Poly, polyEq p q = true → polyEval env p = polyEval env q
  | [], [], _ => rfl
  | (c1, m1) :: p1, (c2, m2) :: p2, h => by
      simp only [polyEq, Bool.and_eq_true] at h
      rcases h with ⟨⟨hc, hm⟩, hp⟩
      have hc' : c1 = c2 := beq_iff_eq.mp hc
      have hm' : monomCmp m1 m2 = Ordering.eq := by
        cases hcmp : monomCmp m1 m2 <;> simp_all
      have hev := monomEval_of_cmp_eq env m1 m2 0 hm'
      have hp' := polyEval_of_polyEq env p1 p2 hp
      simp only [polyEval, hc', hev, hp']
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private def polySub (p q : Poly) : Poly :=
  polyAdd p (polyScale (-1) [] q)

private theorem polyEval_sub (env : Nat → Int) (p q : Poly) :
    polyEval env (polySub p q) = polyEval env p - polyEval env q := by
  simp only [polySub, polyEval_add, polyEval_scale, monomEval]
  omega

private def polyDet3 (a b c d e f g h i : Poly) : Poly :=
  polyAdd
    (polySub
      (polyMul a (polySub (polyMul e i) (polyMul f h)))
      (polyMul b (polySub (polyMul d i) (polyMul f g))))
    (polyMul c (polySub (polyMul d h) (polyMul e g)))

private theorem polyEval_det3 (env : Nat → Int) (a b c d e f g h i : Poly) :
    polyEval env (polyDet3 a b c d e f g h i) =
      polyEval env a * (polyEval env e * polyEval env i - polyEval env f * polyEval env h) -
      polyEval env b * (polyEval env d * polyEval env i - polyEval env f * polyEval env g) +
      polyEval env c * (polyEval env d * polyEval env h - polyEval env e * polyEval env g) := by
  simp only [polyDet3, polyEval_add, polyEval_sub, polyEval_mul]

/-! ### Section 2: `GL_2`-Relative Invariance of `I(F)` and `J(F)` -/

private def pI (a4 a3 a2 a1 a0 : PExpr) : PExpr :=
  .add (.sub (.mul (.mul (.const 12) a4) a0) (.mul (.mul (.const 3) a3) a1)) (.pow a2 2)

private def pJ (a4 a3 a2 a1 a0 : PExpr) : PExpr :=
  .sub
    (.sub
      (.sub
        (.add (.mul (.mul (.mul (.const 72) a4) a2) a0) (.mul (.mul (.mul (.const 9) a3) a2) a1))
        (.mul (.mul (.const 27) a4) (.pow a1 2)))
      (.mul (.mul (.const 27) a0) (.pow a3 2)))
    (.mul (.const 2) (.pow a2 3))

private def polyI (a4 a3 a2 a1 a0 : Poly) : Poly :=
  polyAdd (polySub (polyMul [(12, [])] (polyMul a4 a0)) (polyMul [(3, [])] (polyMul a3 a1))) (polyPow a2 2)

private theorem polyEval_polyI (env : Nat → Int) (a4 a3 a2 a1 a0 : Poly) :
    polyEval env (polyI a4 a3 a2 a1 a0) =
      12 * polyEval env a4 * polyEval env a0 - 3 * polyEval env a3 * polyEval env a1 + (polyEval env a2) ^ 2 := by
  simp only [polyI, polyEval_add, polyEval_sub, polyEval_mul, polyEval_pow, polyEval, monomEval,
    Int.mul_one, Int.add_zero, Int.mul_assoc]

private def polyJ (a4 a3 a2 a1 a0 : Poly) : Poly :=
  polySub
    (polySub
      (polySub
        (polyAdd (polyMul [(72, [])] (polyMul (polyMul a4 a2) a0)) (polyMul [(9, [])] (polyMul (polyMul a3 a2) a1)))
        (polyMul [(27, [])] (polyMul a4 (polyPow a1 2))))
      (polyMul [(27, [])] (polyMul a0 (polyPow a3 2))))
    (polyMul [(2, [])] (polyPow a2 3))

private theorem polyEval_polyJ (env : Nat → Int) (a4 a3 a2 a1 a0 : Poly) :
    polyEval env (polyJ a4 a3 a2 a1 a0) =
      72 * polyEval env a4 * polyEval env a2 * polyEval env a0 +
      9 * polyEval env a3 * polyEval env a2 * polyEval env a1 -
      27 * polyEval env a4 * (polyEval env a1) ^ 2 -
      27 * polyEval env a0 * (polyEval env a3) ^ 2 -
      2 * (polyEval env a2) ^ 3 := by
  simp only [polyJ, polyEval_sub, polyEval_add, polyEval_mul, polyEval_pow, polyEval, monomEval,
    Int.mul_one, Int.add_zero, Int.mul_assoc]

private def b4P : Poly := [(1, [0, 0, 0, 0, 1, 0, 0, 4]), (1, [0, 0, 0, 1, 0, 1, 0, 3]), (1, [0, 0, 1, 0, 0, 2, 0, 2]), (1, [0, 1, 0, 0, 0, 3, 0, 1]), (1, [1, 0, 0, 0, 0, 4])]
private def b3P : Poly := [(4, [0, 0, 0, 0, 1, 0, 0, 3, 1]), (1, [0, 0, 0, 1, 0, 0, 1, 3]), (3, [0, 0, 0, 1, 0, 1, 0, 2, 1]), (2, [0, 0, 1, 0, 0, 1, 1, 2]), (2, [0, 0, 1, 0, 0, 2, 0, 1, 1]), (3, [0, 1, 0, 0, 0, 2, 1, 1]), (1, [0, 1, 0, 0, 0, 3, 0, 0, 1]), (4, [1, 0, 0, 0, 0, 3, 1])]
private def b2P : Poly := [(6, [0, 0, 0, 0, 1, 0, 0, 2, 2]), (3, [0, 0, 0, 1, 0, 0, 1, 2, 1]), (3, [0, 0, 0, 1, 0, 1, 0, 1, 2]), (1, [0, 0, 1, 0, 0, 0, 2, 2]), (4, [0, 0, 1, 0, 0, 1, 1, 1, 1]), (1, [0, 0, 1, 0, 0, 2, 0, 0, 2]), (3, [0, 1, 0, 0, 0, 1, 2, 1]), (3, [0, 1, 0, 0, 0, 2, 1, 0, 1]), (6, [1, 0, 0, 0, 0, 2, 2])]
private def b1P : Poly := [(4, [0, 0, 0, 0, 1, 0, 0, 1, 3]), (3, [0, 0, 0, 1, 0, 0, 1, 1, 2]), (1, [0, 0, 0, 1, 0, 1, 0, 0, 3]), (2, [0, 0, 1, 0, 0, 0, 2, 1, 1]), (2, [0, 0, 1, 0, 0, 1, 1, 0, 2]), (1, [0, 1, 0, 0, 0, 0, 3, 1]), (3, [0, 1, 0, 0, 0, 1, 2, 0, 1]), (4, [1, 0, 0, 0, 0, 1, 3])]
private def b0P : Poly := [(1, [0, 0, 0, 0, 1, 0, 0, 0, 4]), (1, [0, 0, 0, 1, 0, 0, 1, 0, 3]), (1, [0, 0, 1, 0, 0, 0, 2, 0, 2]), (1, [0, 1, 0, 0, 0, 0, 3, 0, 1]), (1, [1, 0, 0, 0, 0, 0, 4])]
private def dP : Poly := [(-1, [0, 0, 0, 0, 0, 0, 1, 1]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 1])]
private def a4P : Poly := [(1, [1])]
private def a3P : Poly := [(1, [0, 1])]
private def a2P : Poly := [(1, [0, 0, 1])]
private def a1P : Poly := [(1, [0, 0, 0, 1])]
private def a0P : Poly := [(1, [0, 0, 0, 0, 1])]

set_option maxRecDepth 4096 in
private theorem gl2_invI_invJ (M : Mat2) (F : BinaryQuartic) :
    invI (actMat2 M F) = M.det ^ 4 * invI F ∧
    invJ (actMat2 M F) = M.det ^ 6 * invJ F := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => F.a4
    | 1 => F.a3
    | 2 => F.a2
    | 3 => F.a1
    | 4 => F.a0
    | 5 => M.m1
    | 6 => M.m2
    | 7 => M.m3
    | _ => M.m4
  have hb4 : polyEval env b4P = (actMat2 M F).a4 := by
    simp only [b4P, polyEval, monomEval, Int.pow_zero, Int.pow_one, Int.one_mul, Int.mul_one,
      Int.add_zero, env, actMat2, Int.mul_assoc]
    omega
  have hb3 : polyEval env b3P = (actMat2 M F).a3 := by
    simp only [b3P, polyEval, monomEval, Int.pow_zero, Int.pow_one, Int.one_mul, Int.mul_one,
      Int.add_zero, env, actMat2, Int.mul_add, Int.mul_assoc]
    simp only [Int.mul_left_comm F.a3 3, Int.mul_left_comm F.a2 2, Int.mul_left_comm F.a1 3]
    omega
  have hb2 : polyEval env b2P = (actMat2 M F).a2 := by
    simp only [b2P, polyEval, monomEval, Int.pow_zero, Int.pow_one, Int.one_mul, Int.mul_one,
      Int.add_zero, env, actMat2, Int.mul_add, Int.mul_assoc]
    simp only [Int.mul_left_comm F.a3 3, Int.mul_left_comm F.a2 4, Int.mul_left_comm F.a1 3]
    omega
  have hb1 : polyEval env b1P = (actMat2 M F).a1 := by
    simp only [b1P, polyEval, monomEval, Int.pow_zero, Int.pow_one, Int.one_mul, Int.mul_one,
      Int.add_zero, env, actMat2, Int.mul_add, Int.mul_assoc]
    simp only [Int.mul_left_comm F.a3 3, Int.mul_left_comm F.a2 2, Int.mul_left_comm F.a1 3]
    omega
  have hb0 : polyEval env b0P = (actMat2 M F).a0 := by
    simp only [b0P, polyEval, monomEval, Int.pow_zero, Int.pow_one, Int.one_mul, Int.mul_one,
      Int.add_zero, env, actMat2, Int.mul_assoc]
    omega
  have hd : polyEval env dP = M.det := by
    simp only [dP, polyEval, monomEval, Int.pow_zero, Int.pow_one, Int.one_mul, Int.mul_one,
      Int.add_zero, env, Mat2.det]
    omega
  have ha4 : polyEval env a4P = F.a4 := by
    simp only [a4P, polyEval, monomEval, Int.pow_one, Int.one_mul, Int.mul_one, Int.add_zero, env]
  have ha3 : polyEval env a3P = F.a3 := by
    simp only [a3P, polyEval, monomEval, Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one, Int.add_zero, env]
  have ha2 : polyEval env a2P = F.a2 := by
    simp only [a2P, polyEval, monomEval, Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one, Int.add_zero, env]
  have ha1 : polyEval env a1P = F.a1 := by
    simp only [a1P, polyEval, monomEval, Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one, Int.add_zero, env]
  have ha0 : polyEval env a0P = F.a0 := by
    simp only [a0P, polyEval, monomEval, Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one, Int.add_zero, env]
  constructor
  · have hI := polyEval_of_polyEq env (polyI b4P b3P b2P b1P b0P)
      (polyMul (polyPow dP 4) (polyI a4P a3P a2P a1P a0P)) rfl
    rw [polyEval_polyI, polyEval_mul, polyEval_pow, polyEval_polyI,
      hb4, hb3, hb2, hb1, hb0, hd, ha4, ha3, ha2, ha1, ha0] at hI
    simpa [invI] using hI
  · have hJ := polyEval_of_polyEq env (polyJ b4P b3P b2P b1P b0P)
      (polyMul (polyPow dP 6) (polyJ a4P a3P a2P a1P a0P)) rfl
    rw [polyEval_polyJ, polyEval_mul, polyEval_pow, polyEval_polyJ,
      hb4, hb3, hb2, hb1, hb0, hd, ha4, ha3, ha2, ha1, ha0] at hJ
    simpa [invJ] using hJ

/-! ### Section 3: Ring Axioms for `QuarticRing` and `CubicRing` -/

private theorem quartic_mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 : Int}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    QuarticElem.mk a0 a1 a2 a3 = QuarticElem.mk b0 b1 b2 b3 := by
  subst h0; subst h1; subst h2; subst h3; rfl

private theorem cubic_mk_eq {a0 b0 a1 b1 a2 b2 : Int}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    CubicElem.mk a0 a1 a2 = CubicElem.mk b0 b1 b2 := by
  subst h0; subst h1; subst h2; rfl

private theorem int_mul3_comm (a b c : Int) : a * (b * c) = c * (b * a) := by
  rw [Int.mul_comm a (b * c), Int.mul_comm b c, Int.mul_assoc]

private theorem quarticMul_comm (F : BinaryQuartic) (x y : QuarticElem) :
    quarticMul F x y = quarticMul F y x := by
  simp only [quarticMul]
  refine quartic_mk_eq ?_ ?_ ?_ ?_
  · simp only [Int.mul_add, Int.mul_assoc]
    rw [Int.mul_comm x.c0 y.c0, Int.mul_comm x.c1 y.c3, Int.mul_comm x.c3 y.c1,
      Int.mul_comm x.c2 y.c2, Int.mul_comm x.c2 y.c3, Int.mul_comm x.c3 y.c2,
      Int.mul_comm x.c3 y.c3]
    omega
  · simp only [Int.mul_add]
    rw [Int.mul_comm x.c0 y.c1, Int.mul_comm x.c1 y.c0, Int.mul_comm x.c1 y.c1,
      Int.mul_comm x.c1 y.c2, Int.mul_comm x.c2 y.c1, Int.mul_comm x.c1 y.c3,
      Int.mul_comm x.c3 y.c1, Int.mul_comm x.c2 y.c2, Int.mul_comm x.c2 y.c3,
      Int.mul_comm x.c3 y.c2]
    omega
  · simp only [Int.mul_add]
    rw [Int.mul_comm x.c0 y.c2, Int.mul_comm x.c2 y.c0, Int.mul_comm x.c1 y.c1,
      Int.mul_comm x.c2 y.c2, Int.mul_comm x.c2 y.c3, Int.mul_comm x.c3 y.c2,
      Int.mul_comm x.c3 y.c3]
    omega
  · simp only [Int.mul_add]
    rw [Int.mul_comm x.c0 y.c3, Int.mul_comm x.c3 y.c0, Int.mul_comm x.c1 y.c2,
      Int.mul_comm x.c2 y.c1, Int.mul_comm x.c2 y.c2, Int.mul_comm x.c3 y.c3]
    omega

private theorem quarticMul_left_distrib (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F x (y.add z) = (quarticMul F x y).add (quarticMul F x z) := by
  simp only [quarticMul, QuarticElem.add, Int.mul_add]
  refine quartic_mk_eq ?_ ?_ ?_ ?_ <;> omega

private theorem quarticMul_right_distrib (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F (x.add y) z = (quarticMul F x z).add (quarticMul F y z) := by
  rw [quarticMul_comm F (x.add y) z, quarticMul_left_distrib,
    quarticMul_comm F z x, quarticMul_comm F z y]

private def qSmul (k : Int) (x : QuarticElem) : QuarticElem :=
  ⟨k * x.c0, k * x.c1, k * x.c2, k * x.c3⟩

private theorem quarticMul_smul_left (F : BinaryQuartic) (k : Int) (x y : QuarticElem) :
    quarticMul F (qSmul k x) y = qSmul k (quarticMul F x y) := by
  simp only [quarticMul, qSmul]
  refine quartic_mk_eq ?_ ?_ ?_ ?_ <;>
  · simp only [Int.mul_assoc, Int.mul_left_comm _ k, Int.mul_add, Int.mul_sub]
    try omega

private theorem quarticMul_smul_right (F : BinaryQuartic) (k : Int) (x y : QuarticElem) :
    quarticMul F x (qSmul k y) = qSmul k (quarticMul F x y) := by
  rw [quarticMul_comm, quarticMul_smul_left, quarticMul_comm]

private theorem quarticMul_one_left (F : BinaryQuartic) (x : QuarticElem) :
    quarticMul F QuarticElem.one x = x := by
  simp only [quarticMul, QuarticElem.one]
  refine quartic_mk_eq (by omega) (by omega) (by omega) (by omega)

private def qBasis (t : Fin 4) : QuarticElem :=
  match t.val with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

private theorem quartic_basis_assoc_aux (F : BinaryQuartic) (b0 : QuarticElem)
    (hb0 : b0 = qBasis ⟨0, by omega⟩ ∨ b0 = qBasis ⟨1, by omega⟩ ∨
           b0 = qBasis ⟨2, by omega⟩ ∨ b0 = qBasis ⟨3, by omega⟩)
    (j k : Fin 4) :
    quarticMul F (quarticMul F b0 (qBasis j)) (qBasis k) =
      quarticMul F b0 (quarticMul F (qBasis j) (qBasis k)) := by
  rcases j with ⟨jv, hjv⟩
  rcases k with ⟨kv, hkv⟩
  have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
  have hk : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
  rcases hb0 with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [qBasis, quarticMul, Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
      Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub, Int.neg_neg, Int.mul_neg] <;>
    refine quartic_mk_eq ?_ ?_ ?_ ?_ <;>
    (try omega) <;>
    (try simp only [Int.mul_assoc, Int.mul_add, Int.mul_neg]) <;>
    (try rw [Int.mul_comm F.a4 F.a3];
     try rw [Int.mul_comm F.a4 F.a2];
     try rw [Int.mul_comm F.a4 F.a1];
     try rw [Int.mul_comm F.a4 F.a0];
     try rw [Int.mul_comm F.a3 F.a2];
     try rw [Int.mul_comm F.a3 F.a1];
     try rw [Int.mul_comm F.a3 F.a0];
     try rw [Int.mul_comm F.a2 F.a1];
     try rw [Int.mul_comm F.a2 F.a0];
     try rw [Int.mul_comm F.a1 F.a0];
     try rw [int_mul3_comm F.a3 F.a0 F.a4];
     try rw [int_mul3_comm F.a2 F.a0 F.a4];
     try rw [int_mul3_comm F.a2 F.a0 F.a3])
  all_goals try omega

private theorem quartic_basis_assoc (F : BinaryQuartic) :
    ∀ i j k : Fin 4,
      quarticMul F (quarticMul F (qBasis i) (qBasis j)) (qBasis k) =
        quarticMul F (qBasis i) (quarticMul F (qBasis j) (qBasis k)) := by
  rintro ⟨iv, hiv⟩ j k
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact quartic_basis_assoc_aux F (qBasis ⟨0, by omega⟩) (Or.inl rfl) j k
  · exact quartic_basis_assoc_aux F (qBasis ⟨1, by omega⟩) (Or.inr (Or.inl rfl)) j k
  · exact quartic_basis_assoc_aux F (qBasis ⟨2, by omega⟩) (Or.inr (Or.inr (Or.inl rfl))) j k
  · exact quartic_basis_assoc_aux F (qBasis ⟨3, by omega⟩) (Or.inr (Or.inr (Or.inr rfl))) j k

private theorem quartic_decomp (x : QuarticElem) :
    x = (((qSmul x.c0 (qBasis ⟨0, by omega⟩)).add (qSmul x.c1 (qBasis ⟨1, by omega⟩))).add
      (qSmul x.c2 (qBasis ⟨2, by omega⟩))).add (qSmul x.c3 (qBasis ⟨3, by omega⟩)) := by
  simp only [QuarticElem.add, qSmul, qBasis]
  refine quartic_mk_eq (by omega) (by omega) (by omega) (by omega)

private theorem quarticMul_assoc (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F (quarticMul F x y) z = quarticMul F x (quarticMul F y z) := by
  have hb := quartic_basis_assoc F
  have h1 : ∀ (a b : QuarticElem) (k : Fin 4),
      quarticMul F (quarticMul F a b) (qBasis k) = quarticMul F a (quarticMul F b (qBasis k)) := by
    intro a b k
    have hstep1 : ∀ b' : QuarticElem, ∀ i : Fin 4,
        quarticMul F (quarticMul F (qBasis i) b') (qBasis k) =
          quarticMul F (qBasis i) (quarticMul F b' (qBasis k)) := by
      intro b' i
      rw [quartic_decomp b']
      simp only [quarticMul_left_distrib, quarticMul_right_distrib,
        quarticMul_smul_left, quarticMul_smul_right]
      rw [hb i ⟨0, by omega⟩ k, hb i ⟨1, by omega⟩ k, hb i ⟨2, by omega⟩ k, hb i ⟨3, by omega⟩ k]
    rw [quartic_decomp a]
    simp only [quarticMul_right_distrib, quarticMul_smul_left]
    rw [hstep1 b ⟨0, by omega⟩, hstep1 b ⟨1, by omega⟩, hstep1 b ⟨2, by omega⟩, hstep1 b ⟨3, by omega⟩]
  rw [quartic_decomp z]
  simp only [quarticMul_left_distrib, quarticMul_smul_right]
  rw [h1 x y ⟨0, by omega⟩, h1 x y ⟨1, by omega⟩, h1 x y ⟨2, by omega⟩, h1 x y ⟨3, by omega⟩]

private theorem cubicMul_comm (F : BinaryQuartic) (x y : CubicElem) :
    cubicMul F x y = cubicMul F y x := by
  simp only [cubicMul]
  refine cubic_mk_eq ?_ ?_ ?_
  · simp only [Int.add_mul]
    rw [Int.mul_comm x.d0 y.d0, Int.mul_comm x.d1 y.d2, Int.mul_comm x.d2 y.d1,
      Int.mul_comm x.d2 y.d2]
    omega
  · simp only [Int.add_mul]
    rw [Int.mul_comm x.d0 y.d1, Int.mul_comm x.d1 y.d0, Int.mul_comm x.d1 y.d2,
      Int.mul_comm x.d2 y.d1, Int.mul_comm x.d2 y.d2]
    omega
  · simp only [Int.add_mul]
    rw [Int.mul_comm x.d0 y.d2, Int.mul_comm x.d2 y.d0, Int.mul_comm x.d1 y.d1,
      Int.mul_comm x.d1 y.d2, Int.mul_comm x.d2 y.d1, Int.mul_comm x.d2 y.d2]
    omega

private theorem cubicMul_left_distrib (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F x (y.add z) = (cubicMul F x y).add (cubicMul F x z) := by
  simp only [cubicMul, CubicElem.add, Int.mul_add, Int.add_mul]
  refine cubic_mk_eq ?_ ?_ ?_ <;> omega

private theorem cubicMul_right_distrib (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F (x.add y) z = (cubicMul F x z).add (cubicMul F y z) := by
  rw [cubicMul_comm F (x.add y) z, cubicMul_left_distrib,
    cubicMul_comm F z x, cubicMul_comm F z y]

private theorem cubicMul_smul_left (F : BinaryQuartic) (k : Int) (x y : CubicElem) :
    cubicMul F (CubicElem.smul k x) y = CubicElem.smul k (cubicMul F x y) := by
  simp only [cubicMul, CubicElem.smul]
  refine cubic_mk_eq ?_ ?_ ?_ <;>
  · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc]

private theorem cubicMul_smul_right (F : BinaryQuartic) (k : Int) (x y : CubicElem) :
    cubicMul F x (CubicElem.smul k y) = CubicElem.smul k (cubicMul F x y) := by
  rw [cubicMul_comm, cubicMul_smul_left, cubicMul_comm]

private theorem cubicMul_one_left (F : BinaryQuartic) (x : CubicElem) :
    cubicMul F CubicElem.one x = x := by
  simp only [cubicMul, CubicElem.one]
  refine cubic_mk_eq (by omega) (by omega) (by omega)

private def cBasis (t : Fin 3) : CubicElem :=
  match t.val with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

private theorem cubic_basis_assoc (F : BinaryQuartic) :
    ∀ i j k : Fin 3,
      cubicMul F (cubicMul F (cBasis i) (cBasis j)) (cBasis k) =
        cubicMul F (cBasis i) (cubicMul F (cBasis j) (cBasis k)) := by
  rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ ⟨kv, hkv⟩
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
  have hk : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
  rcases hi with rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;>
    simp only [cBasis, cubicMul, Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
      Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub, Int.neg_neg, Int.mul_neg, Int.neg_mul] <;>
    refine cubic_mk_eq ?_ ?_ ?_ <;>
    (try omega) <;>
    (try simp only [Int.mul_assoc, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.mul_neg, Int.neg_mul]) <;>
    (try rw [Int.mul_comm F.a4 F.a0];
     try rw [Int.mul_comm F.a3 F.a1];
     try rw [Int.mul_comm F.a2 F.a0];
     omega)

private theorem cubic_decomp (x : CubicElem) :
    x = ((CubicElem.smul x.d0 (cBasis ⟨0, by omega⟩)).add (CubicElem.smul x.d1 (cBasis ⟨1, by omega⟩))).add
      (CubicElem.smul x.d2 (cBasis ⟨2, by omega⟩)) := by
  simp only [CubicElem.add, CubicElem.smul, cBasis]
  refine cubic_mk_eq (by omega) (by omega) (by omega)

private theorem cubicMul_assoc (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F (cubicMul F x y) z = cubicMul F x (cubicMul F y z) := by
  have hb := cubic_basis_assoc F
  have h1 : ∀ (a b : CubicElem) (k : Fin 3),
      cubicMul F (cubicMul F a b) (cBasis k) = cubicMul F a (cubicMul F b (cBasis k)) := by
    intro a b k
    have hstep1 : ∀ b' : CubicElem, ∀ i : Fin 3,
        cubicMul F (cubicMul F (cBasis i) b') (cBasis k) =
          cubicMul F (cBasis i) (cubicMul F b' (cBasis k)) := by
      intro b' i
      rw [cubic_decomp b']
      simp only [cubicMul_left_distrib, cubicMul_right_distrib,
        cubicMul_smul_left, cubicMul_smul_right]
      rw [hb i ⟨0, by omega⟩ k, hb i ⟨1, by omega⟩ k, hb i ⟨2, by omega⟩ k]
    rw [cubic_decomp a]
    simp only [cubicMul_right_distrib, cubicMul_smul_left]
    rw [hstep1 b ⟨0, by omega⟩, hstep1 b ⟨1, by omega⟩, hstep1 b ⟨2, by omega⟩]
  rw [cubic_decomp z]
  simp only [cubicMul_left_distrib, cubicMul_smul_right]
  rw [h1 x y ⟨0, by omega⟩, h1 x y ⟨1, by omega⟩, h1 x y ⟨2, by omega⟩]

/-! ### Section 4: Discriminant Identities and Trace-Zero Generator Laws -/

private def det3Expr (a b c d e f g h i : PExpr) : PExpr :=
  .add (.sub (.mul a (.sub (.mul e i) (.mul f h)))
    (.mul b (.sub (.mul d i) (.mul f g))))
    (.mul c (.sub (.mul d h) (.mul e g)))

private def qDiscExpr (a4 a3 a2 a1 a0 : PExpr) : PExpr :=
  let t00 : PExpr := .const 4
  let t01 : PExpr := .neg a3
  let t02 : PExpr := .mul (.const (-2)) a2
  let t03 : PExpr := .mul (.const (-3)) a1
  let t11 : PExpr := .sub (.pow a3 2) (.mul (.const 2) (.mul a2 a4))
  let t12 : PExpr := .sub (.mul a3 a2) (.mul (.const 3) (.mul a1 a4))
  let t13 : PExpr := .sub (.mul a3 a1) (.mul (.const 4) (.mul a4 a0))
  let t22 : PExpr := .sub (.sub (.mul (.const 2) (.pow a2 2)) (.mul (.const 2) (.mul a3 a1)))
    (.mul (.const 4) (.mul a4 a0))
  let t23 : PExpr := .sub (.mul (.const 2) (.mul a2 a1)) (.mul (.const 3) (.mul a3 a0))
  let t33 : PExpr := .sub (.mul (.const 3) (.pow a1 2)) (.mul (.const 2) (.mul a2 a0))
  .sub
    (.add
      (.sub
        (.mul t00 (det3Expr t11 t12 t13 t12 t22 t23 t13 t23 t33))
        (.mul t01 (det3Expr t01 t12 t13 t02 t22 t23 t03 t23 t33)))
      (.mul t02 (det3Expr t01 t11 t13 t02 t12 t23 t03 t13 t33)))
    (.mul t03 (det3Expr t01 t11 t12 t02 t12 t22 t03 t13 t23))

private def cDiscExpr (a4 a3 a2 a1 a0 : PExpr) : PExpr :=
  let p1 : PExpr := .sub (.mul a3 a1) (.mul (.const 4) (.mul a4 a0))
  let p0 : PExpr := .neg (.sub (.add (.mul a4 (.pow a1 2)) (.mul a0 (.pow a3 2)))
    (.mul (.mul (.const 4) a4) (.mul a2 a0)))
  let s00 : PExpr := .const 3
  let s01 : PExpr := a2
  let s02 : PExpr := .sub (.pow a2 2) (.mul (.const 2) p1)
  let s12 : PExpr := .sub (.sub (.pow a2 3) (.mul (.const 3) (.mul a2 p1))) (.mul (.const 3) p0)
  let s22 : PExpr := .add (.sub (.add (.pow a2 4) (.mul (.const 2) (.pow p1 2)))
    (.mul (.const 4) (.mul (.pow a2 2) p1))) (.neg (.mul (.const 4) (.mul a2 p0)))
  det3Expr s00 s01 s02 s01 s02 s12 s02 s12 s22

private theorem quartic_trace_entries (F : BinaryQuartic) :
    let t (x y : QuarticElem) := quarticTrace F (quarticMul F x y)
    let b0 : QuarticElem := ⟨1, 0, 0, 0⟩
    let b1 : QuarticElem := ⟨0, 1, 0, 0⟩
    let b2 : QuarticElem := ⟨0, 0, 1, 0⟩
    let b3 : QuarticElem := ⟨0, 0, 0, 1⟩
    t b0 b0 = 4 ∧
    t b0 b1 = -F.a3 ∧
    t b0 b2 = -2 * F.a2 ∧
    t b0 b3 = -3 * F.a1 ∧
    t b1 b1 = F.a3 ^ 2 - 2 * (F.a2 * F.a4) ∧
    t b1 b2 = F.a3 * F.a2 - 3 * (F.a1 * F.a4) ∧
    t b1 b3 = F.a3 * F.a1 - 4 * (F.a4 * F.a0) ∧
    t b2 b2 = 2 * F.a2 ^ 2 - 2 * (F.a3 * F.a1) - 4 * (F.a4 * F.a0) ∧
    t b2 b3 = 2 * (F.a2 * F.a1) - 3 * (F.a3 * F.a0) ∧
    t b3 b3 = 3 * F.a1 ^ 2 - 2 * (F.a2 * F.a0) := by
  dsimp only
  have hpow2 : ∀ z : Int, z ^ 2 = z * z := fun z => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  simp only [quarticMul, quarticTrace, hpow2, Int.mul_zero, Int.mul_one,
    Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub, Int.neg_neg,
    Int.mul_neg, Int.neg_mul]
  refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.mul_assoc]
  · rw [Int.mul_assoc]
  · omega
  · rw [Int.mul_assoc 3 F.a1 F.a3, Int.mul_comm F.a1 F.a3, Int.mul_assoc 2 F.a2 F.a2]; omega
  · rw [Int.mul_assoc 2 F.a2 F.a1]; omega
  · rw [Int.mul_assoc 3 F.a1 F.a1, Int.mul_assoc 2 F.a2 F.a0]; omega

private theorem cubic_trace_b12 (F : BinaryQuartic) :
    let b1 : CubicElem := ⟨0, 1, 0⟩
    let b2 : CubicElem := ⟨0, 0, 1⟩
    let p1 := F.a3 * F.a1 - 4 * (F.a4 * F.a0)
    let p0 := -(F.a4 * F.a1 ^ 2 + F.a0 * F.a3 ^ 2 - 4 * F.a4 * (F.a2 * F.a0))
    cubicTrace F (cubicMul F b1 b2) = F.a2 ^ 3 - 3 * (F.a2 * p1) - 3 * p0 := by
  dsimp only
  simp only [cubicMul, cubicTrace, Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
    Int.add_zero, Int.sub_zero, Int.zero_sub, Int.neg_neg, Int.mul_neg, Int.neg_mul,
    Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  rw [Int.pow_succ F.a2 2, Int.pow_succ F.a2 1, Int.pow_succ F.a2 0, Int.pow_zero, Int.one_mul, Int.mul_assoc F.a2 F.a2 F.a2]
  rw [Int.mul_comm F.a2 (F.a3 * F.a1), Int.mul_assoc F.a3 F.a1 F.a2]
  rw [Int.mul_left_comm F.a2 4 (F.a4 * F.a0), Int.mul_comm F.a2 (F.a4 * F.a0), Int.mul_assoc F.a4 F.a0 F.a2]
  omega

private theorem cubic_trace_b22 (F : BinaryQuartic) :
    let b2 : CubicElem := ⟨0, 0, 1⟩
    let p1 := F.a3 * F.a1 - 4 * (F.a4 * F.a0)
    let p0 := -(F.a4 * F.a1 ^ 2 + F.a0 * F.a3 ^ 2 - 4 * F.a4 * (F.a2 * F.a0))
    cubicTrace F (cubicMul F b2 b2) =
      F.a2 ^ 4 + 2 * p1 ^ 2 - 4 * (F.a2 ^ 2 * p1) - 4 * (F.a2 * p0) := by
  dsimp only
  have hpow2 : ∀ z : Int, z ^ 2 = z * z := fun z => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hpow4 : F.a2 ^ 4 = F.a2 * F.a2 * (F.a2 * F.a2) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
      Int.mul_assoc]
  simp only [cubicMul, cubicTrace, hpow4, hpow2, Int.mul_zero, Int.zero_mul, Int.mul_one,
    Int.one_mul, Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub, Int.neg_neg,
    Int.mul_neg, Int.neg_mul, Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  rw [← Int.mul_assoc F.a3 F.a1 (F.a2 * F.a2), Int.mul_comm (F.a3 * F.a1) (F.a2 * F.a2),
    Int.mul_assoc F.a2 F.a2 (F.a3 * F.a1)]
  rw [← Int.mul_assoc F.a4 F.a0 (F.a2 * F.a2), Int.mul_comm (F.a4 * F.a0) (F.a2 * F.a2),
    Int.mul_assoc F.a2 F.a2 (F.a4 * F.a0)]
  simp only [Int.mul_left_comm F.a2 4]
  omega

private theorem cubic_trace_entries (F : BinaryQuartic) :
    let t (x y : CubicElem) := cubicTrace F (cubicMul F x y)
    let b0 : CubicElem := ⟨1, 0, 0⟩
    let b1 : CubicElem := ⟨0, 1, 0⟩
    let b2 : CubicElem := ⟨0, 0, 1⟩
    let p1 := F.a3 * F.a1 - 4 * (F.a4 * F.a0)
    let p0 := -(F.a4 * F.a1 ^ 2 + F.a0 * F.a3 ^ 2 - 4 * F.a4 * (F.a2 * F.a0))
    t b0 b0 = 3 ∧
    t b0 b1 = F.a2 ∧
    t b0 b2 = F.a2 ^ 2 - 2 * p1 ∧
    t b1 b1 = F.a2 ^ 2 - 2 * p1 ∧
    t b1 b2 = F.a2 ^ 3 - 3 * (F.a2 * p1) - 3 * p0 ∧
    t b2 b2 = F.a2 ^ 4 + 2 * p1 ^ 2 - 4 * (F.a2 ^ 2 * p1) - 4 * (F.a2 * p0) := by
  have hpow2 : ∀ z : Int, z ^ 2 = z * z := fun z => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, cubic_trace_b12 F, cubic_trace_b22 F⟩
  · simp only [cubicMul, cubicTrace, Int.mul_zero, Int.zero_mul, Int.mul_one, Int.add_zero,
      Int.sub_zero]
  · simp only [cubicMul, cubicTrace, Int.mul_zero, Int.zero_mul, Int.mul_one,
      Int.add_zero, Int.sub_zero]; omega
  · simp only [cubicMul, cubicTrace, hpow2, Int.mul_zero, Int.zero_mul, Int.mul_one,
      Int.add_zero, Int.sub_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [Int.mul_assoc]; omega
  · simp only [cubicMul, cubicTrace, hpow2, Int.mul_zero, Int.zero_mul, Int.mul_one,
      Int.add_zero, Int.zero_add, Int.sub_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [Int.mul_assoc]; omega

private theorem quarticDisc_eq_expr (F : BinaryQuartic) :
    quarticDisc F = pexprEval (fun i =>
      match i with | 0 => F.a4 | 1 => F.a3 | 2 => F.a2 | 3 => F.a1 | _ => F.a0)
      (qDiscExpr (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) := by
  rcases quartic_trace_entries F with ⟨h00, h01, h02, h03, h11, h12, h13, h22, h23, h33⟩
  dsimp only at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  have hsym : ∀ x y : QuarticElem,
      quarticTrace F (quarticMul F x y) = quarticTrace F (quarticMul F y x) := fun x y => by
    rw [quarticMul_comm]
  simp only [quarticDisc, det4]
  rw [h00, h01, h02, h03, hsym ⟨0, 1, 0, 0⟩ ⟨1, 0, 0, 0⟩, h01, h11, h12, h13,
    hsym ⟨0, 0, 1, 0⟩ ⟨1, 0, 0, 0⟩, h02, hsym ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩, h12, h22, h23,
    hsym ⟨0, 0, 0, 1⟩ ⟨1, 0, 0, 0⟩, h03, hsym ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩, h13,
    hsym ⟨0, 0, 0, 1⟩ ⟨0, 0, 1, 0⟩, h23, h33]
  rfl

private theorem cubicDisc_eq_expr (F : BinaryQuartic) :
    cubicDisc F = pexprEval (fun i =>
      match i with | 0 => F.a4 | 1 => F.a3 | 2 => F.a2 | 3 => F.a1 | _ => F.a0)
      (cDiscExpr (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) := by
  rcases cubic_trace_entries F with ⟨h00, h01, h02, h11, h12, h22⟩
  dsimp only at h00 h01 h02 h11 h12 h22
  have hsym : ∀ x y : CubicElem,
      cubicTrace F (cubicMul F x y) = cubicTrace F (cubicMul F y x) := fun x y => by
    rw [cubicMul_comm]
  simp only [cubicDisc]
  rw [h00, h01, h02, hsym ⟨0, 1, 0⟩ ⟨1, 0, 0⟩, h01, h11, h12,
    hsym ⟨0, 0, 1⟩ ⟨1, 0, 0⟩, h02, hsym ⟨0, 0, 1⟩ ⟨0, 1, 0⟩, h12, h22]
  rfl

private def qt00 : Poly := normExpr (.const 4)
private def qt01 : Poly := normExpr (.neg (.var 1))
private def qt02 : Poly := normExpr (.mul (.const (-2)) (.var 2))
private def qt03 : Poly := normExpr (.mul (.const (-3)) (.var 3))
private def qt11 : Poly := normExpr (.sub (.pow (.var 1) 2) (.mul (.const 2) (.mul (.var 2) (.var 0))))
private def qt12 : Poly := normExpr (.sub (.mul (.var 1) (.var 2)) (.mul (.const 3) (.mul (.var 3) (.var 0))))
private def qt13 : Poly := normExpr (.sub (.mul (.var 1) (.var 3)) (.mul (.const 4) (.mul (.var 0) (.var 4))))
private def qt22 : Poly := normExpr (.sub (.sub (.mul (.const 2) (.pow (.var 2) 2))
  (.mul (.const 2) (.mul (.var 1) (.var 3)))) (.mul (.const 4) (.mul (.var 0) (.var 4))))
private def qt23 : Poly := normExpr (.sub (.mul (.const 2) (.mul (.var 2) (.var 3)))
  (.mul (.const 3) (.mul (.var 1) (.var 4))))
private def qt33 : Poly := normExpr (.sub (.mul (.const 3) (.pow (.var 3) 2))
  (.mul (.const 2) (.mul (.var 2) (.var 4))))

private def qm0Lit : Poly := [(1, [0, 2, 2, 2, 0]), (-2, [0, 2, 3, 0, 1]), (-4, [0, 3, 0, 3, 0]), (10, [0, 3, 1, 1, 1]), (-9, [0, 4, 0, 0, 2]), (-4, [1, 0, 3, 2, 0]), (8, [1, 0, 4, 0, 1]), (18, [1, 1, 1, 3, 0]), (-44, [1, 1, 2, 1, 1]), (-6, [1, 2, 0, 2, 1]), (50, [1, 2, 1, 0, 2]), (-27, [2, 0, 0, 4, 0]), (90, [2, 0, 1, 2, 1]), (-48, [2, 0, 2, 0, 2]), (-72, [2, 1, 0, 1, 2]), (64, [3, 0, 0, 0, 3])]
private def qm1Lit : Poly := [(-1, [0, 2, 1, 1, 1]), (9, [0, 3, 0, 0, 2]), (4, [1, 0, 2, 1, 1]), (-3, [1, 1, 0, 2, 1]), (-32, [1, 1, 1, 0, 2]), (48, [2, 0, 0, 1, 2])]
private def qm2Lit : Poly := [(-2, [0, 2, 2, 0, 1]), (6, [0, 3, 0, 1, 1]), (8, [1, 0, 3, 0, 1]), (-28, [1, 1, 1, 1, 1]), (12, [1, 2, 0, 0, 2]), (36, [2, 0, 0, 2, 1]), (-32, [2, 0, 1, 0, 2])]
private def qm3Lit : Poly := [(-1, [0, 2, 2, 1, 0]), (4, [0, 3, 0, 2, 0]), (-3, [0, 3, 1, 0, 1]), (4, [1, 0, 3, 1, 0]), (-18, [1, 1, 1, 2, 0]), (12, [1, 1, 2, 0, 1]), (7, [1, 2, 0, 1, 1]), (27, [2, 0, 0, 3, 0]), (-48, [2, 0, 1, 1, 1]), (16, [2, 1, 0, 0, 2])]
private def qDiscLit : Poly := [(1, [0, 2, 2, 2, 0]), (-4, [0, 2, 3, 0, 1]), (-4, [0, 3, 0, 3, 0]), (18, [0, 3, 1, 1, 1]), (-27, [0, 4, 0, 0, 2]), (-4, [1, 0, 3, 2, 0]), (16, [1, 0, 4, 0, 1]), (18, [1, 1, 1, 3, 0]), (-80, [1, 1, 2, 1, 1]), (-6, [1, 2, 0, 2, 1]), (144, [1, 2, 1, 0, 2]), (-27, [2, 0, 0, 4, 0]), (144, [2, 0, 1, 2, 1]), (-128, [2, 0, 2, 0, 2]), (-192, [2, 1, 0, 1, 2]), (256, [3, 0, 0, 0, 3])]
private def i2Lit : Poly := [(1, [0, 0, 4, 0, 0]), (-6, [0, 1, 2, 1, 0]), (9, [0, 2, 0, 2, 0]), (24, [1, 0, 2, 0, 1]), (-72, [1, 1, 0, 1, 1]), (144, [2, 0, 0, 0, 2])]
private def i3Lit : Poly := [(1, [0, 0, 6, 0, 0]), (-9, [0, 1, 4, 1, 0]), (27, [0, 2, 2, 2, 0]), (-27, [0, 3, 0, 3, 0]), (36, [1, 0, 4, 0, 1]), (-216, [1, 1, 2, 1, 1]), (324, [1, 2, 0, 2, 1]), (432, [2, 0, 2, 0, 2]), (-1296, [2, 1, 0, 1, 2]), (1728, [3, 0, 0, 0, 3])]
private def j2Lit : Poly := [(4, [0, 0, 6, 0, 0]), (-36, [0, 1, 4, 1, 0]), (81, [0, 2, 2, 2, 0]), (108, [0, 2, 3, 0, 1]), (-486, [0, 3, 1, 1, 1]), (729, [0, 4, 0, 0, 2]), (108, [1, 0, 3, 2, 0]), (-288, [1, 0, 4, 0, 1]), (-486, [1, 1, 1, 3, 0]), (1296, [1, 1, 2, 1, 1]), (1458, [1, 2, 0, 2, 1]), (-3888, [1, 2, 1, 0, 2]), (729, [2, 0, 0, 4, 0]), (-3888, [2, 0, 1, 2, 1]), (5184, [2, 0, 2, 0, 2])]

private theorem qm0_eq : polyEq (polyDet3 qt11 qt12 qt13 qt12 qt22 qt23 qt13 qt23 qt33) qm0Lit = true := rfl
private theorem qm1_eq : polyEq (polyDet3 qt01 qt12 qt13 qt02 qt22 qt23 qt03 qt23 qt33) qm1Lit = true := rfl
private theorem qm2_eq : polyEq (polyDet3 qt01 qt11 qt13 qt02 qt12 qt23 qt03 qt13 qt33) qm2Lit = true := rfl
private theorem qm3_eq : polyEq (polyDet3 qt01 qt11 qt12 qt02 qt12 qt22 qt03 qt13 qt23) qm3Lit = true := rfl

private theorem qDisc_lit_eq :
    polyEq (polySub (polyAdd (polySub (polyMul qt00 qm0Lit) (polyMul qt01 qm1Lit))
      (polyMul qt02 qm2Lit)) (polyMul qt03 qm3Lit)) qDiscLit = true := rfl

private def iPoly : Poly :=
  normExpr (pI (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

private def jPoly : Poly :=
  normExpr (pJ (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

private theorem i2_eq : polyEq (polyMul iPoly iPoly) i2Lit = true := rfl
private theorem i3_eq : polyEq (polyMul i2Lit iPoly) i3Lit = true := rfl
private theorem j2_eq : polyEq (polyMul jPoly jPoly) j2Lit = true := rfl

private theorem qDisc_eq_rhs_lit :
    polyEq (polyScale 27 [] qDiscLit) (polySub (polyScale 4 [] i3Lit) j2Lit) = true := rfl

private def cDiscPoly : Poly :=
  let a4 := PExpr.var 0; let a3 := PExpr.var 1; let a2 := PExpr.var 2
  let a1 := PExpr.var 3; let a0 := PExpr.var 4
  let p1 : PExpr := .sub (.mul a3 a1) (.mul (.const 4) (.mul a4 a0))
  let p0 : PExpr := .neg (.sub (.add (.mul a4 (.pow a1 2)) (.mul a0 (.pow a3 2)))
    (.mul (.mul (.const 4) a4) (.mul a2 a0)))
  let s00 := normExpr (.const 3)
  let s01 := normExpr a2
  let s02 := normExpr (.sub (.pow a2 2) (.mul (.const 2) p1))
  let s12 := normExpr (.sub (.sub (.pow a2 3) (.mul (.const 3) (.mul a2 p1))) (.mul (.const 3) p0))
  let s22 := normExpr (.add (.sub (.add (.pow a2 4) (.mul (.const 2) (.pow p1 2)))
    (.mul (.const 4) (.mul (.pow a2 2) p1))) (.neg (.mul (.const 4) (.mul a2 p0))))
  polyDet3 s00 s01 s02 s01 s02 s12 s02 s12 s22

private theorem cDisc_eq_qDisc_poly :
    polyEq cDiscPoly qDiscLit = true := rfl

private theorem disc_identities (F : BinaryQuartic) :
    27 * quarticDisc F = 4 * invI F ^ 3 - invJ F ^ 2 ∧
    cubicDisc F = quarticDisc F := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => F.a4 | 1 => F.a3 | 2 => F.a2 | 3 => F.a1 | _ => F.a0
  let a4 := PExpr.var 0; let a3 := PExpr.var 1; let a2 := PExpr.var 2
  let a1 := PExpr.var 3; let a0 := PExpr.var 4
  have hm0 := polyEval_of_polyEq env _ _ qm0_eq
  have hm1 := polyEval_of_polyEq env _ _ qm1_eq
  have hm2 := polyEval_of_polyEq env _ _ qm2_eq
  have hm3 := polyEval_of_polyEq env _ _ qm3_eq
  have hqd_lit := polyEval_of_polyEq env _ _ qDisc_lit_eq
  simp only [polyEval_sub, polyEval_add, polyEval_mul] at hqd_lit
  rw [← hm0, ← hm1, ← hm2, ← hm3] at hqd_lit
  simp only [polyEval_det3] at hqd_lit
  have hq : pexprEval env (qDiscExpr a4 a3 a2 a1 a0) = polyEval env qDiscLit := by
    rw [← hqd_lit]
    dsimp only [qt00, qt01, qt02, qt03, qt11, qt12, qt13, qt22, qt23, qt33]
    simp only [polyEval_normExpr]
    rfl
  have hc : pexprEval env (cDiscExpr a4 a3 a2 a1 a0) = polyEval env cDiscPoly := by
    dsimp only [cDiscPoly]
    rw [polyEval_det3]
    simp only [polyEval_normExpr]
    rfl
  have hi2 := polyEval_of_polyEq env _ _ i2_eq
  have hi3 := polyEval_of_polyEq env _ _ i3_eq
  have hj2 := polyEval_of_polyEq env _ _ j2_eq
  have hrhs := polyEval_of_polyEq env _ _ qDisc_eq_rhs_lit
  simp only [polyEval_sub, polyEval_scale, monomEval, Int.mul_one] at hrhs
  simp only [polyEval_mul] at hi2 hi3 hj2
  rw [← hi2] at hi3
  have hi : polyEval env iPoly = invI F := by
    dsimp only [iPoly]; rw [polyEval_normExpr]; rfl
  have hj : polyEval env jPoly = invJ F := by
    dsimp only [jPoly]; rw [polyEval_normExpr]; rfl
  rw [hi] at hi3
  rw [hj] at hj2
  have h1 : 27 * polyEval env qDiscLit = 4 * invI F ^ 3 - invJ F ^ 2 := by
    rw [hrhs, ← hi3, ← hj2]
    rw [Int.pow_succ _ 2, Int.pow_succ _ 1, Int.pow_succ _ 0, Int.pow_zero, Int.one_mul]
    rw [Int.pow_succ _ 1, Int.pow_succ _ 0, Int.pow_zero, Int.one_mul]
  have h2 : polyEval env cDiscPoly = polyEval env qDiscLit :=
    polyEval_of_polyEq env cDiscPoly qDiscLit cDisc_eq_qDisc_poly
  rw [quarticDisc_eq_expr F, cubicDisc_eq_expr F, hq, hc]
  exact ⟨h1, h2⟩

private theorem centeredGen_sq (F : BinaryQuartic) :
    cubicMul F (centeredGen F) (centeredGen F) = ⟨F.a2 ^ 2, -6 * F.a2, 9⟩ := by
  simp only [cubicMul, centeredGen, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.sub_zero]
  refine cubic_mk_eq ?_ ?_ rfl
  · rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg]
  · omega

private theorem centeredGen_tr2 (F : BinaryQuartic) :
    cubicTrace F (cubicMul F (centeredGen F) (centeredGen F)) = 6 * invI F := by
  rw [centeredGen_sq F]
  simp only [cubicTrace, invI, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_add,
    Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  rw [Int.pow_succ F.a2 1, Int.pow_succ F.a2 0, Int.pow_zero, Int.one_mul]
  rw [Int.mul_left_comm F.a2 6 F.a2]
  rw [Int.mul_comm F.a2 9, Int.mul_left_comm F.a2 9 F.a2]
  rw [Int.mul_comm F.a1 9, Int.mul_left_comm F.a3 9 F.a1]
  rw [Int.mul_comm F.a0 9, Int.mul_left_comm F.a4 9 F.a0]
  omega

private theorem centeredGen_cube (F : BinaryQuartic) :
    let t := centeredGen F
    cubicMul F (cubicMul F t t) t =
      ⟨-(F.a2 ^ 3) + 27 * (F.a4 * F.a1 ^ 2 + F.a0 * F.a3 ^ 2 - 4 * F.a4 * F.a2 * F.a0),
       9 * F.a2 ^ 2 - 27 * (F.a3 * F.a1 - 4 * F.a4 * F.a0),
       0⟩ := by
  dsimp only
  rw [centeredGen_sq F]
  simp only [cubicMul, centeredGen, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_neg, Int.mul_neg, Int.neg_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  refine cubic_mk_eq ?_ ?_ (by omega)
  · rw [Int.pow_succ F.a2 2, Int.pow_succ F.a2 1, Int.pow_succ F.a2 0, Int.pow_zero, Int.one_mul]
    omega
  · rw [Int.pow_succ F.a2 1, Int.pow_succ F.a2 0, Int.pow_zero, Int.one_mul]
    omega

private theorem centeredGen_tr3 (F : BinaryQuartic) :
    let t := centeredGen F
    cubicTrace F (cubicMul F (cubicMul F t t) t) = -3 * invJ F := by
  dsimp only
  rw [centeredGen_cube F]
  simp only [cubicTrace, invJ, Int.mul_zero, Int.add_zero, Int.neg_neg, Int.mul_neg, Int.neg_mul,
    Int.mul_add, Int.mul_sub, Int.mul_assoc]
  rw [Int.pow_succ F.a2 2, Int.pow_succ F.a2 1, Int.pow_succ F.a2 0, Int.pow_zero, Int.one_mul,
    Int.pow_succ F.a1 1, Int.pow_succ F.a1 0, Int.pow_zero, Int.one_mul,
    Int.pow_succ F.a3 1, Int.pow_succ F.a3 0, Int.pow_zero, Int.one_mul]
  simp only [Int.mul_left_comm F.a2 27, Int.mul_left_comm F.a2 4]
  rw [Int.mul_comm F.a2 (F.a3 * F.a1), Int.mul_assoc F.a3 F.a1 F.a2]
  rw [Int.mul_comm F.a2 (F.a4 * F.a0), Int.mul_assoc F.a4 F.a0 F.a2]
  rw [Int.mul_left_comm F.a2 9, ← Int.mul_assoc F.a2 F.a2 F.a2, Int.mul_comm F.a2 F.a0, Int.mul_comm F.a2 F.a1]
  omega

private theorem centeredGen_dep (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    let t3 := cubicMul F t2 t
    t3.add (CubicElem.smul (-3 * invI F) t) = CubicElem.smul (-invJ F) CubicElem.one := by
  dsimp only
  rw [centeredGen_cube F]
  simp only [CubicElem.add, CubicElem.smul, CubicElem.one, centeredGen, invI, invJ,
    Int.mul_zero, Int.add_zero, Int.mul_one, Int.mul_neg, Int.neg_mul,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  refine cubic_mk_eq ?_ ?_ rfl
  · rw [Int.pow_succ F.a2 2, Int.pow_succ F.a2 1, Int.pow_succ F.a2 0, Int.pow_zero, Int.one_mul,
      Int.pow_succ F.a1 1, Int.pow_succ F.a1 0, Int.pow_zero, Int.one_mul,
      Int.pow_succ F.a3 1, Int.pow_succ F.a3 0, Int.pow_zero, Int.one_mul]
    rw [Int.mul_comm F.a2 F.a0, Int.mul_comm F.a2 F.a1]
    omega
  · rw [Int.pow_succ F.a2 1, Int.pow_succ F.a2 0, Int.pow_zero, Int.one_mul]
    rw [Int.mul_comm F.a0 3, Int.mul_left_comm F.a4 3 F.a0]
    rw [Int.mul_comm F.a1 3, Int.mul_left_comm F.a3 3 F.a1]
    omega

private theorem centeredGen_laws (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    let t3 := cubicMul F t2 t
    cubicTrace F t = 0 ∧
    cubicTrace F t2 = 6 * invI F ∧
    cubicTrace F t3 = -3 * invJ F ∧
    t3.add (CubicElem.smul (-3 * invI F) t) = CubicElem.smul (-invJ F) CubicElem.one := by
  refine ⟨?_, centeredGen_tr2 F, centeredGen_tr3 F, centeredGen_dep F⟩
  simp only [cubicTrace, centeredGen]
  rw [Int.mul_zero, Int.add_zero, Int.mul_comm 3 (-F.a2)]
  omega

private theorem invI_zero_iff (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    let t3 := cubicMul F t2 t
    (invI F = 0 ↔ cubicTrace F t2 = 0) ∧
    (invI F = 0 ↔ t3 = CubicElem.smul (-invJ F) CubicElem.one) ∧
    (invI F = 0 → 27 * quarticDisc F = -(invJ F ^ 2) ∧ 27 * quarticDisc F ≤ 0) := by
  dsimp only
  rcases centeredGen_laws F with ⟨_, htr2, _, hdep⟩
  have hd := (disc_identities F).1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hI; rw [htr2, hI, Int.mul_zero]
    · intro htr; rw [htr2] at htr; omega
  · constructor
    · intro hI
      rw [hI, Int.mul_zero] at hdep
      have hzero : CubicElem.smul (0 : Int) (centeredGen F) = ⟨0, 0, 0⟩ := by
        simp only [CubicElem.smul, Int.zero_mul]
      rw [hzero] at hdep
      have hadd : (cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F)).add ⟨0, 0, 0⟩ =
          cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F) := by
        simp only [CubicElem.add, Int.add_zero]
      rw [hadd] at hdep
      exact hdep
    · intro ht3
      rw [ht3] at hdep
      have h1 := congrArg CubicElem.d1 hdep
      simp only [CubicElem.add, CubicElem.smul, CubicElem.one, centeredGen] at h1
      omega
  · intro hI
    rw [hI] at hd
    have hsq : invJ F ^ 2 ≥ 0 := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rcases Int.le_total (invJ F) 0 with hx | hx
      · exact Int.mul_nonneg_of_nonpos_of_nonpos hx hx
      · exact Int.mul_nonneg hx hx
    have h03 : (0 : Int) ^ 3 = 0 := rfl
    rw [h03, Int.mul_zero, Int.zero_sub] at hd
    exact ⟨hd, by omega⟩

private theorem invJ_zero_iff (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    let t3 := cubicMul F t2 t
    (invJ F = 0 ↔ cubicTrace F t3 = 0) ∧
    (invJ F = 0 ↔ cubicMul F t (t2.add (CubicElem.smul (-3 * invI F) CubicElem.one)) = ⟨0, 0, 0⟩) ∧
    (invJ F = 0 → 27 * quarticDisc F = 4 * invI F ^ 3) := by
  dsimp only
  rcases centeredGen_laws F with ⟨_, _, htr3, hdep⟩
  have hd := (disc_identities F).1
  have hmul_dist : cubicMul F (centeredGen F)
      ((cubicMul F (centeredGen F) (centeredGen F)).add
        (CubicElem.smul (-3 * invI F) CubicElem.one)) =
      (cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F)).add
        (CubicElem.smul (-3 * invI F) (centeredGen F)) := by
    rw [cubicMul_left_distrib,
      cubicMul_comm F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F),
      cubicMul_smul_right, cubicMul_comm F (centeredGen F) CubicElem.one, cubicMul_one_left]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hJ; rw [htr3, hJ, Int.mul_zero]
    · intro htr; rw [htr3] at htr; omega
  · constructor
    · intro hJ
      rw [hmul_dist, hdep, hJ]
      simp only [CubicElem.smul, CubicElem.one, Int.neg_zero, Int.zero_mul]
    · intro hprod
      rw [hmul_dist, hdep] at hprod
      have h0 := congrArg CubicElem.d0 hprod
      simp only [CubicElem.smul, CubicElem.one, Int.mul_one] at h0
      omega
  · intro hJ
    rw [hJ] at hd
    have h02 : (0 : Int) ^ 2 = 0 := rfl
    rw [h02, Int.sub_zero] at hd
    exact hd

end OMA.P_mo_376233

open OMA.S_mo_376233 OMA.P_mo_376233

theorem OMA.solution : type_of% @OMA.S_mo_376233.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M F
    exact gl2_invI_invJ M F
  · intro M F hdet
    have hpow : M.det ^ 4 = 1 ∧ M.det ^ 6 = 1 := by
      rcases hdet with h1 | h1 <;> rw [h1] <;> exact ⟨rfl, rfl⟩
    rcases gl2_invI_invJ M F with ⟨hI, hJ⟩
    rw [hpow.1, Int.one_mul] at hI
    rw [hpow.2, Int.one_mul] at hJ
    refine ⟨hI, hJ, ?_⟩
    have hd1 := (disc_identities (actMat2 M F)).1
    have hd2 := (disc_identities F).1
    rw [hI, hJ, ← hd2] at hd1
    omega
  · intro F x y z
    exact ⟨quarticMul_comm F x y, quarticMul_assoc F x y z,
      quarticMul_one_left F x, quarticMul_left_distrib F x y z⟩
  · intro F x y z
    exact ⟨cubicMul_comm F x y, cubicMul_assoc F x y z,
      cubicMul_one_left F x, cubicMul_left_distrib F x y z⟩
  · exact disc_identities
  · exact centeredGen_laws
  · exact invI_zero_iff
  · exact invJ_zero_iff
  · intro F
    have hI := (invI_zero_iff F).2.1
    have hdep := (centeredGen_laws F).2.2.2
    constructor
    · rintro ⟨hI0, hJ0⟩
      have ht3 := hI.mp hI0
      rw [hJ0] at ht3
      simp only [CubicElem.smul, CubicElem.one, Int.neg_zero, Int.zero_mul] at ht3
      exact ht3
    · intro ht3
      rw [ht3] at hdep
      have h0 := congrArg CubicElem.d0 hdep
      have h1 := congrArg CubicElem.d1 hdep
      simp only [CubicElem.add, CubicElem.smul, CubicElem.one, centeredGen, Int.mul_one,
        Int.zero_add] at h0 h1
      have hI0 : invI F = 0 := by omega
      rw [hI0, Int.mul_zero, Int.zero_mul] at h0
      exact ⟨hI0, by omega⟩
  · constructor
    · refine ⟨rfl, rfl, rfl, rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl⟩
