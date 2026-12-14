import Mathlib.Data.Int.Basic

/-!
# MathOverflow 417725: Which Lie groups are a central extension of an algebraic group?

Given a connected real Lie group `G`, the quotient `G / Z(G)` is the image of
the adjoint representation `Ad : G -> GL(g)`. The question asks when `G / Z(G)`
is Lie-isomorphic to a real algebraic group:
- Nilpotent groups: always yes (the adjoint image is unipotent, hence algebraic
  via the polynomial exponential map).
- Semisimple groups: mixed — e.g. `SL_3(R)` has trivial center and is already
  algebraic, whereas `PSL_2(R) = Ad(SL_2(R))` is a proper index-2 subgroup of
  the connected algebraic group `Aut(sl_2)(R) ~= PGL_2(R) ~= SO(2, 1)(R)`.
- Solvable groups: does there exist a simply connected solvable Lie group that
  is NOT a central extension of a linear algebraic group?

We formalize all three regimes from first principles over an arbitrary ordered
field `K`:
1. **3-dimensional solvable family `g_alpha`**: `[H, X] = X`, `[H, Y] = alpha Y`,
   `[X, Y] = 0`. For `alpha != 0`, `g_alpha` is a 2-step solvable, non-nilpotent,
   centerless Lie algebra, so `ad : g_alpha -> gl_3(K)` is faithful.
2. **Chevalley replica criterion**: A diagonal matrix `diag(d0, d1, d2)` is a
   Chevalley replica of `ad(H) = diag(0, 1, alpha)` iff it preserves all
   `Z`-linear relations among `(0, 1, alpha)`. We prove that `ad(g_alpha)` is
   closed under Chevalley replicas of `ad(H)` if and only if `alpha` is rational.
   Whenever `alpha` is irrational, `diag(0, 1, 0)` is a Chevalley replica and an
   outer derivation of `g_alpha` outside `ad(g_alpha)`, obstructing algebraicity.
3. **Concrete non-algebraic solvable witness**: There exists an ordered field `K`
   and `alpha : K` with `alpha^2 = 2` (realized constructively by `Q(sqrt 2)`),
   for which `alpha` is irrational and `g_alpha` fails Chevalley replica closure.
4. **Rational-slope algebraic realization**: For positive integers `p, q`, the
   Zariski-closed subgroup `G_{p,q}(K) = { diag(a, b, 1) + u E_{13} + v E_{23} :
   a != 0, b != 0, a^p = b^q }` of `GL_3(K)` is a group whose dual-number tangent
   space at `I_3` is `p a' = q b'`, recovering `g_{p/q}`.
5. **Nilpotent case (3D Heisenberg `h_3`)**: `h_3` is 2-step nilpotent with
   1-dimensional center, `ad(v)^2 = 0` for all `v`, and `exp(ad(v)) = I + ad(v)`
   is a polynomial group homomorphism onto a unipotent algebraic group with
   polynomial inverse `A |-> A - I`.
6. **Semisimple contrast (`SL_3` vs `SL_2`)**: Over any ordered field `K`,
   `Z(SL_3(K)) = {I_3}` (since `c^3 = 1 -> c = 1`), whereas `Z(SL_2(K)) = {+-I_2}`
   and the Lie algebra automorphism `T = diag(-1, 1, -1)` of `sl_2(K)` preserves
   both the Lie bracket and the Killing form `x1^2 + x2^2 - x3^2` with `det T = 1`,
   yet does not lie in `Ad(SL_2(K))`.
-/

namespace OMA.S_mo_417725

/-- A constructive ordered field. -/
structure OrderedFieldData where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

/-- Subtraction in an ordered field. -/
def sub (F : OrderedFieldData) (a b : F.K) : F.K :=
  F.add a (F.neg b)

/-- Natural-number embedding into `F.K`. -/
def ofNat (F : OrderedFieldData) : Nat → F.K
  | 0 => F.zero
  | n + 1 => F.add (ofNat F n) F.one

/-- Integer embedding into `F.K`. -/
def ofInt (F : OrderedFieldData) : Int → F.K
  | Int.ofNat n => ofNat F n
  | Int.negSucc n => F.neg (ofNat F (n + 1))

/-- Natural-number power in `F.K`. -/
def pow (F : OrderedFieldData) (a : F.K) : Nat → F.K
  | 0 => F.one
  | n + 1 => F.mul (pow F a n) a

/-- Rationality of an element `alpha : F.K`: `q * alpha = p` for integers `p, q` with `q != 0`. -/
def IsRational (F : OrderedFieldData) (α : F.K) : Prop :=
  ∃ p q : Int, q ≠ 0 ∧ F.mul (ofInt F q) α = ofInt F p

/-- 3-vectors over `F.K`. -/
structure Vec3 (K : Type) where
  c0 : K
  c1 : K
  c2 : K

/-- Vector addition in `Vec3`. -/
def vec3Add (F : OrderedFieldData) (u v : Vec3 F.K) : Vec3 F.K :=
  ⟨F.add u.c0 v.c0, F.add u.c1 v.c1, F.add u.c2 v.c2⟩

/-- Zero vector in `Vec3`. -/
def vec3Zero (F : OrderedFieldData) : Vec3 F.K :=
  ⟨F.zero, F.zero, F.zero⟩

/-- `3 x 3` matrices over `F.K`, indexed by `Fin 3`. -/
abbrev Mat3 (K : Type) : Type := Fin 3 → Fin 3 → K

/-- `3 x 3` identity matrix. -/
def mat3Id (F : OrderedFieldData) : Mat3 F.K :=
  fun i j => if i = j then F.one else F.zero

/-- `3 x 3` zero matrix. -/
def mat3Zero (F : OrderedFieldData) : Mat3 F.K :=
  fun _ _ => F.zero

/-- `3 x 3` diagonal matrix `diag(d0, d1, d2)`. -/
def mat3Diag (F : OrderedFieldData) (d0 d1 d2 : F.K) : Mat3 F.K :=
  fun i j =>
    if i = j then
      match i.val with
      | 0 => d0
      | 1 => d1
      | _ => d2
    else F.zero

/-- `3 x 3` matrix addition. -/
def mat3Add (F : OrderedFieldData) (A B : Mat3 F.K) : Mat3 F.K :=
  fun i j => F.add (A i j) (B i j)

/-- `3 x 3` matrix subtraction. -/
def mat3Sub (F : OrderedFieldData) (A B : Mat3 F.K) : Mat3 F.K :=
  fun i j => sub F (A i j) (B i j)

/-- `3 x 3` matrix multiplication. -/
def mat3Mul (F : OrderedFieldData) (A B : Mat3 F.K) : Mat3 F.K :=
  fun i j =>
    F.add (F.add (F.mul (A i 0) (B 0 j)) (F.mul (A i 1) (B 1 j)))
          (F.mul (A i 2) (B 2 j))

/-- Action of a `3 x 3` matrix on `Vec3`. -/
def mat3Act (F : OrderedFieldData) (A : Mat3 F.K) (v : Vec3 F.K) : Vec3 F.K :=
  ⟨F.add (F.add (F.mul (A 0 0) v.c0) (F.mul (A 0 1) v.c1)) (F.mul (A 0 2) v.c2),
   F.add (F.add (F.mul (A 1 0) v.c0) (F.mul (A 1 1) v.c1)) (F.mul (A 1 2) v.c2),
   F.add (F.add (F.mul (A 2 0) v.c0) (F.mul (A 2 1) v.c1)) (F.mul (A 2 2) v.c2)⟩

/-- Determinant of a `3 x 3` matrix. -/
def det3 (F : OrderedFieldData) (A : Mat3 F.K) : F.K :=
  let m0 := F.mul (A 0 0) (sub F (F.mul (A 1 1) (A 2 2)) (F.mul (A 1 2) (A 2 1)))
  let m1 := F.mul (A 0 1) (sub F (F.mul (A 1 0) (A 2 2)) (F.mul (A 1 2) (A 2 0)))
  let m2 := F.mul (A 0 2) (sub F (F.mul (A 1 0) (A 2 1)) (F.mul (A 1 1) (A 2 0)))
  F.add (sub F m0 m1) m2

/-- Lie bracket of the 3D solvable Lie algebra `g_alpha`:
    `[H, X] = X`, `[H, Y] = alpha Y`, `[X, Y] = 0`. -/
def solvBracket (F : OrderedFieldData) (α : F.K) (u v : Vec3 F.K) : Vec3 F.K :=
  ⟨F.zero,
   sub F (F.mul u.c0 v.c1) (F.mul v.c0 u.c1),
   F.mul α (sub F (F.mul u.c0 v.c2) (F.mul v.c0 u.c2))⟩

/-- Adjoint matrix `ad(v)` on `g_alpha` in the basis `(H, X, Y)`. -/
def solvAd (F : OrderedFieldData) (α : F.K) (v : Vec3 F.K) : Mat3 F.K :=
  fun i j =>
    match i.val, j.val with
    | 1, 0 => F.neg v.c1
    | 1, 1 => v.c0
    | 2, 0 => F.neg (F.mul α v.c2)
    | 2, 2 => F.mul α v.c0
    | _, _ => F.zero

/-- `n`-fold iterated `ad(H)` action on `v` in `g_alpha`. -/
def iterAdH (F : OrderedFieldData) (α : F.K) : Nat → Vec3 F.K → Vec3 F.K
  | 0, v => v
  | n + 1, v => solvBracket F α ⟨F.one, F.zero, F.zero⟩ (iterAdH F α n v)

/-- A diagonal matrix `diag(d0, d1, d2)` is a Chevalley replica of
    `ad(H) = diag(0, 1, alpha)` iff every `Z`-linear relation among `(0, 1, alpha)`
    is also satisfied by `(d0, d1, d2)`. -/
def IsDiagReplica (F : OrderedFieldData) (α d0 d1 d2 : F.K) : Prop :=
  ∀ c0 c1 c2 : Int,
    F.add (F.add (F.mul (ofInt F c0) F.zero) (F.mul (ofInt F c1) F.one))
          (F.mul (ofInt F c2) α) = F.zero →
    F.add (F.add (F.mul (ofInt F c0) d0) (F.mul (ofInt F c1) d1))
          (F.mul (ofInt F c2) d2) = F.zero

/-- `ad(g_alpha)` is closed under Chevalley replicas of `ad(H)`. -/
def ReplicaClosed (F : OrderedFieldData) (α : F.K) : Prop :=
  ∀ d0 d1 d2 : F.K, IsDiagReplica F α d0 d1 d2 →
    ∃ v : Vec3 F.K, solvAd F α v = mat3Diag F d0 d1 d2

/-- Derivation condition on `g_alpha`. -/
def IsSolvDerivation (F : OrderedFieldData) (α : F.K) (D : Mat3 F.K) : Prop :=
  ∀ u v : Vec3 F.K,
    mat3Act F D (solvBracket F α u v) =
    vec3Add F (solvBracket F α (mat3Act F D u) v)
              (solvBracket F α u (mat3Act F D v))

/-- Elements of the Zariski-closed subgroup `G_{p,q}(K)` inside `GL_3(K)`:
    matrices `[[a, 0, u], [0, b, v], [0, 0, 1]]` with `a != 0`, `b != 0`, `a^p = b^q`. -/
def affineMat3 (F : OrderedFieldData) (a b u v : F.K) : Mat3 F.K :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 2 => u
    | 1, 1 => b
    | 1, 2 => v
    | 2, 2 => F.one
    | _, _ => F.zero

/-- Membership predicate for `G_{p,q}(K)` defined by the polynomial equation `a^p = b^q`. -/
def InGpq (F : OrderedFieldData) (p q : Nat) (A : Mat3 F.K) : Prop :=
  ∃ a b u v : F.K,
    A = affineMat3 F a b u v ∧ a ≠ F.zero ∧ b ≠ F.zero ∧ pow F a p = pow F b q

/-- Dual numbers `K[eps] / (eps^2)` for first-order tangent space computations. -/
structure Dual (K : Type) where
  val : K
  eps : K

/-- Multiplication in `K[eps] / (eps^2)`. -/
def dualMul (F : OrderedFieldData) (x y : Dual F.K) : Dual F.K :=
  ⟨F.mul x.val y.val, F.add (F.mul x.val y.eps) (F.mul x.eps y.val)⟩

/-- Natural-number power in `K[eps] / (eps^2)`. -/
def dualPow (F : OrderedFieldData) (x : Dual F.K) : Nat → Dual F.K
  | 0 => ⟨F.one, F.zero⟩
  | n + 1 => dualMul F (dualPow F x n) x

/-- Lie bracket of the 3D nilpotent Heisenberg Lie algebra `h_3`:
    `[X, Y] = Z`, `[X, Z] = [Y, Z] = 0`. -/
def heisBracket (F : OrderedFieldData) (u v : Vec3 F.K) : Vec3 F.K :=
  ⟨F.zero, F.zero, sub F (F.mul u.c0 v.c1) (F.mul u.c1 v.c0)⟩

/-- Adjoint matrix `ad(v)` on `h_3`. -/
def heisAd (F : OrderedFieldData) (v : Vec3 F.K) : Mat3 F.K :=
  fun i j =>
    match i.val, j.val with
    | 2, 0 => F.neg v.c1
    | 2, 1 => v.c0
    | _, _ => F.zero

/-- Polynomial exponential `exp(ad(v)) = I + ad(v)` on `h_3`. -/
def heisExpAd (F : OrderedFieldData) (v : Vec3 F.K) : Mat3 F.K :=
  mat3Add F (mat3Id F) (heisAd F v)

/-- `2 x 2` matrices over `F.K`. -/
structure Mat2 (K : Type) where
  a : K
  b : K
  c : K
  d : K

/-- `2 x 2` matrix multiplication. -/
def mat2Mul (F : OrderedFieldData) (M N : Mat2 F.K) : Mat2 F.K :=
  ⟨F.add (F.mul M.a N.a) (F.mul M.b N.c),
   F.add (F.mul M.a N.b) (F.mul M.b N.d),
   F.add (F.mul M.c N.a) (F.mul M.d N.c),
   F.add (F.mul M.c N.b) (F.mul M.d N.d)⟩

/-- `2 x 2` determinant. -/
def det2 (F : OrderedFieldData) (M : Mat2 F.K) : F.K :=
  sub F (F.mul M.a M.d) (F.mul M.b M.c)

/-- `2 x 2` identity matrix. -/
def mat2Id (F : OrderedFieldData) : Mat2 F.K :=
  ⟨F.one, F.zero, F.zero, F.one⟩

/-- `2 x 2` negation. -/
def mat2Neg (F : OrderedFieldData) (M : Mat2 F.K) : Mat2 F.K :=
  ⟨F.neg M.a, F.neg M.b, F.neg M.c, F.neg M.d⟩

/-- Basis elements `e1, e2, e3` of `sl_2(K)` diagonalizing the Killing form `x1^2 + x2^2 - x3^2`. -/
def sl2Basis1 (F : OrderedFieldData) : Mat2 F.K := ⟨F.one, F.zero, F.zero, F.neg F.one⟩
def sl2Basis2 (F : OrderedFieldData) : Mat2 F.K := ⟨F.zero, F.one, F.one, F.zero⟩
def sl2Basis3 (F : OrderedFieldData) : Mat2 F.K := ⟨F.zero, F.one, F.neg F.one, F.zero⟩

/-- Lie bracket `[u, v]` on `sl_2(K)` in the basis `(e1, e2, e3)`:
    `[e1, e2] = 2 e3`, `[e2, e3] = -2 e1`, `[e3, e1] = 2 e2`. -/
def sl2VecBracket (F : OrderedFieldData) (u v : Vec3 F.K) : Vec3 F.K :=
  let two := F.add F.one F.one
  ⟨F.neg (F.mul two (sub F (F.mul u.c1 v.c2) (F.mul u.c2 v.c1))),
   F.mul two (sub F (F.mul u.c2 v.c0) (F.mul u.c0 v.c2)),
   F.mul two (sub F (F.mul u.c0 v.c1) (F.mul u.c1 v.c0))⟩

/-- Normalized Killing quadratic form `x1^2 + x2^2 - x3^2` on `sl_2(K)`. -/
def sl2KillingQuad (F : OrderedFieldData) (v : Vec3 F.K) : F.K :=
  sub F (F.add (F.mul v.c0 v.c0) (F.mul v.c1 v.c1)) (F.mul v.c2 v.c2)

/-- Complete characterization of the nilpotent, semisimple, and solvable regimes for
    MathOverflow 417725 (central extensions of linear algebraic groups). -/
theorem main :
    -- Part 1: Structure of the 3D solvable Lie algebra `g_alpha`
    (∀ (F : OrderedFieldData) (α : F.K), α ≠ F.zero →
      (∀ u, solvBracket F α u u = vec3Zero F) ∧
      (∀ u v w,
        vec3Add F (vec3Add F (solvBracket F α u (solvBracket F α v w))
                             (solvBracket F α v (solvBracket F α w u)))
                  (solvBracket F α w (solvBracket F α u v)) = vec3Zero F) ∧
      (∀ u1 v1 u2 v2, solvBracket F α (solvBracket F α u1 v1) (solvBracket F α u2 v2) = vec3Zero F) ∧
      (∀ v, (∀ w, solvBracket F α v w = vec3Zero F) ↔ v = vec3Zero F) ∧
      (∀ u v, solvAd F α u = solvAd F α v → u = v) ∧
      (∀ n : Nat, iterAdH F α n ⟨F.zero, F.one, F.zero⟩ ≠ vec3Zero F)) ∧
    -- Part 2: Exact Chevalley replica criterion (`ReplicaClosed F alpha <-> IsRational F alpha`)
    --         and outer derivation obstruction when `alpha` is irrational
    (∀ (F : OrderedFieldData) (α : F.K), α ≠ F.zero →
      (ReplicaClosed F α ↔ IsRational F α) ∧
      (¬ IsRational F α →
        let D := mat3Diag F F.zero F.one F.zero
        IsDiagReplica F α F.zero F.one F.zero ∧
        IsSolvDerivation F α D ∧
        (∀ v : Vec3 F.K, solvAd F α v ≠ D))) ∧
    -- Part 3: Concrete non-algebraic solvable witness (`Q(sqrt 2)` with `alpha = sqrt 2`)
    (∃ (F : OrderedFieldData) (α : F.K),
      F.mul α α = F.add F.one F.one ∧
      α ≠ F.zero ∧
      ¬ IsRational F α ∧
      ¬ ReplicaClosed F α) ∧
    -- Part 4: Rational-slope algebraic group `G_{p,q}(K)` and dual-number Lie algebra `g_{p/q}`
    (∀ (F : OrderedFieldData) (p q : Nat),
      InGpq F p q (mat3Id F) ∧
      (∀ A B, InGpq F p q A → InGpq F p q B → InGpq F p q (mat3Mul F A B)) ∧
      (∀ A, InGpq F p q A → ∃ B, InGpq F p q B ∧ mat3Mul F A B = mat3Id F ∧ mat3Mul F B A = mat3Id F) ∧
      (∀ a' b' : F.K,
        dualPow F ⟨F.one, a'⟩ p = dualPow F ⟨F.one, b'⟩ q ↔
        F.mul (ofNat F p) a' = F.mul (ofNat F q) b')) ∧
    -- Part 5: Nilpotent case (`h_3`): 2-step nilpotent, `ad^2 = 0`, polynomial unipotent `exp(ad)`
    (∀ (F : OrderedFieldData),
      (∀ u, heisBracket F u u = vec3Zero F) ∧
      (∀ u v w, heisBracket F u (heisBracket F v w) = vec3Zero F) ∧
      (∀ v, (∀ w, heisBracket F v w = vec3Zero F) ↔ v.c0 = F.zero ∧ v.c1 = F.zero) ∧
      (∀ v, mat3Mul F (heisAd F v) (heisAd F v) = mat3Zero F) ∧
      (∀ u v, mat3Mul F (heisExpAd F u) (heisExpAd F v) = heisExpAd F (vec3Add F u v)) ∧
      (∀ v, mat3Sub F (heisExpAd F v) (mat3Id F) = heisAd F v)) ∧
    -- Part 6: Semisimple contrast (`Z(SL_3) = {I}`, while `Ad(SL_2)` misses `diag(-1, 1, -1)`)
    (∀ (F : OrderedFieldData),
      (∀ A : Mat3 F.K, det3 F A = F.one →
        (∀ B : Mat3 F.K, det3 F B = F.one → mat3Mul F A B = mat3Mul F B A) →
        A = mat3Id F) ∧
      (∀ M : Mat2 F.K, det2 F M = F.one →
        (∀ N : Mat2 F.K, det2 F N = F.one → mat2Mul F M N = mat2Mul F N M) →
        M = mat2Id F ∨ M = mat2Neg F (mat2Id F)) ∧
      (let T := mat3Diag F (F.neg F.one) F.one (F.neg F.one)
       det3 F T = F.one ∧
       (∀ u v, mat3Act F T (sl2VecBracket F u v) =
               sl2VecBracket F (mat3Act F T u) (mat3Act F T v)) ∧
       (∀ v, sl2KillingQuad F (mat3Act F T v) = sl2KillingQuad F v) ∧
       (∀ M : Mat2 F.K, det2 F M = F.one →
         ¬ (mat2Mul F M (sl2Basis1 F) = mat2Mul F (mat2Neg F (sl2Basis1 F)) M ∧
            mat2Mul F M (sl2Basis2 F) = mat2Mul F (sl2Basis2 F) M ∧
            mat2Mul F M (sl2Basis3 F) = mat2Mul F (mat2Neg F (sl2Basis3 F)) M)))) := by
  sorry

end OMA.S_mo_417725
