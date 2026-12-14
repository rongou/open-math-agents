import Mathlib.Logic.Basic

namespace OMA.S_mo_188777

/-- Concrete commutative ring operations on a carrier type A. -/
structure RingData (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A

/-- Concrete group operations on a carrier type G. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G

/-- Predicate that a group G acts on a ring A by ring homomorphisms. -/
def IsRingAction {G A : Type} (Gr : GroupData G) (R : RingData A) (act : G → A → A) : Prop :=
  (∀ a : A, act Gr.one a = a) ∧
  (∀ g h : G, ∀ a : A, act (Gr.mul g h) a = act g (act h a)) ∧
  (∀ g : G, act g R.zero = R.zero) ∧
  (∀ g : G, act g R.one = R.one) ∧
  (∀ g : G, ∀ a b : A, act g (R.add a b) = R.add (act g a) (act g b)) ∧
  (∀ g : G, ∀ a b : A, act g (R.mul a b) = R.mul (act g a) (act g b))

/-- Predicate that a subset I of A is closed under zero, addition, and right multiplication by A. -/
def IsIdeal {A : Type} (R : RingData A) (I : A → Prop) : Prop :=
  I R.zero ∧
  (∀ a b : A, I a → I b → I (R.add a b)) ∧
  (∀ a r : A, I a → I (R.mul a r))

/-- Ideal power I^d (homogeneous degree-d piece of the Rees algebra R(A, I) = bigoplus_d I^d),
    defined inductively as finite sums of products of d elements of I. -/
inductive InIdealPow {A : Type} (R : RingData A) (I : A → Prop) : Nat → A → Prop
  | zero_deg (a : A) : InIdealPow R I 0 a
  | zero_elem (d : Nat) : InIdealPow R I d R.zero
  | add_elem {d : Nat} {x y : A} :
      InIdealPow R I d x → InIdealPow R I d y → InIdealPow R I d (R.add x y)
  | mul_step {d : Nat} {a b : A} :
      I a → InIdealPow R I d b → InIdealPow R I (d + 1) (R.mul a b)

/-- Concrete 2x2 integer matrix representing an element of GL_2(Z) when det = 1 or -1. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Determinant of a 2x2 integer matrix. -/
def matDet (M : Mat2) : Int :=
  M.a * M.d - M.b * M.c

/-- Identity 2x2 matrix. -/
def matId : Mat2 := ⟨1, 0, 0, 1⟩

/-- Product of two 2x2 integer matrices. -/
def matMul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Membership in GL_2(Z): determinant is 1 or -1. -/
def IsGL2 (M : Mat2) : Prop :=
  matDet M = 1 ∨ matDet M = -1

/-- Linear action of a 2x2 matrix on A^2 = Z x Z. -/
def actVec (M : Mat2) (v : Int × Int) : Int × Int :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/-- Projective equivalence [u : v] ~ [u' : v'] on P^1 (nonzero pairs in Z^2). -/
def projEquiv (p q : Int × Int) : Prop :=
  p.1 * q.2 = p.2 * q.1

/-- Incidence predicate for the concrete blowup Bl_0(A^2) subset A^2 x P^1:
    (u, v) != (0, 0) and x * v = y * u. -/
def InBl0 (pt : (Int × Int) × (Int × Int)) : Prop :=
  pt.2 ≠ (0, 0) ∧ pt.1.1 * pt.2.2 = pt.1.2 * pt.2.1

/-- Lifted action of GL_2(Z) on Bl_0(A^2): g * ((x, y), [u : v]) = (g(x, y), [g(u, v)]). -/
def actBl0 (M : Mat2) (pt : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (actVec M pt.1, actVec M pt.2)

/-- Blowup projection pi : Bl_0(A^2) -> A^2. -/
def piBl0 (pt : (Int × Int) × (Int × Int)) : Int × Int :=
  pt.1

/-- Resolved morphism f' : Bl_0(A^2) -> P^1 extending the rational projection (x, y) |-> [x : y]. -/
def projBl0 (pt : (Int × Int) × (Int × Int)) : Int × Int :=
  pt.2

/-- 90-degree rotation matrix S = [[0, -1], [1, 0]] in SL_2(Z) subset GL_2(Z). -/
def rotMat : Mat2 := ⟨0, -1, 1, 0⟩

/-- Main theorem for mo-188777 (Inducing a group action on a blowup and equivariance of rational maps):
    1. General Rees algebra blowup Bl_I(Spec A) = Proj(bigoplus_d I^d) and equivariant rational maps:
       (a) if G acts on A by ring homomorphisms and I is a G-invariant ideal, then every positive
           ideal power I^(d+1) lies in I, every homogeneous piece I^d is G-invariant, and the
           induced graded G-action on the Rees algebra is uniquely determined by degree-0
           compatibility and preservation of zero, addition, and multiplication by I;
       (b) for any G-equivariant blowup map pi : X' -> X and any G-equivariant rational map
           f : U -> Y on a G-invariant domain U subset X, the pullback domain U' = pi^{-1}(U)
           is G-invariant and the induced rational map f' = f o pi : U' -> Y is G-equivariant.
    2. Concrete geometric blowup Bl_0(A^2) under G = GL_2(Z) resolving f : A^2 --> P^1:
       (a) actBl0 preserves InBl0, respects projective equivalence on the fiber, satisfies the group
           action laws (matId and matMul), and makes piBl0 : Bl_0(A^2) -> A^2 equivariant;
       (b) off the exceptional divisor (pt.1 != (0, 0)), the fiber direction [u : v] is uniquely
           determined as [x : y] (projEquiv pt.2 pt.1);
       (c) the resolved morphism projBl0 : Bl_0(A^2) -> P^1 agrees with f o piBl0 off the
           exceptional divisor and is GL_2(Z)-equivariant everywhere on Bl_0(A^2).
    3. Concrete non-degeneracy witnesses:
       (a) rotMat is in GL_2(Z) and acts non-trivially on the exceptional divisor E = pi^{-1}(0,0),
           sending ((0,0), (1,0)) to ((0,0), (0,1)) with not projEquiv (1,0) (0,1);
       (b) failure when the center is not G-invariant: rotMat moves (1, 0) to (0, 1) != (1, 0). -/
theorem main :
    ((∀ {G A : Type} (Gr : GroupData G) (R : RingData A) (act : G → A → A) (I : A → Prop),
        IsRingAction Gr R act → IsIdeal R I → (∀ g : G, ∀ a : A, I a → I (act g a)) →
        (∀ d : Nat, ∀ a : A, InIdealPow R I (d + 1) a → I a) ∧
        (∀ d : Nat, ∀ g : G, ∀ a : A, InIdealPow R I d a → InIdealPow R I d (act g a)) ∧
        (∀ (act' : Nat → G → A → A),
          (∀ g a, act' 0 g a = act g a) →
          (∀ d g, act' d g R.zero = R.zero) →
          (∀ d g x y, act' d g (R.add x y) = R.add (act' d g x) (act' d g y)) →
          (∀ d g a b, I a → InIdealPow R I d b →
            act' (d + 1) g (R.mul a b) = R.mul (act g a) (act' d g b)) →
          ∀ d g a, InIdealPow R I d a → act' d g a = act g a)) ∧
      (∀ {G X X' Y : Type} (actX : G → X → X) (actX' : G → X' → X') (actY : G → Y → Y)
        (pi : X' → X) (U : X → Prop) (f : X → Y),
        (∀ g x', pi (actX' g x') = actX g (pi x')) →
        (∀ g x, U x → U (actX g x)) →
        (∀ g x, U x → f (actX g x) = actY g (f x)) →
        (∀ g x', U (pi x') → U (pi (actX' g x'))) ∧
        (∀ g x', U (pi x') → f (pi (actX' g x')) = actY g (f (pi x'))))) ∧
    ((∀ M : Mat2, IsGL2 M → ∀ pt : (Int × Int) × (Int × Int),
        InBl0 pt → InBl0 (actBl0 M pt)) ∧
      (∀ M : Mat2, ∀ p q : Int × Int,
        projEquiv p q → projEquiv (actVec M p) (actVec M q)) ∧
      (∀ pt : (Int × Int) × (Int × Int), actBl0 matId pt = pt) ∧
      (∀ M N : Mat2, ∀ pt : (Int × Int) × (Int × Int),
        actBl0 (matMul M N) pt = actBl0 M (actBl0 N pt)) ∧
      (∀ M : Mat2, ∀ pt : (Int × Int) × (Int × Int),
        piBl0 (actBl0 M pt) = actVec M (piBl0 pt)) ∧
      (∀ pt : (Int × Int) × (Int × Int),
        InBl0 pt → piBl0 pt ≠ (0, 0) → projEquiv (projBl0 pt) (piBl0 pt)) ∧
      (∀ M : Mat2, ∀ pt : (Int × Int) × (Int × Int),
        projBl0 (actBl0 M pt) = actVec M (projBl0 pt))) ∧
    (IsGL2 rotMat ∧
      InBl0 ((0, 0), (1, 0)) ∧
      piBl0 ((0, 0), (1, 0)) = (0, 0) ∧
      actBl0 rotMat ((0, 0), (1, 0)) = ((0, 0), (0, 1)) ∧
      ¬ projEquiv (1, 0) (0, 1) ∧
      actVec rotMat (1, 0) ≠ (1, 0)) := by
  sorry

end OMA.S_mo_188777
