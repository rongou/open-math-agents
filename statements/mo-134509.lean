import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_134509

/-!
# Normal cone and Segre class of a union of smooth subvarieties (mo-134509)

We formalize the complete negative answer to both questions of MathOverflow 134509:
Given a union X = U_i X_i in Y where every intersection stratum X_J = \bigcap_{j in J} X_j
is smooth and connected (not necessarily transverse):
  Q1: Can the normal cone C_X Y be recovered from the normal cones C_{X_J} X_K and all
      restriction maps between reduced strata?
  Q2: Can the Segre class s(X, Y) be recovered from the Segre classes s(X_J, X_K) and
      pairwise intersection multiplicities?

Both answers are NO, demonstrated by two concrete algebraic-geometric constructions
valid over every field K:

1. Normal cone counterexample (3 concurrent lines X = L_1 U L_2 U L_3 in P^2_K):
   Near the triple point P = [0:0:1], the coordinate ring R = K[x,y]/(xy(x-y)) embeds
   via normalization into K[t]^3 as triples (f_1, f_2, f_3) with f_1(0) = f_2(0) = f_3(0)
   and f_3'(0) = f_1'(0) + f_2'(0).
   For each parameter alpha in K, the rank-1 locally free R-module M_alpha (modeling
   the multidegree-(0,0,0) invertible sheaf L_alpha on X, whose total space Y_alpha =
   V(L_alpha^v) has normal cone C_X Y_alpha ~= V(L_alpha^v)) consists of triples
   (p_1, p_2, p_3) in K[t]^3 with p_1(0) = p_2(0) = p_3(0) and
   p_3'(0) + alpha * p_3(0) = p_1'(0) + p_2'(0).
   - M_alpha is a genuine R-module for every alpha in K.
   - For every alpha in K, all reduced-stratum restrictions M_alpha / I_{L_i} M_alpha -> K[t]
     and M_alpha / m_P M_alpha -> K, together with all commuting restriction diagrams
     between strata, are identical and independent of alpha.
   - Yet L_alpha ~= L_beta as global O_X-modules if and only if alpha = beta, and
     H^0(X, L_0) has a nonzero global section while H^0(X, L_alpha) = 0 for all alpha != 0.

2. Segre class counterexample (3 non-coplanar lines X_A vs. 3 coplanar lines X_B in P^3_K):
   Both X_A = V(xy, xz, yz) and X_B = V(z, xy(x-y)) are unions of 3 lines meeting at the
   single reduced point P = [0:0:0:1], with identical smooth connected strata, identical
   reduced pairwise intersections L_i \cap L_j = {P}, and identical single-line Segre
   classes s(L, P^3) = H^2 - 2 H^3.
   Via exact graded Hilbert-Samuel polynomials of the n-th infinitesimal neighborhoods
   X^{(n)} = Proj(K[x,y,z,w] / I_X^n) for all n >= 0 and D >= 3n:
   - Single line L:           6 P_{L^{(n)}}(D)   = 3 n(n+1) D + (-2 n^3 + 3 n^2 + 5 n)
   - Non-coplanar union X_A:  6 P_{X_A^{(n)}}(D) = 9 n(n+1) D + (-10 n^3 + 3 n^2 + 13 n)
   - Coplanar union X_B:      6 P_{X_B^{(n)}}(D) = 9 n(n+1) D + (-12 n^3 + 12 n)
   Hence s(X_A, P^3) = 3 H^2 - 10 H^3 != 3 H^2 - 12 H^3 = s(X_B, P^3).
-/

/-- Field operations and axioms on a carrier type K. -/
structure BaseField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  neg_add_cancel : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

/-- Univariate coefficient sequences representing elements of K[t]. -/
abbrev Poly1 (K : Type) := Nat → K

/-- Finite-support predicate characterizing polynomials in K[t]. -/
def FinSupp {K : Type} (F : BaseField K) (p : Poly1 K) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → p n = F.zero

/-- Zero polynomial in K[t]. -/
def polyZero {K : Type} (F : BaseField K) : Poly1 K :=
  fun _ => F.zero

/-- Pointwise addition of polynomials in K[t]. -/
def polyAdd {K : Type} (F : BaseField K) (p q : Poly1 K) : Poly1 K :=
  fun n => F.add (p n) (q n)

/-- Scalar multiplication in K[t]. -/
def polyScale {K : Type} (F : BaseField K) (c : K) (p : Poly1 K) : Poly1 K :=
  fun n => F.mul c (p n)

/-- Partial Cauchy product sum for polynomial multiplication in K[t]. -/
def cauchySumAux {K : Type} (F : BaseField K) (p q : Poly1 K) (n : Nat) : Nat → K
  | 0 => F.mul (p 0) (q n)
  | k + 1 => F.add (cauchySumAux F p q n k) (F.mul (p (k + 1)) (q (n - (k + 1))))

/-- Multiplication of polynomials in K[t]. -/
def polyMul {K : Type} (F : BaseField K) (p q : Poly1 K) : Poly1 K :=
  fun n => cauchySumAux F p q n n

/-- Constant polynomial predicate on K[t] (global sections of O_{P^1}). -/
def isConstPoly {K : Type} (F : BaseField K) (p : Poly1 K) : Prop :=
  ∀ n : Nat, 1 ≤ n → p n = F.zero

/-- Triple of polynomials on the normalization L_1 \sqcup L_2 \sqcup L_3. -/
structure TriplePoly (K : Type) where
  p1 : Poly1 K
  p2 : Poly1 K
  p3 : Poly1 K

/-- Componentwise addition on K[t]^3. -/
def tripleAdd {K : Type} (F : BaseField K) (p q : TriplePoly K) : TriplePoly K :=
  ⟨polyAdd F p.p1 q.p1, polyAdd F p.p2 q.p2, polyAdd F p.p3 q.p3⟩

/-- Componentwise multiplication on K[t]^3. -/
def tripleMul {K : Type} (F : BaseField K) (f p : TriplePoly K) : TriplePoly K :=
  ⟨polyMul F f.p1 p.p1, polyMul F f.p2 p.p2, polyMul F f.p3 p.p3⟩

/-- Restriction to the i-th line component L_i (i in {0, 1, 2}). -/
def resBranch {K : Type} (i : Fin 3) (p : TriplePoly K) : Poly1 K :=
  match i.val with
  | 0 => p.p1
  | 1 => p.p2
  | _ => p.p3

/-- Coordinate ring R = K[x,y]/(xy(x-y)) of 3 concurrent lines near the triple point P. -/
def inCoordRing {K : Type} (F : BaseField K) (f : TriplePoly K) : Prop :=
  FinSupp F f.p1 ∧ FinSupp F f.p2 ∧ FinSupp F f.p3 ∧
    f.p1 0 = f.p2 0 ∧ f.p2 0 = f.p3 0 ∧ f.p3 1 = F.add (f.p1 1) (f.p2 1)

/-- Ideal I_{L_i} of the i-th reduced line stratum inside R. -/
def inBranchIdeal {K : Type} (F : BaseField K) (i : Fin 3) (f : TriplePoly K) : Prop :=
  inCoordRing F f ∧ resBranch i f = polyZero F

/-- Maximal ideal m_P of the triple point P inside R. -/
def inPointIdeal {K : Type} (F : BaseField K) (f : TriplePoly K) : Prop :=
  inCoordRing F f ∧ f.p1 0 = F.zero

/-- Locally free rank-1 R-module M_alpha = L_alpha(U) modeling the normal cone C_X Y_alpha. -/
def inLineBundle {K : Type} (F : BaseField K) (α : K) (p : TriplePoly K) : Prop :=
  FinSupp F p.p1 ∧ FinSupp F p.p2 ∧ FinSupp F p.p3 ∧
    p.p1 0 = p.p2 0 ∧ p.p2 0 = p.p3 0 ∧
    F.add (p.p3 1) (F.mul α (p.p3 0)) = F.add (p.p1 1) (p.p2 1)

/-- Global sections H^0(X, L_alpha) on the projective union X = L_1 U L_2 U L_3. -/
def isGlobalSection {K : Type} (F : BaseField K) (α : K) (p : TriplePoly K) : Prop :=
  inLineBundle F α p ∧ isConstPoly F p.p1 ∧ isConstPoly F p.p2 ∧ isConstPoly F p.p3

/-- Global O_X-module isomorphism L_alpha ~= L_beta (equivalently linear cone isomorphism C_X Y_alpha ~= C_X Y_beta). -/
structure BundleIso {K : Type} (F : BaseField K) (α β : K) where
  u1 : K
  u2 : K
  u3 : K
  hu1 : u1 ≠ F.zero
  hu2 : u2 ≠ F.zero
  hu3 : u3 ≠ F.zero
  maps_to : ∀ p : TriplePoly K, inLineBundle F α p →
    inLineBundle F β ⟨polyScale F u1 p.p1, polyScale F u2 p.p2, polyScale F u3 p.p3⟩
  maps_inv : ∀ q : TriplePoly K, inLineBundle F β q →
    inLineBundle F α ⟨polyScale F (F.inv u1) q.p1, polyScale F (F.inv u2) q.p2, polyScale F (F.inv u3) q.p3⟩

/-- Sum of f(0) + f(1) + ... + f(bound - 1). -/
def sumRange (bound : Nat) (f : Nat → Nat) : Nat :=
  match bound with
  | 0 => 0
  | m + 1 => sumRange m f + f m

/-- The 3 non-coplanar lines L_{A,0} = V(y,z), L_{A,1} = V(x,z), L_{A,2} = V(x,y) in A^3_K. -/
def lineA {K : Type} (F : BaseField K) (i : Fin 3) (x y z : K) : Prop :=
  match i.val with
  | 0 => y = F.zero ∧ z = F.zero
  | 1 => x = F.zero ∧ z = F.zero
  | _ => x = F.zero ∧ y = F.zero

/-- The 3 coplanar lines L_{B,0} = V(z,x), L_{B,1} = V(z,y), L_{B,2} = V(z,x-y) in A^3_K. -/
def lineB {K : Type} (F : BaseField K) (i : Fin 3) (x y z : K) : Prop :=
  match i.val with
  | 0 => z = F.zero ∧ x = F.zero
  | 1 => z = F.zero ∧ y = F.zero
  | _ => z = F.zero ∧ x = y

/-- Membership of monomial x^a y^b z^c in the n-th power of I_A = (xy, xz, yz). -/
def inNonCoplanarPow (n a b c : Nat) : Prop :=
  ∃ i j k : Nat, i + j + k = n ∧ i + j ≤ a ∧ i + k ≤ b ∧ j + k ≤ c

/-- Decidable linear-inequality criterion for monomial membership in I_A^n. -/
def nonCoplanarDec (n a b c : Nat) : Bool :=
  decide (2 * n ≤ a + b + c ∧ n ≤ a + b ∧ n ≤ a + c ∧ n ≤ b + c)

/-- Exact degree-d quotient dimension dim_K (K[x,y,z] / (x,y)^n)_d for a single line in P^3. -/
def dimSingleLine (n d : Nat) : Nat :=
  sumRange (d + 1) (fun a => sumRange (d - a + 1) (fun b => if a + b < n then 1 else 0))

/-- Exact degree-d quotient dimension dim_K (K[x,y,z] / (xy,xz,yz)^n)_d for 3 non-coplanar lines. -/
def dimNonCoplanar (n d : Nat) : Nat :=
  sumRange (d + 1) (fun a => sumRange (d - a + 1) (fun b =>
    if nonCoplanarDec n a b (d - a - b) then 0 else 1))

/-- Exact degree-d quotient dimension dim_K (K[x,y,z] / (z, xy(x-y))^n)_d for 3 coplanar lines. -/
def dimCoplanar (n d : Nat) : Nat :=
  sumRange n (fun k => if k ≤ d then Nat.min (d - k + 1) (3 * (n - k)) else 0)

/-- Projective Hilbert function dim_K (K[x,y,z,w] / I_L^n)_D of the n-th neighborhood of a line. -/
def hilbSingleLine (n D : Nat) : Nat :=
  sumRange (D + 1) (fun d => dimSingleLine n d)

/-- Projective Hilbert function dim_K (K[x,y,z,w] / I_A^n)_D of the n-th neighborhood of X_A. -/
def hilbNonCoplanar (n D : Nat) : Nat :=
  sumRange (D + 1) (fun d => dimNonCoplanar n d)

/-- Projective Hilbert function dim_K (K[x,y,z,w] / I_B^n)_D of the n-th neighborhood of X_B. -/
def hilbCoplanar (n D : Nat) : Nat :=
  sumRange (D + 1) (fun d => dimCoplanar n d)

/--
Main theorem for mo-134509:
Neither the normal cone C_X Y nor the Segre class s(X, Y) of a union X = U_i X_i
with smooth connected intersections X_J is determined by the cones C_{X_J} X_K,
restriction maps on reduced strata, stratum Segre classes s(X_J, X_K), and pairwise
intersection multiplicities.
-/
theorem main :
    (∀ (K : Type) (F : BaseField K),
      -- Part 1a: M_alpha is an R-module for every alpha in K
      (∀ α : K, ∀ p q : TriplePoly K,
        inLineBundle F α p → inLineBundle F α q → inLineBundle F α (tripleAdd F p q)) ∧
      (∀ α : K, ∀ f p : TriplePoly K,
        inCoordRing F f → inLineBundle F α p → inLineBundle F α (tripleMul F f p)) ∧
      -- Part 1b: Identical reduced-stratum restrictions and commuting diagrams for all alpha in K
      (∀ α : K, ∀ i : Fin 3,
        (∀ q : Poly1 K, FinSupp F q → ∃ p : TriplePoly K, inLineBundle F α p ∧ resBranch i p = q) ∧
        (∀ p : TriplePoly K, inLineBundle F α p →
          (resBranch i p = polyZero F ↔
            ∃ f1 f2 q1 q2 : TriplePoly K,
              inBranchIdeal F i f1 ∧ inBranchIdeal F i f2 ∧
              inLineBundle F α q1 ∧ inLineBundle F α q2 ∧
              p = tripleAdd F (tripleMul F f1 q1) (tripleMul F f2 q2)))) ∧
      (∀ α : K,
        (∀ c : K, ∃ p : TriplePoly K, inLineBundle F α p ∧ p.p1 0 = c) ∧
        (∀ i : Fin 3, ∀ p : TriplePoly K, inLineBundle F α p → (resBranch i p) 0 = p.p1 0) ∧
        (∀ p : TriplePoly K, inLineBundle F α p →
          (p.p1 0 = F.zero ↔
            ∃ f1 f2 q1 q2 : TriplePoly K,
              inPointIdeal F f1 ∧ inPointIdeal F f2 ∧
              inLineBundle F α q1 ∧ inLineBundle F α q2 ∧
              p = tripleAdd F (tripleMul F f1 q1) (tripleMul F f2 q2)))) ∧
      -- Part 1c: Exact classification and global section separation
      (∀ α β : K, Nonempty (BundleIso F α β) ↔ α = β) ∧
      (∃ p : TriplePoly K, isGlobalSection F F.zero p ∧ p.p1 0 ≠ F.zero) ∧
      (∀ α : K, α ≠ F.zero → ∀ p : TriplePoly K, isGlobalSection F α p →
        p.p1 = polyZero F ∧ p.p2 = polyZero F ∧ p.p3 = polyZero F) ∧
      -- Part 2a: Identical reduced pairwise intersections for X_A and X_B
      (∀ i j : Fin 3, i ≠ j → ∀ x y z : K,
        (lineA F i x y z ∧ lineA F j x y z ↔ x = F.zero ∧ y = F.zero ∧ z = F.zero) ∧
        (lineB F i x y z ∧ lineB F j x y z ↔ x = F.zero ∧ y = F.zero ∧ z = F.zero))) ∧
    -- Part 2b: Exact monomial criterion for I_A^n
    (∀ n a b c : Nat, inNonCoplanarPow n a b c ↔ nonCoplanarDec n a b c = true) ∧
    -- Part 2c: Exact Hilbert-Samuel / Segre polynomials for L, X_A, X_B in P^3
    (∀ n D : Nat, n ≤ D →
      (6 : Int) * (hilbSingleLine n D : Int) =
        3 * (n : Int) * ((n : Int) + 1) * (D : Int) +
          ((-2) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 5 * (n : Int))) ∧
    (∀ n D : Nat, 2 * n ≤ D →
      (6 : Int) * (hilbNonCoplanar n D : Int) =
        9 * (n : Int) * ((n : Int) + 1) * (D : Int) +
          ((-10) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 13 * (n : Int))) ∧
    (∀ n D : Nat, 3 * n ≤ D →
      (6 : Int) * (hilbCoplanar n D : Int) =
        9 * (n : Int) * ((n : Int) + 1) * (D : Int) +
          ((-12) * (n : Int) ^ 3 + 12 * (n : Int))) ∧
    -- Part 2d: Strict Segre class separation s_0(X_A, P^3) = -10 != -12 = s_0(X_B, P^3)
    (∀ n D : Nat, 3 * n ≤ D →
      (6 : Int) * ((hilbNonCoplanar n D : Int) - (hilbCoplanar n D : Int)) =
        2 * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + (n : Int)) ∧
    (∀ n D : Nat, 1 ≤ n → 3 * n ≤ D → hilbNonCoplanar n D ≠ hilbCoplanar n D) := by
  sorry

end OMA.S_mo_134509
