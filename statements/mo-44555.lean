import Mathlib.Logic.Basic

namespace OMA.S_mo_44555

/-- Bivariate integer polynomial sum_{i,j} p(i,j) x^i y^j in Z[x, y]. -/
abbrev Poly2 := Nat → Nat → Int

/-- Zero polynomial in Z[x, y]. -/
def pZero : Poly2 := fun _ _ => 0

/-- Constant polynomial c in Z[x, y]. -/
def pConst (c : Int) : Poly2 :=
  fun i j => match i, j with
    | 0, 0 => c
    | _, _ => 0

/-- Pointwise addition in Z[x, y]. -/
def pAdd (p q : Poly2) : Poly2 :=
  fun i j => p i j + q i j

/-- Pointwise negation in Z[x, y]. -/
def pNeg (p : Poly2) : Poly2 :=
  fun i j => -p i j

/-- Scalar multiplication by c in Z on Z[x, y]. -/
def pSmul (c : Int) (p : Poly2) : Poly2 :=
  fun i j => c * p i j

/-- Multiplication by x in Z[x, y]. -/
def mulX (p : Poly2) : Poly2 :=
  fun i j => match i with
    | 0 => 0
    | i' + 1 => p i' j

/-- Multiplication by y in Z[x, y]. -/
def mulY (p : Poly2) : Poly2 :=
  fun i j => match j with
    | 0 => 0
    | j' + 1 => p i j'

/-- Integer power a^n. -/
def powInt (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * powInt a n

/-- Finite sum sum_{k=0}^{n-1} f(k). -/
def sumNat (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- Bounded degree support predicate: all coefficients with i >= N or j >= N vanish. -/
def Bounded (N : Nat) (p : Poly2) : Prop :=
  ∀ i j : Nat, N ≤ i ∨ N ≤ j → p i j = 0

/-- Finite-support predicate for polynomials in Z[x, y]. -/
def FinSupp2 (p : Poly2) : Prop :=
  ∃ N : Nat, Bounded N p

/-- Evaluation of a polynomial with support < N at (c, d) in Z^2. -/
def evalBound (N : Nat) (p : Poly2) (c d : Int) : Int :=
  sumNat (fun i => sumNat (fun j => p i j * powInt c i * powInt d j) N) N

/-- Membership in the maximal ideal I_Q = (x - c, y - d) of the point Q = (c, d) in A^2:
    finite-support polynomial vanishing at (c, d). -/
def inPointIdeal (c d : Int) (p : Poly2) : Prop :=
  ∃ N : Nat, Bounded N p ∧ evalBound N p c d = 0

/-- Koszul resolution differential d_1 : Z[x, y] -> Z[x, y]^2 for I_P = (x, y) at P = (0, 0):
    f |-> (-y * f, x * f). -/
def koszulD1 (f : Poly2) : Poly2 × Poly2 :=
  (pNeg (mulY f), mulX f)

/-- Koszul resolution differential d_0 : Z[x, y]^2 -> I_P = (x, y) at P = (0, 0):
    (g, h) |-> x * g + y * h. -/
def koszulD0 (gh : Poly2 × Poly2) : Poly2 :=
  pAdd (mulX gh.1) (mulY gh.2)

/-- The canonical torsion generator tau = (y, -x) in I_P + I_P, representing
    x tensor y - y tensor x in I_P tensor_{Z[x, y]} I_P. -/
def tauGen : Poly2 × Poly2 :=
  (mulY (pConst 1), pNeg (mulX (pConst 1)))

/-- Main theorem for mo-44555 (Tor_1(I_P, I_Q) and Tor_1(I_P, I_P) on a smooth surface A^2):
    1. Exactness of the Koszul free resolution 0 -> A --d_1--> A^2 --d_0--> I_P -> 0 of I_P = (x, y):
       (a) d_1 preserves finite support and is injective;
       (b) d_0 (d_1 f) = 0;
       (c) ker(d_0) = im(d_1) on A^2;
       (d) im(d_0) = I_P (exact characterization of the point ideal at P = (0, 0)).
    2. Main answer to mo-44555: Tor_1^A(I_P, I_Q) = ker(d_1 tensor id_{I_Q} : I_Q -> I_Q^2) = 0
       for EVERY point Q = (c, d) in A^2 (both Q != P and Q = P = (0, 0)!):
       (a) d_1 maps I_Q into I_Q x I_Q;
       (b) d_1 is injective on I_Q, so Tor_1^A(I_P, I_Q) = 0 for all (c, d), including Q = P.
    3. Sharp contrast with ker(I_P tensor_A I_Q -> I_P I_Q) = Tor_1^A(I_P, k_Q):
       (a) when Q != P ((c, d) != (0, 0)): every (g, h) in I_Q x I_Q with x*g + y*h = 0 lies in
           d_1(I_Q), so I_P tensor_A I_Q -> I_P I_Q is an isomorphism (zero torsion);
       (b) when Q = P = (0, 0): tauGen = (y, -x) lies in I_P x I_P, satisfies d_0(tauGen) = 0,
           does NOT lie in d_1(I_P) (so tauGen is nonzero in I_P tensor_A I_P), is killed by
           both x and y modulo d_1(I_P), and generates ker(I_P tensor_A I_P -> I_P^2) = Z
           (every (g, h) in I_P x I_P with d_0(g, h) = 0 splits as c * tauGen + d_1(f_0)
           with unique c in Z and f_0 in I_P). -/
theorem main :
    ((∀ f : Poly2, FinSupp2 f → FinSupp2 (koszulD1 f).1 ∧ FinSupp2 (koszulD1 f).2) ∧
      (∀ f : Poly2, koszulD1 f = (pZero, pZero) → f = pZero) ∧
      (∀ f : Poly2, koszulD0 (koszulD1 f) = pZero) ∧
      (∀ g h : Poly2, FinSupp2 g → FinSupp2 h →
        (koszulD0 (g, h) = pZero ↔ ∃ f : Poly2, FinSupp2 f ∧ koszulD1 f = (g, h))) ∧
      (∀ p : Poly2,
        inPointIdeal 0 0 p ↔
          ∃ g h : Poly2, FinSupp2 g ∧ FinSupp2 h ∧ koszulD0 (g, h) = p)) ∧
    (∀ c d : Int,
      (∀ f : Poly2, inPointIdeal c d f →
        inPointIdeal c d (koszulD1 f).1 ∧ inPointIdeal c d (koszulD1 f).2) ∧
      (∀ f : Poly2, inPointIdeal c d f → koszulD1 f = (pZero, pZero) → f = pZero)) ∧
    ((∀ c d : Int, (c, d) ≠ (0, 0) →
        ∀ g h : Poly2, inPointIdeal c d g → inPointIdeal c d h → koszulD0 (g, h) = pZero →
          ∃ f : Poly2, inPointIdeal c d f ∧ koszulD1 f = (g, h)) ∧
      inPointIdeal 0 0 tauGen.1 ∧
      inPointIdeal 0 0 tauGen.2 ∧
      koszulD0 tauGen = pZero ∧
      (¬ ∃ f : Poly2, inPointIdeal 0 0 f ∧ koszulD1 f = tauGen) ∧
      (∃ f : Poly2, inPointIdeal 0 0 f ∧ koszulD1 f = (mulX tauGen.1, mulX tauGen.2)) ∧
      (∃ f : Poly2, inPointIdeal 0 0 f ∧ koszulD1 f = (mulY tauGen.1, mulY tauGen.2)) ∧
      (∀ g h : Poly2, inPointIdeal 0 0 g → inPointIdeal 0 0 h → koszulD0 (g, h) = pZero →
        ∃ (c : Int) (f0 : Poly2),
          inPointIdeal 0 0 f0 ∧
          g = pAdd (pSmul c tauGen.1) (koszulD1 f0).1 ∧
          h = pAdd (pSmul c tauGen.2) (koszulD1 f0).2) ∧
      (∀ (c1 c2 : Int) (f1 f2 : Poly2),
        inPointIdeal 0 0 f1 → inPointIdeal 0 0 f2 →
        pAdd (pSmul c1 tauGen.1) (koszulD1 f1).1 = pAdd (pSmul c2 tauGen.1) (koszulD1 f2).1 →
        pAdd (pSmul c1 tauGen.2) (koszulD1 f1).2 = pAdd (pSmul c2 tauGen.2) (koszulD1 f2).2 →
        c1 = c2)) := by
  sorry

end OMA.S_mo_44555
