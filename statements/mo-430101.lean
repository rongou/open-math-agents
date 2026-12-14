import Mathlib.Logic.Basic

/-!
# Hecke Operators for Modular Forms on Gamma_theta(2), Gamma_0(2), and Gamma^0(2)

Problem `mo-430101`: Hecke operators for modular forms with respect to the
congruence subgroup Gamma_theta(2), as well as Gamma_0(2) and Gamma^0(2).

We formalize the three index-3 congruence subgroups of SL_2(Z):
- Gamma_0(2) = { (a, b; c, d) in SL_2(Z) | c = 0 (mod 2) },
- Gamma^0(2) = { (a, b; c, d) in SL_2(Z) | b = 0 (mod 2) },
- Gamma_theta(2) = { (a, b; c, d) in SL_2(Z) | (a, b; c, d) = I or S (mod 2) },

and prove:
1. All three are index-3 subgroups of SL_2(Z) with explicit right coset
   decompositions, and are mutually conjugate in SL_2(Z) via S, T, and TS.
2. For every odd prime p, the double cosets Gamma diag(1, p) Gamma decompose
   into p + 1 pairwise disjoint right cosets with explicit upper-triangular
   representatives: (1, j; 0, p) and (p, 0; 0, 1) for Gamma_0(2), and
   (1, 2j; 0, p) and (p, 0; 0, 1) for both Gamma^0(2) and Gamma_theta(2).
3. For p = 2, the Atkin-Lehner U_2 double cosets decompose into 2 pairwise
   disjoint right cosets for each of the three subgroups, mutually conjugate
   via S, T, and TS.
4. For any abelian group V with a right action of positive-determinant 2x2
   integer matrices (covering scalar and vector-valued modular forms), the
   explicit Hecke operators T_p (p odd prime) and U_2 preserve invariance.
5. Conjugation by S, T, and TS yields isomorphisms between the spaces of
   Gamma_0(2)-, Gamma^0(2)-, and Gamma_theta(2)-invariant forms that strictly
   intertwine T_p (for every odd prime p) and U_2.
6. For any distinct odd primes p and q, T_p and T_q commute on Gamma_theta(2)-,
   Gamma_0(2)-, and Gamma^0(2)-invariant forms.
-/

namespace OMA.S_mo_430101

/-- 2x2 integer matrix multiplication, encoding (a, b; c, d) as (a, b, c, d). -/
def matMul (A B : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

/-- 2x2 identity matrix. -/
def matId : Int × Int × Int × Int := (1, 0, 0, 1)

/-- Determinant of a 2x2 integer matrix. -/
def matDet (A : Int × Int × Int × Int) : Int :=
  A.1 * A.2.2.2 - A.2.1 * A.2.2.1

/-- Classical adjugate (equals the inverse on SL_2(Z)). -/
def matAdj (A : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (A.2.2.2, -A.2.1, -A.2.2.1, A.1)

/-- Conjugation g * M * g^(-1) for g in SL_2(Z). -/
def matConj (g M : Int × Int × Int × Int) : Int × Int × Int × Int :=
  matMul (matMul g M) (matAdj g)

/-- Standard SL_2(Z) generator S = (0, -1; 1, 0). -/
def matS : Int × Int × Int × Int := (0, -1, 1, 0)

/-- Standard SL_2(Z) generator T = (1, 1; 0, 1). -/
def matT : Int × Int × Int × Int := (1, 1, 0, 1)

/-- Conjugating element g_theta = T * S = (1, -1; 1, 0) mapping Gamma_0(2) to Gamma_theta(2). -/
def matGTheta : Int × Int × Int × Int := matMul matT matS

/-- Membership in SL_2(Z). -/
def inSL2Z (A : Int × Int × Int × Int) : Prop :=
  matDet A = 1

/-- Membership in Gamma_0(2): SL_2(Z) with lower-left entry even. -/
def inGamma0 (A : Int × Int × Int × Int) : Prop :=
  inSL2Z A ∧ A.2.2.1 % 2 = 0

/-- Membership in Gamma^0(2): SL_2(Z) with upper-right entry even. -/
def inGammaUpper0 (A : Int × Int × Int × Int) : Prop :=
  inSL2Z A ∧ A.2.1 % 2 = 0

/-- Membership in Gamma_theta(2): SL_2(Z) congruent to I or S modulo 2. -/
def inGammaTheta (A : Int × Int × Int × Int) : Prop :=
  inSL2Z A ∧
    ((A.1 % 2 = 1 ∧ A.2.1 % 2 = 0 ∧ A.2.2.1 % 2 = 0 ∧ A.2.2.2 % 2 = 1) ∨
     (A.1 % 2 = 0 ∧ A.2.1 % 2 = 1 ∧ A.2.2.1 % 2 = 1 ∧ A.2.2.2 % 2 = 0))

/-- Elementary primality predicate on natural numbers. -/
def isPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Matrix set Delta_0(p) = Gamma_0(2) diag(1, p) Gamma_0(2) for an odd prime p. -/
def inDelta0 (p : Nat) (M : Int × Int × Int × Int) : Prop :=
  matDet M = (p : Int) ∧ M.2.2.1 % 2 = 0

/-- Matrix set Delta^0(p) = Gamma^0(2) diag(1, p) Gamma^0(2) for an odd prime p. -/
def inDeltaUpper0 (p : Nat) (M : Int × Int × Int × Int) : Prop :=
  matDet M = (p : Int) ∧ M.2.1 % 2 = 0

/-- Matrix set Delta_theta(p) = Gamma_theta(2) diag(1, p) Gamma_theta(2) for an odd prime p. -/
def inDeltaTheta (p : Nat) (M : Int × Int × Int × Int) : Prop :=
  matDet M = (p : Int) ∧ M.1 % 2 = M.2.2.2 % 2 ∧ M.2.1 % 2 = M.2.2.1 % 2

/-- Matrix set Delta_0(2) for the Atkin-Lehner U_2 operator on Gamma_0(2). -/
def inDelta0Two (M : Int × Int × Int × Int) : Prop :=
  matDet M = 2 ∧ M.1 % 2 = 1 ∧ M.2.2.1 % 2 = 0

/-- Matrix set Delta^0(2) for the Atkin-Lehner U_2 operator on Gamma^0(2). -/
def inDeltaUpper0Two (M : Int × Int × Int × Int) : Prop :=
  matDet M = 2 ∧ M.2.2.2 % 2 = 1 ∧ M.2.1 % 2 = 0

/-- Matrix set Delta_theta(2) for the Atkin-Lehner U_2 operator on Gamma_theta(2). -/
def inDeltaThetaTwo (M : Int × Int × Int × Int) : Prop :=
  matDet M = 2 ∧ M.1 % 2 = M.2.2.1 % 2 ∧ M.2.1 % 2 = M.2.2.2 % 2 ∧ (M.1 + M.2.2.2) % 2 = 1

/-- Finite right coset representative (1, j; 0, p) for T_p on Gamma_0(2). -/
def repTp0 (p j : Nat) : Int × Int × Int × Int := (1, (j : Int), 0, (p : Int))

/-- Finite right coset representative (1, 2j; 0, p) for T_p on Gamma^0(2) and Gamma_theta(2). -/
def repTpEven (p j : Nat) : Int × Int × Int × Int := (1, 2 * (j : Int), 0, (p : Int))

/-- Infinity right coset representative (p, 0; 0, 1) for T_p on all three subgroups. -/
def repTpInf (p : Nat) : Int × Int × Int × Int := ((p : Int), 0, 0, 1)

/-- Right coset representatives for U_2 on Gamma_0(2): (1, 0; 0, 2) and (1, 1; 0, 2). -/
def repU2Gamma0 (b : Bool) : Int × Int × Int × Int :=
  if b then (1, 1, 0, 2) else (1, 0, 0, 2)

/-- Right coset representatives for U_2 on Gamma^0(2): (2, 0; 0, 1) and (2, 0; -1, 1). -/
def repU2GammaUpper0 (b : Bool) : Int × Int × Int × Int :=
  if b then (2, 0, -1, 1) else (2, 0, 0, 1)

/-- Right coset representatives for U_2 on Gamma_theta(2): (2, -1; 0, 1) and (1, 0; -1, 2). -/
def repU2GammaTheta (b : Bool) : Int × Int × Int × Int :=
  if b then (1, 0, -1, 2) else (2, -1, 0, 1)

/-- Constructive finite sum over 0, ..., n - 1 in an additive monoid. -/
def sumNat {V : Type} (vzero : V) (vadd : V → V → V) : Nat → (Nat → V) → V
  | 0, _ => vzero
  | n + 1, f => vadd (sumNat vzero vadd n f) (f n)

/-- Explicit Hecke operator T_p on Gamma_0(2)-invariant forms. -/
def heckeTp0 {V : Type} (vzero : V) (vadd : V → V → V)
    (act : V → (Int × Int × Int × Int) → V) (p : Nat) (f : V) : V :=
  vadd (sumNat vzero vadd p (fun j => act f (repTp0 p j))) (act f (repTpInf p))

/-- Explicit Hecke operator T_p on Gamma^0(2)- and Gamma_theta(2)-invariant forms. -/
def heckeTpEven {V : Type} (vzero : V) (vadd : V → V → V)
    (act : V → (Int × Int × Int × Int) → V) (p : Nat) (f : V) : V :=
  vadd (sumNat vzero vadd p (fun j => act f (repTpEven p j))) (act f (repTpInf p))

/-- Explicit Atkin-Lehner U_2 operator on Gamma_0(2)-invariant forms. -/
def heckeU20 {V : Type} (vadd : V → V → V)
    (act : V → (Int × Int × Int × Int) → V) (f : V) : V :=
  vadd (act f (repU2Gamma0 false)) (act f (repU2Gamma0 true))

/-- Explicit Atkin-Lehner U_2 operator on Gamma^0(2)-invariant forms. -/
def heckeU2Upper0 {V : Type} (vadd : V → V → V)
    (act : V → (Int × Int × Int × Int) → V) (f : V) : V :=
  vadd (act f (repU2GammaUpper0 false)) (act f (repU2GammaUpper0 true))

/-- Explicit Atkin-Lehner U_2 operator on Gamma_theta(2)-invariant forms. -/
def heckeU2Theta {V : Type} (vadd : V → V → V)
    (act : V → (Int × Int × Int × Int) → V) (f : V) : V :=
  vadd (act f (repU2GammaTheta false)) (act f (repU2GammaTheta true))

/--
Main theorem for `mo-430101`: complete structural theory of Hecke operators
for Gamma_theta(2), Gamma_0(2), and Gamma^0(2).
-/
theorem main :
    -- Part 1: Subgroups of SL_2(Z), mutual conjugacy, and index-3 coset decompositions
    ((inGamma0 matId ∧
      (∀ A B, inGamma0 A → inGamma0 B → inGamma0 (matMul A B)) ∧
      (∀ A, inGamma0 A → inGamma0 (matAdj A))) ∧
     (inGammaUpper0 matId ∧
      (∀ A B, inGammaUpper0 A → inGammaUpper0 B → inGammaUpper0 (matMul A B)) ∧
      (∀ A, inGammaUpper0 A → inGammaUpper0 (matAdj A))) ∧
     (inGammaTheta matId ∧
      (∀ A B, inGammaTheta A → inGammaTheta B → inGammaTheta (matMul A B)) ∧
      (∀ A, inGammaTheta A → inGammaTheta (matAdj A))) ∧
     (∀ A, inGamma0 A ↔ inGammaUpper0 (matConj matS A)) ∧
     (∀ A, inGammaUpper0 A ↔ inGammaTheta (matConj matT A)) ∧
     (∀ A, inGamma0 A ↔ inGammaTheta (matConj matGTheta A)) ∧
     -- Exact index-3 right coset decompositions of SL_2(Z)
     ((∀ A, inSL2Z A →
        inGamma0 A ∨
        inGamma0 (matMul A (matAdj matS)) ∨
        inGamma0 (matMul A (matAdj (matMul matS matT)))) ∧
      ¬ inGamma0 matS ∧ ¬ inGamma0 (matMul matS matT) ∧
      ¬ inGamma0 (matMul matS (matAdj (matMul matS matT)))) ∧
     ((∀ A, inSL2Z A →
        inGammaUpper0 A ∨
        inGammaUpper0 (matMul A (matAdj matT)) ∨
        inGammaUpper0 (matMul A (matAdj matS))) ∧
      ¬ inGammaUpper0 matT ∧ ¬ inGammaUpper0 matS ∧
      ¬ inGammaUpper0 (matMul matT (matAdj matS))) ∧
     ((∀ A, inSL2Z A →
        inGammaTheta A ∨
        inGammaTheta (matMul A (matAdj matT)) ∨
        inGammaTheta (matMul A (matAdj matGTheta))) ∧
      ¬ inGammaTheta matT ∧ ¬ inGammaTheta matGTheta ∧
      ¬ inGammaTheta (matMul matT (matAdj matGTheta)))) ∧
    -- Part 2: Odd-prime double coset decompositions for Gamma_0(2), Gamma^0(2), Gamma_theta(2)
    (∀ p : Nat, isPrimeNat p → p % 2 = 1 →
      -- Mutual conjugacy of double coset matrix sets
      (∀ M, inDelta0 p M ↔ inDeltaUpper0 p (matConj matS M)) ∧
      (∀ M, inDeltaUpper0 p M ↔ inDeltaTheta p (matConj matT M)) ∧
      (∀ M, inDelta0 p M ↔ inDeltaTheta p (matConj matGTheta M)) ∧
      -- Closure under left and right multiplication
      (∀ g M, inGamma0 g → inDelta0 p M → inDelta0 p (matMul g M) ∧ inDelta0 p (matMul M g)) ∧
      (∀ g M, inGammaUpper0 g → inDeltaUpper0 p M →
        inDeltaUpper0 p (matMul g M) ∧ inDeltaUpper0 p (matMul M g)) ∧
      (∀ g M, inGammaTheta g → inDeltaTheta p M →
        inDeltaTheta p (matMul g M) ∧ inDeltaTheta p (matMul M g)) ∧
      -- Exact p + 1 disjoint right coset decomposition for Gamma_0(2)
      ((∀ j, j < p → inDelta0 p (repTp0 p j)) ∧ inDelta0 p (repTpInf p) ∧
       (∀ M, inDelta0 p M →
         (∃ g, inGamma0 g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGamma0 g ∧ M = matMul g (repTp0 p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGamma0 g →
         repTp0 p i = matMul g (repTp0 p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGamma0 g → repTp0 p j ≠ matMul g (repTpInf p))) ∧
      -- Exact p + 1 disjoint right coset decomposition for Gamma^0(2)
      ((∀ j, j < p → inDeltaUpper0 p (repTpEven p j)) ∧ inDeltaUpper0 p (repTpInf p) ∧
       (∀ M, inDeltaUpper0 p M →
         (∃ g, inGammaUpper0 g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGammaUpper0 g ∧ M = matMul g (repTpEven p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGammaUpper0 g →
         repTpEven p i = matMul g (repTpEven p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGammaUpper0 g → repTpEven p j ≠ matMul g (repTpInf p))) ∧
      -- Exact p + 1 disjoint right coset decomposition for Gamma_theta(2)
      ((∀ j, j < p → inDeltaTheta p (repTpEven p j)) ∧ inDeltaTheta p (repTpInf p) ∧
       (∀ M, inDeltaTheta p M →
         (∃ g, inGammaTheta g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGammaTheta g ∧ M = matMul g (repTpEven p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGammaTheta g →
         repTpEven p i = matMul g (repTpEven p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGammaTheta g → repTpEven p j ≠ matMul g (repTpInf p)))) ∧
    -- Part 3: Atkin-Lehner U_2 double coset decompositions for p = 2
    ((∀ M, inDelta0Two M ↔ inDeltaUpper0Two (matConj matS M)) ∧
     (∀ M, inDeltaUpper0Two M ↔ inDeltaThetaTwo (matConj matT M)) ∧
     (∀ M, inDelta0Two M ↔ inDeltaThetaTwo (matConj matGTheta M)) ∧
     (∀ g M, inGamma0 g → inDelta0Two M → inDelta0Two (matMul g M) ∧ inDelta0Two (matMul M g)) ∧
     (∀ g M, inGammaUpper0 g → inDeltaUpper0Two M →
       inDeltaUpper0Two (matMul g M) ∧ inDeltaUpper0Two (matMul M g)) ∧
     (∀ g M, inGammaTheta g → inDeltaThetaTwo M →
       inDeltaThetaTwo (matMul g M) ∧ inDeltaThetaTwo (matMul M g)) ∧
     ((∀ b, inDelta0Two (repU2Gamma0 b)) ∧
      (∀ M, inDelta0Two M → ∃ b g, inGamma0 g ∧ M = matMul g (repU2Gamma0 b)) ∧
      (∀ g, inGamma0 g → repU2Gamma0 false ≠ matMul g (repU2Gamma0 true))) ∧
     ((∀ b, inDeltaUpper0Two (repU2GammaUpper0 b)) ∧
      (∀ M, inDeltaUpper0Two M → ∃ b g, inGammaUpper0 g ∧ M = matMul g (repU2GammaUpper0 b)) ∧
      (∀ g, inGammaUpper0 g → repU2GammaUpper0 false ≠ matMul g (repU2GammaUpper0 true))) ∧
     ((∀ b, inDeltaThetaTwo (repU2GammaTheta b)) ∧
      (∀ M, inDeltaThetaTwo M → ∃ b g, inGammaTheta g ∧ M = matMul g (repU2GammaTheta b)) ∧
      (∀ g, inGammaTheta g → repU2GammaTheta false ≠ matMul g (repU2GammaTheta true)))) ∧
    -- Parts 4, 5, 6: Hecke operators on any right GL_2^+(Z)-module (scalar or vector-valued forms)
    (∀ (V : Type) (vzero : V) (vadd : V → V → V)
       (act : V → (Int × Int × Int × Int) → V),
      (∀ x y z, vadd (vadd x y) z = vadd x (vadd y z)) →
      (∀ x y, vadd x y = vadd y x) →
      (∀ x, vadd vzero x = x) →
      (∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B)) →
      (∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A)) →
      (∀ A, 0 < matDet A → act vzero A = vzero) →
      -- Part 4: Invariance preservation for T_p (odd prime p) and U_2
      ((∀ p, isPrimeNat p → p % 2 = 1 →
         (∀ f, (∀ g, inGamma0 g → act f g = f) →
           ∀ g, inGamma0 g → act (heckeTp0 vzero vadd act p f) g = heckeTp0 vzero vadd act p f) ∧
         (∀ f, (∀ g, inGammaUpper0 g → act f g = f) →
           ∀ g, inGammaUpper0 g →
             act (heckeTpEven vzero vadd act p f) g = heckeTpEven vzero vadd act p f) ∧
         (∀ f, (∀ g, inGammaTheta g → act f g = f) →
           ∀ g, inGammaTheta g →
             act (heckeTpEven vzero vadd act p f) g = heckeTpEven vzero vadd act p f)) ∧
       (∀ f, (∀ g, inGamma0 g → act f g = f) →
         ∀ g, inGamma0 g → act (heckeU20 vadd act f) g = heckeU20 vadd act f) ∧
       (∀ f, (∀ g, inGammaUpper0 g → act f g = f) →
         ∀ g, inGammaUpper0 g → act (heckeU2Upper0 vadd act f) g = heckeU2Upper0 vadd act f) ∧
       (∀ f, (∀ g, inGammaTheta g → act f g = f) →
         ∀ g, inGammaTheta g → act (heckeU2Theta vadd act f) g = heckeU2Theta vadd act f)) ∧
      -- Part 5: Conjugation isomorphisms strictly intertwining T_p and U_2
      ((∀ f, (∀ g, inGamma0 g → act f g = f) →
         (∀ g, inGammaUpper0 g → act (act f (matAdj matS)) g = act f (matAdj matS)) ∧
         (∀ g, inGammaTheta g → act (act f (matAdj matGTheta)) g = act f (matAdj matGTheta)) ∧
         (∀ p, isPrimeNat p → p % 2 = 1 →
           heckeTpEven vzero vadd act p (act f (matAdj matS)) =
             act (heckeTp0 vzero vadd act p f) (matAdj matS) ∧
           heckeTpEven vzero vadd act p (act f (matAdj matGTheta)) =
             act (heckeTp0 vzero vadd act p f) (matAdj matGTheta)) ∧
         heckeU2Upper0 vadd act (act f (matAdj matS)) =
           act (heckeU20 vadd act f) (matAdj matS) ∧
         heckeU2Theta vadd act (act f (matAdj matGTheta)) =
           act (heckeU20 vadd act f) (matAdj matGTheta)) ∧
       (∀ f, (∀ g, inGammaUpper0 g → act f g = f) →
         (∀ g, inGammaTheta g → act (act f (matAdj matT)) g = act f (matAdj matT)) ∧
         (∀ p, isPrimeNat p → p % 2 = 1 →
           heckeTpEven vzero vadd act p (act f (matAdj matT)) =
             act (heckeTpEven vzero vadd act p f) (matAdj matT)) ∧
         heckeU2Theta vadd act (act f (matAdj matT)) =
           act (heckeU2Upper0 vadd act f) (matAdj matT))) ∧
      -- Part 6: Commutativity of T_p and T_q for all distinct odd primes p, q
      (∀ p q, isPrimeNat p → p % 2 = 1 → isPrimeNat q → q % 2 = 1 → p ≠ q →
        (∀ f, (∀ g, inGamma0 g → act f g = f) →
          heckeTp0 vzero vadd act p (heckeTp0 vzero vadd act q f) =
            heckeTp0 vzero vadd act q (heckeTp0 vzero vadd act p f)) ∧
        (∀ f, (∀ g, inGammaUpper0 g → act f g = f) →
          heckeTpEven vzero vadd act p (heckeTpEven vzero vadd act q f) =
            heckeTpEven vzero vadd act q (heckeTpEven vzero vadd act p f)) ∧
        (∀ f, (∀ g, inGammaTheta g → act f g = f) →
          heckeTpEven vzero vadd act p (heckeTpEven vzero vadd act q f) =
            heckeTpEven vzero vadd act q (heckeTpEven vzero vadd act p f)))) := by
  sorry

end OMA.S_mo_430101
