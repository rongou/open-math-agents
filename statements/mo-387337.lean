import Mathlib.Init

namespace OMA.S_mo_387337

-- ============================================================================
-- Part 1: Primitive Elements of Primitively Generated Polynomial Hopf Algebras
--         over F_p (Questions 1 and 2 of MO-387337)
-- ============================================================================

/-- Elementary primality predicate on natural numbers. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Binomial coefficient C(n, k) defined by Pascal recurrence. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Product of binomial coefficients prod_{i < r} C(a i + b i, a i). -/
def prodBinom : (r : Nat) → (Fin r → Nat) → (Fin r → Nat) → Nat
  | 0, _, _ => 1
  | r + 1, a, b =>
      prodBinom r (fun i => a i.castSucc) (fun i => b i.castSucc) *
        chooseNat (a ⟨r, Nat.lt_succ_self r⟩ + b ⟨r, Nat.lt_succ_self r⟩)
                  (a ⟨r, Nat.lt_succ_self r⟩)

/-- Decidable check whether a multi-index is identically zero. -/
def isZeroMulti : (r : Nat) → (Fin r → Nat) → Bool
  | 0, _ => true
  | r + 1, a =>
      isZeroMulti r (fun i => a i.castSucc) && (a ⟨r, Nat.lt_succ_self r⟩ == 0)

/-- Coefficient of x^a y^b in Delta(f) = f(x + y) mod p, where f is a polynomial
    in r primitive variables over F_p represented by its monomial coefficients. -/
def deltaCoeff (p r : Nat) (f : (Fin r → Nat) → Nat) (a b : Fin r → Nat) : Nat :=
  (f (fun i => a i + b i) * prodBinom r a b) % p

/-- Coefficient of x^a y^b in f(x) + f(y) mod p. -/
def sumCoeff (p r : Nat) (f : (Fin r → Nat) → Nat) (a b : Fin r → Nat) : Nat :=
  ((if isZeroMulti r b then f a else 0) + (if isZeroMulti r a then f b else 0)) % p

/-- A polynomial over F_p in r primitive variables is primitive (equivalently,
    defines an additive unstable cohomology operation) iff f(x + y) = f(x) + f(y)
    coefficientwise mod p. -/
def IsPrimitive (p r : Nat) (f : (Fin r → Nat) → Nat) : Prop :=
  ∀ a b : Fin r → Nat, deltaCoeff p r f a b = sumCoeff p r f a b

/-- A multi-index e : Fin r -> Nat represents a pure p^k-th power x_i^(p^k)
    of a single generator. -/
def IsPurePrimePower (p r : Nat) (e : Fin r → Nat) : Prop :=
  ∃ (i : Fin r) (k : Nat), e i = p ^ k ∧ ∀ j : Fin r, j ≠ i → e j = 0

-- ============================================================================
-- Part 2: Mod-2 Steenrod Algebra Admissible Basis, Frobenius Closure, and
--         Stable-to-Unstable Injectivity (Questions 1 and 1')
-- ============================================================================

/-- Admissibility of a Steenrod sequence I = [i_1, ..., i_l]:
    i_r >= 2 * i_{r+1} for consecutive entries, and all entries >= 1. -/
def Admissible : List Nat → Prop
  | [] => True
  | [a] => a ≥ 1
  | a :: b :: rest => a ≥ 2 * b ∧ Admissible (b :: rest)

/-- Total degree of a Steenrod sequence. -/
def seqDeg : List Nat → Nat
  | [] => 0
  | a :: rest => a + seqDeg rest

/-- Excess e(I) = 2 * i_1 - deg(I) of a Steenrod sequence (with e([]) = 0). -/
def excess : List Nat → Nat
  | [] => 0
  | a :: rest => 2 * a - seqDeg (a :: rest)

/-- Iterated Frobenius squaring on an unstable generator Sq^I(iota_m) of
    cohomological degree m + deg(I): prepends the current cohomological degree
    k times, yielding the stable Steenrod operation Sq^(2^(k-1)d) ... Sq^d Sq^I
    representing (Sq^I(iota_m))^(2^k). -/
def iterSqFrob (m : Nat) (I : List Nat) : Nat → List Nat
  | 0 => I
  | k + 1 => (m + seqDeg (iterSqFrob m I k)) :: iterSqFrob m I k

/-- Formal F_2-linear combination of Steenrod sequences evaluated at a given
    sequence by parity of occurrences. -/
def steenrodCoeff (terms : List (List Nat)) (I : List Nat) : Nat :=
  (terms.filter (fun J => J == I)).length % 2

/-- Restriction of a formal F_2-linear combination of Steenrod operations to
    the unstable additive basis at level m (keeping sequences with excess < m). -/
def unstableRestrict (m : Nat) (terms : List (List Nat)) : List (List Nat) :=
  terms.filter (fun I => excess I < m)

-- ============================================================================
-- Part 3: Counterexample for General Spectra E (Question 3: Adams psi^2 on KU)
-- ============================================================================

/-- The Adams operation psi^2 on KU^0(S^(2n)) = Z (for n >= 0) acts as
    multiplication by 2^n. -/
def adamsPsi2 (n : Nat) (x : Int) : Int :=
  (Int.ofNat (2 ^ n)) * x

-- ============================================================================
-- Main Theorem
-- ============================================================================

/-- Complete answer to MO-387337 (Is every additive cohomology operation stable?):
    (1) [Questions 1 and 2, F_p Hopf algebra primitives]: Over any prime p, a
        polynomial f in r primitive variables over F_p is primitive (additive)
        if and only if every nonzero monomial of f is a pure p^k-th power x_i^(p^k)
        of a single generator.
    (2) [Question 1, H F_2 surjectivity]: For every m >= 1, every admissible
        unstable generator I with excess I < m, and every k >= 0, the iterated
        Frobenius power iterSqFrob m I k representing (Sq^I iota_m)^(2^k) is
        admissible of cohomological degree (m + deg I) * 2^k, so every additive
        unstable mod-2 cohomology operation lifts to the Steenrod algebra.
    (3) [Question 1', H F_2 injectivity]: Every admissible sequence I satisfies
        excess I <= seqDeg I; hence for any degree k and any formal F_2-linear
        combination of admissible sequences of degree k, restriction to level
        m = k + 1 preserves every coefficient exactly (so St(H F_2)_k injects
        into the product of Unst^add(H F_2)_{m, m+k}).
    (4) [Question 3, general spectrum counterexample via KU]: The Adams operation
        psi^2 is additive on every KU^0(S^(2n)) = Z (n >= 0), yet admits neither
        a Bott-scaling extension psi : Int -> Int -> Int to all Z-graded homotopy
        groups pi_{2n}(KU) = Z nor a Sigma^2-invariant homomorphism agreeing on
        both S^0 and S^2. -/
theorem main :
    (∀ (p r : Nat) (_hp : IsPrimeNat p) (f : (Fin r → Nat) → Nat)
        (_hred : ∀ e, f e < p),
      IsPrimitive p r f ↔ ∀ e, f e ≠ 0 → IsPurePrimePower p r e) ∧
    (∀ (m : Nat) (_hm : m ≥ 1) (I : List Nat) (_hadm : Admissible I)
        (_hexc : excess I < m) (k : Nat),
      Admissible (iterSqFrob m I k) ∧
      m + seqDeg (iterSqFrob m I k) = (m + seqDeg I) * 2 ^ k) ∧
    ((∀ I : List Nat, Admissible I → excess I ≤ seqDeg I) ∧
     (∀ (k : Nat) (terms : List (List Nat)),
        (∀ I ∈ terms, Admissible I ∧ seqDeg I = k) →
        ∀ I : List Nat,
          steenrodCoeff (unstableRestrict (k + 1) terms) I = steenrodCoeff terms I)) ∧
    ((∀ (n : Nat) (x y : Int), adamsPsi2 n (x + y) = adamsPsi2 n x + adamsPsi2 n y) ∧
     (¬ ∃ ψ : Int → Int → Int,
        ψ 0 1 = adamsPsi2 0 1 ∧ ∀ n : Int, ψ (n + 1) 1 = 2 * ψ n 1) ∧
     (¬ ∃ θ : Int → Int, θ 1 = adamsPsi2 0 1 ∧ θ 1 = adamsPsi2 1 1)) := by
  sorry

end OMA.S_mo_387337
