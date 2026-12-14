import Mathlib.Data.Nat.Choose.Basic

namespace OMA.S_mo_137144

/-- Shift in the x-degree (dual to multiplication by x in H*(K(Z/2,1) x K(Z/2,2); Z/2)). -/
def shiftX (f : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  fun i j => f (i + 1) j

/-- Shift in the y-degree (dual to multiplication by y in H*(K(Z/2,1) x K(Z/2,2); Z/2)). -/
def shiftY (f : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  fun i j => f i (j + 1)

/-- Zero element of the graded dual homology algebra H_*(K(Z/2,1) x K(Z/2,2); Z/2). -/
def zeroH : ℕ → ℕ → Bool :=
  fun _ _ => false

/-- Unit element e_{0, 0} of the graded dual homology algebra. -/
def unitH : ℕ → ℕ → Bool :=
  fun m n => decide (m = 0 ∧ n = 0)

/-- Basis element e_{i, j} (dual to x^i y^j, of topological degree i + 2*j). -/
def basisH (i j : ℕ) : ℕ → ℕ → Bool :=
  fun m n => decide (m = i ∧ n = j)

/-- Pointwise addition over Z/2. -/
def addH (f g : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  fun m n => xor (f m n) (g m n)

/-- Finite support in topological degree i + 2*j (elements of the direct-sum homology ring). -/
def IsFinSuppH (f : ℕ → ℕ → Bool) : Prop :=
  ∃ B : ℕ, ∀ i j : ℕ, B ≤ i + 2 * j → f i j = false

/-- Recursive definition of the twisted Pontryagin product, dual to the twisted coproduct
    Delta_tw(x) = x tensor 1 + 1 tensor x and Delta_tw(y) = y tensor 1 + 1 tensor y + x tensor x
    induced by (a, b) o (a', b') = (a + a', b + b' + a * a'). -/
def mulTwAux : ℕ → ℕ → (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool) → Bool
  | 0, 0, f, g => f 0 0 && g 0 0
  | 0, m + 1, f, g => xor (mulTwAux 0 m (shiftX f) g) (mulTwAux 0 m f (shiftX g))
  | n + 1, m, f, g =>
      xor (xor (mulTwAux n m (shiftY f) g) (mulTwAux n m f (shiftY g)))
          (mulTwAux n m (shiftX f) (shiftX g))

/-- The twisted Pontryagin product on H_*(K(Z/2,1) x K(Z/2,2); Z/2). -/
def mulTw (f g : ℕ → ℕ → Bool) (m n : ℕ) : Bool :=
  mulTwAux n m f g

/-- Recursive definition of the untwisted Pontryagin product, dual to
    Delta_untw(x) = x tensor 1 + 1 tensor x and Delta_untw(y) = y tensor 1 + 1 tensor y. -/
def mulUntwAux : ℕ → ℕ → (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool) → Bool
  | 0, 0, f, g => f 0 0 && g 0 0
  | 0, m + 1, f, g => xor (mulUntwAux 0 m (shiftX f) g) (mulUntwAux 0 m f (shiftX g))
  | n + 1, m, f, g => xor (mulUntwAux n m (shiftY f) g) (mulUntwAux n m f (shiftY g))

/-- The untwisted Pontryagin product on H_*(K(Z/2,1) x K(Z/2,2); Z/2). -/
def mulUntw (f g : ℕ → ℕ → Bool) (m n : ℕ) : Bool :=
  mulUntwAux n m f g

/-- XOR fold over {0, 1, ..., k - 1}. -/
def xorRange (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (xorRange p k) (p k)

/-- Explicit binomial/trinomial closed-form formula for the twisted Pontryagin product
    evaluated on (m, n), directly dual to expanding (x tensor 1 + 1 tensor x)^m *
    (y tensor 1 + 1 tensor y + x tensor x)^n mod 2. -/
def mulTwFormula (f g : ℕ → ℕ → Bool) (m n : ℕ) : Bool :=
  xorRange (fun a =>
    xorRange (fun j =>
      xorRange (fun j' =>
        let k := n - j - j'
        decide (j + j' ≤ n ∧ (Nat.choose m a * Nat.choose n j * Nat.choose (n - j) j') % 2 = 1) &&
          f (a + k) j && g (m - a + k) j') (n + 1)) (n + 1)) (m + 1)

/-- Helper checking that adding two base-4 exponent vectors produces no carry in k digits. -/
def noBase4CarryAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, a, b => decide (a % 4 + b % 4 < 4) && noBase4CarryAux k (a / 4) (b / 4)

/-- Base-4 carry-free test characterizing nonzero products in the truncated polynomial algebra
    bigotimes_{r >= 0} F_2[a_r] / (a_r^4). -/
def noBase4Carry (a b : ℕ) : Bool :=
  noBase4CarryAux (a + b) a b

/-- Zero element of bigotimes_{r >= 0} F_2[a_r] / (a_r^4). -/
def zeroTP : ℕ → Bool :=
  fun _ => false

/-- Unit element of bigotimes_{r >= 0} F_2[a_r] / (a_r^4). -/
def unitTP : ℕ → Bool :=
  fun n => decide (n = 0)

/-- Basis monomial prod_r a_r^{d_r(k)} in bigotimes_{r >= 0} F_2[a_r] / (a_r^4). -/
def basisTP (k : ℕ) : ℕ → Bool :=
  fun n => decide (n = k)

/-- Addition in bigotimes_{r >= 0} F_2[a_r] / (a_r^4). -/
def addTP (f g : ℕ → Bool) : ℕ → Bool :=
  fun n => xor (f n) (g n)

/-- Multiplication in bigotimes_{r >= 0} F_2[a_r] / (a_r^4). -/
def mulTP (f g : ℕ → Bool) (n : ℕ) : Bool :=
  xorRange (fun a => noBase4Carry a (n - a) && f a && g (n - a)) (n + 1)

/-- Finite support predicate for elements of the direct-sum algebra bigotimes_r F_2[a_r]/(a_r^4). -/
def IsFinSuppTP (f : ℕ → Bool) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → f n = false

/-- Twisted power f^k under mulTw. -/
def powTw (f : ℕ → ℕ → Bool) : ℕ → (ℕ → ℕ → Bool)
  | 0 => unitH
  | k + 1 => mulTw f (powTw f k)

/-- Helper evaluating the twisted monomial prod_r (e_{2^r, 0})^{d_r(n)}. -/
def phiBasisAux : ℕ → ℕ → ℕ → (ℕ → ℕ → Bool)
  | 0, _, _ => unitH
  | fuel + 1, r, n =>
      mulTw (powTw (basisH (2 ^ r) 0) (n % 4)) (phiBasisAux fuel (r + 1) (n / 4))

/-- Image of the base-4 basis monomial n under the canonical algebra map
    bigotimes_{r >= 0} F_2[a_r] / (a_r^4) -> H_*^{tw}. -/
def phiBasis (n : ℕ) : ℕ → ℕ → Bool :=
  phiBasisAux n 0 n

/-- Canonical F_2-algebra homomorphism bigotimes_{r >= 0} F_2[a_r] / (a_r^4) -> H_*^{tw}. -/
def phi (f : ℕ → Bool) (m k : ℕ) : Bool :=
  xorRange (fun n => f n && phiBasis n m k) ((m + 2 * k) ^ 2 + 1)

/-- Complete characterization of the twisted Pontryagin homology ring
    H_*(K(Z/2, 1) x K(Z/2, 2); Z/2) on the polynomial sub-Hopf-algebra F_2[x, y]:

1. Commutative F_2-algebra axioms for mulTw (commutativity, associativity, unit, distributivity)
   and exact agreement with the explicit binomial/trinomial expansion mulTwFormula.
2. Exact generator relations for a_r = e_{2^r, 0} and b_r = e_{0, 2^r}:
   a_r o a_r = b_r (nonzero!), b_r o b_r = 0, hence a_r^{o 4} = 0, whereas in the untwisted
   ring a_r * a_r = 0 for every r.
3. Explicit ring isomorphism phi : bigotimes_{r >= 0} F_2[a_r] / (a_r^4) ~= H_*^{tw}
   preserving 0, 1, +, *, and restricting to a bijection between finitely supported elements.
4. Strict non-isomorphism: no ring isomorphism exists between the twisted ring
   (IsFinSuppH, addH, mulTw) and the untwisted ring (IsFinSuppH, addH, mulUntw), because
   every 4-nilpotent element in the untwisted ring already squares to 0, whereas e_{1, 0}
   satisfies e_{1, 0}^4 = 0 and e_{1, 0}^2 = e_{0, 1} != 0 in the twisted ring. -/
theorem main :
    (∀ f g : ℕ → ℕ → Bool, mulTw f g = mulTw g f) ∧
    (∀ f g h : ℕ → ℕ → Bool, mulTw (mulTw f g) h = mulTw f (mulTw g h)) ∧
    (∀ f : ℕ → ℕ → Bool, mulTw unitH f = f) ∧
    (∀ f₁ f₂ g : ℕ → ℕ → Bool, mulTw (addH f₁ f₂) g = addH (mulTw f₁ g) (mulTw f₂ g)) ∧
    (∀ f g : ℕ → ℕ → Bool, mulTw f g = mulTwFormula f g) ∧
    (∀ r : ℕ,
      mulTw (basisH (2 ^ r) 0) (basisH (2 ^ r) 0) = basisH 0 (2 ^ r) ∧
      mulTw (basisH 0 (2 ^ r)) (basisH 0 (2 ^ r)) = zeroH ∧
      powTw (basisH (2 ^ r) 0) 4 = zeroH ∧
      mulUntw (basisH (2 ^ r) 0) (basisH (2 ^ r) 0) = zeroH) ∧
    (phi zeroTP = zeroH ∧
      phi unitTP = unitH ∧
      (∀ k : ℕ, phi (basisTP k) = phiBasis k) ∧
      (∀ f g : ℕ → Bool, phi (addTP f g) = addH (phi f) (phi g)) ∧
      (∀ f g : ℕ → Bool, IsFinSuppTP f → IsFinSuppTP g →
        phi (mulTP f g) = mulTw (phi f) (phi g)) ∧
      (∀ f : ℕ → Bool, IsFinSuppTP f → IsFinSuppH (phi f)) ∧
      (∀ f g : ℕ → Bool, IsFinSuppTP f → IsFinSuppTP g → phi f = phi g → f = g) ∧
      (∀ h : ℕ → ℕ → Bool, IsFinSuppH h → ∃ f : ℕ → Bool, IsFinSuppTP f ∧ phi f = h)) ∧
    (¬ ∃ ψ : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool),
      (∀ f, IsFinSuppH f → IsFinSuppH (ψ f)) ∧
      ψ zeroH = zeroH ∧
      (∀ f g, IsFinSuppH f → IsFinSuppH g → ψ (mulTw f g) = mulUntw (ψ f) (ψ g)) ∧
      (∀ f g, IsFinSuppH f → IsFinSuppH g → ψ f = ψ g → f = g)) := by
  sorry

end OMA.S_mo_137144
