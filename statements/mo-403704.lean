import Mathlib.Init

namespace OMA.S_mo_403704

/-- Evaluate a rational polynomial `a₀ + a₁ x + ⋯ + a_d x^d` (stored as a list of coefficients)
at `x : Rat` using Horner's rule. -/
def eval : List Rat → Rat → Rat
  | [], _ => 0
  | a :: p, x => a + x * eval p x

/-- Addition of polynomials in `ℚ[x]`. -/
def polyAdd : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Scalar multiplication in `ℚ[x]`. -/
def polySmul (c : Rat) : List Rat → List Rat
  | [] => []
  | a :: p => (c * a) :: polySmul c p

/-- Multiplication of polynomials in `ℚ[x]`. -/
def polyMul : List Rat → List Rat → List Rat
  | [], _ => []
  | a :: p, q => polyAdd (polySmul a q) (0 :: polyMul p q)

/-- Shift operator `p(x) ↦ p(x + s)` in `ℚ[x]`. -/
def polyShift (s : Rat) : List Rat → List Rat
  | [] => []
  | a :: p => polyAdd [a] (polyMul [s, 1] (polyShift s p))

/-- Central finite difference operator `(Δ_c p)(x) = p(x + 1/2) - p(x - 1/2)`. -/
def centralDiff (p : List Rat) : List Rat :=
  polyAdd (polyShift (1 / 2) p) (polySmul (-1) (polyShift (-1 / 2) p))

/-- Auxiliary coefficient-level formal derivative starting at exponent `k`. -/
def derivAux (k : Nat) : List Rat → List Rat
  | [] => []
  | a :: p => (a * (k : Rat)) :: derivAux (k + 1) p

/-- Formal derivative `D : ℚ[x] → ℚ[x]`. -/
def deriv : List Rat → List Rat
  | [] => []
  | _ :: p => derivAux 1 p

/-- Auxiliary coefficient-level formal antiderivative starting at exponent `k`. -/
def antiDerivAux (k : Nat) : List Rat → List Rat
  | [] => []
  | a :: p => (a / ((k + 1 : Nat) : Rat)) :: antiDerivAux (k + 1) p

/-- Formal antiderivative `D⁻¹ : ℚ[x] → ℚ[x]` normalized by `(D⁻¹ p)(0) = 0`. -/
def antiDeriv (p : List Rat) : List Rat :=
  0 :: antiDerivAux 0 p

/-- The monomial `x^n` in `ℚ[x]`. -/
def monomial : Nat → List Rat
  | 0 => [1]
  | n + 1 => 0 :: monomial n

/-- The `n`-th Bernoulli polynomial `B_n(x) ∈ ℚ[x]`, defined recursively by `B₀(x) = 1`,
`B'_{n+1}(x) = (n + 1) B_n(x)`, and `∫₀¹ B_{n+1}(t) dt = 0`. -/
def bernoulliPoly : Nat → List Rat
  | 0 => [1]
  | n + 1 =>
      let q := polySmul ((n + 1 : Nat) : Rat) (antiDeriv (bernoulliPoly n))
      polyAdd [-eval (antiDeriv q) 1] q

/-- Right inverse `Δ_c⁻¹ : ℚ[x] → ℚ[x]` of the central difference operator, mapping
`∑ a_k x^k ↦ ∑ (a_k / (k + 1)) B_{k+1}(x + 1/2)`. -/
def centralDiffInvAux (k : Nat) : List Rat → List Rat
  | [] => []
  | a :: p =>
      polyAdd
        (polySmul (a / ((k + 1 : Nat) : Rat)) (polyShift (1 / 2) (bernoulliPoly (k + 1))))
        (centralDiffInvAux (k + 1) p)

/-- Right inverse `Δ_c⁻¹` of `centralDiff` on `ℚ[x]`. -/
def centralDiffInv (p : List Rat) : List Rat :=
  centralDiffInvAux 0 p

/-- Forward transform `Φ : ℚ × ℚ[x] → ℚ[τ]` encoding `c + ∫₀^∞ f(x) dx` as
`c + (Δ_c D⁻² f)(τ)`. -/
def phi (c : Rat) (f : List Rat) : List Rat :=
  polyAdd [c] (centralDiff (antiDeriv (antiDeriv f)))

/-- Inverse transform `Ψ : ℚ[τ] → ℚ × ℚ[x]` given by `P ↦ ((D Δ_c⁻¹ P)(0), D² Δ_c⁻¹ P)`. -/
def psi (P : List Rat) : Rat × List Rat :=
  (eval (deriv (centralDiffInv P)) 0, deriv (deriv (centralDiffInv P)))

/-- Umbral product on extended polynomial integrals `ℚ × ℚ[x]` transported from `ℚ[τ]`
via `Φ` and `Ψ`: `u ⋆ v = Ψ(Φ(u) · Φ(v))`. -/
def umbralMul (u v : Rat × List Rat) : Rat × List Rat :=
  psi (polyMul (phi u.1 u.2) (phi v.1 v.2))

/-- Polynomial equivalence relation (equality of polynomial functions on `ℚ`). -/
def polyEq (p q : List Rat) : Prop :=
  ∀ (x : Rat), eval p x = eval q x

/-- Equivalence of extended polynomial integrals `(c₁, f₁) ~ (c₂, f₂)`. -/
def extEq (u v : Rat × List Rat) : Prop :=
  u.1 = v.1 ∧ polyEq u.2 v.2

/-- Complete algebraic theory of the polynomial integral multiplication operator in `mo-403704`:
1. Bernoulli polynomials satisfy the Appell derivative law `B'_{n+1} = (n+1) B_n` and the
   finite-difference law `B_{n+1}(x + 1) - B_{n+1}(x) = (n + 1) x^n` for all `n ∈ ℕ, x ∈ ℚ`.
2. Exact monomial formulas: `Φ(0, x^n)(τ) = ((τ + 1/2)^{n+2} - (τ - 1/2)^{n+2}) / ((n+1)(n+2))`,
   and `Ψ(τ^n) = (B_n(1/2), n · B_{n-1}(x + 1/2))` (with integrand `0` for `n = 0`).
3. Two-sided isomorphism & operator identity: `Δ_c(Δ_c⁻¹ P) = P`, `Φ(Ψ(P)) = P`, and
   `Ψ(Φ(c, f)) = (c, f)` for all `c ∈ ℚ` and all polynomials `f, P ∈ ℚ[x]`.
4. `umbralMul` makes `ℚ × ℚ[x]` a commutative, associative, unital algebra with unit `(1, 0)`
   isomorphic via `Φ` to `ℚ[τ]`.
5. Exact verification of both benchmark examples from the problem:
   - `(0, x) ⋆ (0, x) = (1/180, x³ - (1/6) x)`,
   - `(0, 2x³ - 3x² + x - 4) ⋆ (0, 2x² - 3x + 1) =
      (127/420, (7/3)x⁶ - (17/2)x⁵ + 10x⁴ - (41/3)x³ + (1007/60)x² - (63/10)x - 113/120)`. -/
theorem main :
    (∀ (n : Nat) (x : Rat),
      eval (deriv (bernoulliPoly (n + 1))) x = ((n + 1 : Nat) : Rat) * eval (bernoulliPoly n) x ∧
      eval (bernoulliPoly (n + 1)) (x + 1) - eval (bernoulliPoly (n + 1)) x =
        ((n + 1 : Nat) : Rat) * x ^ n)
    ∧ ((∀ (n : Nat) (t : Rat),
          eval (phi 0 (monomial n)) t =
            ((t + 1 / 2) ^ (n + 2) - (t - 1 / 2) ^ (n + 2)) /
              (((n + 1 : Nat) : Rat) * ((n + 2 : Nat) : Rat))) ∧
       (∀ (n : Nat),
          (psi (monomial n)).1 = eval (bernoulliPoly n) (1 / 2)) ∧
       (∀ (n : Nat) (x : Rat),
          eval (psi (monomial (n + 1))).2 x =
            ((n + 1 : Nat) : Rat) * eval (bernoulliPoly n) (x + 1 / 2)))
    ∧ ((∀ (P : List Rat), polyEq (centralDiff (centralDiffInv P)) P) ∧
       (∀ (P : List Rat), polyEq (phi (psi P).1 (psi P).2) P) ∧
       (∀ (c : Rat) (f : List Rat), extEq (psi (phi c f)) (c, f)))
    ∧ ((∀ (u v : Rat × List Rat), extEq (umbralMul u v) (umbralMul v u)) ∧
       (∀ (u v w : Rat × List Rat),
          extEq (umbralMul (umbralMul u v) w) (umbralMul u (umbralMul v w))) ∧
       (∀ (u : Rat × List Rat), extEq (umbralMul (1, []) u) u) ∧
       (∀ (u v : Rat × List Rat),
          polyEq (phi (umbralMul u v).1 (umbralMul u v).2)
            (polyMul (phi u.1 u.2) (phi v.1 v.2))))
    ∧ (extEq (umbralMul (0, [0, 1]) (0, [0, 1]))
          (1 / 180, [0, -1 / 6, 0, 1]) ∧
       extEq (umbralMul (0, [-4, 1, -3, 2]) (0, [1, -3, 2]))
          (127 / 420, [-113 / 120, -63 / 10, 1007 / 60, -41 / 3, 10, -17 / 2, 7 / 3])) := by
  sorry

end OMA.S_mo_403704
