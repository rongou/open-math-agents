import Mathlib.Tactic.Ring

namespace OMA.S_mo_280608

/-!
# Multivalued functions with three independent branches (MO 280608)

For `n = 3` branches with regular singularities at `{0, 1, ∞}` and generic prescribed
exponents `α = (α₀, α₁, α₂)`, `β = (β₀, β₁, β₂)`, `γ = (γ₀, γ₁, γ₂)`, we formalize
the exact Fuchsian ODE classification, Frobenius power-series recurrence, non-uniqueness
via the single accessory parameter, and the rigidity/dimension jump from `n ≤ 2` to `n = 3`:

1. A 3rd-order Fuchsian ODE on `ℙ¹ \ {0, 1, ∞}` has 9 partial-fraction coefficients
   `(a₀, a₁, b₀, b₁, b₂, c₀, c₁, c₂, c₃)`. Its three monic cubic indicial polynomials
   at `0, 1, ∞` force the Fuchs relation `∑ α_i + ∑ β_i + ∑ γ_i = 3`.
2. Whenever the Fuchs relation holds, the equations realizing `(α, β, γ)` form an
   explicit 1-parameter affine family parametrized by the accessory parameter `λ = c₂`.
3. Under generic non-resonance at `0`, every `λ` determines a unique formal Frobenius
   solution `z^α₀ ∑ u_m z^m` (`u₀ = 1`) via an explicit 4-term linear recurrence;
   distinct accessory parameters `λ₁ ≠ λ₂` yield distinct solutions already at `m = 1`:
   `u₁(λ₁) - u₁(λ₂) = (λ₁ - λ₂) / I₀(α₀ + 1) ≠ 0`.
4. Parameter counts explain the contrast with `n = 1, 2` and `₃F₂`: for general `n ≥ 1`,
   the scalar ODE accessory count is `(n - 1)(n - 2)/2` and the regular-semisimple
   character variety dimension is `(n - 1)(n - 2)` (both `0` iff `n ∈ {1, 2}`, positive
   for `n = 3`), whereas a pseudoreflection at `z = 1` (as in `₃F₂`, exponents `(0, 1, γ)`)
   drops the rank-3 character variety dimension from `2` to `0` (rigid).
-/

/-- A 3rd-order linear Fuchsian ODE on `ℙ¹ \ {0, 1, ∞}`:
`y''' + (a0/z + a1/(z-1)) y'' + (b0/z² + b1/(z-1)² + b2/(z(z-1))) y'`
`+ (c0/z³ + c1/(z-1)³ + c2/(z²(z-1)) + c3/(z(z-1)²)) y = 0`. -/
structure Fuchsian3 (K : Type*) where
  a0 : K
  a1 : K
  b0 : K
  b1 : K
  b2 : K
  c0 : K
  c1 : K
  c2 : K
  c3 : K

/-- First elementary symmetric polynomial of 3 exponents. -/
def sym1 {K : Type*} [CommRing K] (x : Fin 3 → K) : K :=
  x 0 + x 1 + x 2

/-- Second elementary symmetric polynomial of 3 exponents. -/
def sym2 {K : Type*} [CommRing K] (x : Fin 3 → K) : K :=
  x 0 * x 1 + x 1 * x 2 + x 2 * x 0

/-- Third elementary symmetric polynomial of 3 exponents. -/
def sym3 {K : Type*} [CommRing K] (x : Fin 3 → K) : K :=
  x 0 * x 1 * x 2

/-- Monic cubic polynomial with roots `x 0, x 1, x 2`. -/
def rootPoly {K : Type*} [CommRing K] (x : Fin 3 → K) (r : K) : K :=
  (r - x 0) * (r - x 1) * (r - x 2)

/-- Indicial polynomial at `z = 0`. -/
def indicial0 {K : Type*} [CommRing K] (E : Fuchsian3 K) (r : K) : K :=
  r * (r - 1) * (r - 2) + E.a0 * r * (r - 1) + E.b0 * r + E.c0

/-- Indicial polynomial at `z = 1`. -/
def indicial1 {K : Type*} [CommRing K] (E : Fuchsian3 K) (r : K) : K :=
  r * (r - 1) * (r - 2) + E.a1 * r * (r - 1) + E.b1 * r + E.c1

/-- Indicial polynomial at `z = ∞` (in the local coordinate `t = 1/z`). -/
def indicialInf {K : Type*} [CommRing K] (E : Fuchsian3 K) (r : K) : K :=
  r * (r + 1) * (r + 2) - (E.a0 + E.a1) * r * (r + 1) +
    (E.b0 + E.b1 + E.b2) * r - (E.c0 + E.c1 + E.c2 + E.c3)

/-- Predicate that `E` has prescribed Riemann exponents `α, β, γ` at `0, 1, ∞`. -/
def HasExponents {K : Type*} [CommRing K] (E : Fuchsian3 K) (α β γ : Fin 3 → K) : Prop :=
  (∀ r : K, indicial0 E r = rootPoly α r) ∧
  (∀ r : K, indicial1 E r = rootPoly β r) ∧
  (∀ r : K, indicialInf E r = rootPoly γ r)

/-- Explicit 1-parameter family of 3rd-order Fuchsian ODEs with exponents `α, β, γ`
and accessory parameter `lam = c₂`. -/
def fuchsianFromExponents {K : Type*} [CommRing K]
    (α β γ : Fin 3 → K) (lam : K) : Fuchsian3 K where
  a0 := 3 - sym1 α
  a1 := 3 - sym1 β
  b0 := sym2 α - sym1 α + 1
  b1 := sym2 β - sym1 β + 1
  b2 := sym2 γ - sym2 α - sym2 β + 2
  c0 := -sym3 α
  c1 := -sym3 β
  c2 := lam
  c3 := sym3 α + sym3 β + sym3 γ - lam

/-- Degree-0 Euler-operator polynomial `P₀(r) = I₀(r)` in `z³(1-z)³ L(z^r)`. -/
def polyP0 {K : Type*} [CommRing K] (E : Fuchsian3 K) (r : K) : K :=
  indicial0 E r

/-- Degree-1 Euler-operator polynomial `P₁(r)` in `z³(1-z)³ L(z^r)`. -/
def polyP1 {K : Type*} [CommRing K] (E : Fuchsian3 K) (r : K) : K :=
  -(3 * r * (r - 1) * (r - 2) + (3 * E.a0 + E.a1) * r * (r - 1) +
    (3 * E.b0 + E.b2) * r + (3 * E.c0 + E.c2))

/-- Degree-2 Euler-operator polynomial `P₂(r)` in `z³(1-z)³ L(z^r)`. -/
def polyP2 {K : Type*} [CommRing K] (E : Fuchsian3 K) (r : K) : K :=
  3 * r * (r - 1) * (r - 2) + (3 * E.a0 + 2 * E.a1) * r * (r - 1) +
    (3 * E.b0 + E.b1 + 2 * E.b2) * r + (3 * E.c0 + 2 * E.c2 + E.c3)

/-- Degree-3 Euler-operator polynomial `P₃(r)` in `z³(1-z)³ L(z^r)`. -/
def polyP3 {K : Type*} [CommRing K] (E : Fuchsian3 K) (r : K) : K :=
  -(r * (r - 1) * (r - 2) + (E.a0 + E.a1) * r * (r - 1) +
    (E.b0 + E.b1 + E.b2) * r + (E.c0 + E.c1 + E.c2 + E.c3))

/-- The `m`-th Frobenius recurrence residual for `y(z) = z^α ∑ u_m z^m`. -/
def frobeniusResidual {K : Type*} [CommRing K]
    (E : Fuchsian3 K) (α : K) (u : ℕ → K) : ℕ → K
  | 0 => polyP0 E α * u 0
  | 1 => polyP0 E (α + 1) * u 1 + polyP1 E α * u 0
  | 2 => polyP0 E (α + 2) * u 2 + polyP1 E (α + 1) * u 1 + polyP2 E α * u 0
  | m + 3 =>
    polyP0 E (α + (m + 3 : ℕ)) * u (m + 3) +
    polyP1 E (α + (m + 2 : ℕ)) * u (m + 2) +
    polyP2 E (α + (m + 1 : ℕ)) * u (m + 1) +
    polyP3 E (α + (m : ℕ)) * u m

/-- Sliding window `(u_m, u_{m+1}, u_{m+2})` computing the Frobenius series by 4-term recurrence. -/
def frobeniusStep {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) : ℕ → K × K × K
  | 0 =>
    let u0 : K := 1
    let u1 : K := -(polyP1 E α * u0) / polyP0 E (α + 1)
    let u2 : K := -(polyP1 E (α + 1) * u1 + polyP2 E α * u0) / polyP0 E (α + 2)
    (u0, u1, u2)
  | m + 1 =>
    let (um, um1, um2) := frobeniusStep E α m
    let um3 : K :=
      -(polyP1 E (α + (m + 2 : ℕ)) * um2 +
        polyP2 E (α + (m + 1 : ℕ)) * um1 +
        polyP3 E (α + (m : ℕ)) * um) / polyP0 E (α + (m + 3 : ℕ))
    (um1, um2, um3)

/-- Explicit formal Frobenius power-series coefficients `u_m` for `z^α ∑ u_m z^m`. -/
def frobeniusSeries {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) (m : ℕ) : K :=
  (frobeniusStep E α m).1

/-- Total number of coefficients `∑_{k=1}^n (k + 1)` in an `n`-th order Fuchsian ODE
on `ℙ¹ \ {0, 1, ∞}`. -/
def odeParamCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => odeParamCount n + (n + 2)

/-- Dimension of the `GL_n` character variety for 3 regular semisimple conjugacy classes
on `ℙ¹ \ {0, 1, ∞}`: `3(n² - n) - 2(n² - 1)`. -/
def charVarDim (n : ℕ) : ℤ :=
  3 * ((n : ℤ) ^ 2 - (n : ℤ)) - 2 * ((n : ℤ) ^ 2 - 1)

/-- Main theorem for MO 280608:
1. Fuchs relation & exact 1-parameter accessory classification of 3rd-order Fuchsian ODEs.
2. Operator identity `P₃(r) = I_∞(-r)` and unique 4-term Frobenius recurrence for each `λ`.
3. Non-uniqueness for `n = 3`: distinct accessory parameters `λ₁ ≠ λ₂` give distinct
   Frobenius solutions with the exact same generic exponents at `0, 1, ∞`.
4. Parameter-count and rigidity explanation for `n = 1, 2` vs `n = 3` and `₃F₂`. -/
theorem main :
    (∀ {K : Type*} [Field K] [CharZero K] (E : Fuchsian3 K) (α β γ : Fin 3 → K),
      HasExponents E α β γ ↔
        sym1 α + sym1 β + sym1 γ = 3 ∧ E = fuchsianFromExponents α β γ E.c2) ∧
    (∀ {K : Type*} [Field K] (E : Fuchsian3 K) (r : K),
      polyP3 E r = indicialInf E (-r)) ∧
    (∀ {K : Type*} [Field K] (E : Fuchsian3 K) (α : K),
      indicial0 E α = 0 →
      (∀ m : ℕ, 1 ≤ m → indicial0 E (α + (m : K)) ≠ 0) →
      frobeniusSeries E α 0 = 1 ∧
      (∀ m : ℕ, frobeniusResidual E α (frobeniusSeries E α) m = 0) ∧
      (∀ v : ℕ → K, v 0 = 1 → (∀ m : ℕ, frobeniusResidual E α v m = 0) →
        v = frobeniusSeries E α)) ∧
    (∀ {K : Type*} [Field K] (α β γ : Fin 3 → K) (lam₁ lam₂ : K),
      sym1 α + sym1 β + sym1 γ = 3 →
      (∀ m : ℕ, 1 ≤ m → rootPoly α (α 0 + (m : K)) ≠ 0) →
      lam₁ ≠ lam₂ →
      let E₁ := fuchsianFromExponents α β γ lam₁
      let E₂ := fuchsianFromExponents α β γ lam₂
      HasExponents E₁ α β γ ∧ HasExponents E₂ α β γ ∧
      frobeniusSeries E₁ (α 0) 1 - frobeniusSeries E₂ (α 0) 1 =
        (lam₁ - lam₂) / rootPoly α (α 0 + 1) ∧
      frobeniusSeries E₁ (α 0) ≠ frobeniusSeries E₂ (α 0)) ∧
    ((∀ n : ℕ, 1 ≤ n →
        2 * odeParamCount n = 2 * (3 * n - 1) + (n - 1) * (n - 2)) ∧
      (∀ n : ℕ, 1 ≤ n → charVarDim n = ((n : ℤ) - 1) * ((n : ℤ) - 2)) ∧
      (∀ n : ℕ, 1 ≤ n → (charVarDim n = 0 ↔ n = 1 ∨ n = 2)) ∧
      charVarDim 3 = 2 ∧
      (2 * ((3 : ℤ) ^ 2 - 3) + 4 - 2 * ((3 : ℤ) ^ 2 - 1) = 0)) := by
  sorry

end OMA.S_mo_280608
