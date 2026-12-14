import Mathlib.Init

namespace OMA.S_mo_482516

/-- Integer polynomials represented by their coefficient sequence `k ↦ c_k`. -/
abbrev Poly := Nat → Int

/-- Finite sum `∑_{i = 0}^{m - 1} h i`. -/
def sumRange (m : Nat) (h : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k h + h k

/-- Pointwise polynomial addition. -/
def polyAdd (p q : Poly) : Poly := fun k => p k + q k

/-- Pointwise polynomial subtraction. -/
def polySub (p q : Poly) : Poly := fun k => p k - q k

/-- Scalar multiplication `c · p(x)`. -/
def polyScale (c : Int) (p : Poly) : Poly := fun k => c * p k

/-- Constant polynomial `c`. -/
def polyConst (c : Int) : Poly := fun k => if k = 0 then c else 0

/-- Monomial `x^d`. -/
def polyMonomial (d : Nat) : Poly := fun k => if k = d then 1 else 0

/-- Multiplication by `x`. -/
def polyMulX (p : Poly) : Poly := fun k => if k = 0 then 0 else p (k - 1)

/-- Cauchy polynomial product `(p * q)(x)`. -/
def polyMul (p q : Poly) : Poly :=
  fun k => sumRange (k + 1) (fun i => p i * q (k - i))

/-- Formal derivative `p'(x)` with `(p')_k = (k + 1) · p_{k+1}`. -/
def polyDeriv (p : Poly) : Poly :=
  fun k => ((k + 1 : Nat) : Int) * p (k + 1)

/-- Degree bound `deg(p) ≤ d`, i.e., all coefficients above degree `d` vanish. -/
def degLe (p : Poly) (d : Nat) : Prop :=
  ∀ k : Nat, d < k → p k = 0

/-- General second-order Sturm–Liouville differential operator
`L_{σ, τ}(p) = σ(x) p''(x) + τ(x) p'(x)`. -/
def slOp (σ τ p : Poly) : Poly :=
  polyAdd (polyMul σ (polyDeriv (polyDeriv p))) (polyMul τ (polyDeriv p))

/-- Formal power series `∑_{n ≥ 0} A_n(x) t^n` with polynomial coefficients. -/
abbrev FPS := Nat → Poly

/-- Formal power series Cauchy product `(A * B)_n = ∑_{j = 0}^n A_j · B_{n - j}`. -/
def fpsMul (A B : FPS) : FPS :=
  fun n k => sumRange (n + 1) (fun j => polyMul (A j) (B (n - j)) k)

/-- Probabilists' Hermite polynomials `He_n(x)`:
`He_0 = 1`, `He_1 = x`, `He_{n+2} = x He_{n+1} - (n + 1) He_n`. -/
def hermite : Nat → Poly
  | 0 => polyConst 1
  | 1 => polyMonomial 1
  | n + 2 => polySub (polyMulX (hermite (n + 1))) (polyScale ((n + 1 : Nat) : Int) (hermite n))

/-- Chebyshev polynomials of the first kind `T_n(x)`:
`T_0 = 1`, `T_1 = x`, `T_{n+2} = 2x T_{n+1} - T_n`. -/
def chebT : Nat → Poly
  | 0 => polyConst 1
  | 1 => polyMonomial 1
  | n + 2 => polySub (polyScale 2 (polyMulX (chebT (n + 1)))) (chebT n)

/-- Chebyshev polynomials of the second kind `U_n(x)`:
`U_0 = 1`, `U_1 = 2x`, `U_{n+2} = 2x U_{n+1} - U_n`. -/
def chebU : Nat → Poly
  | 0 => polyConst 1
  | 1 => polyScale 2 (polyMonomial 1)
  | n + 2 => polySub (polyScale 2 (polyMulX (chebU (n + 1)))) (chebU n)

/-- Scaled integer Laguerre polynomials `L̃_n(x) = n! · L_n(x)`:
`L̃_0 = 1`, `L̃_1 = 1 - x`, `L̃_{n+2} = (2n + 3 - x) L̃_{n+1} - (n + 1)^2 L̃_n`. -/
def laguerreInt : Nat → Poly
  | 0 => polyConst 1
  | 1 => polySub (polyConst 1) (polyMonomial 1)
  | n + 2 =>
      polySub
        (polySub (polyScale ((2 * n + 3 : Nat) : Int) (laguerreInt (n + 1)))
                 (polyMulX (laguerreInt (n + 1))))
        (polyScale (((n + 1) * (n + 1) : Nat) : Int) (laguerreInt n))

/-- Quadratic denominator `Q(x, t) = 1 - 2x t + t^2` of the Chebyshev generating functions. -/
def chebDenom : FPS
  | 0 => polyConst 1
  | 1 => polyScale (-2) (polyMonomial 1)
  | 2 => polyConst 1
  | _ + 3 => polyConst 0

/-- Sturm–Liouville / Bochner foundation for why classical orthogonal polynomials have
simple closed-form generating functions:
1. Bochner degree-obstruction and universal eigenvalue theorem: if `L_{σ, τ}` preserves
   `deg ≤ 1` and `deg ≤ 2`, then necessarily `deg(τ) ≤ 1` and `deg(σ) ≤ 2`; moreover,
   for any `σ, τ` with `deg(σ) ≤ 2` and `deg(τ) ≤ 1`, `L_{σ, τ}` preserves `deg ≤ n` for
   all `n`, and the degree-`n` coefficient of `L_{σ, τ}(x^n)` is `n(n - 1) σ_2 + n τ_1`.
2. Hermite family: Appell lowering law `He'_{n+1} = (n + 1) He_n` (encoding the generating-
   function PDE `∂_x G = t G`) and Sturm–Liouville eigen-equation `He''_n - x He'_n = -n He_n`.
3. Chebyshev family: Sturm–Liouville eigen-equation `(1 - x^2) T''_n - x T'_n = -n^2 T_n`
   together with exact rational generating-function identities in the formal power series
   ring: `(1 - 2xt + t^2) · U(x, t) = 1` and `(1 - 2xt + t^2) · T(x, t) = 1 - xt`.
4. Laguerre family: Sheffer generating-function differential law
   `L̃'_{n+1} - (n + 1) L̃'_n = -(n + 1) L̃_n` (encoding `(1 - t) ∂_x G = -t G`) and
   Sturm–Liouville eigen-equation `x L̃''_n + (1 - x) L̃'_n = -n L̃_n`.
5. Concrete coefficient verification for `He_3`, `T_4`, `U_3`, and `L̃_3`. -/
theorem main :
    (∀ (σ τ : Poly),
      degLe (slOp σ τ (polyMonomial 1)) 1 →
      degLe (slOp σ τ (polyMonomial 2)) 2 →
      degLe τ 1 ∧ degLe σ 2)
    ∧ (∀ (σ τ : Poly) (n : Nat),
        degLe σ 2 → degLe τ 1 →
        degLe (slOp σ τ (polyMonomial n)) n ∧
        slOp σ τ (polyMonomial n) n =
          ((n : Int) * ((n : Int) - 1)) * σ 2 + (n : Int) * τ 1)
    ∧ (∀ (n k : Nat),
        polyDeriv (hermite (n + 1)) k = polyScale ((n + 1 : Nat) : Int) (hermite n) k ∧
        slOp (polyConst 1) (polyScale (-1) (polyMonomial 1)) (hermite n) k =
          polyScale (-(n : Int)) (hermite n) k)
    ∧ (∀ (n k : Nat),
        slOp (polySub (polyConst 1) (polyMonomial 2))
             (polyScale (-1) (polyMonomial 1)) (chebT n) k =
          polyScale (-((n : Int) * (n : Int))) (chebT n) k ∧
        fpsMul chebDenom chebU n k = (if n = 0 then polyConst 1 k else 0) ∧
        fpsMul chebDenom chebT n k =
          (if n = 0 then polyConst 1 k
           else if n = 1 then polyScale (-1) (polyMonomial 1) k
           else 0))
    ∧ (∀ (n k : Nat),
        polySub (polyDeriv (laguerreInt (n + 1)))
                (polyScale ((n + 1 : Nat) : Int) (polyDeriv (laguerreInt n))) k =
          polyScale (-((n + 1 : Nat) : Int)) (laguerreInt n) k ∧
        slOp (polyMonomial 1) (polySub (polyConst 1) (polyMonomial 1)) (laguerreInt n) k =
          polyScale (-(n : Int)) (laguerreInt n) k)
    ∧ (hermite 3 0 = 0 ∧ hermite 3 1 = -3 ∧ hermite 3 2 = 0 ∧ hermite 3 3 = 1 ∧
       chebT 4 0 = 1 ∧ chebT 4 1 = 0 ∧ chebT 4 2 = -8 ∧ chebT 4 3 = 0 ∧ chebT 4 4 = 8 ∧
       chebU 3 0 = 0 ∧ chebU 3 1 = -4 ∧ chebU 3 2 = 0 ∧ chebU 3 3 = 8 ∧
       laguerreInt 3 0 = 6 ∧ laguerreInt 3 1 = -18 ∧ laguerreInt 3 2 = 9 ∧ laguerreInt 3 3 = -1) := by
  sorry

end OMA.S_mo_482516
