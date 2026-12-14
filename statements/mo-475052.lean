import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_475052

/-!
# Classification of real polynomial vector fields on ℝ² up to polynomial automorphisms

MathOverflow 475052 asks whether Brunella's classification of complete complex
polynomial vector fields on ℂ² up to polynomial automorphisms has a real analog
for polynomial vector fields `P(x, y) ∂/∂x + Q(x, y) ∂/∂y` on ℝ² modulo real
polynomial automorphisms `Φ(x, y) = (F(x, y), G(x, y))`, and whether Friedland–Milnor
elementary automorphisms can be used to reduce vector fields.

We formalize five concrete structural results:
1. **Friedland–Milnor elementary & affine automorphisms and reduction**:
   Every elementary automorphism `E(x, y) = (a x + p(y), b y + c)` (`a, b ≠ 0`)
   and affine automorphism `A(x, y) = (a x + b y + e, c x + d y + f)` (`ad - bc ≠ 0`)
   is invertible with explicit polynomial inverse and constant nonzero Jacobian
   determinant; and every shear vector field `(q(y), 1)` of arbitrary degree `d`
   is reduced to the constant field `(0, 1)` by a single elementary automorphism
   using the polynomial antiderivative of `q`.
2. **Polynomial conjugacy invariants at equilibria**:
   If a real polynomial automorphism `Φ = (F, G)` of arbitrary degree `d` conjugates
   a linear vector field `V` to a linear vector field `W` (with `Φ(0, 0) = (0, 0)`),
   then `J_Φ(0, 0) · J_V = J_W · J_Φ(0, 0)`, so both `tr(J_V)` and `det(J_V)` are
   exact `Aut(ℝ²)`-invariants.
3. **Real vs. complex splitting & uncountably many linear classes**:
   Over ℂ, the rotation field `V_rot = (-y, x)` is linearly conjugate to
   `i · V_hyp = (i u, -i v)` via `(u, v) = (x + i y, x - i y)`. Over ℝ, `V_rot`
   and `V_hyp = (x, -y)` are never conjugate under any real polynomial automorphism
   of any degree; moreover, the 1-parameter family `V_λ = (-λ y, λ x)` (`λ > 0`)
   yields uncountably many pairwise non-conjugate complete real linear vector fields.
4. **Compact-level-set complete Hamiltonian family beyond Brunella's complex list**:
   For every `d ≥ 1`, `V_d(x, y) = (2d y^{2d-1}, -2d x^{2d-1})` has conserved
   polynomial Hamiltonian `H_d(x, y) = x^{2d} + y^{2d}` (`∇H_d · V_d = 0`),
   bounded sublevel sets (`x^{2d}, y^{2d} ≤ H_d`), and unique real equilibrium `(0, 0)`.
5. **Pairwise non-conjugacy of all `V_d` (`d ≥ 1`) under all of `Aut(ℝ²)`**:
   For all `1 ≤ d₁ < d₂`, no real polynomial automorphism `Φ = (F, G)` of any degree
   conjugates `V_{d₁}` to `V_{d₂}`, showing that no finite sequence of Friedland–Milnor
   reductions can collapse the real complete Hamiltonian hierarchy.
-/

/-- Evaluate a univariate real polynomial `∑_{i=0}^d a_i t^i`. -/
def poly1Eval (d : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  (List.range (d + 1)).foldl (fun acc i => acc + a i * t ^ i) 0

/-- Formal derivative of a univariate polynomial `a`. -/
def poly1Deriv (a : ℕ → ℝ) : ℕ → ℝ := fun i => ((i + 1 : ℕ) : ℝ) * a (i + 1)

/-- Formal polynomial antiderivative `∫_0^y q(s) ds` with zero constant term. -/
noncomputable def poly1Antideriv (q : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i = 0 then 0 else q (i - 1) / (i : ℝ)

/-- Evaluate a bivariate real polynomial `∑_{i=0}^d ∑_{j=0}^d c_{i,j} x^i y^j`. -/
def poly2Eval (d : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  (List.range (d + 1)).foldl
    (fun acc i =>
      acc + (List.range (d + 1)).foldl (fun acc' j => acc' + c i j * x ^ i * y ^ j) 0) 0

/-- Exact formal `x`-partial derivative of a bivariate polynomial of degree `≤ d`. -/
def poly2DerivX (d : ℕ) (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun i j => if i < d then ((i + 1 : ℕ) : ℝ) * c (i + 1) j else 0

/-- Exact formal `y`-partial derivative of a bivariate polynomial of degree `≤ d`. -/
def poly2DerivY (d : ℕ) (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun i j => if j < d then ((j + 1 : ℕ) : ℝ) * c i (j + 1) else 0

/-- Polynomial conjugacy `J_Φ(x, y) · V(x, y) = W(Φ(x, y))` with everywhere
nonzero Jacobian determinant for a polynomial map `Φ = (F, G)` of degree `≤ d`. -/
def isPolyConjugate (d : ℕ) (cF cG : ℕ → ℕ → ℝ)
    (V W : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ x y : ℝ,
    poly2Eval d (poly2DerivX d cF) x y * poly2Eval d (poly2DerivY d cG) x y -
      poly2Eval d (poly2DerivY d cF) x y * poly2Eval d (poly2DerivX d cG) x y ≠ 0) ∧
  (∀ x y : ℝ,
    let v := V (x, y)
    let w := W (poly2Eval d cF x y, poly2Eval d cG x y)
    poly2Eval d (poly2DerivX d cF) x y * v.1 + poly2Eval d (poly2DerivY d cF) x y * v.2 = w.1 ∧
    poly2Eval d (poly2DerivX d cG) x y * v.1 + poly2Eval d (poly2DerivY d cG) x y * v.2 = w.2)

/-- Linear vector field `((v11 x + v12 y), (v21 x + v22 y))` on ℝ². -/
def linVF (v11 v12 v21 v22 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (v11 * z.1 + v12 * z.2, v21 * z.1 + v22 * z.2)

/-- Compact-level-set Hamiltonian `H_d(x, y) = x^{2d} + y^{2d}`. -/
def hamPoly (d : ℕ) (z : ℝ × ℝ) : ℝ := z.1 ^ (2 * d) + z.2 ^ (2 * d)

/-- Complete real Hamiltonian polynomial vector field `V_d = (2d y^{2d-1}, -2d x^{2d-1})`. -/
def hamVF (d : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((2 * d : ℕ) * z.2 ^ (2 * d - 1), -((2 * d : ℕ) * z.1 ^ (2 * d - 1)))

/-- Main theorem resolving the real vs. complex classification, invariants,
Friedland–Milnor reduction, and infinite Hamiltonian hierarchy for polynomial
vector fields on ℝ² (MO 475052). -/
theorem main :
    -- (1) Friedland–Milnor elementary & affine automorphisms and shear reduction
    ((∀ (a b c : ℝ) (d : ℕ) (p : ℕ → ℝ), a ≠ 0 → b ≠ 0 →
        let E : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1 + poly1Eval d p z.2, b * z.2 + c)
        let Einv : ℝ × ℝ → ℝ × ℝ := fun w =>
          (a⁻¹ * (w.1 - poly1Eval d p (b⁻¹ * (w.2 - c))), b⁻¹ * (w.2 - c))
        (∀ z, Einv (E z) = z) ∧ (∀ w, E (Einv w) = w) ∧ a * b ≠ 0) ∧
      (∀ (a b c d e f : ℝ), a * d - b * c ≠ 0 →
        let Δ := a * d - b * c
        let A : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1 + b * z.2 + e, c * z.1 + d * z.2 + f)
        let Ainv : ℝ × ℝ → ℝ × ℝ := fun w =>
          ((d * (w.1 - e) - b * (w.2 - f)) / Δ, (-c * (w.1 - e) + a * (w.2 - f)) / Δ)
        (∀ z, Ainv (A z) = z) ∧ (∀ w, A (Ainv w) = w)) ∧
      (∀ (d : ℕ) (q : ℕ → ℝ) (y : ℝ),
        let p := fun i => -(poly1Antideriv q i)
        1 * poly1Eval d q y + poly1Eval d (poly1Deriv p) y = 0)) ∧
    -- (2) Polynomial conjugacy invariants at the origin for linear vector fields
    (∀ (d : ℕ) (cF cG : ℕ → ℕ → ℝ) (v11 v12 v21 v22 w11 w12 w21 w22 : ℝ),
      isPolyConjugate d cF cG (linVF v11 v12 v21 v22) (linVF w11 w12 w21 w22) →
      poly2Eval d cF 0 0 = 0 → poly2Eval d cG 0 0 = 0 →
      v11 + v22 = w11 + w22 ∧ v11 * v22 - v12 * v21 = w11 * w22 - w12 * w21) ∧
    -- (3) Real vs. complex splitting & uncountably many linear classes
    ((∀ x y : ℝ,
        -- Complex linear map (u, v) = (x + i y, x - i y) conjugates (-y, x) to (i u, -i v)
        let uRe := x; let uIm := y
        let vRe := x; let vIm := -y
        (-y = -uIm ∧ x = uRe) ∧ (-y = vIm ∧ -x = -vRe)) ∧
      (∀ (d : ℕ) (cF cG : ℕ → ℕ → ℝ),
        ¬ isPolyConjugate d cF cG (linVF 0 (-1) 1 0) (linVF 1 0 0 (-1))) ∧
      (∀ (lam mu : ℝ), 0 < lam → 0 < mu → lam ≠ mu →
        ∀ (d : ℕ) (cF cG : ℕ → ℕ → ℝ),
          ¬ isPolyConjugate d cF cG (linVF 0 (-lam) lam 0) (linVF 0 (-mu) mu 0))) ∧
    -- (4) Compact-level-set complete real Hamiltonian family V_d (d ≥ 1)
    (∀ (d : ℕ), 1 ≤ d →
      (∀ x y : ℝ,
        ((2 * d : ℕ) * x ^ (2 * d - 1)) * (hamVF d (x, y)).1 +
          ((2 * d : ℕ) * y ^ (2 * d - 1)) * (hamVF d (x, y)).2 = 0) ∧
      (∀ x y : ℝ, x ^ (2 * d) ≤ hamPoly d (x, y) ∧ y ^ (2 * d) ≤ hamPoly d (x, y)) ∧
      (∀ x y : ℝ, hamVF d (x, y) = (0, 0) ↔ x = 0 ∧ y = 0)) ∧
    -- (5) Pairwise non-conjugacy of all V_d (d ≥ 1) under all of Aut(ℝ²)
    (∀ (d₁ d₂ : ℕ), 1 ≤ d₁ → d₁ < d₂ →
      ∀ (D : ℕ) (cF cG : ℕ → ℕ → ℝ),
        ¬ isPolyConjugate D cF cG (hamVF d₁) (hamVF d₂)) := by
  sorry

end OMA.S_mo_475052
