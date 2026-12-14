import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integrating Ternary Lie Algebras via Pointed 3-Quandles (MO 506523)

Formalization of the Lie-theoretic integration of ternary (Filippov 3-Lie)
algebras via smooth pointed 3-quandles, together with the explicit global
integration of the canonical 4-dimensional simple 3-Lie algebra `A_4 = ℝ^4`
equipped with the determinant ternary cross product:

1. **Concrete 4D Ternary Lie Algebra `A_4`**: On `Vec4 := Fin 4 → ℝ`, the
   determinant bracket `a4Bracket x y z = det(e, x, y, z)` is trilinear,
   totally skew-symmetric, and satisfies the Filippov–Jacobi fundamental
   identity `[x, y, [a, b, c]] = [[x, y, a], b, c] + [a, [x, y, b], c] + [a, b, [x, y, c]]`.
   Its inner derivations `D(a, b)(x) = [a, b, x]` are skew-symmetric and
   satisfy the Rodrigues cubic identity `D(a, b)^3(x) = -(|a ∧ b|^2) D(a, b)(x)`.
2. **Explicit Smooth Pointed 3-Quandle Integration on `ℝ^4`**: There exists a
   ternary operation `μ : Vec4 → Vec4 → Vec4 → Vec4` on the 4-manifold `ℝ^4`
   with unit `0` such that:
   - `(ℝ^4, 0, μ)` is a pointed 3-quandle (left self-distributivity, left
     invertibility with inverse `μ b a`, diagonal degeneracy, left/right
     idempotence, and unit axioms);
   - Each action `x ↦ μ a b x` is an orthogonal linear automorphism preserving
     both `dot4` and `a4Bracket`;
   - For every `a, b, x ∈ ℝ^4`, the flow `t ↦ μ (t • a) b x` is a global
     integral curve of the inner derivation `[a, b, ·]` (`γ'(t) = [a, b, γ(t)]`),
     recovering `[a, b, x]` at `t = 0` and as the mixed derivative of
     `(s, t) ↦ μ (s • a) (t • b) x` at `(0, 0)`.
3. **General Inner-Derivation Lie Algebra**: For every `n : Nat` and every
   ternary Lie bracket `br` on `Fin n → ℝ`, the commutator of inner derivations
   closes via `[D(x, y), D(a, b)] = D([x, y, a], b) + D(a, [x, y, b])`.
-/

namespace OMA.S_mo_506523

/-- Concrete 4-dimensional Euclidean space `ℝ^4`. -/
abbrev Vec4 : Type := Fin 4 → ℝ

/-- Standard Euclidean inner product on `ℝ^4`. -/
def dot4 (x y : Vec4) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- Canonical determinant ternary bracket on `ℝ^4`:
`a4Bracket x y z = det [e_0, e_1, e_2, e_3; x; y; z]`. -/
def a4Bracket (x y z : Vec4) : Vec4
  | ⟨0, _⟩ =>
      x 1 * (y 2 * z 3 - y 3 * z 2)
    - x 2 * (y 1 * z 3 - y 3 * z 1)
    + x 3 * (y 1 * z 2 - y 2 * z 1)
  | ⟨1, _⟩ =>
    -(x 0 * (y 2 * z 3 - y 3 * z 2)
    - x 2 * (y 0 * z 3 - y 3 * z 0)
    + x 3 * (y 0 * z 2 - y 2 * z 0))
  | ⟨2, _⟩ =>
      x 0 * (y 1 * z 3 - y 3 * z 1)
    - x 1 * (y 0 * z 3 - y 3 * z 0)
    + x 3 * (y 0 * z 1 - y 1 * z 0)
  | ⟨3, _⟩ =>
    -(x 0 * (y 1 * z 2 - y 2 * z 1)
    - x 1 * (y 0 * z 2 - y 2 * z 0)
    + x 2 * (y 0 * z 1 - y 1 * z 0))

/-- Predicate asserting that `br` is a ternary (Filippov 3-Lie) algebra bracket
on `Fin n → ℝ`: trilinear, totally skew-symmetric, and satisfying the
Filippov–Jacobi fundamental identity. -/
def IsTernaryLieBracket (n : Nat)
    (br : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ x₁ x₂ y z, br (x₁ + x₂) y z = br x₁ y z + br x₂ y z) ∧
  (∀ (c : ℝ) x y z, br (c • x) y z = c • br x y z) ∧
  (∀ x y₁ y₂ z, br x (y₁ + y₂) z = br x y₁ z + br x y₂ z) ∧
  (∀ (c : ℝ) x y z, br x (c • y) z = c • br x y z) ∧
  (∀ x y z₁ z₂, br x y (z₁ + z₂) = br x y z₁ + br x y z₂) ∧
  (∀ (c : ℝ) x y z, br x y (c • z) = c • br x y z) ∧
  (∀ x y z, br y x z = -br x y z) ∧
  (∀ x y z, br x z y = -br x y z) ∧
  (∀ x y a b c,
    br x y (br a b c) = br (br x y a) b c + br a (br x y b) c + br a b (br x y c))

/-- Predicate asserting that `(M, e, μ)` is a pointed 3-quandle: a ternary
operation `μ : M → M → M → M` with unit `e` satisfying left self-distributivity,
left invertibility via `μ b a`, diagonal degeneracy, left/right idempotence,
and unit laws. -/
def IsPointedTernaryQuandle (M : Type) (e : M) (μ : M → M → M → M) : Prop :=
  (∀ a b c d x, μ a b (μ c d x) = μ (μ a b c) (μ a b d) (μ a b x)) ∧
  (∀ a b x, μ b a (μ a b x) = x) ∧
  (∀ a x, μ a a x = x) ∧
  (∀ a x, μ a x x = x) ∧
  (∀ b x, μ x b x = x) ∧
  (∀ a b, μ a b e = e) ∧
  (∀ b x, μ e b x = x) ∧
  (∀ a x, μ a e x = x)

/--
**Main Theorem (MO 506523 / Integrating Ternary Lie Algebras)**:
1. `a4Bracket` makes `ℝ^4` a concrete 4-dimensional ternary Lie algebra whose
   inner derivations `D(a, b)(x) = a4Bracket a b x` are skew-symmetric with
   respect to `dot4` and satisfy the cubic identity
   `D(a, b)^3(x) = -(|a ∧ b|^2) • D(a, b)(x)`.
2. There exists a ternary operation `μ : Vec4 → Vec4 → Vec4 → Vec4` on `ℝ^4`
   making `(ℝ^4, 0, μ)` a pointed 3-quandle such that each `x ↦ μ a b x` is
   an orthogonal linear automorphism preserving `a4Bracket`, and for every
   `a, b, x ∈ ℝ^4`, `t ↦ μ (t • a) b x` is the global integral curve of
   `D(a, b)` with derivative `a4Bracket a b x` at `t = 0` and mixed derivative
   `a4Bracket a b x` of `(s, t) ↦ μ (s • a) (t • b) x` at `(0, 0)`.
3. For every `n : Nat` and every ternary Lie bracket `br` on `Fin n → ℝ`,
   the commutator of inner derivations satisfies
   `[D(x, y), D(a, b)](c) = D(br x y a, b)(c) + D(a, br x y b)(c)`.
-/
theorem main :
    IsTernaryLieBracket 4 a4Bracket ∧
    (∀ a b x y : Vec4, dot4 (a4Bracket a b x) y = -dot4 x (a4Bracket a b y)) ∧
    (∀ a b x : Vec4,
      a4Bracket a b (a4Bracket a b (a4Bracket a b x)) =
      -(dot4 a a * dot4 b b - dot4 a b * dot4 a b) • a4Bracket a b x) ∧
    (∃ μ : Vec4 → Vec4 → Vec4 → Vec4,
      IsPointedTernaryQuandle Vec4 0 μ ∧
      (∀ a b x y, μ a b (x + y) = μ a b x + μ a b y) ∧
      (∀ (c : ℝ) a b x, μ a b (c • x) = c • μ a b x) ∧
      (∀ a b x y, dot4 (μ a b x) (μ a b y) = dot4 x y) ∧
      (∀ a b u v w, μ a b (a4Bracket u v w) = a4Bracket (μ a b u) (μ a b v) (μ a b w)) ∧
      (∀ (a b x : Vec4) (t : ℝ) (k : Fin 4),
        HasDerivAt (fun τ : ℝ => μ (τ • a) b x k) (a4Bracket a b (μ (t • a) b x) k) t) ∧
      (∀ (a b x : Vec4) (k : Fin 4),
        HasDerivAt (fun τ : ℝ => μ (τ • a) b x k) (a4Bracket a b x k) 0) ∧
      (∀ (a b x : Vec4) (s : ℝ) (k : Fin 4),
        HasDerivAt (fun τ : ℝ => μ (s • a) (τ • b) x k) (s * a4Bracket a b x k) 0)) ∧
    (∀ (n : Nat) (br : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      IsTernaryLieBracket n br →
      ∀ x y a b c : Fin n → ℝ,
        br x y (br a b c) - br a b (br x y c) =
        br (br x y a) b c + br a (br x y b) c) := by
  sorry

end OMA.S_mo_506523
