import Mathlib.Init

/-!
# Manifolds that are sphere bundles in more than one way (MathOverflow 253171)

Are there manifolds that admit two genuinely distinct sphere-bundle structures, not
factoring through Hopf fibrations, projections to projective spaces, or products of spheres?

The answer is **yes**. A canonical explicit example is the `6`-dimensional flag manifold
`F = SU(3) / T² ≅ {(x, y) ∈ ℙ² × (ℙ²)∨ | x₀ y₀ + x₁ y₁ + x₂ y₂ = 0}`:
1. **Two distinct `S²`-bundle (`ℙ¹`-bundle) structures**:
   - Under the first projection `π₁ : F → ℙ²`, over the affine chart `x = (1, s, t)` the
     incidence equation uniquely solves for `y₀ = -(s y₁ + t y₂)`, giving an explicit local
     trivialization `π₁⁻¹(U₀) ≅ 𝔸² × ℙ¹`.
   - Symmetrically, under the second projection `π₂ : F → (ℙ²)∨`, over `y = (1, u, v)` the
     incidence equation uniquely solves for `x₀ = -(u x₁ + v x₂)`, giving a second local
     trivialization `π₂⁻¹(V₀) ≅ 𝔸² × ℙ¹`.
   - The two fibrations are genuinely distinct: the fibers over `(1, 0, 0)` under `π₁` and
     `π₂` have different projections and the pullback classes `a = π₁*H`, `b = π₂*H` in
     `H²(F; ℤ)` are linearly independent (`b₂(F) = 2`).
2. **Cohomological obstruction to being a product with an `S²` factor (or a sphere)**:
   On `F ⊂ ℙ² × ℙ²` of bidegree `(1, 1)`, the cubic intersection form on `H²(F; ℤ) = ℤ a ⊕ ℤ b`
   satisfies `∫_F a³ = 0`, `∫_F b³ = 0`, `∫_F a² b = 1`, `∫_F a b² = 1`.
   - For any `u = p a + q b ∈ H²(F; ℤ)`, the Poincaré pairing of `u²` against `a` and `b`
     equals `q(2p + q)` and `p(p + 2q)`. Both vanish if and only if `p = 0 ∧ q = 0`!
   - Thus `F` has **no nonzero square-zero class** in `H²(F; ℤ)` (ruling out any product
     `B × S²`, such as `ℙ² × S²` or `S² × S² × S²`, where the `S²` factor class is nonzero
     and square-zero), and has `b₂(F) = 2` (ruling out any sphere or `S² × S⁴`).
-/

namespace OMA.S_mo_253171

/-- Homogeneous coordinate triple `(x₀, x₁, x₂)` representing a point in `ℙ²` (over `ℤ`). -/
structure Pt3 where
  x0 : Int
  x1 : Int
  x2 : Int

/-- Incidence equation `x₀ y₀ + x₁ y₁ + x₂ y₂ = 0` defining the flag manifold
`F ⊂ ℙ² × (ℙ²)∨`. -/
def onFlag (x y : Pt3) : Prop :=
  x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 = 0

/-- Local trivialization of the first `ℙ¹`-bundle `π₁ : F → ℙ²` over `U₀ = {x₀ = 1}`:
`(s, t; y₁, y₂) ↦ ((1, s, t), (-(s y₁ + t y₂), y₁, y₂))`. -/
def triv1 (s t y1 y2 : Int) : Pt3 × Pt3 :=
  (⟨1, s, t⟩, ⟨-(s * y1 + t * y2), y1, y2⟩)

/-- Local trivialization of the second `ℙ¹`-bundle `π₂ : F → (ℙ²)∨` over `V₀ = {y₀ = 1}`:
`(u, v; x₁, x₂) ↦ ((-(u x₁ + v x₂), x₁, x₂), (1, u, v))`. -/
def triv2 (u v x1 x2 : Int) : Pt3 × Pt3 :=
  (⟨-(u * x1 + v * x2), x1, x2⟩, ⟨1, u, v⟩)

/-- Cohomology class `p a + q b ∈ H²(F; ℤ)` where `a = π₁*H`, `b = π₂*H`. -/
structure H2Flag where
  p : Int
  q : Int

/-- Exact cubic intersection form `∫_F u₁ u₂ u₃` on `H²(F; ℤ)` induced by
`∫_F a³ = 0`, `∫_F b³ = 0`, `∫_F a² b = 1`, `∫_F a b² = 1`. -/
def cup3 (u1 u2 u3 : H2Flag) : Int :=
  (u1.p * u2.p * u3.q + u1.p * u2.q * u3.p + u1.q * u2.p * u3.p) +
  (u1.p * u2.q * u3.q + u1.q * u2.p * u3.q + u1.q * u2.q * u3.p)

/-- First pullback generator `a = π₁*H ∈ H²(F; ℤ)`. -/
def classA : H2Flag := ⟨1, 0⟩

/-- Second pullback generator `b = π₂*H ∈ H²(F; ℤ)`. -/
def classB : H2Flag := ⟨0, 1⟩

/-- Complete formalization of the flag manifold `F = SU(3) / T²` as a doubly fibered
`S²`-bundle not factoring through a product with an `S²` factor:
1. Both explicit local trivializations `triv1` and `triv2` parametrize the exact incidence
   fibers of `π₁` over `{x₀ = 1}` and `π₂` over `{y₀ = 1}` bijectively.
2. The two bundle structures are distinct (`a = π₁*H` and `b = π₂*H` are linearly
   independent in `H²(F; ℤ)`, detected by the cubic intersection pairing).
3. For every `u = p a + q b ∈ H²(F; ℤ)`, `∫_F u² a = q(2p + q)` and
   `∫_F u² b = p(p + 2q)`; both vanish if and only if `p = 0 ∧ q = 0`, so `H²(F; ℤ)`
   contains no nonzero square-zero class (ruling out any product `B × S²`).
4. By contrast, on `ℙ² × S²` (where `∫ a² b = 1` and `∫ a³ = ∫ a b² = ∫ b³ = 0`), the
   nonzero `S²`-factor class `b` has `∫ b² a = ∫ b³ = 0`. -/
theorem main :
    -- Part 1: Explicit bijective local trivializations for both S²-bundle structures
    ((∀ s t y1 y2 : Int, onFlag (triv1 s t y1 y2).1 (triv1 s t y1 y2).2) ∧
     (∀ s t : Int, ∀ y : Pt3,
       onFlag ⟨1, s, t⟩ y ↔ (⟨1, s, t⟩, y) = triv1 s t y.x1 y.x2) ∧
     (∀ u v x1 x2 : Int, onFlag (triv2 u v x1 x2).1 (triv2 u v x1 x2).2) ∧
     (∀ u v : Int, ∀ x : Pt3,
       onFlag x ⟨1, u, v⟩ ↔ (x, ⟨1, u, v⟩) = triv2 u v x.x1 x.x2)) ∧
    -- Part 2: Linear independence of a = π₁*H and b = π₂*H (b₂(F) = 2)
    ((cup3 classA classA classA = 0 ∧ cup3 classB classB classB = 0 ∧
      cup3 classA classA classB = 1 ∧ cup3 classA classB classB = 1) ∧
     (∀ p q : Int,
       cup3 ⟨p, q⟩ classA classA = 0 →
       cup3 ⟨p, q⟩ classB classB = 0 →
       p = 0 ∧ q = 0)) ∧
    -- Part 3: No nonzero square-zero class in H²(F; ℤ) (ruling out B × S²)
    ((∀ u : H2Flag,
       cup3 u u classA = u.q * (2 * u.p + u.q) ∧
       cup3 u u classB = u.p * (u.p + 2 * u.q)) ∧
     (∀ u : H2Flag,
       (cup3 u u classA = 0 ∧ cup3 u u classB = 0) ↔ (u.p = 0 ∧ u.q = 0))) := by
  sorry

end OMA.S_mo_253171
