import Mathlib

/-!
# Uniqueness of a SDE with non-negativity constraint

Joe asks whether any two real-valued Hölder solutions of exponent λ with the same
positive initial value, coefficients, and fixed driving path agree on all of [0,L].
https://mathoverflow.net/questions/280618

The opening specifies a fixed sample and the driving-path paragraph identifies its
regularity as Hölder of exponent H − ε for every ε > 0. We use precisely the
positive exponents below H and the usual normalization W(0) = 0 of fractional
Brownian motion. On the canonical continuous path space, an individual sample is
a continuous path starting at zero. The stated Hölder bounds specify the samples
under consideration. The exponent bounds follow the displayed summary, including
H ≤ ν ≤ 1.

The range 0 ≤ T ≤ L in the question gives the nonnegative time horizon.
The paths and coefficients use real time arguments to express the integrals.
All conditions and the equality use their restrictions to [0,L], the declared
domain for the coefficients and the λ-solutions. Coefficient measurability
is joint Borel measurability on the product of that time interval with ℝ.
The drift uses the Lebesgue interval integral.
The opening calls the other integral a Young integral, which we express as the
limit of tagged Riemann–Stieltjes sums as the mesh goes to zero. Repeated partition
points contribute zero and the integral on a singleton is zero. The running
supremum in the opening is the least upper bound of the negative parts, using
max (−z) 0, as required for the nonnegative reflected path.

Not stated here: the existence result cited as background and the question about
excluding a zero limsup in the proposed proof. The theorem states uniqueness.

Exact rational controls used W(t) = t at six times from 0 through 2. With ξ₀ = 1,
zero drift and σ = −2, the sums equal −2t and the reflected values agree with
max (1 − 2t) 0. With σ(t,x) = t, the errors from the exact integral t²/2
agree with the uniform-mesh formulas for left, midpoint, and right tags.
Both checks used partitions with 1, 2, and 16 subintervals.
-/

namespace OMA.S_mo_280618

open Set MeasureTheory

def HasYoungIntegral (f W : ℝ → ℝ) (t value : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (points tags : ℕ → ℝ),
    points 0 = 0 → points n = t →
    (∀ i < n, points i ≤ tags i ∧ tags i ≤ points (i + 1) ∧
      points (i + 1) - points i < δ) →
    |(∑ i ∈ Finset.range n, f (tags i) * (W (points (i + 1)) - W (points i))) -
      value| < ε

def IsCoefficient (L : ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : Set.Icc (0 : ℝ) L × ℝ => c p.1.val p.2) ∧
    ∃ M : ℝ, ∀ t ∈ Set.Icc 0 L, ∀ u : ℝ, |c t u| ≤ M

def IsSolution (L ξ₀ lam : ℝ) (b σ : ℝ → ℝ → ℝ) (W x : ℝ → ℝ) : Prop :=
  (∃ C : NNReal, HolderOnWith C (Real.toNNReal lam) x (Set.Icc 0 L)) ∧
    ∃ z noiseIntegral : ℝ → ℝ, ∀ t ∈ Set.Icc 0 L,
      HasYoungIntegral (fun s => σ s (x s)) W t (noiseIntegral t) ∧
      z t = ξ₀ + (∫ s in (0 : ℝ)..t, b s (x s)) + noiseIntegral t ∧
      IsLUB ((fun s => max (-(z s)) 0) '' Set.Icc 0 t) (x t - z t)

theorem main :
    ∀ (L ξ₀ K₀ ν H lam : ℝ) (b σ : ℝ → ℝ → ℝ) (W : ℝ → ℝ),
      0 ≤ L → 0 < ξ₀ → 0 < K₀ →
      1 / 2 < lam → lam < H → H ≤ ν → ν ≤ 1 →
      IsCoefficient L b → IsCoefficient L σ →
      (∀ t ∈ Set.Icc 0 L, ∀ u v : ℝ, |b t u - b t v| ≤ K₀ * |u - v|) →
      (∀ t ∈ Set.Icc 0 L, ∀ u v : ℝ, |σ t u - σ t v| ≤ K₀ * |u - v|) →
      (∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, ∀ u : ℝ,
        |σ t u - σ s u| ≤ K₀ * |t - s| ^ ν) →
      W 0 = 0 →
      (∀ α : ℝ, 0 < α → α < H →
        ∃ C : NNReal, HolderOnWith C (Real.toNNReal α) W (Set.Icc 0 L)) →
      ∀ x₁ x₂ : ℝ → ℝ, IsSolution L ξ₀ lam b σ W x₁ → IsSolution L ξ₀ lam b σ W x₂ →
        Set.EqOn x₁ x₂ (Set.Icc 0 L) := by
  sorry

end OMA.S_mo_280618
