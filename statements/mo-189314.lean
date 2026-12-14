import Mathlib

/-!
# Local fractional Sobolev inequality

Source: https://mathoverflow.net/questions/189314
Credit: @evnsnclr
-/

namespace OMA.S_mo_189314

open MeasureTheory
open scoped ENNReal ContDiff Topology

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev H (n : ℕ) := Lp ℂ 2 (volume : Measure (Rn n))

variable {n : ℕ}

def IsCutoff (χ : Rn n → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ᶠ x in 𝓝 (0 : Rn n), χ x = 1

/-- Action of χ (−Δ + Id) χ on a test function. -/
noncomputable def mTest (χ : Rn n → ℝ) (f : Rn n → ℂ) : Rn n → ℂ :=
  let g := fun x => (χ x : ℂ) * f x
  fun x => (χ x : ℂ) * (g x - Laplacian.laplacian g x)

/-- Graph of the closure in complex L² of the test function operator. -/
def mGraph (χ : Rn n → ℝ) : Set (H n × H n) :=
  closure {p | ∃ f : Rn n → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (⇑p.1 =ᵐ[volume] f) ∧ (⇑p.2 =ᵐ[volume] mTest χ f)}

/-- The relation w = M₀ᵏ v, including membership in the domain. -/
def powerGraph (χ : Rn n → ℝ) : ℕ → H n → H n → Prop
  | 0, v, w => v = w
  | k + 1, v, w => ∃ z, powerGraph χ k v z ∧ (z, w) ∈ mGraph χ

/-- Squared quadratic K-functional at √t for the seminorm ‖M₀ᵏ v‖. -/
noncomputable def kSq (χ : Rn n → ℝ) (k : ℕ) (u : H n) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (v : H n) (w : H n) (_ : powerGraph χ k v w), ENNReal.ofReal (‖u - v‖ ^ 2 + t * ‖w‖ ^ 2)

noncomputable def weightedIntegral (θ : ℝ) (F : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (t ^ (-θ - 1)) * F t

/-- Squared spectral norm ‖M₀ˢ u‖² for s > 0, infinite outside the power domain. -/
noncomputable def powerNormSq (χ : Rn n → ℝ) (s : ℝ) (u : H n) : ℝ≥0∞ :=
  let k := ⌊s⌋₊ + 1
  let θ := s / (k : ℝ)
  weightedIntegral θ (kSq χ k u) /
    weightedIntegral θ (fun t => ENNReal.ofReal (t / (1 + t)))

/--
[Local fractional Sobolev inequality](https://mathoverflow.net/questions/189314)
by LI Jialun.

For each dimension and cutoff, does one positive constant C give
‖M₀^(n/4 + ε) u‖₂ ≥ C ε^(-1/2) |u(0)| for every ε > 0 and every u
in the domain of that power?

The opening sentence about a smooth cutoff near 0 in ℝⁿ uses the usual
convention here of a positive integer n and a smooth compactly supported
function χ with values in [0,1] equal to 1 on a neighborhood of 0.
For the self-adjoint operator in L² in that sentence, we use Lebesgue
measure, complex scalars and the graph closure of χ (−Δ + Id) χ on
smooth compactly supported functions. This realization is canonical.
Indeed, for Df = (∇(χf), χf), the operator is the scalar block of the
square of the symmetric system with off-diagonal entries D and D*.
Its coefficients have compact support, so the bounded propagation speed
criterion of [Chernoff](https://doi.org/10.1016/0022-1236(73)90003-7) applies.

The second sentence specifies the nonnegative spectral power. We compute
its squared norm by the normalized
[quadratic K-method](https://arxiv.org/abs/1404.3599). For k = ⌊s⌋ + 1
and θ = s/k, the minimization at spectral value λ has multiplier
t a / (1 + t a), where a = λ^(2k). Integrating against t^(-θ-1) dt
and dividing by the same integral for a = 1 gives a^θ = λ^(2s)
by scaling, including zero by direct evaluation. Since 0 < θ < 1,
the denominator is positive and finite. Thus q < ⊤ expresses precisely
the domain condition for the norm in the display.

The display uses u(0), so u denotes an L² representative continuous at
0, making its value there independent of the choice of such a representative.
The single C preceding the quantifier over ε, and the following sentence
about the power of ε, give C independent of ε and u. It may depend on n and χ.

Numerical controls in dimension two used a unit mesh 3 × 3 Dirichlet grid
with the five-point Laplacian. The cutoff was 1 at the center, 1/2 on the
edges and 0 at the corners. For u equal to this cutoff with one corner
changed to 1, quadrature in log t and direct matrix diagonalization gave
norms agreeing within 10⁻¹⁶ at ε = 1/256, 1/16, 1/4, 1/2, 3/4 and 3/2.
In the continuum with χ = 1 on the unit disk, we took the radial bump
u(r) = exp(1 − 1/(1 − r²)) for r < 1 and zero elsewhere. Radial quadrature
gave 7.1544833 for both ⟨u,M₀u⟩ and ‖∇u‖₂² + ‖u‖₂².
-/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ χ : Rn n → ℝ, IsCutoff χ →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ (u : Rn n → ℂ) (hu : MemLp u 2 volume), ContinuousAt u 0 →
        let q := powerNormSq χ ((n : ℝ) / 4 + ε) (hu.toLp u)
        q < ⊤ → Real.sqrt q.toReal ≥ C * ε ^ (-(1 / 2 : ℝ)) * ‖u 0‖ := by
  sorry

end OMA.S_mo_189314
