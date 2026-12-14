import Mathlib

/-!
# Approximate unit of specific form in a crossed product by ℝ

Source: https://mathoverflow.net/questions/272917
Credit: @bufoproover

This is Lemma 6.5 of Rokhlin dimension for flows. Let A be a σ-unital complex
C⋆-algebra, not necessarily unital, with a point-norm continuous flow α of the
additive group ℝ. Then the crossed product A ⋊α ℝ is σ-unital. There exist a
countable approximate unit g of C⋆(ℝ), whose terms come from integrable
convolution functions with compactly supported Fourier transforms, and a
countable approximately α-invariant approximate unit a of A, such that the
commutators of a j and g j tend to zero in multiplier norm.

Approximate units are two-sided approximate units of positive contractions,
and σ-unital means there is such a sequence. Approximate invariance means that
α t (a j) − a j tends to zero uniformly for t in each compact subset of ℝ.
Sequences are indexed by ℕ starting at zero, and every sequence limit is at
infinity, correcting the limit at zero in the post.

The full crossed product is presented in any concrete realization obtained by
taking the norm closure of the integrated compactly supported continuous
A-valued functions in a nondegenerate covariant representation realizing the
full norm. The norm comparison can use Hilbert spaces in the universe of A:
cyclic subrepresentations of the integrated representations suffice to test
the full norm. The canonical multiplier images of a j and g j are represented
by π (a j) and the integrated operator of g j against U, respectively, so the
commutator norm is the operator norm in this realization. Integration uses
Lebesgue measure. The Fourier transform identifies C⋆(ℝ) with C₀(ℝ, ℂ), with
positivity and the approximate unit condition taken in this algebra, not in
the time-domain representatives.
-/

namespace OMA.S_mo_272917

open Filter MeasureTheory
open scoped Topology FourierTransform

def IsSequentialApproximateUnit {D : Type*} [TopologicalSpace D] [Mul D]
    [Star D] [Norm D] (e : ℕ → D) : Prop :=
  (Filter.map e atTop).IsApproximateUnit ∧
    ∀ j, ‖e j‖ ≤ 1 ∧ ∃ d : D, e j = star d * d

def IsFlow {A : Type*} [NonUnitalCStarAlgebra A]
    (α : ℝ → (A →⋆ₙₐ[ℂ] A)) : Prop :=
  (∀ a, α 0 a = a) ∧
  (∀ s t a, α (s + t) a = α s (α t a)) ∧
  (∀ a, Continuous (fun t => α t a))

def IsCovariant {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (α : ℝ → (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (U : ℝ → (H →L[ℂ] H)) : Prop :=
  Dense (↑(Submodule.span ℂ {x : H | ∃ (a : A) (y : H), π a y = x}) : Set H) ∧
  (∀ t, U t ∈ unitary (H →L[ℂ] H)) ∧
  U 0 = 1 ∧
  (∀ s t, U (s + t) = U s * U t) ∧
  (∀ x : H, Continuous (fun t => U t x)) ∧
  (∀ t a, U t * π a * star (U t) = π (α t a))

def IsIntegratedOperator {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : ℝ → (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, T x = ∫ t : ℝ, F t x

def IsFullCrossedProduct.{u, v} {A : Type u} {H : Type v}
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (α : ℝ → (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (U : ℝ → (H →L[ℂ] H))
    (B : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  IsCovariant α π U ∧
  (B : Set (H →L[ℂ] H)) =
    closure {T | ∃ f : CompactlySupportedContinuousMap ℝ A,
      IsIntegratedOperator (fun t => π (f t) * U t) T} ∧
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : ℝ → (K →L[ℂ] K)),
    IsCovariant α ρ V →
    ∀ (f : CompactlySupportedContinuousMap ℝ A) (T : H →L[ℂ] H) (S : K →L[ℂ] K),
      IsIntegratedOperator (fun t => π (f t) * U t) T →
      IsIntegratedOperator (fun t => ρ (f t) * V t) S →
      ‖S‖ ≤ ‖T‖

theorem main :
    ∀ (A : Type*) [NonUnitalCStarAlgebra A]
      (α : ℝ → (A →⋆ₙₐ[ℂ] A)),
      IsFlow α →
      (∃ e : ℕ → A, IsSequentialApproximateUnit e) →
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (U : ℝ → (H →L[ℂ] H))
        (B : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)),
        IsFullCrossedProduct α π U B →
        (∃ b : ℕ → ↥B, IsSequentialApproximateUnit b) ∧
        ∃ (a : ℕ → A) (g : ℕ → ℝ → ℂ)
          (G : ℕ → ZeroAtInftyContinuousMap ℝ ℂ) (T : ℕ → (H →L[ℂ] H)),
          IsSequentialApproximateUnit a ∧
          IsSequentialApproximateUnit G ∧
          (∀ C : Set ℝ, IsCompact C →
            TendstoUniformlyOn (fun j t => α t (a j) - a j)
              (fun _ => (0 : A)) atTop C) ∧
          (∀ j, Integrable (g j) ∧
            (∀ ξ : ℝ, G j ξ = FourierTransform.fourier (g j) ξ) ∧
            HasCompactSupport (fun ξ => G j ξ) ∧
            IsIntegratedOperator (fun t => g j t • U t) (T j)) ∧
          Tendsto (fun j => ‖π (a j) * T j - T j * π (a j)‖)
            atTop (𝓝 (0 : ℝ)) := by
  sorry

end OMA.S_mo_272917
