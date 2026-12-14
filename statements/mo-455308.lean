import Mathlib

/-!
# Smooth Dirichlet solutions with time-dependent coefficients

Source: https://mathoverflow.net/questions/455308
Credit: @Eloitor

The question asks which additional conditions guarantee smoothness up to the
closed cylinder. We use the smooth-boundary, uniformly parabolic setting of
Ladyzhenskaya, Solonnikov and Ural'tseva, Linear and Quasi-linear Equations
of Parabolic Type, Ch. IV, §5, (5.3), (5.6)–(5.8) and Theorem 5.2, applied
at every order. The interval (0,1) in the question is included when n = 1.
All coefficients may vary with time. The compatibility conditions come from
differentiating the equation at time zero and imposing the Dirichlet data.
-/

namespace OMA.S_mo_455308

open Set
open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev ScalarField (n : ℕ) := Point n × ℝ → ℝ

structure Coefficients (n : ℕ) where
  a : Fin n → Fin n → ScalarField n
  b : Fin n → ScalarField n
  c : ScalarField n

variable {n : ℕ}

/-- Near each boundary point the domain lies on the negative side of a
smooth defining function with nonzero differential. -/
def SmoothBoundary (U : Set (Point n)) : Prop :=
  ∀ x ∈ frontier U, ∃ (V : Set (Point n)) (ρ : Point n → ℝ),
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ ρ V ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∀ y ∈ V, (y ∈ U ↔ ρ y < 0)

def UniformlyParabolic (A : Coefficients n) (Q : Set (Point n × ℝ)) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ z ∈ Q, ∀ ξ : Point n,
    θ * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, A.a i j z * ξ i * ξ j

noncomputable def dx (i : Fin n) (v : Point n → ℝ) (x : Point n) : ℝ :=
  fderiv ℝ v x (Pi.single i 1)

/-- The spatial operator L(t) in u_t + L(t)u = f, in divergence form. -/
noncomputable def spatial (A : Coefficients n) (t : ℝ) (v : Point n → ℝ)
    (x : Point n) : ℝ :=
  -(∑ i, ∑ j, dx j (fun y => A.a i j (y, t) * dx i v y) x) +
    (∑ i, A.b i (x, t) * dx i v x) + A.c (x, t) * v x

/-- The recurrence determines v k on U from the data alone, starting with g.
Each v k must extend continuously with zero boundary values. In the time
derivative of L(t)(v j), the spatial function v j is held fixed. -/
def Compatible (U : Set (Point n)) (T : ℝ) (A : Coefficients n)
    (f : ScalarField n) (g : Point n → ℝ) : Prop :=
  ∃ v : ℕ → Point n → ℝ,
    EqOn (v 0) g (closure U) ∧
    (∀ k, ContinuousOn (v k) (closure U) ∧ ∀ x ∈ frontier U, v k x = 0) ∧
    ∀ k : ℕ, ∀ x ∈ U,
      v (k + 1) x + (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * iteratedDerivWithin (k - j)
          (fun t => spatial A t (v j) x) (Icc 0 T) 0) =
        iteratedDerivWithin k (fun t => f (x, t)) (Icc 0 T) 0

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (U : Set (Point n)) (T : ℝ),
    IsOpen U → Bornology.IsBounded U → SmoothBoundary U → 0 < T →
    ∀ (A : Coefficients n) (f : ScalarField n) (g : Point n → ℝ),
    let Q := closure U ×ˢ Icc 0 T
    UniformlyParabolic A Q →
    (∀ i j, ContDiffOn ℝ ∞ (A.a i j) Q) →
    (∀ i, ContDiffOn ℝ ∞ (A.b i) Q) →
    ContDiffOn ℝ ∞ A.c Q → ContDiffOn ℝ ∞ f Q → ContDiffOn ℝ ∞ g (closure U) →
    (Compatible U T A f g ↔
      ∃ u : ScalarField n, ContDiffOn ℝ ∞ u Q ∧
        (∀ x ∈ U, ∀ t ∈ Ioo 0 T,
          deriv (fun s => u (x, s)) t + spatial A t (fun y => u (y, t)) x = f (x, t)) ∧
        (∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u (x, t) = 0) ∧
        (∀ x ∈ U, u (x, 0) = g x)) := by
  sorry

end OMA.S_mo_455308

