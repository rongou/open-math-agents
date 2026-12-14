import Mathlib

/-!
# Convergence of mountain pass solutions of −Δu + u = |u|^(p−2)u

MathOverflow question by HorizonsMaths.
https://mathoverflow.net/questions/63842

For N ≥ 3 and 2 < p < 2N/(N−2), must the weak H¹ limit of a uniformly
H¹-bounded sequence of nontrivial mountain-pass solutions on the balls
of positive integer radius be nonzero?

The asker clarifies that J is viewed on the fixed space E for the action
σ.u = s u ∘ σ and that uₖ belongs to Eₖ. Here s is the sign with which σ acts
on the last coordinate axis. Thus the functions are invariant under O(N−1)
on the transverse coordinates and odd under reflection of the last coordinate.
https://mathoverflow.net/posts/comments/160768

The question refers to J as the functional associated to (E), so we use
the usual quadratic H¹ energy minus the integral of |u|^p divided by p.
Following the answer's definition of the mountain-pass level and its reply
about E, the paths have a common endpoint of negative energy in E₁.
The negative sublevel in Eₖ is path connected by scaling rays and joining their
directions inside a finite-dimensional subspace at sufficiently large radius.
Criticality of J restricted to Eₖ is expressed by its first variation
against every member of Eₖ.
https://mathoverflow.net/a/63852
https://mathoverflow.net/posts/comments/160777

The question refers to restrictions to H¹₀(Bₖ(0)) and to bounds and weak
convergence in H¹(ℝᴺ). As in the answer, we use zero extensions. We represent
H¹ and the extended H¹₀ as closures of smooth function-gradient pairs in
L² × L², with compact support in the whole space and in the ball respectively.
The product topology gives the H¹ topology on this graph, and weak convergence
is tested by the H¹ inner product. Equality of L² functions is almost
everywhere. The sequence at index n : ℕ corresponds to radius n + 1.

Controls included Lean compilation and a numerical check at N = 3 and p = 4.
We used two opposite disjoint bumps with profile max(1 − 16r², 0)²
centered at ±e₃/2.
Radial quadrature and a grid search gave the ray maximum at t ≈ 20.36529,
matching the Nehari scaling. A centered difference gave |dJ/dt| < 10⁻⁶
there, and doubling t gave negative energy.
-/

namespace OMA.S_mo_63842

open MeasureTheory Filter
open scoped ContDiff Topology

abbrev Point (N : ℕ) := EuclideanSpace ℝ (Fin N)

abbrev SobolevPair (N : ℕ) :=
  Lp ℝ 2 (volume : Measure (Point N)) × Lp (Point N) 2 (volume : Measure (Point N))

def sobolevClosure (N : ℕ) (Ω : Set (Point N)) : Set (SobolevPair N) :=
  closure {u | ∃ f : Point N → ℝ,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
      u.1 =ᵐ[volume] f ∧ u.2 =ᵐ[volume] gradient f}

def wholeSpace (N : ℕ) : Set (SobolevPair N) :=
  sobolevClosure N Set.univ

noncomputable def axis (N : ℕ) : Point N :=
  WithLp.toLp 2 (fun i : Fin N => if i.val + 1 = N then 1 else 0)

def hasSymmetry {N : ℕ} (u : SobolevPair N) : Prop :=
  ∀ (σ : Point N ≃ₗᵢ[ℝ] Point N) (s : ℝ), (s = 1 ∨ s = -1) →
    σ (axis N) = s • axis N →
    (fun x => s * u.1 (σ x)) =ᵐ[volume] u.1

def symmetricBallSpace (N : ℕ) (r : ℕ) : Set (SobolevPair N) :=
  {u | u ∈ sobolevClosure N (Metric.ball 0 (r : ℝ)) ∧ hasSymmetry u}

noncomputable def sobolevInner {N : ℕ} (u v : SobolevPair N) : ℝ :=
  inner ℝ u.1 v.1 + inner ℝ u.2 v.2

noncomputable def energy {N : ℕ} (p : ℝ) (u : SobolevPair N) : ℝ :=
  sobolevInner u u / 2 - (∫ x, |u.1 x| ^ p ∂volume) / p

noncomputable def mountainPassLevel {N : ℕ} (p : ℝ) (r : ℕ)
    (endpoint : SobolevPair N) : ℝ :=
  sInf {c : ℝ | ∃ γ : Set.Icc (0 : ℝ) 1 → SobolevPair N,
    Continuous γ ∧ (∀ t, γ t ∈ symmetricBallSpace N r) ∧
      γ ⟨0, by simp⟩ = 0 ∧ γ ⟨1, by simp⟩ = endpoint ∧
      c = sSup (Set.range fun t => energy p (γ t))}

def mountainPassSolution {N : ℕ} (p : ℝ) (r : ℕ)
    (endpoint u : SobolevPair N) : Prop :=
  u ∈ symmetricBallSpace N r ∧ u.1 ≠ 0 ∧
    energy p u = mountainPassLevel p r endpoint ∧
    ∀ v ∈ symmetricBallSpace N r,
      sobolevInner u v = ∫ x, |u.1 x| ^ (p - 2) * u.1 x * v.1 x ∂volume

theorem main :
    ∀ (N : ℕ) (p : ℝ), 3 ≤ N → 2 < p → p < 2 * (N : ℝ) / ((N : ℝ) - 2) →
    ∀ (endpoint : SobolevPair N), endpoint ∈ symmetricBallSpace N 1 →
    energy p endpoint < 0 →
    ∀ (u : ℕ → SobolevPair N) (uLim : SobolevPair N),
      (∀ n, mountainPassSolution p (n + 1) endpoint (u n)) →
      (∃ C : ℝ, ∀ n, Real.sqrt (sobolevInner (u n) (u n)) ≤ C) →
      uLim ∈ wholeSpace N →
      (∀ v ∈ wholeSpace N,
        Tendsto (fun n => sobolevInner (u n) v) atTop (𝓝 (sobolevInner uLim v))) →
      uLim.1 ≠ 0 := by
  sorry

end OMA.S_mo_63842
