import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.CompactOpen

/-!
# Holomorphic images of the cube and the family of convex sets

Source: https://mathoverflow.net/questions/425614
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

We state the source's concrete question whether the image family can be
the entire family of nonempty closed convex subsets of the real closed
unit ball. The ball is Euclidean, and the compact-open topology is used
on holomorphic maps with a common domain. Degenerate convex sets are included.
-/

namespace OMA.S_mo_425614

open scoped BigOperators

/-- The real unit cube in coordinates. -/
def cube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The coordinatewise inclusion of the real space into the complex space. -/
def complexify {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ :=
  fun i => (x i : ℂ)

/-- The Euclidean closed unit ball in real coordinates. -/
def unitBall (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i, (x i) ^ 2 ≤ 1}

/-- Complex differentiability of a continuous map on its open domain. The
values assigned outside the domain have no effect on this condition. -/
def HolomorphicOnDomain {n : ℕ} {V : Set (Fin n → ℂ)}
    (f : C(↥V, Fin n → ℂ)) : Prop := by
  classical
  exact DifferentiableOn ℂ (fun z => if hz : z ∈ V then f ⟨z, hz⟩ else 0) V

/-- The cube image expressed in real coordinates. -/
def realCubeImage {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : ∀ x ∈ cube n, complexify x ∈ V) (f : C(↥V, Fin n → ℂ)) :
    Set (Fin n → ℝ) :=
  Set.range (fun x : cube n => fun i => (f ⟨complexify x, hV x x.property⟩ i).re)

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ (V : Set (Fin n → ℂ)) (hV : ∀ x ∈ cube n, complexify x ∈ V),
        IsOpen V ∧
        ∃ F : Set C(↥V, Fin n → ℂ), IsCompact F ∧
          (∀ f ∈ F, HolomorphicOnDomain f ∧
            ∀ x, ∀ hx : x ∈ cube n, ∀ i, (f ⟨complexify x, hV x hx⟩ i).im = 0) ∧
          realCubeImage hV '' F =
            {K | K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ K ⊆ unitBall n} := by
  sorry

end OMA.S_mo_425614
