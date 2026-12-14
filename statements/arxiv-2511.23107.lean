import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Simple connectivity of the characteristic group of a compact LCP manifold

Del Barco and Moroianu, Definition 2.8 and Question 2.9,
https://arxiv.org/html/2511.23107#S2.SS2.
We use the equivalent similarity structure on the universal cover, in
the Euclidean and nonflat product decomposition of Kourganoff
(https://arxiv.org/abs/1507.05573, Theorem 1.5). Maximality of the Euclidean
factor is expressed by excluding an additional Euclidean line in the
nonflat factor. The characteristic group has an additional contractible
Euclidean factor, so simple connectivity is tested on its reduced group.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2511_23107

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

universe u v

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def PreservesDistancesUpTo {N : Type u} [MetricSpace N] (f : N → N) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x y, dist (f x) (f y) = r * dist x y

/-- The similarity group carries the subspace topology of the compact-open
topology on continuous self-maps. A bijective similarity is a homeomorphism. -/
abbrev Similarity (N : Type u) [MetricSpace N] :=
  {f : ContinuousMap N N // Function.Bijective f ∧ ∃ r, PreservesDistancesUpTo f r}

def identitySimilarity (N : Type u) [MetricSpace N] : Similarity N :=
  ⟨ContinuousMap.id N, Function.bijective_id, 1, by
    constructor
    · exact zero_lt_one
    · intro x y
      simp⟩

/-- The identity component in the closure of the projected deck group. -/
def ReducedCharacteristicGroup {N : Type u} [MetricSpace N]
    (Γ : Type v) [Group Γ] [MulAction Γ N] : Set (Similarity N) :=
  connectedComponentIn
    (closure {f : Similarity N | ∃ γ : Γ, ∀ x : N, f.val x = γ • x})
    (identitySimilarity N)

def IsLocallyFlat (d : ℕ) (N : Type u) [MetricSpace N] : Prop :=
  ∀ x : N, ∃ (U : Set N) (f : N → E d),
    IsOpen U ∧ x ∈ U ∧ IsOpen (f '' U) ∧
      ∀ y ∈ U, ∀ z ∈ U, dist (f y) (f z) = dist y z

/-- Squared distances use the Riemannian product norm. -/
def HasEuclideanLineFactor (N : Type u) [MetricSpace N] : Prop :=
  ∃ (Y : Type u) (_ : MetricSpace Y) (e : N ≃ ℝ × Y),
    ∀ x y, dist x y ^ 2 =
      dist (e x).1 (e y).1 ^ 2 + dist (e x).2 (e y).2 ^ 2

/-- A free, properly discontinuous, cocompact deck action on the cover. -/
def IsDeckAction {q : ℕ} (N : Type u) [MetricSpace N]
    (Γ : Type v) [Group Γ] [MulAction Γ (E q)] [MulAction Γ N] : Prop :=
  let act := fun (γ : Γ) (x : E q × N) => (γ • x.1, γ • x.2)
  (∀ γ x, act γ x = x → γ = 1) ∧
  (∀ K : Set (E q × N), IsCompact K → {γ : Γ | ∃ x ∈ K, act γ x ∈ K}.Finite) ∧
  ∃ K : Set (E q × N), IsCompact K ∧ ∀ x, ∃ γ, act γ x ∈ K

/-- Question 2.9 for the compact quotient of a nonflat Riemannian product
by a deck group containing a strict similarity. -/
theorem main :
    ∀ (q d : ℕ), 0 < q → 2 ≤ d →
    ∀ (N : Type u) [MetricSpace N] [SecondCountableTopology N]
      [ChartedSpace (E d) N] [IsManifold (𝓘(ℝ, E d)) ∞ N]
      [RiemannianBundle (fun x : N => TangentSpace (𝓘(ℝ, E d)) x)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, E d)) ∞ (E d)
        (fun x : N => TangentSpace (𝓘(ℝ, E d)) x)]
      [IsRiemannianManifold (𝓘(ℝ, E d)) N] [SimplyConnectedSpace N],
    ¬CompleteSpace N → ¬IsLocallyFlat d N → ¬HasEuclideanLineFactor N →
    ∀ (Γ : Type v) [Group Γ] [MulAction Γ (E q)] [MulAction Γ N],
    IsDeckAction (q := q) N Γ →
    ∀ ratio : Γ → ℝ,
      (∀ γ, PreservesDistancesUpTo (fun x : E q => γ • x) (ratio γ) ∧
        PreservesDistancesUpTo (fun x : N => γ • x) (ratio γ)) →
      (∃ γ, ratio γ ≠ 1) →
      SimplyConnectedSpace (ReducedCharacteristicGroup (N := N) Γ) := by
  sorry

end

end OMA.S_arxiv_2511_23107
