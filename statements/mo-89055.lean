import Mathlib

/-!
# Gromov's question on the number of triangulations of a fixed manifold

Source: MathOverflow question 89055, https://mathoverflow.net/questions/89055

In a lecture at the Clay Research Conference, Gromov asks the following. Fix a closed manifold `X`
and let `N_k(X)` be the number of triangulations of `X` with `k` simplices, up to isomorphism. The
easy bounds are `(1 + ε)^k ≤ N_k(X) ≤ k^k` (roughly), and the question is where the truth lies; for
surfaces the growth is exponential, and Gromov says that otherwise nothing is known. The post
quotes this and asks for further literature. The yes-or-no core of the problem is whether, as for
surfaces, the number of triangulations of every fixed closed manifold grows at most exponentially
in the number of simplices. Even for the `3`-sphere this is a long-standing open problem (Durhuus
and Jonsson, Gromov; see Durhuus, arXiv 2611.16518, which shows that it is equivalent to the
corresponding problem for one-vertex generalized triangulations). `main` states the yes answer
for every closed triangulable manifold.

Formalization. A finite abstract simplicial complex on the vertex set `Fin v` is a family of
finsets that contains the empty set, is closed under subsets and contains every singleton (so every
vertex is used). Its geometric realization is the standard subspace of the simplex in `Fin v → ℝ`.
The fixed manifold is the realization `X` of a complex `K₀` (a manifold with no triangulation has
no triangulations to count), and it is a closed topological `d`-manifold: every point has an open
neighbourhood homeomorphic to `ℝ^d` (compactness is automatic). Manifolds are taken closed, as in
the cases discussed by Gromov and in the literature (surfaces, spheres). A triangulation of `X` is a
complex `K` with a homeomorphism from its realization onto `X`, counted up to relabelling of
vertices, and `k` is the number of `d`-simplices of `K`. A complex whose realization is a
`d`-manifold is pure of dimension `d`, so it has at most `(d + 1) k` vertices, and all such vertex
sets are included in the count. Counting all simplices instead of the `d`-simplices changes `k`
by a factor between `1` and `2^{d+1}`, which does not affect whether the growth is at most
exponential.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_89055

abbrev Faces (v : ℕ) := Set (Finset (Fin v))

abbrev Realization {v : ℕ} (K : Faces v) :=
  {x : Fin v → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ K, ∀ i, i ∉ s → x i = 0}

def IsSimplicialComplex {v : ℕ} (K : Faces v) : Prop :=
  ∅ ∈ K ∧ (∀ s ∈ K, ∀ t ⊆ s, t ∈ K) ∧ ∀ i : Fin v, {i} ∈ K

def IsLocallyEuclidean (d : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin d))

noncomputable def topSimplexCount {v : ℕ} (K : Faces v) (d : ℕ) : ℕ :=
  Nat.card {s : Finset (Fin v) // s ∈ K ∧ s.card = d + 1}

abbrev Triangulations {v₀ : ℕ} (K₀ : Faces v₀) (d N v : ℕ) :=
  {K : Faces v // IsSimplicialComplex K ∧ topSimplexCount K d = N ∧
    Nonempty (Realization K ≃ₜ Realization K₀)}

def IsCombinatoriallyIsomorphic {v : ℕ} (K L : Faces v) : Prop :=
  ∃ e : Equiv.Perm (Fin v), ∀ s, s ∈ K ↔ s.map e.toEmbedding ∈ L

noncomputable def count {v₀ : ℕ} (K₀ : Faces v₀) (d N : ℕ) : ℕ :=
  ∑ v ∈ Finset.range ((d + 1) * N + 1),
    Nat.card (Quot (fun K L : Triangulations K₀ d N v =>
      IsCombinatoriallyIsomorphic K.val L.val))

theorem main :
    ∀ (d v₀ : ℕ) (K₀ : Faces v₀), IsSimplicialComplex K₀ →
      IsLocallyEuclidean d (Realization K₀) →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (count K₀ d N : ℝ) ≤ C ^ N := by
  sorry

end OMA.S_mo_89055
