import Mathlib

open scoped Manifold ContDiff
open Topology Function

namespace OMA.S_mo_280295

/-!
MathOverflow 280295, https://mathoverflow.net/questions/280295

The first part gives the graph construction for any Whitney embedding,
without compactness or bundle hypotheses. The second supplies the embedding
and lift for the actual noncompact source in GMTW, math/0605249, p. 16.
There W = M × ℝ and M is compact because its projection to compact X is
proper. Take B = X × ℝ and p = (π₂, f). We allow any smooth p.

We use the conclusion of Mathlib's Whitney theorem verbatim in mathematical
content: smoothness, a topological embedding, and injective tangent maps.
-/

theorem main :
    ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (M B : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [TopologicalSpace B] [ChartedSpace G B],
    (∀ (k : ℕ) (e : M → EuclideanSpace ℝ (Fin k)),
      ContMDiff I (𝓡 k) ∞ e → IsEmbedding e →
      (∀ x, Injective (mfderiv I (𝓡 k) e x)) →
      ∀ p : M → B, ContMDiff I J ∞ p →
        ∃ L : M → B × EuclideanSpace ℝ (Fin k),
          Prod.fst ∘ L = p ∧ Prod.snd ∘ L = e ∧
          ContMDiff I (J.prod (𝓡 k)) ∞ L ∧ IsEmbedding L ∧
          ∀ x, Injective (mfderiv I (J.prod (𝓡 k)) L x)) ∧
    (CompactSpace M → ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let k := d - 1 + n
      let K := I.prod 𝓘(ℝ, ℝ)
      ∃ e : M × ℝ → EuclideanSpace ℝ (Fin k),
        ContMDiff K (𝓡 k) ∞ e ∧ IsEmbedding e ∧
        (∀ x, Injective (mfderiv K (𝓡 k) e x)) ∧
        ∀ p : M × ℝ → B, ContMDiff K J ∞ p →
          ∃ L : M × ℝ → B × EuclideanSpace ℝ (Fin k),
            Prod.fst ∘ L = p ∧ Prod.snd ∘ L = e ∧
            ContMDiff K (J.prod (𝓡 k)) ∞ L ∧ IsEmbedding L ∧
            ∀ x, Injective (mfderiv K (J.prod (𝓡 k)) L x)) := by
  sorry

end OMA.S_mo_280295
