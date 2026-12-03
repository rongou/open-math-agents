import Mathlib

/-!
# Limits of vectors in a convergent family of subspaces

Vasily Krylov, Inna Mashanova-Golikova, and Leonid Rybnikov,
*Bethe subalgebras in Yangians and Kirillov–Reshetikhin crystals*, Lemma 2.8.
https://arxiv.org/abs/2212.11995

A vector lies in the limit of a sequence of complex d-planes precisely when it is
the limit of vectors chosen from those planes. We use the orthogonal projection
realization of the Grassmannian, with convergence in operator norm.
-/

namespace OMA.S_arxiv_2212_11995

open Filter Topology

abbrev Plane (d : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :=
  {P : Submodule ℂ W // Module.finrank ℂ P = d}

theorem main : ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {d : ℕ} (_hd : 1 ≤ d)
    (P : ℕ → Plane d W) (Q : Plane d W)
    (hP : Tendsto (fun n => (P n).val.starProjection) atTop (𝓝 Q.val.starProjection))
    (a : W),
    a ∈ Q.val ↔ ∃ x : ℕ → W, (∀ n, x n ∈ (P n).val) ∧ Tendsto x atTop (𝓝 a) := by
  sorry

end OMA.S_arxiv_2212_11995
