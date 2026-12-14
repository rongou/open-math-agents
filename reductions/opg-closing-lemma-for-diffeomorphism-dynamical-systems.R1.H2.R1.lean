import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1

/-!
# Late returns of non-periodic nonwandering points

The open step `opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1.H2` asks to close the
orbit of a non-periodic nonwandering point `p` of a `C^r` diffeomorphism `f` by a small
perturbation. A perturbation that creates a periodic orbit through `p` must exploit returns of
small neighbourhoods of `p` to themselves, and the period obtained is bounded below by the
first return time. This reduction records the classical fact that, for a non-periodic point,
such returns only happen at arbitrarily late times.

* `H1` (point-set dynamics): in a Hausdorff space, if `f` is continuous and `p` is a
  nonwandering point that is not periodic, then for every neighbourhood `U` of `p` and every
  `N`, some `n > N` satisfies `U ∩ f^{-n} U ≠ ∅`. Proof idea: `f^[n] p ≠ p` for `1 ≤ n ≤ N`, so
  Hausdorff separation and continuity of `f^[n]` give a neighbourhood `W_n` of `p` with
  `W_n ∩ f^{-n} W_n = ∅`; apply nonwandering to `U ∩ ⋂_{n ≤ N} W_n`.
* `H2` (the remaining step): the statement of `R1.H2` where the nonwandering hypothesis is
  strengthened to returns at arbitrarily late times.
-/

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

namespace OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] (f : M → M) (p : M), Continuous f →
    IsNonwandering f p → (∀ n : ℕ, 0 < n → (f^[n]) p ≠ p) →
      ∀ U : Set M, U ∈ 𝓝 p → ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (U ∩ (f^[n]) ⁻¹' U).Nonempty

def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M], 1 ≤ d →
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M),
      (∀ U : Set M, U ∈ 𝓝 p → ∀ N : ℕ,
        ∃ n : ℕ, N < n ∧ (U ∩ ((f : M → M)^[n]) ⁻¹' U).Nonempty) →
      (∀ n : ℕ, 0 < n → ((f : M → M)^[n]) p ≠ p) →
      ∀ (o m : ℕ), 1 ≤ o → (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ i, IsCompact (K i) ∧ FitsCharts d f (s i) (t i) (K i)) → ∀ k : ℕ,
          ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r, (∃ n : ℕ, 0 < n ∧ ((g : M → M)^[n]) p = p) ∧
            ∀ i, FitsCharts d g (s i) (t i) (K i) ∧ ∀ l ≤ o, ∀ z ∈ K i,
              ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
                iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 →
    OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1.H2 := by
  intro h1 h2 d M _ _ _ _ _ _ hd r hr f p hnw hper
  exact h2 d M hd r hr f p (h1 M f p f.continuous hnw hper) hper

end OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1
