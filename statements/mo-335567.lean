import Mathlib
/-! # About height function in the Arthur trace formula
Source: https://mathoverflow.net/questions/335567

Abstract group formulation of compatibility of parabolic heights. `G` denotes
the adelic group; `N₁,M₁` and `N,M` are the unipotent and Levi groups of nested
standard parabolics, with common compact `K`. `X₁,X` are rational character
groups. Character evaluations in `Multiplicative ℝ` encode logarithms of adelic
absolute values. The structural hypotheses express nested Iwasawa decomposition
and triviality on the extra unipotent group `N₁ ∩ M`. The projection is the dual
of restriction. Heights are specified by their defining Iwasawa evaluations.
-/
namespace OMA.S_mo_335567

theorem main : ∀
    {G : Type*} [Group G]
    (N₁ M₁ N M K : Subgroup G)
    (hM : M₁ ≤ M)
    (nested : ∀ n ∈ N₁, ∃ a ∈ N, ∃ u ∈ N₁, u ∈ M ∧ n = a * u)
    (iwasawa : ∀ x : G, ∃ n ∈ N₁, ∃ m ∈ M₁, ∃ k ∈ K, x = n * m * k)
    {X₁ X : Type*} [AddCommGroup X₁] [AddCommGroup X]
    (restrict : X →+ X₁)
    (χ₁ : X₁ → (M₁ →* Multiplicative ℝ))
    (χ : X → (M →* Multiplicative ℝ))
    (restriction : ∀ c m hm, χ₁ (restrict c) ⟨m, hm⟩ = χ c ⟨m, hM hm⟩)
    (unipotent : ∀ c u (hu : u ∈ M), u ∈ N₁ → χ c ⟨u, hu⟩ = 1)
    (H₁ : G → (X₁ →+ ℝ)) (H : G → (X →+ ℝ))
    (height₁ : ∀ n (hn : n ∈ N₁) m (hm : m ∈ M₁) k (hk : k ∈ K) c,
      H₁ (n * m * k) c = Multiplicative.toAdd (χ₁ c ⟨m, hm⟩))
    (height : ∀ n (hn : n ∈ N) m (hm : m ∈ M) k (hk : k ∈ K) c,
      H (n * m * k) c = Multiplicative.toAdd (χ c ⟨m, hm⟩)),
    ∀ x, (H₁ x).comp restrict = H x := by sorry
end OMA.S_mo_335567
