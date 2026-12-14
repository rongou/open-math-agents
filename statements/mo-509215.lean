import Mathlib

/-!
# Split quotients of finite-index subgroups in a residually solvable group

Source [MathOverflow 509215](https://mathoverflow.net/questions/509215) (ghc1997).
Credit @deepqntm.

Let `G` be finitely generated, residually finite, and residually solvable. Suppose
`G` has an infinite normal subgroup `K` whose derived subgroups all have finite
index in `K`, and that `G/K` is torsion-free nilpotent. Does a finite-index
subgroup of `G` surject onto a semidirect product `N ⋊ Q` with `N` infinite and
each derived subgroup of `N` of finite index in `N`? The author allows any
finitely generated solvable group for `Q`.
-/

namespace OMA.S_mo_509215

universe u

theorem main :
    ∀ (G : Type u) [Group G] [Group.FG G] [Group.ResiduallyFinite G],
      (∀ g : G, g ≠ 1 → ∃ n : ℕ, g ∉ derivedSeries G n) →
      ∀ (K : Subgroup G) [K.Normal],
        Infinite K → (∀ n : ℕ, (derivedSeries K n).FiniteIndex) →
        (∀ q : G ⧸ K, ∀ n : ℕ, 0 < n → q ^ n = 1 → q = 1) →
        Group.IsNilpotent (G ⧸ K) →
        ∃ (H : Subgroup G) (_ : H.FiniteIndex) (N Q : Type u) (_ : Group N) (_ : Group Q),
          Infinite N ∧ (∀ n : ℕ, (derivedSeries N n).FiniteIndex) ∧
          Group.FG Q ∧ Group.IsSolvable Q ∧
          ∃ (action : Q →* MulAut N) (f : H →* (N ⋊[action] Q)),
            Function.Surjective f := by
  sorry

end OMA.S_mo_509215
