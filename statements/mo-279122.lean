import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Strong additivity implies finite-cover generation and von Neumann density for isotone nets

Source: https://mathoverflow.net/questions/279122 (question body).
The question defines strong additivity and von Neumann density for a conformal net `A` of
von Neumann algebras indexed by proper open intervals `J` of `S^1`, and remarks that it is easy
to see that strong additivity implies von Neumann density (`A(I) ∨ A(I') = ⨆_{J ∈ 𝒥} A(J)`).
We formalize the abstract complete-lattice mechanism behind this implication for any space `X`,
complete lattice `L` (`CompleteLattice L`), and isotone net `A : Set X → L` (`Monotone A`):
(1) if `A` is finitely additive (`∀ U V : Set X, A (U ∪ V) = A U ⊔ A V`), then for any nonempty
finite family `s : Finset (Set X)`, `A (⋃ U ∈ s, U) = s.sup A`, and any `U ⊆ ⋃ V ∈ s, V`
satisfies `A U ≤ s.sup A`;
(2) if in addition `A` is strongly additive under point removal (`∀ U : Set X, ∀ p : X,
A U ≤ A (U \ {p})`), then for any family `𝒥 : Set (Set X)` and any `I, I' ∈ 𝒥` whose union
omits only finitely many points (`∃ F : Finset X, ∀ x : X, x ∉ F → x ∈ I ∪ I'`), we have
`A I ⊔ A I' = ⨆ J ∈ 𝒥, A J` (von Neumann density).
Credit: @yhay81

Not stated here: the open question of whether von Neumann density implies strong additivity
for conformal nets on `S^1`, or Connes fusion of representations.
-/

namespace OMA.S_mo_279122

theorem main :
    ∀ (X L : Type) [CompleteLattice L] (A : Set X → L),
      Monotone A →
      (∀ U V : Set X, A (U ∪ V) = A U ⊔ A V) →
      (∀ (s : Finset (Set X)), s.Nonempty →
        A (⋃ U ∈ s, U) = s.sup A ∧
        ∀ W : Set X, W ⊆ (⋃ U ∈ s, U) → A W ≤ s.sup A) ∧
      ((∀ (U : Set X) (p : X), A U ≤ A (U \ {p})) →
        ∀ (𝒥 : Set (Set X)) (I I' : Set X),
          I ∈ 𝒥 → I' ∈ 𝒥 →
          (∃ F : Finset X, ∀ x : X, x ∉ F → x ∈ I ∪ I') →
          A I ⊔ A I' = ⨆ J ∈ 𝒥, A J) := by
  sorry

end OMA.S_mo_279122
