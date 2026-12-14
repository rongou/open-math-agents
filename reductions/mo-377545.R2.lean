import OMAStatements.S_mo_377545

/-!
# Low-dimensional spheres vs simply-connected spheres for prime-order homotopy groups

Credit: @bigdegenenergy

We split the conjecture that no cyclic group of prime order `p > 3` occurs as a homotopy group
`π_{k+1}(Sⁿ, x)` into two independent components:

1. `H1` (low-dimensional spheres `n ≤ 1`): the complete classical calculation of all homotopy
   groups of `S⁰` and the circle `S¹`, namely `π_{k+1}(S⁰, x) = 1` for all `k ≥ 0`,
   `π₁(S¹, x) ≅ ℤ`, and `π_{k+1}(S¹, x) = 1` for all `k ≥ 1` (via the universal covering
   `Circle.exp : ℝ → Circle` and cube lifting).
2. `H2` (simply-connected spheres `n ≥ 2`): for `n ≥ 2` and every prime `p > 3`, the group
   `π_{k+1}(Sⁿ, x)` never has prime cardinality `p`. By Cauchy's theorem (`isCyclic_of_prime_card`),
   a group has prime cardinality `p` if and only if it is isomorphic to `Multiplicative (ZMod p)`.
-/

namespace OMA.R_mo_377545_R2

open OMA.S_mo_377545

-- Complete calculation of the homotopy groups of S⁰ and S¹ across all degrees k + 1 ≥ 1.
def H1 : Prop :=
  (∀ (k : ℕ) (x : Sphere 0), Subsingleton (HomotopyGroup.Pi (k + 1) (Sphere 0) x)) ∧
    (∀ x : Sphere 1, Nonempty (HomotopyGroup.Pi 1 (Sphere 1) x ≃* Multiplicative ℤ)) ∧
    (∀ (k : ℕ) (x : Sphere 1), 1 ≤ k → Subsingleton (HomotopyGroup.Pi (k + 1) (Sphere 1) x))

-- Open remainder on simply-connected spheres (n ≥ 2): no homotopy group has prime order p > 3.
def H2 : Prop :=
  ∀ (n k p : ℕ) (x : Sphere n), 2 ≤ n → Nat.Prime p → 3 < p →
    Nat.card (HomotopyGroup.Pi (k + 1) (Sphere n) x) ≠ p

lemma group_iso_zmod_iff_card_eq {G : Type*} [Group G] {p : ℕ} (hp : Nat.Prime p) :
    Nonempty (G ≃* Multiplicative (ZMod p)) ↔ Nat.card G = p := by
  constructor
  · rintro ⟨e⟩
    exact (Nat.card_congr e.toEquiv).trans ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))
  · intro hcard
    have : Fact p.Prime := ⟨hp⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card hcard
    refine ⟨(zmodCyclicMulEquiv hcyc).symm.trans ?_⟩
    exact hcard ▸ MulEquiv.refl _

lemma h2_iff_higher_spheres :
    H2 ↔ ∀ p : ℕ, Nat.Prime p → 3 < p →
      ∀ (n k : ℕ) (x : Sphere n), 2 ≤ n →
        ¬ Nonempty (HomotopyGroup.Pi (k + 1) (Sphere n) x ≃* Multiplicative (ZMod p)) := by
  constructor
  · intro h2 p hp hlt n k x hn he
    exact h2 n k p x hn hp hlt ((group_iso_zmod_iff_card_eq hp).mp he)
  · intro h n k p x hn hp hlt hcard
    exact h p hp hlt n k x hn ((group_iso_zmod_iff_card_eq hp).mpr hcard)

lemma low_dim_card_le_one (h1 : H1) {n : ℕ} (k : ℕ) (hn : n ≤ 1) (x : Sphere n) :
    Nat.card (HomotopyGroup.Pi (k + 1) (Sphere n) x) ≤ 1 := by
  rcases h1 with ⟨hs0, hs1_one, hs1_high⟩
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · have : Subsingleton (HomotopyGroup.Pi (k + 1) (Sphere 0) x) := hs0 k x
    exact le_of_eq Nat.card_unique
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨e⟩ := hs1_one x
      have : Infinite (Multiplicative ℤ) := Infinite.of_surjective Multiplicative.ofAdd
        Multiplicative.ofAdd.surjective
      have : Infinite (HomotopyGroup.Pi 1 (Sphere 1) x) := e.toEquiv.infinite_iff.mpr inferInstance
      simp
    · have : Subsingleton (HomotopyGroup.Pi (k + 1) (Sphere 1) x) := hs1_high k x hk
      exact le_of_eq Nat.card_unique

theorem main : H1 → H2 → type_of% @OMA.S_mo_377545.main := by
  intro h1 h2 p hp hlt n k x he
  have hcard : Nat.card (HomotopyGroup.Pi (k + 1) (Sphere n) x) = p :=
    (group_iso_zmod_iff_card_eq hp).mp he
  by_cases hn : n ≤ 1
  · have hle := low_dim_card_le_one h1 k hn x
    omega
  · exact h2 n k p x (by omega) hp hlt hcard

end OMA.R_mo_377545_R2
