import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable

namespace OMA.S_mo_224155

/-!
# Centerless Finite Groups with Exactly Three Prime Divisors (MO 224155)

Given a finite group `G` with set of prime divisors `π(G)` of `|G|`, we formalize:
1. General structure: every non-trivial finite solvable group has a non-trivial normal abelian
   subgroup, and every non-trivial centerless finite group has at least two prime divisors.
2. Sufficient conditions for arbitrary three-prime groups `π(G) = {p, q, r}`:
   - having a normal Sylow `r`-subgroup implies the existence of a non-trivial normal abelian
     subgroup;
   - admitting a Sylow tower (`R ⊴ G` Sylow `r`-subgroup and `G / R` having a normal Sylow
     `q`-subgroup) implies solvability and a non-trivial normal abelian subgroup;
   - every group of square-free three-prime order `|G| = p q r` (`p < q < r` primes) has a normal
     Sylow `r`-subgroup, has a non-trivial normal abelian subgroup, and is solvable.
3. Unboundedness and complete trichotomy for centerless `{2, 3, 5}`-groups: for every `k ≥ 1`,
   there exist centerless finite `{2, 3, 5}`-groups of orders `30^k` (solvable with a non-trivial
   normal abelian subgroup), `60^k` (non-solvable with no non-trivial normal abelian subgroup), and
   `30 * 60^k` (non-solvable yet possessing a non-trivial normal abelian subgroup).
-/

/-- The set `π(G)` of prime divisors of the order `|G|` of a finite group `G`. -/
def primeDivisors (G : Type*) [Fintype G] : Finset ℕ :=
  (Fintype.card G).primeFactors

/-- A group `G` is centerless if its center is trivial (`Z(G) = ⊥`). -/
def IsCenterless (G : Type*) [Group G] : Prop :=
  Subgroup.center G = ⊥

/-- A group `G` has a non-trivial normal abelian subgroup. -/
def HasNontrivialNormalAbelianSubgroup (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ x ∈ N, ∀ y ∈ N, x * y = y * x

/-- A group `G` has a normal Sylow `p`-subgroup. -/
def HasNormalSylow (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ P : Sylow p G, (P : Subgroup G).Normal

/-- Main theorem (MO 224155): Structure, solvability and normal abelian subgroup criteria for
finite `{p, q, r}`-groups, and complete trichotomy for centerless `{2, 3, 5}`-groups. -/
theorem main :
    -- Part 1: General criteria for solvable and centerless finite groups
    ((∀ (G : Type) [Group G] [Fintype G],
        1 < Fintype.card G → Group.IsSolvable G → HasNontrivialNormalAbelianSubgroup G) ∧
     (∀ (G : Type) [Group G] [Fintype G],
        1 < Fintype.card G → IsCenterless G → 2 ≤ (primeDivisors G).card))
    ∧
    -- Part 2: Sufficient conditions for arbitrary `{p, q, r}`-groups
    ((∀ (G : Type) [Group G] [Fintype G] (r : ℕ),
        r ∈ primeDivisors G → HasNormalSylow r G → HasNontrivialNormalAbelianSubgroup G) ∧
     (∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ),
        p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
        primeDivisors G = {p, q, r} →
        ∀ (R : Sylow r G) [(R : Subgroup G).Normal],
          HasNormalSylow q (G ⧸ (R : Subgroup G)) →
          Group.IsSolvable G ∧ HasNontrivialNormalAbelianSubgroup G) ∧
     (∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ),
        p.Prime → q.Prime → r.Prime → p < q → q < r →
        Fintype.card G = p * q * r →
        HasNormalSylow r G ∧ HasNontrivialNormalAbelianSubgroup G ∧ Group.IsSolvable G))
    ∧
    -- Part 3: Unboundedness and complete trichotomy for centerless `{2, 3, 5}`-groups
    (∀ k : ℕ, 1 ≤ k →
      (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 30 ^ k ∧
          primeDivisors G = {2, 3, 5} ∧
          IsCenterless G ∧
          Group.IsSolvable G ∧
          HasNontrivialNormalAbelianSubgroup G) ∧
      (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 60 ^ k ∧
          primeDivisors G = {2, 3, 5} ∧
          IsCenterless G ∧
          ¬ Group.IsSolvable G ∧
          ¬ HasNontrivialNormalAbelianSubgroup G) ∧
      (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 30 * 60 ^ k ∧
          primeDivisors G = {2, 3, 5} ∧
          IsCenterless G ∧
          ¬ Group.IsSolvable G ∧
          HasNontrivialNormalAbelianSubgroup G)) := by
  sorry

end OMA.S_mo_224155
