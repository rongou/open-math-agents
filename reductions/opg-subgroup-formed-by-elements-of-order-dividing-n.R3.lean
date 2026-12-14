import OMAStatements.S_opg_subgroup_formed_by_elements_of_order_dividing_n
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement

/-!
# Frobenius' subgroup conjecture: reduction via subgroup existence and nilpotent groups

In any finite group `G`, if the solution set `{x : G | x ^ n = 1}` has cardinality `n`, then
any subgroup `H ≤ G` of cardinality `n` automatically coincides with `{x : G | x ^ n = 1}`:
by Lagrange's theorem applied inside `H`, every element of `H` satisfies `x ^ n = 1`, and
matching finite cardinalities forces equality of sets.

This reduces Frobenius' subgroup conjecture to constructing a subgroup of cardinality `n`,
which splits naturally along nilpotency of `G`:
- `H1` is the converse of Lagrange's theorem for finite nilpotent groups (`Group.IsNilpotent G`):
  every positive divisor `n` of `|G|` is the order of a subgroup of `G` (provable in Mathlib via
  the decomposition of a finite nilpotent group as the direct product of its Sylow subgroups and
  Sylow's existence theorem for prime-power orders, covering non-abelian nilpotent groups such as
  `D₄`, `Q₈`, `D₄ × C₃`, and finite Heisenberg groups).
- `H2` is the complementary non-nilpotent remainder (`¬ Group.IsNilpotent G`), where the converse
  of Lagrange's theorem fails in general (for instance in `A₄` at `n = 6`), so existence of a
  subgroup of order `n` uses `{x : G | x ^ n = 1}.ncard = n` (Iiyori and Yamaki, 1991, via CFSG).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3

/-- Converse of Lagrange's theorem for finite nilpotent groups: every positive divisor `n` of
`|G|` is realized as the cardinality of a subgroup `H ≤ G`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Group.IsNilpotent G →
    ∀ n : ℕ, 0 < n → n ∣ Fintype.card G → ∃ H : Subgroup G, Nat.card H = n

/-- Subgroup-existence form of Frobenius' subgroup conjecture for non-nilpotent finite groups:
when `G` is not nilpotent and `{x : G | x ^ n = 1}` has cardinality `n` for a positive divisor `n`
of `|G|`, there exists a subgroup `H ≤ G` of cardinality `n`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsNilpotent G →
    ∀ n : ℕ, 0 < n → n ∣ Fintype.card G → {x : G | x ^ n = 1}.ncard = n →
    ∃ H : Subgroup G, Nat.card H = n

lemma subgroup_mem_iff_pow_eq_one_of_card_eq
    {G : Type} [Group G] [Fintype G] {n : ℕ}
    (hcount : {x : G | x ^ n = 1}.ncard = n)
    {H : Subgroup G} (hcard : Nat.card H = n) :
    ∀ x : G, x ∈ H ↔ x ^ n = 1 := by
  have hsub : (H : Set G) ⊆ {x : G | x ^ n = 1} := by
    intro x hx
    rw [Set.mem_setOf_eq]
    have hpow : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    have hval : x ^ Nat.card H = 1 := congrArg Subtype.val hpow
    rwa [hcard] at hval
  have hncard : (H : Set G).ncard = n := by
    rw [← Nat.card_coe_set_eq]
    exact hcard
  have heq : (H : Set G) = {x : G | x ^ n = 1} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcount, hncard]) (Set.toFinite _)
  intro x
  simpa [Set.ext_iff] using congrFun (congrArg Membership.mem heq) x

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_subgroup_formed_by_elements_of_order_dividing_n.main := by
  intro h1 h2 G _ _ n hn hdvd hcount
  by_cases hnil : Group.IsNilpotent G
  · obtain ⟨H, hcard⟩ := h1 G hnil n hn hdvd
    exact ⟨H, subgroup_mem_iff_pow_eq_one_of_card_eq hcount hcard⟩
  · obtain ⟨H, hcard⟩ := h2 G hnil n hn hdvd hcount
    exact ⟨H, subgroup_mem_iff_pow_eq_one_of_card_eq hcount hcard⟩

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3
