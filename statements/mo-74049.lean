import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Taking finite-group invariants via the averaging idempotent

Source: https://mathoverflow.net/questions/74049 (first answer).

In the discussion of invariant functors on representations, the answer remarks that taking
invariants under a finite (or compact) group is the same as applying a certain averaging
idempotent $e_H$ to the representation space $V$.

Here `H` is a finite group (`[Group H] [Fintype H]`), `k` is a field with `(Fintype.card H : k) ≠ 0`,
and `V` is a `k`-vector space with a `k`-linear `H`-action (`[DistribMulAction H V]
[SMulCommClass k H V]`). We define the averaging linear endomorphism
`avgMap H k V : V →ₗ[k] V` by `v ↦ (Fintype.card H : k)⁻¹ • ∑ h : H, h • v`, and state that:
1. `avgMap H k V` is idempotent (`avgMap H k V (avgMap H k V v) = avgMap H k V v`);
2. its range equals the set of `H`-invariants (`v ∈ LinearMap.range (avgMap H k V) ↔ ∀ h : H, h • v = v`);
3. `avgMap H k V` is `H`-invariant on both sides (`h • avgMap H k V v = avgMap H k V v` and
   `avgMap H k V (h • v) = avgMap H k V v`).

Credit: @yhay81

Not stated here: $p$-adic reductive groups, Bruhat-Tits buildings, pro-$p$-radicals $G_x^+$,
parabolic induction, or Bushnell-Kutzko simple characters.
-/

namespace OMA.S_mo_74049

/-- The averaging linear endomorphism `e_H(v) = |H|⁻¹ • ∑ h : H, h • v` for a `k`-linear
action of a finite group `H` on a `k`-vector space `V`. -/
noncomputable def avgMap (H k V : Type*) [Group H] [Fintype H] [Field k] [AddCommGroup V]
    [Module k V] [DistribMulAction H V] [SMulCommClass k H V] : V →ₗ[k] V where
  toFun v := (Fintype.card H : k)⁻¹ • ∑ h : H, h • v
  map_add' u v := by
    simp only [smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply]
    have hcomm : ∀ h : H, h • c • v = c • h • v := fun h => (smul_comm c h v).symm
    simp_rw [hcomm]
    have hsum : ∑ x : H, c • x • v = c • ∑ x : H, x • v :=
      (map_sum (DistribSMul.toAddMonoidHom V c) (fun x : H => x • v) Finset.univ).symm
    rw [hsum, smul_smul, smul_smul, mul_comm]

/-- When `(Fintype.card H : k) ≠ 0`, the averaging map `avgMap H k V` is an idempotent projection
onto the `H`-invariant subspace `{v : V | ∀ h : H, h • v = v}`. -/
theorem main :
    ∀ (H k V : Type*) [Group H] [Fintype H] [Field k] [AddCommGroup V]
      [Module k V] [DistribMulAction H V] [SMulCommClass k H V],
      (Fintype.card H : k) ≠ 0 →
      (∀ v : V, avgMap H k V (avgMap H k V v) = avgMap H k V v) ∧
      (∀ v : V, v ∈ LinearMap.range (avgMap H k V) ↔ ∀ h : H, h • v = v) ∧
      (∀ (h : H) (v : V),
        h • avgMap H k V v = avgMap H k V v ∧ avgMap H k V (h • v) = avgMap H k V v) := by
  sorry

end OMA.S_mo_74049
