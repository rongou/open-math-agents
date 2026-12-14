import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat

/-!
# Chern character of finite CW-complexes and rational Pontryagin class of vector bundles

Source: https://mathoverflow.net/questions/223702
Credit: @yhay81

For a finite CW-complex `K`, item (1) states that the Pontryagin character
`ph : KÕ^0(K) ⊗ ℚ → ⨁_{j ≥ 1} H^{4j}(K; ℚ)` is an isomorphism. Item (2) asks why it follows
that if all rational Pontryagin classes `p_k(ξ)` (`k ≥ 1`) of a real vector bundle `ξ` vanish,
then some positive multiple `N ξ` is stably trivial (i.e. `N • [ξ - rk(ξ)] = 0` in `KÕ^0(K)`).

We formalize both algebraic steps:
1. **Newton's identities:** In any commutative `ℚ`-algebra `R` (modeling `H^{4*}(K; ℚ)`),
   if the power sums `s_k = k! * ph_k` and Pontryagin classes `p_k` satisfy Newton's recurrence
   `s_k + ∑_{j=1}^{k-1} (-1)^j p_j s_{k-j} + (-1)^k k p_k = 0` for all `k ≥ 1`, then
   `∀ k ≥ 1, p_k = 0` implies `∀ k ≥ 1, s_k = 0` (and hence `ph_k = 0`).
2. **Rationalization kernel & stable triviality:** For any additive abelian group `A`
   (modeling `KÕ^0(K)`), constructing the explicit rationalization `RatOf A = (A × ℕ+) / ~`,
   the canonical map `toRat : A → RatOf A` has kernel equal to the torsion subgroup
   `{a : ∃ N ≥ 1, N • a = 0}`. Hence if `ph : RatOf A → (ℕ → R)` is injective and
   `(ph (toRat a)) k = 0` for all `k ≥ 1` (with degree-0 component `0`), then
   `∃ N : ℕ, 0 < N ∧ N • a = 0`.
-/

namespace OMA.S_mo_223702

def ratSetoid (A : Type*) [AddCommGroup A] : Setoid (A × ℕ+) where
  r p q := ∃ r : ℕ+, (r.1 * q.2.1) • p.1 = (r.1 * p.2.1) • q.1
  iseqv :=
    { refl := fun _ => ⟨1, rfl⟩
      symm := fun ⟨r, hr⟩ => ⟨r, hr.symm⟩
      trans := fun {p q w} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ => by
        refine ⟨r₁ * r₂ * q.2, ?_⟩
        have hA : (r₁.1 * r₂.1 * q.2.1 * w.2.1) • p.1 =
            (r₂.1 * w.2.1) • ((r₁.1 * q.2.1) • p.1) := by
          rw [← mul_smul]; congr 1; ac_rfl
        have hB : (r₁.1 * r₂.1 * q.2.1 * p.2.1) • w.1 =
            (r₁.1 * p.2.1) • ((r₂.1 * q.2.1) • w.1) := by
          rw [← mul_smul]; congr 1; ac_rfl
        have hC : (r₂.1 * w.2.1) • ((r₁.1 * p.2.1) • q.1) =
            (r₁.1 * p.2.1) • ((r₂.1 * w.2.1) • q.1) := by
          rw [← mul_smul, ← mul_smul]; congr 1; ac_rfl
        change (r₁.1 * r₂.1 * q.2.1 * w.2.1) • p.1 = (r₁.1 * r₂.1 * q.2.1 * p.2.1) • w.1
        rw [hA, h₁, hC, h₂, ← hB] }

def RatOf (A : Type*) [AddCommGroup A] : Type _ :=
  Quotient (ratSetoid A)

def toRat {A : Type*} [AddCommGroup A] (a : A) : RatOf A :=
  Quotient.mk (ratSetoid A) (a, 1)

theorem main :
    -- (1) Newton's recurrence: vanishing Pontryagin classes force vanishing power sums / ph_k
    (∀ {R : Type*} [CommRing R] [Algebra ℚ R] (p s : ℕ → R),
      (∀ k : ℕ, 1 ≤ k →
        s k + (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j)) +
          (-1 : R) ^ k * (k : R) * p k = 0) →
      (∀ k : ℕ, 1 ≤ k → p k = 0) →
      ∀ k : ℕ, 1 ≤ k → s k = 0) ∧
    -- (2) Kernel of A → RatOf A is the torsion subgroup, yielding stable triviality of N ξ
    (∀ {A : Type*} [AddCommGroup A] {R : Type*} [CommRing R] [Algebra ℚ R]
      (ph : RatOf A → (ℕ → R)),
      Function.Injective ph →
      ph (toRat (0 : A)) = 0 →
      ∀ (a : A) (p : ℕ → R),
        ph (toRat a) 0 = 0 →
        (∀ k : ℕ, 1 ≤ k →
          ph (toRat a) k +
            (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * ph (toRat a) (k - j)) +
            (-1 : R) ^ k * (k : R) * p k = 0) →
        (∀ k : ℕ, 1 ≤ k → p k = 0) →
        ∃ N : ℕ, 0 < N ∧ N • a = 0) := by
  sorry

end OMA.S_mo_223702
