import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Field

/-!
# Connections Between the efg Theorem and Clifford's Theorem

Formalization of MathOverflow 489485:
We formalize the common group-theoretic mechanism underlying both the Galois
`e * f * g = |G|` theorem in algebraic number theory and Clifford's theorem
in the representation theory of finite groups:

1. **Unified Transitive-Orbit Decomposition**: For any finite group `G` acting
   transitively on a nonempty finite set `Ω`, all stabilizers have equal size,
   `|Ω| = [G : Stab_G(ω₀)]`, and any `G`-invariant multiplicity and degree
   functions `m, d : Ω → ℕ` are constant on `Ω` with
   `∑ ω, m ω * d ω = m ω₀ * d ω₀ * [G : Stab_G(ω₀)]`.
2. **Galois `efg` Theorem**: For any `G`-equivariant family of inertia
   subgroups `I ω ≤ Stab_G(ω)`, the ramification index `e = |I ω|` and
   inertia degree `f = [Stab_G(ω) : I ω]` are constant across the orbit, and
   `e * f * |Ω| = |G|`.
3. **Character-Theoretic Clifford's Theorem**: For a normal subgroup `N ⊴ G`,
   conjugation-invariant class function `χ : G → K` over a field `K` with
   `(|N| : K) ≠ 0`, and a `G`-orbit `O` of pairwise orthonormal class functions
   on `N` decomposing `χ|_N = ∑ θ ∈ O, m θ • θ`:
   - `N ≤ T_{θ₀}` (the Clifford inertia subgroup),
   - all multiplicities equal the ramification index `e = ⟨χ|_N, θ₀⟩_N`,
   - `|O| = [G : T_{θ₀}]`,
   - `χ 1 = e * θ₀ 1 * [G : T_{θ₀}]`,
   - `⟨χ|_N, χ|_N⟩_N = [G : T_{θ₀}] * e^2`.
4. **Subgroup-Tower Bridge**: `[G : N] = [T_{θ₀} : N] * |O|`, mirroring
   `[G : I_{ω₀}] = f * g` from the `efg` tower `I_{ω₀} ≤ D_{ω₀} ≤ G`.
-/

namespace OMA.S_mo_489485

/-- Left conjugation action of `G` on functions `N → K` for a normal subgroup `N ⊴ G`. -/
def conjFn {G K : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) (θ : N → K) : N → K :=
  fun n => θ ⟨g⁻¹ * (n : G) * g, Subgroup.Normal.conj_mem' ‹N.Normal› n.1 n.2 g⟩

/-- The Clifford inertia subgroup `T_θ = {g ∈ G | θ^g = θ}` of a function `θ : N → K`. -/
def inertiaSubgroup {G K : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (θ : N → K) : Subgroup G where
  carrier := {g : G | conjFn N g θ = θ}
  one_mem' := by
    funext n
    simp [conjFn]
  mul_mem' := by
    intro a b ha hb
    funext n
    have h1 := congrFun ha n
    have h2 := congrFun hb ⟨a⁻¹ * n.1 * a, Subgroup.Normal.conj_mem' ‹N.Normal› n.1 n.2 a⟩
    simp only [conjFn, mul_inv_rev, mul_assoc] at h1 h2 ⊢
    rw [← h1, ← h2]
  inv_mem' := by
    intro a ha
    funext n
    have h1 := congrFun ha ⟨a * n.1 * a⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› n.1 n.2 a⟩
    simp only [conjFn, inv_inv] at h1 ⊢
    have hEq : a⁻¹ * (a * (n : G) * a⁻¹) * a = (n : G) := by
      simp [mul_assoc]
    have hSub : (⟨a⁻¹ * (a * (n : G) * a⁻¹) * a,
        Subgroup.Normal.conj_mem' ‹N.Normal› (a * (n : G) * a⁻¹)
          (Subgroup.Normal.conj_mem ‹N.Normal› n.1 n.2 a) a⟩ : N) = n :=
      Subtype.ext hEq
    rw [hSub] at h1
    exact h1.symm

/-- Normalized character inner product `⟨α, β⟩_N = |N|⁻¹ ∑_{n ∈ N} α(n) β(n⁻¹)`. -/
noncomputable def charInner {G K : Type*} [Group G] [Field K]
    (N : Subgroup G) [Fintype N] (α β : N → K) : K :=
  (Fintype.card N : K)⁻¹ * ∑ n : N, α n * β n⁻¹

/-- Conjugation invariance of a function on a group `G`. -/
def IsClassFn {G K : Type*} [Group G] (χ : G → K) : Prop :=
  ∀ g x : G, χ (g⁻¹ * x * g) = χ x

/-- A `G`-equivariant family of subgroups `I ω ≤ Stab_G(ω)` indexed by a `G`-set `Ω`. -/
def IsConjEquivariantSubgroupFamily {G Ω : Type*} [Group G] [MulAction G Ω]
    (I : Ω → Subgroup G) : Prop :=
  (∀ ω : Ω, I ω ≤ MulAction.stabilizer G ω) ∧
  (∀ (g : G) (ω : Ω) (x : G), x ∈ I ω ↔ g * x * g⁻¹ ∈ I (g • ω))

theorem main :
    (∀ {G Ω : Type} [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
      [MulAction.IsPretransitive G Ω] (ω₀ : Ω),
      (∀ ω : Ω, Nat.card (MulAction.stabilizer G ω) = Nat.card (MulAction.stabilizer G ω₀)) ∧
      Fintype.card Ω = (MulAction.stabilizer G ω₀).index ∧
      (∀ m d : Ω → ℕ,
        (∀ (g : G) (ω : Ω), m (g • ω) = m ω) →
        (∀ (g : G) (ω : Ω), d (g • ω) = d ω) →
        (∀ ω : Ω, m ω = m ω₀) ∧
        (∀ ω : Ω, d ω = d ω₀) ∧
        ∑ ω : Ω, m ω * d ω = m ω₀ * d ω₀ * (MulAction.stabilizer G ω₀).index)) ∧
    (∀ {G Ω : Type} [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
      [MulAction.IsPretransitive G Ω] (I : Ω → Subgroup G),
      IsConjEquivariantSubgroupFamily I →
      ∀ ω₀ : Ω,
        (∀ ω : Ω, Nat.card (I ω) = Nat.card (I ω₀)) ∧
        (∀ ω : Ω,
          (I ω).relIndex (MulAction.stabilizer G ω) =
            (I ω₀).relIndex (MulAction.stabilizer G ω₀)) ∧
        Nat.card (I ω₀) * (I ω₀).relIndex (MulAction.stabilizer G ω₀) * Fintype.card Ω =
          Fintype.card G) ∧
    (∀ {G K : Type} [Group G] [Fintype G] [Field K]
      (N : Subgroup G) [N.Normal] [Fintype N],
      (∀ (g : G) (α β : N → K),
        charInner N (conjFn N g α) (conjFn N g β) = charInner N α β) ∧
      (∀ (g : G) (α : N → K), conjFn N g α 1 = α 1) ∧
      (∀ [DecidableEq (N → K)] (χ : G → K) (θ₀ : N → K)
        (O : Finset (N → K)) (m : (N → K) → K),
        IsClassFn χ →
        (∀ n x : N, θ₀ (n⁻¹ * x * n) = θ₀ x) →
        (∀ θ : N → K, θ ∈ O ↔ ∃ g : G, θ = conjFn N g θ₀) →
        (∀ θ₁ ∈ O, ∀ θ₂ ∈ O, charInner N θ₁ θ₂ = if θ₁ = θ₂ then 1 else 0) →
        (∀ n : N, χ n.1 = ∑ θ ∈ O, m θ * θ n) →
        N ≤ inertiaSubgroup N θ₀ ∧
        (∀ θ ∈ O, m θ = charInner N (fun n : N => χ n.1) θ₀) ∧
        O.card = (inertiaSubgroup N θ₀).index ∧
        χ 1 = charInner N (fun n : N => χ n.1) θ₀ * θ₀ 1 *
          ((inertiaSubgroup N θ₀).index : K) ∧
        charInner N (fun n : N => χ n.1) (fun n : N => χ n.1) =
          ((inertiaSubgroup N θ₀).index : K) *
            (charInner N (fun n : N => χ n.1) θ₀) ^ 2 ∧
        N.index = N.relIndex (inertiaSubgroup N θ₀) * O.card)) := by
  sorry

end OMA.S_mo_489485
