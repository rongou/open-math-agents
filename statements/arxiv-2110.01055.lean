import Mathlib

/-!
# Foulkes' conjecture

Source: P. Hegedüs and S. P. Madireddi, *Some Properties of Generalized Foulkes Module*,
https://arxiv.org/abs/2110.01055

For integers `a, b ≥ 1` and `n = ab`, the Foulkes module is the complex permutation module of the
symmetric group `S_n` acting on the set partitions of `{1, …, n}` into `b` blocks of size `a`. The
abstract says that describing its decomposition into Specht modules is an open problem for
`a, b > 3`. The introduction recalls the conjecture of Foulkes about these modules: for `a ≤ b`,
the Foulkes module for partitions into `a` blocks of size `b` embeds into the Foulkes module for
partitions into `b` blocks of size `a`. For `a = 2` this follows from Thrall's decomposition, and the
paper notes that it is proven for `a ≤ 5`; it is open in general. `main` states Foulkes'
conjecture.

Formalization. A partition of `Fin n` into blocks of size `k` is a finset `P` of finsets of
`Fin n`, each of cardinality `k`, such that every `x` lies in exactly one of them. A permutation
`σ` acts by mapping every block. Over `ℂ`, an `S_n`-module homomorphism from the permutation
module on a finite `S_n`-set `Y` to the one on `X` is the same thing as a kernel `K` on `X × Y`
with `K (σ P) (σ Q) = K P Q` for all `σ`, acting by `f ↦ (P ↦ ∑ Q, K P Q * f Q)`. A kernel on all
pairs of finsets of finsets that is invariant under every `σ` restricts to such a kernel, and
every invariant kernel on `X × Y` extends by `0` to one, since `σ` maps partitions into blocks of
size `k` to partitions into blocks of size `k` and the other finsets to other finsets. So `main`
asks for an invariant kernel whose operator, from functions on partitions into blocks of size `b`
to functions on partitions into blocks of size `a`, is injective.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_arxiv_2110_01055

def IsUniformPartition {n : ℕ} (k : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ P, B.card = k) ∧ ∀ x : Fin n, ∃! B, B ∈ P ∧ x ∈ B

open Classical in
noncomputable def uniformPartitions (n k : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (IsUniformPartition k)

def permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  P.image fun B => B.map σ.toEmbedding

theorem main : ∀ a b : ℕ, 0 < a → a ≤ b →
    ∃ K : Finset (Finset (Fin (a * b))) → Finset (Finset (Fin (a * b))) → ℂ,
      (∀ σ : Equiv.Perm (Fin (a * b)), ∀ P Q, K (permAct σ P) (permAct σ Q) = K P Q) ∧
      ∀ f : Finset (Finset (Fin (a * b))) → ℂ,
        (∀ P ∈ uniformPartitions (a * b) a,
          ∑ Q ∈ uniformPartitions (a * b) b, K P Q * f Q = 0) →
        ∀ Q ∈ uniformPartitions (a * b) b, f Q = 0 := by
  sorry

end OMA.S_arxiv_2110_01055
