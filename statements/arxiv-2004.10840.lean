import Mathlib

/-!
# Additivity of the splitting-tree ideal

The Hein–Spinas conjecture, discussed in Section 3 of
https://doi.org/10.1002/malq.202200022 (https://arxiv.org/abs/2004.10840).

For every eventually unbounded family of functions, there is a family
of splitting-tree meager sets of at most the same size whose union is
not splitting-tree meager. This states add(I_SP) ≤ 𝔟.
-/

namespace OMA.S_arxiv_2004_10840

open Filter

def IsSplittingTree (T : Set (List Bool)) : Prop :=
  T.Nonempty ∧
    (∀ s t, t ∈ T → s <+: t → s ∈ T) ∧
    ∀ s ∈ T, ∃ k : ℕ, ∀ n ≥ k, ∀ i : Bool,
      ∃ t ∈ T, s <+: t ∧ t[n]? = some i

def branches (T : Set (List Bool)) : Set (ℕ → Bool) :=
  {x | ∀ n : ℕ, List.ofFn (fun i : Fin n => x i.val) ∈ T}

def IsSPNowhereDense (A : Set (ℕ → Bool)) : Prop :=
  ∀ T, IsSplittingTree T →
    ∃ S, IsSplittingTree S ∧ S ⊆ T ∧ Disjoint (branches S) A

def IsSPMeager (A : Set (ℕ → Bool)) : Prop :=
  ∃ B : ℕ → Set (ℕ → Bool), (∀ n, IsSPNowhereDense (B n)) ∧ A ⊆ ⋃ n, B n

theorem main :
    ∀ U : Set (ℕ → ℕ),
      (¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) →
      ∃ A : U → Set (ℕ → Bool), (∀ f, IsSPMeager (A f)) ∧
        ¬ IsSPMeager (⋃ f, A f) := by
  sorry

end OMA.S_arxiv_2004_10840
