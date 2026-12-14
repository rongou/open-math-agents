import Mathlib

/-! Covering lemmas in Hochman's paper: do the local density hypotheses force the
proposed covering inclusion or the claimed lower bound for shifted overlap?
https://mathoverflow.net/questions/328417 -/
namespace OMA.S_mo_328417

noncomputable def blocks (I' : Finset ℤ) (k : ℤ) : Finset ℤ :=
  I'.biUnion (fun i => Finset.Icc i (i+k))

def overlap (S : Finset ℤ) (k : ℤ) : Finset ℤ :=
  S ∩ S.image (fun x => x-k)

theorem main : ∀ (n m : ℤ) (δ : ℝ) (I J I' : Finset ℤ),
    0 < m → m < n → 0 < δ → δ < 1 → I.Nonempty → J.Nonempty →
    I ⊆ Finset.Icc 0 (n-m) → J ⊆ Finset.Icc 0 n →
    (∀ i ∈ I, (1-δ)*(m : ℝ) ≤ ((J ∩ Finset.Icc i (i+m)).card : ℝ)) →
    I' ⊆ I → I ⊆ blocks I' m →
    (∀ i ∈ I', ∀ j ∈ I', i < j → i+m < j) →
    ∀ ℓ : ℤ, 0 < ℓ → ℓ < m →
    ∃ J' : Finset ℤ, J' ⊆ J ∧
      (J ∩ blocks I' (m-ℓ) ⊆ overlap J' ℓ ∨
        (1-δ-(ℓ:ℝ)/(m:ℝ))*(I.card : ℝ) ≤ ((overlap J' ℓ).card : ℝ)) := by
  sorry
end OMA.S_mo_328417
