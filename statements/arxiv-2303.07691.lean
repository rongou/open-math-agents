import Mathlib

/-!
# Addition for intermediate closure operators

Ondřej F. K. Kalenda and Matias Raja, *Topologies related to (I)-envelopes*, Lemma 4.8(b).
https://arxiv.org/abs/2303.07691

For translation-invariant operators satisfying the hypotheses of Lemma 4.1, the sum
of two intermediate closures lies in the twice-iterated intermediate closure of
the sum. A finite cover is represented by a sequence that is eventually empty.
-/

namespace OMA.S_arxiv_2303_07691

open Set
open scoped Pointwise

def translate {X : Type*} [Add X] (x : X) (A : Set X) : Set X := (x + ·) '' A

def intermediate {X : Type*} (α β : Set X → Set X) (finite : Bool)
    (A : Set X) : Set X :=
  {x | ∀ D : ℕ → Set X, (⋃ n, D n) = A →
    (finite = true → ∃ N : ℕ, ∀ n ≥ N, D n = ∅) →
    x ∈ β (⋃ n, α (D n))}

theorem main : ∀ {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (α β : Set X → Set X) (hαEmpty : α ∅ = ∅) (hβEmpty : β ∅ = ∅)
    (hαExt : ∀ A, A ⊆ α A) (hβExt : ∀ A, A ⊆ β A)
    (hαMono : Monotone α) (hβUnion : ∀ A B, β (A ∪ B) = β A ∪ β B)
    (hβα : ∀ A, β A ⊆ α A)
    (hαTr : ∀ x A, α (translate x A) = translate x (α A))
    (hβTr : ∀ x A, β (translate x A) = translate x (β A))
    (finite : Bool) (A B : Set X),
    intermediate α β finite A + intermediate α β finite B ⊆
      intermediate α β finite (intermediate α β finite (A + B)) := by
  sorry

end OMA.S_arxiv_2303_07691
