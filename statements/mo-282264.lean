import Mathlib

/-! # What does $L(A,\mathbb{R})$ mean?
https://mathoverflow.net/questions/282264

We compare the least-model specifications for the relative constructible
universes by comparing their admissible classes. An ambient hypothesis `inner`
specifies the inner models under consideration; only their transitivity and
closure under pairing are needed. The real line is represented by the set of
subsets of omega (the set-theoretic convention for reals).
-/
namespace OMA.S_mo_282264

open ZFSet

theorem main :
    ∀ (inner : (ZFSet → Prop) → Prop),
      (∀ M, inner M →
        (∀ ⦃x y : ZFSet⦄, x ∈ y → M y → M x) ∧
        (∀ ⦃x y : ZFSet⦄, M x → M y → M ({x, y} : ZFSet))) →
      ∀ A : ZFSet,
        (let R : ZFSet := powerset omega
         (∀ M, (inner M ∧ M A ∧ M R) ↔ (inner M ∧ M ({A, R} : ZFSet))) ∧
         (∀ L : ZFSet → Prop,
           (inner L ∧ L A ∧ L R ∧
             ∀ M, inner M → M A → M R → ∀ x, L x → M x) ↔
           (inner L ∧ L ({A, R} : ZFSet) ∧
             ∀ M, inner M → M ({A, R} : ZFSet) → ∀ x, L x → M x)) ∧
         (A ⊆ R → ∀ M, (inner M ∧ M (A ∪ R)) ↔ (inner M ∧ M R))) := by
  sorry

end OMA.S_mo_282264
