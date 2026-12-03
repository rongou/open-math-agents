import Mathlib

/-!
# Doubling on finite abelian groups

Fabio Nicola and Federico Riccardi, *The Hudson theorem in LCA groups and
infinite quantum spin systems*, Section 6.1.
https://arxiv.org/abs/2507.13154

On a finite discrete abelian group, doubling is bijective exactly when
the group has odd order. In this case doubling preserves counting Haar measure.
-/

namespace OMA.S_arxiv_2507_13154

open MeasureTheory

theorem main : ∀ (A : Type*) [AddCommGroup A] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A],
    (Function.Bijective (fun x : A => x + x) ↔ Odd (Fintype.card A)) ∧
    (Odd (Fintype.card A) →
      MeasurePreserving (fun x : A => x + x) Measure.count Measure.count) := by
  sorry

end OMA.S_arxiv_2507_13154
