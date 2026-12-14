import Mathlib

open Set Filter Topology Function
open scoped symmDiff

namespace OMA.S_mo_446865

/-!
MathOverflow 446865, https://mathoverflow.net/questions/446865

We work in the concrete algebra of operators from Argument 2. Only sequential
strong closure and faithfulness of its Gelfand representation are needed.
The proposed measure is specified by its defining property: the continuous
transform agrees with the indicator of the inverse image off a meagre set.
We use the clopen representatives of the post. We also recover the actual clopen
representative for the union and identify every strong sequential limit.
-/

theorem main :
    ∀ (H X : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (A : StarSubalgebra ℂ (H →L[ℂ] H))
      (Γ : A →⋆ₐ[ℂ] C(X, ℂ)) (T : A) (μ : Set ℂ → A),
    Function.Injective Γ →
    (∀ (S : ℕ → A) (Q : H →L[ℂ] H),
      (∀ v, Tendsto (fun n => A.subtype (S n) v) atTop (𝓝 (Q v))) → Q ∈ A) →
    (∀ B, MeasurableSet B → ∃ K : Set X, IsClopen K ∧
      IsMeagre ((Γ T ⁻¹' B) ∆ K) ∧
      ∀ x, Γ (μ B) x = K.indicator (fun _ => (1 : ℂ)) x) →
    ∀ M : ℕ → Set ℂ, (∀ n, MeasurableSet (M n)) → Pairwise (Disjoint on M) →
      (∀ v, HasSum (fun n => A.subtype (μ (M n)) v) (A.subtype (μ (⋃ n, M n)) v)) ∧
      (∀ Q : H →L[ℂ] H,
        (∀ v, Tendsto (fun k => ∑ n ∈ Finset.range k, A.subtype (μ (M n)) v)
          atTop (𝓝 (Q v))) → Q = A.subtype (μ (⋃ n, M n))) ∧
      ∀ Q : A, (∀ v, Tendsto (fun k => ∑ n ∈ Finset.range k, A.subtype (μ (M n)) v)
          atTop (𝓝 (A.subtype Q v))) →
        ∃ K : Set X, IsClopen K ∧ IsMeagre ((Γ T ⁻¹' (⋃ n, M n)) ∆ K) ∧
          ∀ x, Γ Q x = K.indicator (fun _ => (1 : ℂ)) x := by
  sorry

end OMA.S_mo_446865
