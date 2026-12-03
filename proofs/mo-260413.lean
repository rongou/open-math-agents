import OMAStatements.S_mo_260413
import Mathlib
open CategoryTheory MonoidalCategory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_260413.main := by
  classical
  intro G _ _ A B C D _ _ _ _ _ I J _ _ L R K N _ _ l r
  let x (i : I) (k : K i) := l i k ≫ (L.inc i ▷ C) ≫ (α_ A B C).hom
  let F : Matrix (Σ j, N j) (Σ i, K i) ℂ := fun j i => (r j.1).repr (x i.1 i.2 ≫ (A ◁ R.proj j.1)) j.2
  refine ⟨F, ?_, ?_⟩
  · intro i k
    change _ = x i k
    simp only [F, ← Linear.smul_comp, ← Preadditive.sum_comp, Module.Basis.sum_repr, Category.assoc, ← whiskerLeft_comp, ← Preadditive.comp_sum, ← whiskerLeft_sum, R.total, whiskerLeft_id, Category.comp_id]
  · intro M h
    ext ⟨j,n⟩ ⟨i,k⟩
    have hh := congrArg (fun f => f ≫ (A ◁ R.proj j)) (h i k)
    change (∑ t, ∑ b, M ⟨t,b⟩ ⟨i,k⟩ • (r t b ≫ (A ◁ R.inc t))) ≫ (A ◁ R.proj j) = x i k ≫ (A ◁ R.proj j) at hh
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← whiskerLeft_comp] at hh
    rw [Finset.sum_eq_single j] at hh
    · simp only [R.diag, whiskerLeft_id, Category.comp_id] at hh
      have z := congrArg (fun f => (r j).repr f n) hh
      simpa [F, Finsupp.finsetSum_apply, Finsupp.single_apply] using z
    · intro t _ ht; simp [R.offDiag t j ht]
    · simp
