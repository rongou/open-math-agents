import OMAStatements.S_arxiv_2204_13202
import Mathlib

open scoped TensorProduct

theorem OMA.descent_aux {k K A : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A]
    {ι : Type*} (b : Module.Basis ι K A) (K₀ : IntermediateField k K)
    (h1 : ∀ i, b.repr 1 i ∈ K₀) (hmul : ∀ i j l, b.repr (b i * b j) l ∈ K₀)
    (S : Set A) (hS : ∀ s ∈ S, ∀ i, b.repr s i ∈ K₀) :
    ∃ A₀ : Subalgebra K₀ A, S ⊆ A₀ ∧
      ∃ e : (K ⊗[K₀] A₀) ≃ₐ[K] A, ∀ (x : K) (a : A₀), e (x ⊗ₜ a) = x • (a : A) := by
  classical
  haveI : Module.IsTorsionFree K₀ K := DivisionSemiring.to_moduleIsTorsionFree
  have hmem : ∀ a : A, (∀ i, b.repr a i ∈ K₀) → a ∈ Submodule.span K₀ (Set.range b) := by
    intro a ha
    rw [Module.Basis.mem_span_iff_repr_mem]
    intro i
    exact ⟨⟨_, ha i⟩, rfl⟩
  have h_one : (1 : A) ∈ Submodule.span K₀ (Set.range b) := hmem 1 h1
  have h_mul : ∀ x y, x ∈ Submodule.span K₀ (Set.range b) →
      y ∈ Submodule.span K₀ (Set.range b) → x * y ∈ Submodule.span K₀ (Set.range b) := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hmem _ (hmul i j)
  refine ⟨(Submodule.span K₀ (Set.range b)).toSubalgebra h_one h_mul, ?_, ?_⟩
  · intro s hs
    exact hmem s (hS s hs)
  · let b₀ : Module.Basis ι K₀ ((Submodule.span K₀ (Set.range b)).toSubalgebra h_one h_mul) :=
      b.restrictScalars K₀
    have hb₀ : ∀ i, (b₀ i : A) = b i := fun i => b.restrictScalars_apply K₀ i
    let B : Module.Basis ι K
        (K ⊗[K₀] ((Submodule.span K₀ (Set.range b)).toSubalgebra h_one h_mul)) :=
      Algebra.TensorProduct.basis K b₀
    let f : K ⊗[K₀] ((Submodule.span K₀ (Set.range b)).toSubalgebra h_one h_mul) →ₐ[K] A :=
      Algebra.TensorProduct.lift (Algebra.ofId K A)
        ((Submodule.span K₀ (Set.range b)).toSubalgebra h_one h_mul).val
        (fun x y => Algebra.commute_algebraMap_left x (y : A))
    have hf : ∀ (x : K) (a : (Submodule.span K₀ (Set.range b)).toSubalgebra h_one h_mul),
        f (x ⊗ₜ a) = x • (a : A) := by
      intro x a
      rw [Algebra.smul_def]
      rfl
    have hfB : ∀ i, f (B i) = b i := by
      intro i
      rw [Algebra.TensorProduct.basis_apply, hf, one_smul, hb₀]
    have hlin : f.toLinearMap = (B.equiv b (Equiv.refl _)).toLinearMap := by
      refine B.ext (fun i => ?_)
      simp [hfB]
    have hbij : Function.Bijective f := by
      have h := (B.equiv b (Equiv.refl _)).bijective
      have h2 : (f : K ⊗[K₀] ((Submodule.span K₀ (Set.range b)).toSubalgebra h_one h_mul) → A) =
          (B.equiv b (Equiv.refl _)) := by
        funext x
        exact LinearMap.congr_fun hlin x
      rw [h2]; exact h
    exact ⟨AlgEquiv.ofBijective f hbij, fun x a => hf x a⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main := by
  intro k K A _ _ _ _ _ _ S
  classical
  have hT : (Set.range (fun q : Fin (Module.finrank K A) × Fin (Module.finrank K A) ×
        Fin (Module.finrank K A) =>
          (Module.finBasis K A).repr ((Module.finBasis K A) q.1 * (Module.finBasis K A) q.2.1)
            q.2.2) ∪
      Set.range (fun i : Fin (Module.finrank K A) => (Module.finBasis K A).repr 1 i) ∪
      Set.range (fun q : S × Fin (Module.finrank K A) =>
        (Module.finBasis K A).repr (q.1 : A) q.2)).Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  refine ⟨IntermediateField.adjoin k _, IntermediateField.fg_adjoin_of_finite hT, ?_⟩
  refine OMA.descent_aux (Module.finBasis K A) _ ?_ ?_ (↑S : Set A) ?_
  · intro i
    exact IntermediateField.subset_adjoin k _ (Or.inl (Or.inr ⟨i, rfl⟩))
  · intro i j l
    exact IntermediateField.subset_adjoin k _ (Or.inl (Or.inl ⟨(i, j, l), rfl⟩))
  · intro s hs i
    exact IntermediateField.subset_adjoin k _ (Or.inr ⟨(⟨s, Finset.mem_coe.1 hs⟩, i), rfl⟩)
