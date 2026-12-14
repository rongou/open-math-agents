import OMAStatements.S_mo_255626
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_255626.main := by
  intro C k _ _ _ _ _ _ _ H S E hS hE hcl
  apply hE
  clear hE
  induction hcl with
  | zero =>
    refine ⟨?_, ?_⟩
    · have hempty : { n : ℤ | Nontrivial (H.obj 0 n) } = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_nontrivial_iff_subsingleton]
        exact H.zero_subsingleton n
      rw [hempty]
      exact Set.finite_empty
    · intro n
      let := H.addCommGroup 0 n
      let := H.module 0 n
      have := H.zero_subsingleton n
      exact ⟨⟨∅, by
        ext x
        simp only [Submodule.mem_top, iff_true]
        rw [Subsingleton.elim x 0]
        exact Submodule.zero_mem _⟩⟩
  | gen => exact hS
  | @iso X Y he _ ih =>
    rcases he with ⟨e⟩
    refine ⟨?_, ?_⟩
    · refine ih.1.subset ?_
      intro n hn
      let := H.addCommGroup X n
      let := H.addCommGroup Y n
      let := H.module X n
      let := H.module Y n
      exact (H.iso_equiv e n).symm.toEquiv.nontrivial_congr.mp hn
    · intro n
      let := H.addCommGroup X n
      let := H.addCommGroup Y n
      let := H.module X n
      let := H.module Y n
      have := ih.2 n
      exact Module.Finite.equiv (H.iso_equiv e n)
  | @shift X m _ ih =>
    refine ⟨?_, ?_⟩
    · have hsub : { n : ℤ | Nontrivial (H.obj (X⟦m⟧) n) } ⊆
          (fun t : ℤ => t + m) '' { t : ℤ | Nontrivial (H.obj X t) } := by
        intro n hn
        refine ⟨n - m, ?_, sub_add_cancel n m⟩
        let := H.addCommGroup (X⟦m⟧) n
        let := H.addCommGroup X (n - m)
        let := H.module (X⟦m⟧) n
        let := H.module X (n - m)
        exact (H.shift_equiv X m n).toEquiv.nontrivial_congr.mp hn
      exact (ih.1.image _).subset hsub
    · intro n
      let := H.addCommGroup (X⟦m⟧) n
      let := H.addCommGroup X (n - m)
      let := H.module (X⟦m⟧) n
      let := H.module X (n - m)
      have := ih.2 (n - m)
      exact Module.Finite.equiv (H.shift_equiv X m n).symm
  | cofiber T hT _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · have hsub : { n : ℤ | Nontrivial (H.obj T.obj₃ n) } ⊆
          { n : ℤ | Nontrivial (H.obj T.obj₂ n) } ∪
          (fun t : ℤ => t + 1) '' { t : ℤ | Nontrivial (H.obj T.obj₁ t) } := by
        intro n hn
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        rcases hnot with ⟨hnot₂, hnot₁⟩
        have hsub₂ : Subsingleton (H.obj T.obj₂ n) := not_nontrivial_iff_subsingleton.mp hnot₂
        have hsub₁ : Subsingleton (H.obj T.obj₁ (n - 1)) := by
          apply not_nontrivial_iff_subsingleton.mp
          intro hnt₁
          apply hnot₁
          exact ⟨n - 1, hnt₁, sub_add_cancel n 1⟩
        let := H.addCommGroup T.obj₂ n
        let := H.addCommGroup T.obj₃ n
        let := H.addCommGroup T.obj₁ (n - 1)
        let := H.module T.obj₂ n
        let := H.module T.obj₃ n
        let := H.module T.obj₁ (n - 1)
        rcases H.triangle_exact T hT n with ⟨f, g, hex⟩
        rcases hn with ⟨x, y, hxy⟩
        have hgx : g x = 0 := Subsingleton.elim _ _
        have hgy : g y = 0 := Subsingleton.elim _ _
        have hxker : x ∈ LinearMap.range f := by rw [← hex]; exact hgx
        have hyker : y ∈ LinearMap.range f := by rw [← hex]; exact hgy
        rcases hxker with ⟨a, rfl⟩
        rcases hyker with ⟨b, rfl⟩
        exact hxy (congrArg f (Subsingleton.elim a b))
      exact (ih₂.1.union (ih₁.1.image _)).subset hsub
    · intro n
      let := H.addCommGroup T.obj₂ n
      let := H.addCommGroup T.obj₃ n
      let := H.addCommGroup T.obj₁ (n - 1)
      let := H.module T.obj₂ n
      let := H.module T.obj₃ n
      let := H.module T.obj₁ (n - 1)
      have := ih₂.2 n
      have := ih₁.2 (n - 1)
      rcases H.triangle_exact T hT n with ⟨f, g, hex⟩
      have hfin_ker : Module.Finite k (LinearMap.ker g) := by
        rw [hex]
        exact Module.Finite.range f
      have : IsNoetherianRing k := by
        constructor
        intro I
        by_cases hI : ∃ x ∈ I, x ≠ (0 : k)
        · rcases hI with ⟨x, hxI, hx0⟩
          have h1 : (1 : k) ∈ I := by
            simpa [inv_mul_cancel₀ hx0] using I.smul_mem x⁻¹ hxI
          refine ⟨{1}, ?_⟩
          ext y
          simp only [Finset.coe_singleton, Submodule.mem_span_singleton, smul_eq_mul, mul_one,
            exists_eq, true_iff]
          simpa using I.smul_mem y h1
        · push Not at hI
          refine ⟨∅, ?_⟩
          ext y
          simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot]
          exact ⟨fun hy => hy ▸ I.zero_mem, fun hy => hI y hy⟩
      have : IsNoetherian k (H.obj T.obj₁ (n - 1)) :=
        isNoetherian_of_isNoetherianRing_of_finite k _
      have hfin_range_g : Module.Finite k (LinearMap.range g) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range g))
      have hfin_quot : Module.Finite k (H.obj T.obj₃ n ⧸ LinearMap.ker g) :=
        Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
