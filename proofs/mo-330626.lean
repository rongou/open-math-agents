import OMAStatements.S_mo_330626
import Mathlib

namespace OMA.P330626

open AlgebraicGeometry CategoryTheory

abbrev R := ℕ → ZMod 2

lemma sq_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

def M : Submonoid R where
  carrier := {s | {n | s n = 0}.Finite}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, mul_eq_zero] at *
    exact (ha.union hb)
  one_mem' := by simp

lemma surj : Function.Surjective (algebraMap R (Localization M)) := by
  intro y
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective M y
  refine ⟨r, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, IsLocalization.eq_iff_exists M]
  refine ⟨s, ?_⟩
  funext n
  simp only [Pi.mul_apply]
  rw [mul_comm (r n), ← mul_assoc, sq_self]

lemma mem_ker_fin (r : R) (h : algebraMap R (Localization M) r = 0) :
    {n | r n ≠ 0}.Finite := by
  obtain ⟨⟨m, hm⟩, hmr⟩ := (IsLocalization.map_eq_zero_iff M _ r).1 h
  refine Set.Finite.subset hm ?_
  intro n hn
  have := congrFun hmr n
  simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
  simp only [Set.mem_ofPred_eq] at hn ⊢
  tauto

lemma not_fg : ¬ (RingHom.ker (algebraMap R (Localization M))).FG := by
  rintro ⟨F, hF⟩
  have hfin : (⋃ g ∈ F, {n | g n ≠ 0}).Finite := by
    refine Set.Finite.biUnion F.finite_toSet fun g hg => mem_ker_fin g ?_
    have : g ∈ RingHom.ker (algebraMap R (Localization M)) := hF ▸ Ideal.subset_span hg
    simpa using this
  obtain ⟨N, hN⟩ := hfin.infinite_compl.nonempty
  have hsub : Ideal.span (F : Set R) ≤ RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ZMod 2) N) := by
    rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hN
    have := hN g hg
    simpa using this
  have hmem : Pi.single N 1 ∈ RingHom.ker (algebraMap R (Localization M)) := by
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff M]
    refine ⟨⟨fun n => if n = N then 0 else 1, ?_⟩, ?_⟩
    · show {n | (if n = N then (0 : ZMod 2) else 1) = 0}.Finite
      refine (Set.finite_singleton N).subset ?_
      intro n hn
      by_contra h
      simp [show n ≠ N from h] at hn
    · funext n
      by_cases h : n = N <;> simp [h]
  rw [← hF] at hmem
  have := hsub hmem
  simp at this

end OMA.P330626

theorem OMA.solution : type_of% @OMA.S_mo_330626.main := by
  intro H
  let φ : CommRingCat.of OMA.P330626.R ⟶ CommRingCat.of (Localization OMA.P330626.M) :=
    CommRingCat.ofHom (algebraMap OMA.P330626.R (Localization OMA.P330626.M))
  have hci : AlgebraicGeometry.IsClosedImmersion (AlgebraicGeometry.Spec.map φ) :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective φ OMA.P330626.surj
  have hfl : AlgebraicGeometry.Flat (AlgebraicGeometry.Spec.map φ) := by
    rw [AlgebraicGeometry.Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ OMA.P330626.M)
  have := H _ _ (AlgebraicGeometry.Spec.map φ) inferInstance hfl
  rw [AlgebraicGeometry.LocallyOfFinitePresentation.SpecMap_iff] at this
  have hfp : Algebra.FinitePresentation OMA.P330626.R (Localization OMA.P330626.M) :=
    RingHom.finitePresentation_algebraMap.mp this
  apply OMA.P330626.not_fg
  exact Algebra.FinitePresentation.ker_fG_of_surjective
    (Algebra.ofId OMA.P330626.R (Localization OMA.P330626.M)) OMA.P330626.surj
