import OMAStatements.S_mo_143633
import Mathlib

/-!
The statement is false. Take k = ℚ and A = ℝ: every finite module over any ring is a quotient
of a finite free module, so the hypothesis holds. An immersion is locally of finite type, so
the composite i ≫ g = Spec.map (algebraMap ℚ ℝ) would be locally of finite type, hence ℝ
would be a finitely generated ℚ-algebra, a quotient of a polynomial ring in finitely many
variables over ℚ, which is countable. But ℝ is uncountable.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143633.main) := by
  intro h
  obtain ⟨Y, g, hg, i, hi, heq⟩ := h ℚ ℝ (fun M _ _ _ => Module.Finite.exists_fin' ℝ M)
  have hlft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ))) := by
    rw [← heq]
    infer_instance
  have h2 : (algebraMap ℚ ℝ).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hlft
  have h3 : Algebra.FiniteType ℚ ℝ := RingHom.finiteType_algebraMap.mp h2
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h3
  have h4 : Cardinal.mk ℝ ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_surjective hf).trans (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have h5 : Countable ℝ := Cardinal.mk_le_aleph0_iff.mp h4
  exact Cardinal.not_countable_real Set.countable_univ
