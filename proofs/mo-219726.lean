import OMAStatements.S_mo_219726
import Mathlib

namespace OMA.Yo

open OMA.S_mo_219726

universe u

noncomputable def repEquiv {k : Type u} [CommRing k] {n : ℕ}
    (es : Set (MvPolynomial (Fin n) k)) (R : Type u) [CommRing R] [Algebra k R] :
    ((MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R) ≃ Solutions es R where
  toFun g := ⟨fun i => g (Ideal.Quotient.mk (Ideal.span es) (MvPolynomial.X i)), by
    intro p hp
    have h : MvPolynomial.aeval
        (fun i => g (Ideal.Quotient.mk (Ideal.span es) (MvPolynomial.X i))) =
        g.comp (Ideal.Quotient.mkₐ k (Ideal.span es)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    rw [h]
    show g (Ideal.Quotient.mk (Ideal.span es) p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp), map_zero]⟩
  invFun x := Ideal.Quotient.liftₐ (Ideal.span es) (MvPolynomial.aeval x.val) (by
    intro a ha
    have hle : Ideal.span es ≤ RingHom.ker (MvPolynomial.aeval (R := k) x.val) :=
      Ideal.span_le.2 (fun p hp => RingHom.mem_ker.2 (x.property p hp))
    exact RingHom.mem_ker.1 (hle ha))
  left_inv g := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    simp
    refine (Ideal.Quotient.lift_mk (Ideal.span es) _ _).trans ?_
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    simp
    refine (Ideal.Quotient.lift_mk (Ideal.span es) _ _).trans ?_
    simp

lemma repEquiv_nat {k : Type u} [CommRing k] {n : ℕ}
    (es : Set (MvPolynomial (Fin n) k)) {R T : Type u} [CommRing R] [Algebra k R]
    [CommRing T] [Algebra k T] (f : R →ₐ[k] T)
    (g : (MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R) :
    repEquiv es T (f.comp g) = mapSolutions es f (repEquiv es R g) :=
  Subtype.ext rfl

lemma yoneda {k : Type u} [CommRing k] (A B : Type u) [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B]
    (θ : ∀ (R : Type u) [CommRing R] [Algebra k R], (A →ₐ[k] R) ≃ (B →ₐ[k] R))
    (hθ : ∀ (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (g : A →ₐ[k] R), θ T (f.comp g) = f.comp (θ R g)) :
    Nonempty (A ≃ₐ[k] B) := by
  have h1 : ((θ B).symm (AlgHom.id k B)).comp (θ A (AlgHom.id k A)) = AlgHom.id k B := by
    have h := hθ A B ((θ B).symm (AlgHom.id k B)) (AlgHom.id k A)
    rw [AlgHom.comp_id, Equiv.apply_symm_apply] at h
    exact h.symm
  have h2 : (θ A (AlgHom.id k A)).comp ((θ B).symm (AlgHom.id k B)) = AlgHom.id k A := by
    apply (θ A).injective
    rw [hθ B A (θ A (AlgHom.id k A)) ((θ B).symm (AlgHom.id k B)), Equiv.apply_symm_apply,
      AlgHom.comp_id]
  exact ⟨AlgEquiv.ofAlgHom _ _ h1 h2⟩

end OMA.Yo

open OMA.Yo OMA.S_mo_219726 in
theorem OMA.solution : type_of% @OMA.S_mo_219726.main := by
  intro k _ n m E F es fs A B
  refine ⟨⟨fun R _ _ => repEquiv es R, fun R T _ _ _ _ f g => repEquiv_nat es f g⟩, ?_⟩
  rintro ⟨e, he⟩
  have key : Nonempty ((MvPolynomial (Fin n) k ⧸ Ideal.span es) ≃ₐ[k]
      (MvPolynomial (Fin m) k ⧸ Ideal.span fs)) := by
    refine yoneda (k := k) _ _
      (fun R _ _ => ((repEquiv es R).trans (e R)).trans (repEquiv fs R).symm) ?_
    intro R T _ _ _ _ f g
    simp only [Equiv.trans_apply]
    rw [Equiv.symm_apply_eq, repEquiv_nat fs, Equiv.apply_symm_apply, repEquiv_nat es, he]
  exact key
