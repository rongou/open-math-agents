import OMAStatements.S_mo_476866
import Mathlib

-- Problem: mo-476866
-- Upstream: https://mathoverflow.net/questions/476866
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_476866 MvPolynomial

namespace OMA.Aux_mo_476866

lemma lower {A : Type} [CommRing A] [IsDomain A] (d : A) (k : Type) [Field k]
    (n : ℕ) (e : A ≃+* MvPolynomial (Fin (n+1)) k) (he : e d = X (Fin.last n)) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away d) := by
  let v : Fin (n+1) → MvPolynomial (Fin n) k :=
    Fin.lastCases (motive := fun _ => MvPolynomial (Fin n) k) 1 X
  let g := (aeval v).toRingHom.comp e.toRingHom
  have gd : g d = 1 := by
    change aeval v (e d) = 1
    simp [he, v]
  have hd : d ≠ 0 := by
    intro h
    simp [h] at gd
  have h1 : d ≠ 1 := by
    intro h
    rw [h, map_one] at he
    have := congrArg (constantCoeff : MvPolynomial (Fin (n+1)) k →+* k) he
    simp at this
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors hd
  let B := Localization.Away d
  let : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hm
  have hu : IsUnit (g d) := gd.symm ▸ isUnit_one
  let f : B →+* MvPolynomial (Fin n) k := IsLocalization.Away.lift d hu
  have hf : Function.Surjective f := by
    intro p
    refine ⟨algebraMap A B (e.symm (rename Fin.castSucc p)), ?_⟩
    rw [show f = IsLocalization.Away.lift d hu from rfl, IsLocalization.Away.lift_eq]
    change aeval v (e (e.symm _)) = _
    rw [RingEquiv.apply_symm_apply]
    have h : (aeval v).comp (rename Fin.castSucc) = AlgHom.id k _ := by
      ext i
      simp [v]
    exact DFunLike.congr_fun h p
  have hn : algebraMap A B (d - 1) ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective B hm)).mpr (sub_ne_zero.mpr h1)
  have hz : f (algebraMap A B (d - 1)) = 0 := by
    rw [show f = IsLocalization.Away.lift d hu from rfl, IsLocalization.Away.lift_eq,
      map_sub, gd, map_one, sub_self]
  simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card] using
    ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero hn) hz

lemma symmRing (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (symmetricSubalgebra (Fin n) R) ∧
    Algebra.FinitePresentation R (symmetricSubalgebra (Fin n) R) ∧
    ringKrullDim (symmetricSubalgebra (Fin n) R) = ringKrullDim R + n := by
  let e := esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  refine ⟨isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective,
    Algebra.FinitePresentation.equiv e, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma glRing (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (glCharRing R n) ∧
    Algebra.FinitePresentation R (glCharRing R n) ∧
    ringKrullDim (glCharRing R n) ≤ ringKrullDim R + (n + 1 : ℕ) := by
  obtain ⟨hN, hF, hD⟩ := symmRing R (n+1)
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [← hD]
  let M := Submonoid.powers (detChar R n)
  refine Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap _ (glCharRing R n))) ?_
  intro a b h
  exact (IsLocalization.orderEmbedding M (glCharRing R n)).strictMono
    (show a.asIdeal < b.asIdeal from h)

end OMA.Aux_mo_476866

open OMA.Aux_mo_476866

theorem OMA.solution : type_of% @OMA.S_mo_476866.main := by
  refine ⟨?_, symmRing, glRing, ?_⟩
  · intro R _ ι I h x y
    let c := TwoSidedIdeal.orderIsoRingCon I
    obtain ⟨a, rfl⟩ := c.mk'_surjective x
    obtain ⟨b, rfl⟩ := c.mk'_surjective y
    change Commute (c.mk' a) (c.mk' b)
    induction a using FreeAlgebra.induction with
    | grade0 r => exact Commute.map (Algebra.commutes r b) c.mk'
    | mul _ _ ha hb => rw [map_mul]; exact ha.mul_left hb
    | add _ _ ha hb => rw [map_add]; exact ha.add_left hb
    | grade1 i =>
      induction b using FreeAlgebra.induction with
      | grade0 r => exact Commute.map (Algebra.commutes r (FreeAlgebra.ι R i)).symm c.mk'
      | mul _ _ ha hb => rw [map_mul]; exact ha.mul_right hb
      | add _ _ ha hb => rw [map_add]; exact ha.add_right hb
      | grade1 j =>
        have hz : c.mk' (FreeAlgebra.ι R i * FreeAlgebra.ι R j -
            FreeAlgebra.ι R j * FreeAlgebra.ι R i) = c.mk' 0 := c.eq.mpr (h i j)
        rw [map_zero, map_sub, map_mul, map_mul, sub_eq_zero] at hz
        exact hz
  · intro k _ n
    apply le_antisymm
    · simpa [ringKrullDim_eq_zero_of_field] using (glRing k n).2.2
    · exact lower (detChar k n) k n
        (esymmAlgEquiv _ k (Fintype.card_fin (n+1))).symm.toRingEquiv
        (esymmAlgEquiv_symm_apply k (Fintype.card_fin (n+1)) (Fin.last n))
