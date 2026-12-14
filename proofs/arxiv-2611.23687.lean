import OMAStatements.S_arxiv_2611_23687

open OMA.S_arxiv_2611_23687

namespace OMA.S_arxiv_2611_23687

-- adapted from `ReciprocityWork.invertX_poly` in OeisA190969.conjecture_1.lean
private theorem shiftCoeff_polynomial (r : CentralField) (p : Polynomial CentralField) :
    shiftCoeff r (algebraMap (Polynomial CentralField) Coeff p) =
      algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r p) := by
  have h := RatFunc.liftAlgHom_apply_div
    ((IsScalarTower.toAlgHom CentralField (Polynomial CentralField) Coeff).comp
      (Polynomial.taylorAlgHom r))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((RatFunc.algebraMap_injective CentralField).comp (Polynomial.taylor_injective r)))
    p 1
  simp only [map_one, div_one] at h
  exact h

private theorem shiftCoeff_X (r : CentralField) :
    shiftCoeff r RatFunc.X = RatFunc.X + algebraMap CentralField Coeff r := by
  rw [← RatFunc.algebraMap_X, shiftCoeff_polynomial, Polynomial.taylor_X, map_add,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rfl

private theorem modes_semiconj_X {A : Type*} [Ring A] [Algebra CentralField A]
    (coeff : Coeff →ₐ[CentralField] A) (Lneg : ℕ → A)
    (bracket : ∀ m : ℕ, coeff RatFunc.X * Lneg m - Lneg m * coeff RatFunc.X =
      algebraMap CentralField A (m : CentralField) * Lneg m)
    (parts : List ℕ) :
    SemiconjBy (parts.map Lneg).prod (coeff RatFunc.X)
      (coeff RatFunc.X - algebraMap CentralField A (parts.sum : CentralField)) := by
  induction parts with
  | nil => simp [SemiconjBy]
  | cons m parts ih =>
    have hm : SemiconjBy (Lneg m) (coeff RatFunc.X)
        (coeff RatFunc.X - algebraMap CentralField A (m : CentralField)) := by
      change Lneg m * coeff RatFunc.X = _
      rw [sub_mul, eq_sub_iff_add_eq, add_comm]
      exact (sub_eq_iff_eq_add.mp (bracket m)).symm
    have hc : Commute (Lneg m) (algebraMap CentralField A (parts.sum : CentralField)) :=
      (Algebra.commutes _ _).symm
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add, map_add, sub_sub]
      using (hm.sub_right hc).mul_left ih

private theorem semiconj_rational {A : Type*} [Ring A] [Algebra CentralField A]
    (left right : Coeff →ₐ[CentralField] A) (a : A)
    (hX : SemiconjBy a (left RatFunc.X) (right RatFunc.X)) (f : Coeff) :
    SemiconjBy a (left f) (right f) := by
  have hpoly (p : Polynomial CentralField) :
      SemiconjBy a (left (algebraMap (Polynomial CentralField) Coeff p))
        (right (algebraMap (Polynomial CentralField) Coeff p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using hp.add_right hq
    | monomial n c =>
      have hc : SemiconjBy a (left (algebraMap CentralField Coeff c))
          (right (algebraMap CentralField Coeff c)) := by
        rw [left.commutes, right.commutes]
        exact (Algebra.commutes c a).symm
      simpa only [RatFunc.algebraMap_monomial, RatFunc.C, map_mul, map_pow] using
        hc.mul_right (hX.pow_right n)
  refine RatFunc.induction_on (P := fun g => SemiconjBy a (left g) (right g)) f ?_
  intro p q hq
  let u : Coeffˣ := Units.mk0 _ (RatFunc.algebraMap_ne_zero hq)
  have hu : SemiconjBy a (↑(Units.map left.toMonoidHom' u) : A)
      (↑(Units.map right.toMonoidHom' u) : A) := hpoly q
  have hinv : SemiconjBy a (left (algebraMap (Polynomial CentralField) Coeff q)⁻¹)
      (right (algebraMap (Polynomial CentralField) Coeff q)⁻¹) := hu.units_inv_right
  simp only [div_eq_mul_inv, map_mul]
  exact (hpoly p).mul_right hinv

end OMA.S_arxiv_2611_23687

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23687.main := by
  intro A _ _ _ coeff Lneg bracket n parts _ _ hweight f
  apply semiconj_rational coeff (coeff.comp (shiftCoeff (-(n : CentralField))))
    (parts.reverse.map Lneg).prod _ f
  have hX := modes_semiconj_X coeff Lneg bracket parts.reverse
  rw [List.sum_reverse, hweight] at hX
  simpa only [AlgHom.comp_apply, shiftCoeff_X, map_add, coeff.commutes, map_neg,
    sub_eq_add_neg] using hX
