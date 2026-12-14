import OMAStatements.S_arxiv_2203_11422

open OMA.S_arxiv_2203_11422 PowerSeries

theorem base_order (p m : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m) :
    (((1 + X : PowerSeries (ZMod p))^m - 1)).order = 1 := by
  apply (order_eq_nat (n := 1)).mpr
  constructor
  · have hc : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp hm
    simpa [map_sub, coeff_one_pow, coeff_one, coeff_one_X] using hc
  · intro i hi
    have : i = 0 := by omega
    subst i
    simp [coeff_zero_eq_constantCoeff_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11422.main := by
  intro p t m hp hp' hm
  let R := PowerSeries (ZMod p)
  letI : CharP R p := charP_of_injective_ringHom C_injective p
  let x : R := X
  let a : R := (1+x)^m - 1
  have ha : a.order = 1 := base_order p m hm
  have hnum : (1+x)^(p^t*m) - 1 = a^(p^t) := by
    have h : a + 1 = (1+x)^m := sub_add_cancel _ _
    calc
      (1+x)^(p^t*m) - 1 = (a+1)^(p^t) - 1 := by rw [h, ← pow_mul, Nat.mul_comm]
      _ = a^(p^t) := by rw [add_pow_char_pow a 1 p t, one_pow, add_sub_cancel_right]
  have htwo : (2 : ZMod p) ≠ 0 := by
    have hnd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp'
    exact mt (ZMod.natCast_eq_zero_iff 2 p).mp hnd
  have hd : ((2+x)⁻¹ : R).order = 0 := by
    apply order_zero_of_unit
    apply isUnit_iff_constantCoeff.mpr
    rw [constantCoeff_inv]
    have hcd : constantCoeff (2 + x : R) = (2 : ZMod p) := by
      simp only [x, map_add, constantCoeff_X, add_zero]
      exact map_ofNat (constantCoeff : R →+* ZMod p) 2
    rw [hcd]
    exact (inv_ne_zero htwo).isUnit
  have ho : (reducedAlexander p (p^t*m)).order = ↑(p^t : ℕ) := by
    change (-(((1+x)^(p^t*m)-1)*(2+x)⁻¹)).order = _
    rw [hnum, order_neg, order_mul, order_pow, ha, hd, add_zero]
    simp
  refine ⟨?_, ho⟩
  intro hz
  rw [hz, order_zero] at ho
  exact ENat.natCast_ne_top _ ho.symm
