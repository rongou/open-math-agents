import OMAStatements.S_mo_361586
import Mathlib

-- Problem: mo-361586
-- Upstream: https://mathoverflow.net/questions/361586
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_361586
open OMA.S_mo_361586 LaurentPolynomial
open scoped Pointwise
noncomputable section

abbrev P (f : HomflyRing) (p : ℤ) : Prop :=
  ∀ k : ℤ, f.coeff k ≠ 0 → Even (k - p)

theorem pC (a : LPoly) : P (C a) 0 := by
  intro k hk
  by_cases h : k = 0
  · simp [h]
  · exact False.elim (hk (by simp [C_apply, h]))

theorem pT (k : ℤ) : P (T k) k := by
  intro j hj
  by_cases h : j = k
  · simp [h]
  · exact False.elim (hj (by simp [T_apply, Ne.symm h]))

theorem pchange {f : HomflyRing} {i j : ℤ} (h : P f i) (e : Even (i-j)) : P f j := by
  intro k hk
  obtain ⟨a, ha⟩ := h k hk
  obtain ⟨b, hb⟩ := e
  exact ⟨a+b, by omega⟩

theorem pneg {f : HomflyRing} {p : ℤ} (h : P f p) : P (-f) p := by
  intro k hk
  apply h
  simpa using hk

theorem padd {f g : HomflyRing} {p : ℤ} (h : P f p) (h' : P g p) : P (f+g) p := by
  intro k hk
  by_cases hf : f.coeff k = 0
  · apply h'
    simpa [AddMonoidAlgebra.coeff_add, hf] using hk
  · exact h k hf

theorem psub {f g : HomflyRing} {p : ℤ} (h : P f p) (h' : P g p) : P (f-g) p := by
  rw [sub_eq_add_neg]
  exact padd h (pneg h')

theorem pmul {f g : HomflyRing} {p q : ℤ} (h : P f p) (h' : P g q) :
    P (f*g) (p+q) := by
  intro k hk
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hk))
  obtain ⟨a, ha⟩ := h i (Finsupp.mem_support_iff.mp hi)
  obtain ⟨b, hb⟩ := h' j (Finsupp.mem_support_iff.mp hj)
  exact ⟨a+b, by omega⟩

theorem ppow {f : HomflyRing} {p : ℤ} (h : P f p) (n : ℕ) :
    P (f^n) (n*p) := by
  induction n with
  | zero => simpa using pC 1
  | succ n ih =>
    rw [pow_succ]
    convert pmul ih h using 1; push_cast; ring

theorem parityL : P varL 0 := pC _
theorem parityLi : P varLinv 0 := pC _
theorem parityM : P varM 1 := pT _
theorem parityMi : P varMinv (-1) := pT _
theorem parityUnlinkBase : P (-(C lAddInv) * varMinv) 1 := by
  apply pchange (pmul (pneg (pC _)) parityMi)
  exact ⟨-1, by norm_num⟩

theorem parityHom {n : ℕ} (L : SkeinLink n) : HasMParity (homfly L) n := by
  change P (homfly L) (n : ℤ)
  induction L with
  | unlink n =>
    simpa [homfly] using ppow parityUnlinkBase n
  | posSplit a b ha hb =>
    simp only [homfly]
    apply psub
    · simpa using pmul (pneg (ppow parityLi 2)) ha
    · apply pchange (pmul (pmul parityLi parityM) hb)
      exact ⟨1, by push_cast; ring⟩
  | posMerge a b ha hb =>
    simp only [homfly]
    apply psub
    · simpa using pmul (pneg (ppow parityLi 2)) ha
    · convert pmul (pmul parityLi parityM) hb using 1; push_cast; ring
  | negSplit a b ha hb =>
    simp only [homfly]
    apply psub
    · simpa using pmul (pneg (ppow parityL 2)) ha
    · apply pchange (pmul (pmul parityL parityM) hb)
      exact ⟨1, by push_cast; ring⟩
  | negMerge a b ha hb =>
    simp only [homfly]
    apply psub
    · simpa using pmul (pneg (ppow parityL 2)) ha
    · convert pmul (pmul parityL parityM) hb using 1; push_cast; ring
  | splitUnion a b ha hb =>
    simp only [homfly]
    convert pmul (pmul parityUnlinkBase ha) hb using 1; push_cast; ring
  | connSum a b ha hb =>
    simp only [homfly]
    convert pmul ha hb using 1; push_cast; ring

theorem lInv : varL * varLinv = 1 := by
  unfold varL varLinv
  rw [← map_mul, ← T_add]
  norm_num

theorem mInv : varM * varMinv = 1 := by
  unfold varM varMinv
  rw [← T_add]
  norm_num

theorem cA : (C lAddInv : HomflyRing) = varL + varLinv := by simp [lAddInv, varL, varLinv]

theorem delta_eq : deltaFactor = varL^2 * ((C lAddInv)^2 - varM^2) := by
  have h : (C lAddInv : HomflyRing)^2 = C (T 2 + 2 + T (-2) : LPoly) := by
    rw [← map_pow]
    congr 1
    unfold lAddInv
    have h1 : (T 1 : LPoly) * T (-1) = 1 := by rw [← T_add]; norm_num
    rw [add_sq, mul_assoc, h1]
    norm_num [T_pow]
  rw [h, varL, varM, deltaFactor, ← map_pow, mul_sub, ← map_mul]
  congr 1
  · congr 1
    simp only [T_pow]
    norm_num
    rw [add_mul, add_mul, ← T_add, ← T_add]
    norm_num
  · norm_num [T_pow]

def u : EvalRingˣ := (IsLocalization.Away.algebraMap_isUnit (S := EvalRing) lAddInv).unit

theorem uval : (u : EvalRing) = algebraMap LPoly EvalRing lAddInv := IsUnit.unit_spec _

theorem plusT (k : ℤ) : evalPlus (T k) = (↑(u ^ k) : EvalRing) := by
  unfold evalPlus T
  rw [AddMonoidAlgebra.lift_single]
  simp [zpowersHom_apply, u]

theorem minusT (k : ℤ) : evalMinus (T k) = (↑((-u) ^ k) : EvalRing) := by
  unfold evalMinus T
  rw [AddMonoidAlgebra.lift_single]
  simp [zpowersHom_apply, u]

theorem evalC (e : HomflyRing →ₐ[LPoly] EvalRing) (a : LPoly) :
    e (C a) = algebraMap LPoly EvalRing a := e.commutes a

theorem plusM : evalPlus varM = algebraMap LPoly EvalRing lAddInv := by
  simpa [varM, uval] using plusT 1

theorem minusM : evalMinus varM = -(algebraMap LPoly EvalRing lAddInv) := by
  simpa [varM, uval] using minusT 1

theorem deltaPlus : evalPlus deltaFactor = 0 := by
  simp only [delta_eq, map_mul, map_sub, map_pow, evalC, plusM, sub_self, mul_zero]

theorem deltaMinus : evalMinus deltaFactor = 0 := by
  simp only [delta_eq, map_mul, map_sub, map_pow, evalC, minusM]
  ring

theorem evalDiv {f : HomflyRing} (h : deltaFactor ∣ f) :
    evalPlus f = 0 ∧ evalMinus f = 0 := by
  obtain ⟨g, rfl⟩ := h
  simp [deltaPlus, deltaMinus]

end
end OMA.Aux_mo_361586

namespace OMA.Aux_mo_361586
open OMA.S_mo_361586 LaurentPolynomial
noncomputable section

theorem aNe : lAddInv ≠ 0 := by
  intro h
  have hh := congrArg (fun x : LPoly => x.coeff 1) h
  norm_num [lAddInv, AddMonoidAlgebra.coeff_add] at hh

theorem evalInjective : Function.Injective (algebraMap LPoly EvalRing) := by
  apply IsLocalization.injective (M := Submonoid.powers lAddInv)
  intro x hx
  obtain ⟨n, rfl⟩ := hx
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n aNe)

theorem deltaDvdBase : deltaFactor ∣ varM^2 - (C lAddInv)^2 := by
  refine ⟨-(varLinv^2), ?_⟩
  rw [delta_eq]
  calc
    _ = (varL * varLinv)^2 * (varM^2 - (C lAddInv)^2) := by rw [lInv]; ring
    _ = _ := by ring

theorem deltaDvdPower (j : ℕ) :
    deltaFactor ∣ (T (2*(j : ℤ)) : HomflyRing) - C (lAddInv^(2*j)) := by
  have h := deltaDvdBase.trans (sub_dvd_pow_sub_pow (varM^2) ((C lAddInv)^2) j)
  simpa [varM, ← pow_mul, T_pow, mul_comm] using h

theorem plusTN (j : ℕ) : evalPlus (T (j : ℤ)) = algebraMap LPoly EvalRing (lAddInv^j) := by
  rw [show (T (j : ℤ) : HomflyRing) = varM^j by simp [varM, T_pow], map_pow, plusM, map_pow]

theorem characterize (f : HomflyRing) (p : ℕ) (hp : HasMParity f p) :
    deltaFactor ∣ f ↔ evalPlus f = 0 := by
  refine ⟨fun h => (evalDiv h).1, ?_⟩
  intro hf
  classical
  let s := f.coeff.support
  let N : ℕ := p + 2 * ∑ k ∈ s, k.natAbs
  let j (k : ℤ) : ℕ := ((k + (N : ℤ)) / 2).toNat
  have hj : ∀ k ∈ s, k + (N : ℤ) = 2 * (j k : ℤ) := by
    intro k hk
    have hbound : k.natAbs ≤ ∑ t ∈ s, t.natAbs :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i.natAbs) hk
    have hpar := hp k (Finsupp.mem_support_iff.mp hk)
    obtain ⟨t, ht⟩ := hpar
    have hN : (N : ℤ) = (p : ℤ) + 2 * (↑(∑ k ∈ s, k.natAbs) : ℤ) := by
      dsimp [N]
    have hnonneg : 0 ≤ k + (N : ℤ) := by
      have ha : -(k.natAbs : ℤ) ≤ k := by omega
      rw [hN]
      omega
    dsimp [j]
    omega
  let b : LPoly := ∑ k ∈ s, f.coeff k * lAddInv^(2 * j k)
  have hsum : f * T (N : ℤ) = ∑ k ∈ s, C (f.coeff k) * T (2 * (j k : ℤ)) := by
    have hs : (∑ k ∈ s, C (f.coeff k) * T k) = f := by
      simpa only [s, Finsupp.sum, ← single_eq_C_mul_T] using AddMonoidAlgebra.sum_coeff_single f
    conv_lhs => rw [← hs]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_T_assoc, hj k hk]
  have hb : evalPlus (f * T (N : ℤ)) = algebraMap LPoly EvalRing b := by
    rw [hsum, map_sum]
    unfold b
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_mul, evalC, ← Nat.cast_ofNat, ← Nat.cast_mul, plusTN, map_mul]
  have hb0 : b = 0 := by
    apply evalInjective
    rw [← hb, map_mul, hf, zero_mul, map_zero]
  have hd : deltaFactor ∣ f * T (N : ℤ) - C b := by
    rw [hsum]
    unfold b
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k hk
    rw [map_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (deltaDvdPower (j k)) _
  rw [hb0, map_zero, sub_zero] at hd
  exact (isUnit_T (N : ℤ)).dvd_mul_right.mp hd

end
end OMA.Aux_mo_361586

namespace OMA.Aux_mo_361586
open OMA.S_mo_361586 LaurentPolynomial
noncomputable section

theorem evalLInv (e : HomflyRing →ₐ[LPoly] EvalRing) : e varL * e varLinv = 1 := by
  rw [← map_mul, lInv, map_one]

theorem evalMInv (e : HomflyRing →ₐ[LPoly] EvalRing) : e varM * e varMinv = 1 := by
  rw [← map_mul, mInv, map_one]

theorem special (e : HomflyRing →ₐ[LPoly] EvalRing) (b : EvalRing)
    (hb : b*b = 1) (hm : e varM = -(e (C lAddInv)) * b)
    {n : ℕ} (L : SkeinLink n) : e (homfly L) = b^n := by
  have hbase : e (-(C lAddInv) * varMinv) = b := by
    have h := evalMInv e
    rw [hm] at h
    simp only [map_mul, map_neg]
    calc
      _ = (-(e (C lAddInv)) * b * e varMinv) * b := by
        calc
          _ = (-e (C lAddInv) * e varMinv) * (b*b) := by rw [hb, mul_one]
          _ = _ := by ring
      _ = b := by rw [h, one_mul]
  have hL := evalLInv e
  have hm' : e varM = -(e varL + e varLinv) * b := by
    simpa only [cA, map_add] using hm
  have hs (x y z : EvalRing) (hxy : x*y = 1) (hz : z = -(x+y)*b) (k : ℕ) :
      -(y^2)*b^k - y*z*b^(k+1) = b^k := by
    rw [hz, pow_succ]
    calc
      _ = b^k * (-(y^2) + y*(x+y)*(b*b)) := by ring
      _ = _ := by rw [hb]; linear_combination b^k * hxy
  have hg (x y z : EvalRing) (hxy : x*y = 1) (hz : z = -(x+y)*b) (k : ℕ) :
      -(y^2)*b^(k+1) - y*z*b^k = b^(k+1) := by
    rw [hz, pow_succ]
    linear_combination (b^k*b) * hxy
  induction L with
  | unlink n => simp only [homfly, map_pow, hbase]
  | posSplit a c ha hc =>
    simp only [homfly, map_sub, map_mul, map_neg, map_pow, ha, hc]
    exact hs _ _ _ hL hm' _
  | posMerge a c ha hc =>
    simp only [homfly, map_sub, map_mul, map_neg, map_pow, ha, hc]
    exact hg _ _ _ hL hm' _
  | negSplit a c ha hc =>
    simp only [homfly, map_sub, map_mul, map_neg, map_pow, ha, hc]
    exact hs _ _ _ (by rw [mul_comm]; exact hL) (by rw [add_comm]; exact hm') _
  | negMerge a c ha hc =>
    simp only [homfly, map_sub, map_mul, map_neg, map_pow, ha, hc]
    exact hg _ _ _ (by rw [mul_comm]; exact hL) (by rw [add_comm]; exact hm') _
  | splitUnion a c ha hc =>
    simp only [homfly, map_mul, map_neg, ha, hc, pow_add, pow_one]
    rw [← map_neg, ← map_mul, hbase]
    ring
  | connSum a c ha hc =>
    simp only [homfly, map_mul, ha, hc, pow_add]

theorem specialPlus {n : ℕ} (L : SkeinLink n) : evalPlus (homfly L) = (-1 : EvalRing)^n := by
  apply special evalPlus (-1) (by ring) _ L
  rw [plusM, evalC]
  ring

theorem specialMinus {n : ℕ} (L : SkeinLink n) : evalMinus (homfly L) = 1 := by
  simpa using special evalMinus 1 (by ring) (by rw [minusM, evalC, mul_one]) L

theorem sameDvd {n : ℕ} (a b : SkeinLink n) : deltaFactor ∣ homfly a - homfly b := by
  apply (characterize _ n (psub (parityHom a) (parityHom b))).mpr
  rw [map_sub, specialPlus, specialPlus, sub_self]

theorem skeinPos (a b : HomflyRing) :
    varL * (-(varLinv^2)*a - varLinv*varM*b) + varLinv*a + varM*b = 0 := by
  linear_combination -(varLinv*a + varM*b) * lInv

theorem skeinNeg (a b : HomflyRing) :
    varL*a + varLinv * (-(varL^2)*a - varL*varM*b) + varM*b = 0 := by
  linear_combination -(varL*a + varM*b) * lInv

theorem splitUnionRel (a b : HomflyRing) :
    varM * (-(C lAddInv) * varMinv * a * b) = -(varL + varLinv) * (a*b) := by
  rw [cA]
  linear_combination -(varL+varLinv)*a*b*mInv

end
end OMA.Aux_mo_361586

namespace OMA.Aux_mo_361586
open OMA.S_mo_361586 LaurentPolynomial
noncomputable section

theorem linvPow (k : ℕ) : (varLinv : HomflyRing)^k = C (T (-(k : ℤ)) : LPoly) := by
  simp [varLinv, ← map_pow, T_pow]

theorem hopfFormula :
    homfly hopfPos = -(C lAddInv) * varMinv +
      varLinv * ((C lAddInv)^2 - varM^2) * varMinv := by
  simp only [hopfPos, homfly, pow_zero, mul_one, cA]
  linear_combination -(varL+varLinv)*varMinv*lInv + varLinv*varM*mInv

theorem hopfNegFormula :
    homfly hopfNeg = -(C lAddInv) * varMinv +
      varL * ((C lAddInv)^2 - varM^2) * varMinv := by
  simp only [hopfNeg, homfly, pow_zero, mul_one, cA]
  linear_combination -(varL+varLinv)*varMinv*lInv + varL*varM*mInv

theorem hopfQuot : homfly hopfPos - homfly (.unlink 1) =
    deltaFactor * (C (T (-3) : LPoly) * varMinv) := by
  rw [hopfFormula, homfly, pow_one, delta_eq, show C (T (-3) : LPoly) = varLinv^3 by simpa using (linvPow 3).symm]
  have h : varL^2 * varLinv^3 = varLinv := by
    calc
      _ = (varL*varLinv)^2 * varLinv := by ring
      _ = _ := by rw [lInv]; ring
  calc
    _ = (varL^2 * varLinv^3) * ((C lAddInv)^2 - varM^2) * varMinv := by rw [h]; ring
    _ = _ := by ring

theorem trefoilRFormula : homfly trefoilR - homfly (.unlink 0) =
    -(varLinv^2) * ((C lAddInv)^2 - varM^2) := by
  simp only [trefoilR, homfly, pow_zero, mul_one, hopfFormula, cA]
  linear_combination lInv +
    (varLinv*(varL+varLinv) - varLinv^2*((varL+varLinv)^2-varM^2))*mInv

theorem trefoilRQuot : homfly trefoilR - homfly (.unlink 0) =
    deltaFactor * (-C (T (-4) : LPoly)) := by
  rw [trefoilRFormula, delta_eq, show C (T (-4) : LPoly) = varLinv^4 by simpa using (linvPow 4).symm]
  have h : varL^2 * varLinv^4 = varLinv^2 := by
    calc
      _ = (varL*varLinv)^2 * varLinv^2 := by ring
      _ = _ := by rw [lInv]; ring
  calc
    _ = -(varL^2 * varLinv^4) * ((C lAddInv)^2-varM^2) := by rw [h]
    _ = _ := by ring

theorem trefoilLQuot : homfly trefoilL - homfly (.unlink 0) =
    deltaFactor * (-1) := by
  simp only [trefoilL, homfly, pow_zero, mul_one, hopfNegFormula, delta_eq, cA]
  linear_combination lInv +
    (varL*(varL+varLinv) - varL^2*((varL+varLinv)^2-varM^2))*mInv

theorem figureEightQuot : homfly figureEight - homfly (.unlink 0) =
    deltaFactor * (-C (T (-2) : LPoly)) := by
  rw [delta_eq, show C (T (-2) : LPoly) = varLinv^2 by simpa using (linvPow 2).symm]
  have h : varL^2 * varLinv^2 = 1 := by
    rw [← mul_pow, lInv, one_pow]
  calc
    _ = -((C lAddInv)^2 - varM^2) := by
      simp only [figureEight, homfly, pow_zero, mul_one, hopfFormula, cA]
      linear_combination (1-((varL+varLinv)^2-varM^2))*lInv +
        (varL*(varL+varLinv) - varL*varLinv*((varL+varLinv)^2-varM^2))*mInv
    _ = _ := by
      calc
        _ = -(varL^2 * varLinv^2) * ((C lAddInv)^2-varM^2) := by rw [h]; ring
        _ = _ := by ring

theorem parityDiff : ¬ (deltaFactor ∣ homfly (.unlink 1) - homfly (.unlink 0)) := by
  intro h
  have he := (evalDiv h).1
  rw [map_sub, specialPlus, specialPlus, pow_one, pow_zero] at he
  have hh : algebraMap LPoly EvalRing (-1-1) = 0 := by simpa only [map_sub, map_neg, map_one] using he
  have hz := evalInjective (hh.trans (map_zero (algebraMap LPoly EvalRing)).symm)
  have hc := congrArg (fun x : LPoly => x.coeff 0) hz
  norm_num [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg] at hc

end
end OMA.Aux_mo_361586

open OMA.S_mo_361586 OMA.Aux_mo_361586 in
theorem OMA.solution : type_of% @OMA.S_mo_361586.main := by
  refine ⟨by simp [homfly], ?_, ?_, ?_, ?_, ?_, ?_, characterize, ?_, ?_,
    hopfQuot, trefoilRQuot, trefoilLQuot, figureEightQuot, parityDiff⟩
  · intro n a b
    exact skeinPos _ _
  · intro n a b
    exact skeinPos _ _
  · intro n a b
    exact skeinNeg _ _
  · intro n a b
    exact skeinNeg _ _
  · intro n m a b
    exact splitUnionRel _ _
  · intro n a
    exact ⟨specialPlus a, specialMinus a, parityHom a⟩
  · intro f h
    exact evalDiv h
  · intro n a b
    exact sameDvd a b
