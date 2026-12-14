import OMAStatements.S_mo_111921
import Mathlib.Tactic.ComputeDegree

/-!
The 9-division polynomial has a factor in the squared x-coordinate.
Over the cubic field this factor has a monic sextic factor, whose
constant coefficient in turn generates the cubic field.
-/

open Polynomial
open OMA.S_mo_111921 (Closure torsionField)

namespace OMA.S_mo_111921

noncomputable section

private def tripleDen (u : Closure) : Closure := 3 * u ^ 2 + 6 * u - 1

private def tripleNum (u : Closure) : Closure := u ^ 4 - 12 * u ^ 3 + 30 * u ^ 2 + 36 * u + 9

private def nineEquation (u : Closure) : Closure :=
  3 * u ^ 2 * tripleNum u ^ 4 +
    6 * u * tripleNum u ^ 2 * tripleDen u ^ 4 - tripleDen u ^ 8

private theorem preNormEDS'_nine (b c d : Closure) :
    preNormEDS' b c d 9 =
      b * (c * (b * d - c ^ 3 - d ^ 2)) * d ^ 3 - c * (b * d - c ^ 3) ^ 3 := by
  have h5 : preNormEDS' b c d 5 = b * d - c ^ 3 := by
    have h := preNormEDS'_odd b c d 0
    norm_num at h
    rw [h]
    ring
  have h6 : preNormEDS' b c d 6 = c * (b * d - c ^ 3 - d ^ 2) := by
    have h := preNormEDS'_even b c d 0
    norm_num [h5] at h
    rw [h]
    ring
  have h9 := preNormEDS'_odd b c d 2
  norm_num [h5, h6, show Even (2 : ℕ) by decide] at h9
  rw [h9]
  ring

set_option maxHeartbeats 1000000 in
private theorem divisionValue_nine {x y : Closure} (hy : y ^ 2 = x ^ 3 + x) :
    divisionValue 9 x y = tripleDen (x ^ 2) * nineEquation (x ^ 2) := by
  have h : (2 * y) ^ 4 = 16 * x ^ 2 * (x ^ 2 + 1) ^ 2 := by
    calc
      (2 * y) ^ 4 = 16 * (y ^ 2) ^ 2 := by ring
      _ = _ := by rw [hy]; ring
  rw [divisionValue, normEDS_ofNat, if_neg (by decide : ¬Even (9 : ℕ)), mul_one,
    preNormEDS'_nine, h]
  unfold divisionThree divisionFourQuotient nineEquation tripleDen tripleNum
  ring

private theorem torsion_mem_of_nineEquation {u : Closure} (hg : nineEquation u = 0) :
    u ∈ torsionField 9 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < (2 : ℕ))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x) (by decide : 0 < (2 : ℕ))
  have hxmem : x ∈ torsionField 9 := by
    unfold torsionField
    apply IntermediateField.mem_adjoin_of_mem
    refine Or.inr ⟨x, y, hy, ?_, Or.inl rfl⟩
    rw [divisionValue_nine hy, hx, hg, mul_zero]
  rw [← hx]
  exact pow_mem hxmem 2

/-- The constant coefficient of the sextic factor of the squared-coordinate equation. -/
private noncomputable def parameter (r : Closure) : Closure := (-102 * r ^ 2 + 502 * r - 1343) / 41

private theorem parameter_equation {r : Closure} (hr : r ^ 3 - 11 * r + 194 / 3 = 0) :
    parameter r ^ 3 + 153 * parameter r ^ 2 - 5 * parameter r + 1 / 3 = 0 := by
  unfold parameter
  linear_combination
    (-1061208 * r ^ 3 / 68921 + 15668424 * r ^ 2 / 68921 - 1596096 * r / 1681 +
      137679904 / 68921) * hr

private theorem recover_root {r : Closure} (hr : r ^ 3 - 11 * r + 194 / 3 = 0) :
    (51 * parameter r ^ 2 + 7810 * parameter r + 187) / 128 = r := by
  unfold parameter
  linear_combination (132651 * r / 53792 - 652851 / 26896) * hr

private noncomputable def sexticTail (q : Closure) : Closure[X] :=
  C (-3 * q ^ 2 / 4 - 231 * q / 2 + 9 / 4) * X ^ 5 +
  C (-3 * q ^ 2 / 2 - 204 * q + 9 / 2) * X ^ 4 +
  C (-3 * q ^ 2 - 192 * q - 1) * X ^ 3 +
  C (3 * q ^ 2 / 2 - 21 * q - 11 / 2) * X ^ 2 +
  C (15 * q ^ 2 / 4 + 39 * q / 2 - 5 / 4) * X + C q

private noncomputable def sextic (q : Closure) : Closure[X] := X ^ 6 + sexticTail q

private theorem sextic_monic (q : Closure) : (sextic q).Monic := by
  unfold sextic
  apply monic_X_pow_add
  apply lt_of_le_of_lt (b := 5)
  · unfold sexticTail
    compute_degree!
  · norm_num

private theorem sextic_constant (q : Closure) : (sextic q).coeff 0 = q := by
  rw [coeff_zero_eq_eval_zero]
  simp [sextic, sexticTail]

/-- The complementary monic factor, written as a function of its argument. -/
private noncomputable def complementaryFactor (q u : Closure) : Closure :=
  u ^ 12 +
  (3 * q ^ 2 / 4 + 231 * q / 2 + 447 / 4) * u ^ 11 +
  (87 * q ^ 2 + 13287 * q - 4080) * u ^ 10 +
  (-11175 * q ^ 2 / 4 - 855531 * q / 2 - 140723 / 4) * u ^ 9 +
  (-35919 * q ^ 2 - 5496075 * q + 108205) * u ^ 8 +
  (-60897 * q ^ 2 / 2 - 4658685 * q + 285163 / 2) * u ^ 7 +
  (63282 * q ^ 2 + 9684926 * q + 108964) * u ^ 6 +
  (312009 * q ^ 2 / 2 + 23872437 * q - 413347 / 2) * u ^ 5 +
  (116814 * q ^ 2 + 17870946 * q - 828537) * u ^ 4 +
  (27183 * q ^ 2 / 4 + 2072771 * q / 2 - 2195301 / 4) * u ^ 3 +
  (-11145 * q ^ 2 - 1705877 * q - 50148) * u ^ 2 +
  (-2139 * q ^ 2 / 4 - 163631 * q / 2 + 11465 / 4) * u +
  (q ^ 2 + 153 * q - 5)

set_option maxHeartbeats 2500000 in
/-- Factorization modulo the cubic relation of the parameter. -/
private theorem sextic_factorization {q u : Closure} (hq : q ^ 3 + 153 * q ^ 2 - 5 * q + 1 / 3 = 0) :
    nineEquation u = 3 * (sextic q).eval u * complementaryFactor q u := by
  simp only [sextic, sexticTail, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    complementaryFactor, nineEquation, tripleDen, tripleNum]
  linear_combination
    ((27 * q / 16 + 4185 / 16) * u ^ 16 +
      (1593 * q / 8 + 244431 / 8) * u ^ 15 +
      (-94203 * q / 16 - 14642937 / 16) * u ^ 14 +
      (-92610 * q - 28216539 / 2) * u ^ 13 +
      (-4091013 * q / 16 - 546266295 / 16) * u ^ 12 +
      (-2450493 * q / 8 - 140593923 / 8) * u ^ 11 +
      (8876925 * q / 16 + 1170754767 / 16) * u ^ 10 +
      (8301987 * q / 4 + 690545907 / 4) * u ^ 9 +
      (32044329 * q / 16 + 2713383171 / 16) * u ^ 8 +
      (589764393 / 8 - 2856897 * q / 8) * u ^ 7 +
      (-36334521 * q / 16 - 81870147 / 16) * u ^ 6 +
      (-2894895 * q / 2 - 13593069) * u ^ 5 +
      (-497727 * q / 16 - 27464949 / 16) * u ^ 4 +
      (1022373 * q / 8 + 4850091 / 8) * u ^ 3 +
      (96183 * q / 16 + 1036269 / 16) * u ^ 2 +
      (6183 / 4 - 45 * q / 4) * u - 3) * hq

private theorem parameter_mem {r : Closure} (hr : r ^ 3 - 11 * r + 194 / 3 = 0) :
    parameter r ∈ torsionField 9 := by
  classical
  let q := parameter r
  let f := sextic q
  have hm : f.Monic := sextic_monic q
  have hprod : f.roots.prod ∈ torsionField 9 := by
    apply (torsionField 9).multiset_prod_mem
    intro u hu
    have he : f.eval u = 0 := (mem_roots hm.ne_zero).mp hu
    have hg := sextic_factorization (u := u) (parameter_equation hr)
    change nineEquation u = 3 * f.eval u * complementaryFactor q u at hg
    exact torsion_mem_of_nineEquation (by simpa [he] using hg)
  change q ∈ torsionField 9
  rw [← sextic_constant q]
  change f.coeff 0 ∈ torsionField 9
  rw [(IsAlgClosed.splits f).coeff_zero_eq_prod_roots_of_monic hm]
  exact (torsionField 9).mul_mem (pow_mem (neg_mem (one_mem (torsionField 9))) _) hprod

end

end OMA.S_mo_111921

theorem OMA.solution : type_of% @OMA.S_mo_111921.main := by
  refine ⟨9, by decide, by decide, ?_⟩
  intro r hr
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hq := OMA.S_mo_111921.parameter_mem hr
  rw [← OMA.S_mo_111921.recover_root hr]
  exact (torsionField 9).div_mem
    ((torsionField 9).add_mem
      ((torsionField 9).add_mem
        ((torsionField 9).mul_mem ((torsionField 9).natCast_mem 51) (pow_mem hq 2))
        ((torsionField 9).mul_mem ((torsionField 9).natCast_mem 7810) hq))
      ((torsionField 9).natCast_mem 187))
    ((torsionField 9).natCast_mem 128)
