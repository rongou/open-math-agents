import OMAReductions.R_oeis_a033810_R1
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The lower bound on the birthday threshold (A033810, step R1.H2)

David Brink proved that the threshold equals the ceiling of the four-term
expression or that ceiling plus one (2012, Theorem 3, equation (28),
https://doi.org/10.1007/s11139-011-9343-9). This file verifies the
lower bound on the threshold independently for d >= 1000, using the log
survival function also used in A180021.

The sixth-order log expansion and a geometric bound on its remainder
provide a common majorant at b for all integer group sizes 2 <= k <= b.
With x = 1/sqrt(2*d*log 2), the gap to log 2 after multiplication by
1-b/d is x^4 times a positive polynomial on the relevant rectangle.
The coefficient bounds below are rational inequalities checked by Lean.
-/

namespace BrinkSign

/-- Polynomial extensions of the sums of powers from 0 through k-1. -/
noncomputable def moment : ℕ → ℝ → ℝ
  | 1, k => (k^2 - k) / 2
  | 2, k => (2*k^3 - 3*k^2 + k) / 6
  | 3, k => (k^4 - 2*k^3 + k^2) / 4
  | 4, k => (6*k^5 - 15*k^4 + 10*k^3 - k) / 30
  | 5, k => (2*k^6 - 6*k^5 + 5*k^4 - k^2) / 12
  | 6, k => (6*k^7 - 21*k^6 + 21*k^5 - 7*k^3 + k) / 42
  | _, _ => 0

noncomputable def majorant (k d : ℝ) : ℝ :=
  moment 1 k / d + moment 2 k / (2*d^2) + moment 3 k / (3*d^3) +
  moment 4 k / (4*d^4) + moment 5 k / (5*d^5) + moment 6 k / (6*d^6) +
  k^8 / (7*d^7*(1-k/d))

end BrinkSign

namespace BrinkSign

/-- Uniform six-term Taylor majorant on [0,z]. -/
theorem taylor_six {u z : ℝ} (hu : 0 ≤ u) (huz : u ≤ z) (hz : z < 1) :
    -Real.log (1-u) ≤ u + u^2/2 + u^3/3 + u^4/4 + u^5/5 + u^6/6 +
      z^7/(7*(1-z)) := by
  have hz0 := hu.trans huz
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := u)
    (by rw [abs_of_nonneg hu]; exact huz.trans_lt hz)
  let f := fun i : ℕ => u^(i+1)/((i:ℝ)+1)
  have hsum' : HasSum f (-Real.log (1-u)) := hsum
  have hshift := ((summable_nat_add_iff 6).2 hsum'.summable)
  have hgeo := hasSum_geometric_of_lt_one hz0 hz
  have hscaled := hgeo.mul_left (z^7/7)
  have hbound : ∀ i : ℕ, f (i+6) ≤ z^7/7*z^i := by
    intro i
    change u^(i+7)/((i+6:ℕ)+1:ℝ) ≤ _
    push_cast
    calc
      _ ≤ z^(i+7)/7 := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hu huz _) (by norm_num)
        have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      _ = _ := by rw [pow_add]; ring
  have htail := hshift.tsum_le_tsum hbound hscaled.summable
  rw [hscaled.tsum_eq] at htail
  rw [← hsum'.tsum_eq, ← hsum'.summable.sum_add_tsum_nat_add 6]
  have hfin : (∑ i ∈ Finset.range 6, f i) =
      u + u^2/2 + u^3/3 + u^4/4 + u^5/5 + u^6/6 := by
    norm_num [f, Finset.sum_range_succ]
  rw [hfin]
  apply add_le_add_right
  calc
    _ ≤ z^7/7*(1-z)⁻¹ := htail
    _ = z^7/(7*(1-z)) := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

end BrinkSign

namespace BrinkSign

theorem sum_moment {j : ℕ} (h1 : 1 ≤ j) (h6 : j ≤ 6) (k : ℕ) :
    ∑ i ∈ Finset.range k, (i:ℝ)^j = moment j k := by
  induction k with
  | zero => interval_cases j <;> norm_num [moment]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    interval_cases j <;> norm_num [moment, Nat.cast_succ] <;> ring

theorem moment_mono {j : ℕ} (h1 : 1 ≤ j) (h6 : j ≤ 6)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : moment j x ≤ moment j y := by
  have hx0 : 0 ≤ x - 2 := sub_nonneg.mpr hx
  have hy0 : 0 ≤ y - 2 := sub_nonneg.mpr (hx.trans hxy)
  have hshift : x - 2 ≤ y - 2 := sub_le_sub_right hxy 2
  interval_cases j
  · calc
      moment 1 x = 1 + (3/2)*(x-2)^1 + (1/2)*(x-2)^2 := by norm_num [moment] <;> ring
      _ ≤ 1 + (3/2)*(y-2)^1 + (1/2)*(y-2)^2 := by gcongr
      _ = moment 1 y := by norm_num [moment] <;> ring
  · calc
      moment 2 x = 1 + (13/6)*(x-2)^1 + (3/2)*(x-2)^2 + (1/3)*(x-2)^3 := by norm_num [moment] <;> ring
      _ ≤ 1 + (13/6)*(y-2)^1 + (3/2)*(y-2)^2 + (1/3)*(y-2)^3 := by gcongr
      _ = moment 2 y := by norm_num [moment] <;> ring
  · calc
      moment 3 x = 1 + (3)*(x-2)^1 + (13/4)*(x-2)^2 + (3/2)*(x-2)^3 + (1/4)*(x-2)^4 := by norm_num [moment] <;> ring
      _ ≤ 1 + (3)*(y-2)^1 + (13/4)*(y-2)^2 + (3/2)*(y-2)^3 + (1/4)*(y-2)^4 := by gcongr
      _ = moment 3 y := by norm_num [moment] <;> ring
  · calc
      moment 4 x = 1 + (119/30)*(x-2)^1 + (6)*(x-2)^2 + (13/3)*(x-2)^3 + (3/2)*(x-2)^4 + (1/5)*(x-2)^5 := by norm_num [moment] <;> ring
      _ ≤ 1 + (119/30)*(y-2)^1 + (6)*(y-2)^2 + (13/3)*(y-2)^3 + (3/2)*(y-2)^4 + (1/5)*(y-2)^5 := by gcongr
      _ = moment 4 y := by norm_num [moment] <;> ring
  · calc
      moment 5 x = 1 + (5)*(x-2)^1 + (119/12)*(x-2)^2 + (10)*(x-2)^3 + (65/12)*(x-2)^4 + (3/2)*(x-2)^5 + (1/6)*(x-2)^6 := by norm_num [moment] <;> ring
      _ ≤ 1 + (5)*(y-2)^1 + (119/12)*(y-2)^2 + (10)*(y-2)^3 + (65/12)*(y-2)^4 + (3/2)*(y-2)^5 + (1/6)*(y-2)^6 := by gcongr
      _ = moment 5 y := by norm_num [moment] <;> ring
  · calc
      moment 6 x = 1 + (253/42)*(x-2)^1 + (15)*(x-2)^2 + (119/6)*(x-2)^3 + (15)*(x-2)^4 + (13/2)*(x-2)^5 + (3/2)*(x-2)^6 + (1/7)*(x-2)^7 := by norm_num [moment] <;> ring
      _ ≤ 1 + (253/42)*(y-2)^1 + (15)*(y-2)^2 + (119/6)*(y-2)^3 + (15)*(y-2)^4 + (13/2)*(y-2)^5 + (3/2)*(y-2)^6 + (1/7)*(y-2)^7 := by gcongr
      _ = moment 6 y := by norm_num [moment] <;> ring

end BrinkSign

namespace BrinkSign

open OMA.S_oeis_a033810

/-- A rational six-moment test certifies that the collision probability is below 1/2. -/
theorem below_of_majorant (d k : ℕ) (b : ℝ) (hk : 2 ≤ k) (hkb : (k:ℝ) ≤ b)
    (hbd : b < d) (hcert : majorant b d < Real.log 2) :
    1 - pDistinct d k < (1:ℝ)/2 := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hdp : 0 < (d:ℝ) := by linarith
  have hbp : 0 ≤ b := by linarith
  have hz : b/(d:ℝ) < 1 := (div_lt_one hdp).mpr hbd
  have hden : 0 < 1-b/(d:ℝ) := sub_pos.mpr hz
  have hf : ∀ i ∈ Finset.range k, 0 < ((d:ℝ) - i)/d := by
    intro i hi
    have hil : (i:ℝ) < k := by exact_mod_cast Finset.mem_range.mp hi
    exact div_pos (sub_pos.mpr (by linarith)) hdp
  have hpoint (i : ℕ) (hi : i ∈ Finset.range k) :
      -Real.log (((d:ℝ) - i)/d) ≤
        (i:ℝ)/d + (i:ℝ)^2/(2*(d:ℝ)^2) + (i:ℝ)^3/(3*(d:ℝ)^3) +
        (i:ℝ)^4/(4*(d:ℝ)^4) + (i:ℝ)^5/(5*(d:ℝ)^5) + (i:ℝ)^6/(6*(d:ℝ)^6) +
        (b/d)^7/(7*(1-b/d)) := by
    have hil : (i:ℝ) ≤ b := by
      exact le_trans (by exact_mod_cast (Finset.mem_range.mp hi).le : (i:ℝ) ≤ k) hkb
    have ht := taylor_six (div_nonneg (Nat.cast_nonneg i) hdp.le)
      (div_le_div_of_nonneg_right hil hdp.le) hz
    rw [sub_div, div_self hdp.ne']
    convert ht using 1 <;> ring
  have hs := Finset.sum_le_sum hpoint
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun i hi => (hf i hi).ne')] at hs
  change -Real.log (pDistinct d k) ≤ _ at hs
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  have hfirst : ∑ i ∈ Finset.range k, (i:ℝ) = moment 1 k := by
    simpa only [pow_one] using sum_moment (j:=1) (by decide) (by decide) k
  rw [hfirst, sum_moment (j:=2) (by decide) (by decide),
      sum_moment (j:=3) (by decide) (by decide), sum_moment (j:=4) (by decide) (by decide),
      sum_moment (j:=5) (by decide) (by decide), sum_moment (j:=6) (by decide) (by decide)] at hs
  have htail : (k:ℝ)*(b/d)^7/(7*(1-b/d)) ≤ b^8/(7*(d:ℝ)^7*(1-b/d)) := by
    calc
      _ ≤ b*(b/d)^7/(7*(1-b/d)) := by gcongr
      _ = _ := by rw [div_pow]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hcost : -Real.log (pDistinct d k) ≤ majorant b d := by
    refine hs.trans ?_
    unfold majorant
    apply add_le_add _ htail
    gcongr <;> apply moment_mono (by decide) (by decide) hkr hkb
  have hp : 0 < pDistinct d k := Finset.prod_pos hf
  have hlog : Real.log ((2:ℝ)⁻¹) < Real.log (pDistinct d k) := by
    rw [Real.log_inv]
    linarith [hcost.trans_lt hcert]
  have h := (Real.log_lt_log_iff (by norm_num : 0 < (2:ℝ)⁻¹) hp).mp hlog
  linarith

end BrinkSign

namespace BrinkSign

noncomputable def coeff0 (L : ℝ) : ℝ :=
  - (1 / 64 : ℝ) * L + (1 / 8 : ℝ) * L^3 - (23 / 540 : ℝ) * L^5

noncomputable def coeff1 (L : ℝ) : ℝ :=
  (1 / 48 : ℝ) * L^2 + (7 / 270 : ℝ) * L^4 + (179 / 8505 : ℝ) * L^6

noncomputable def coeff2 (L : ℝ) : ℝ :=
  (1 / 64 : ℝ) * L^2 - (1 / 8 : ℝ) * L^4 + (4 / 405 : ℝ) * L^5 + (23 / 540 : ℝ) * L^6 - (2039032 / 127575 : ℝ) * L^7

noncomputable def coeff3 (L : ℝ) : ℝ :=
  (1 / 384 : ℝ) * L^2 + (1 / 96 : ℝ) * L^3 + (7 / 1440 : ℝ) * L^4 - (149 / 540 : ℝ) * L^5 + (23 / 1080 : ℝ) * L^6 - (1243069 / 17010 : ℝ) * L^7 + (31892837 / 765450 : ℝ) * L^8

noncomputable def coeff4 (L : ℝ) : ℝ :=
  (1 / 192 : ℝ) * L^3 + (1 / 96 : ℝ) * L^4 - (197 / 1080 : ℝ) * L^5 - (155 / 324 : ℝ) * L^6 - (5079229 / 34020 : ℝ) * L^7 + (6140507 / 36450 : ℝ) * L^8 - (5234176 / 127575 : ℝ) * L^9

noncomputable def coeff5 (L : ℝ) : ℝ :=
  (1 / 768 : ℝ) * L^3 + (13 / 2880 : ℝ) * L^4 - (23 / 960 : ℝ) * L^5 - (181 / 432 : ℝ) * L^6 - (1249147 / 6480 : ℝ) * L^7 + (22081307 / 72900 : ℝ) * L^8 - (30525913 / 218700 : ℝ) * L^9 + (22407533 / 1148175 : ℝ) * L^10

noncomputable def coeff6 (L : ℝ) : ℝ :=
  (1 / 6144 : ℝ) * L^3 + (91 / 17280 : ℝ) * L^5 + (61 / 1080 : ℝ) * L^6 - (2638223 / 14400 : ℝ) * L^7 + (138989 / 405 : ℝ) * L^8 - (90789913 / 437400 : ℝ) * L^9 + (189934 / 3645 : ℝ) * L^10 - (425875913 / 59049000 : ℝ) * L^11

noncomputable def coeff7 (L : ℝ) : ℝ :=
  (1 / 1536 : ℝ) * L^4 - (1 / 360 : ℝ) * L^5 - (107 / 2268 : ℝ) * L^6 - (219629 / 1620 : ℝ) * L^7 + (27467309 / 97200 : ℝ) * L^8 - (3508336 / 18225 : ℝ) * L^9 + (43387 / 729 : ℝ) * L^10 - (1038556 / 54675 : ℝ) * L^11 + (65335339 / 14762250 : ℝ) * L^12

noncomputable def coeff8 (L : ℝ) : ℝ :=
  (1 / 6144 : ℝ) * L^4 - (11 / 5760 : ℝ) * L^5 - (293 / 17280 : ℝ) * L^6 - (86179 / 1080 : ℝ) * L^7 + (23133817 / 129600 : ℝ) * L^8 - (1843081 / 14580 : ℝ) * L^9 + (6134797 / 145800 : ℝ) * L^10 - (1370318 / 54675 : ℝ) * L^11 + (774831671 / 59049000 : ℝ) * L^12 - (12138286 / 6200145 : ℝ) * L^13

noncomputable def coeff9 (L : ℝ) : ℝ :=
  (1 / 61440 : ℝ) * L^4 - (1 / 3072 : ℝ) * L^5 - (1363 / 193536 : ℝ) * L^6 - (987907 / 25920 : ℝ) * L^7 + (482062463 / 5443200 : ℝ) * L^8 - (11851511 / 194400 : ℝ) * L^9 + (36108083 / 1749600 : ℝ) * L^10 - (5159777 / 218700 : ℝ) * L^11 + (2080033271 / 118098000 : ℝ) * L^12 - (127865263 / 29524500 : ℝ) * L^13 + (761357839 / 1860043500 : ℝ) * L^14

noncomputable def coeff10 (L : ℝ) : ℝ :=
  (1 / 10240 : ℝ) * L^5 + (7 / 15360 : ℝ) * L^6 - (770707 / 51840 : ℝ) * L^7 + (302569 / 8640 : ℝ) * L^8 - (177054527 / 8164800 : ℝ) * L^9 + (4407323 / 583200 : ℝ) * L^10 - (37931743 / 2187000 : ℝ) * L^11 + (387487 / 26244 : ℝ) * L^12 - (222920383 / 59049000 : ℝ) * L^13 + (392804177 / 620014500 : ℝ) * L^14 - (1335539476 / 6975163125 : ℝ) * L^15

noncomputable def coeff11 (L : ℝ) : ℝ :=
  (1 / 40960 : ℝ) * L^5 - (79 / 92160 : ℝ) * L^6 - (87809 / 18432 : ℝ) * L^7 + (5356703 / 483840 : ℝ) * L^8 - (316943 / 57600 : ℝ) * L^9 + (58586093 / 24494400 : ℝ) * L^10 - (2365733 / 233280 : ℝ) * L^11 + (112112371 / 13122000 : ℝ) * L^12 - (407460443 / 236196000 : ℝ) * L^13 + (690495377 / 1240029000 : ℝ) * L^14 - (284979361 / 531441000 : ℝ) * L^15 + (1300927967 / 13950326250 : ℝ) * L^16

noncomputable def coeff12 (L : ℝ) : ℝ :=
  (1 / 491520 : ℝ) * L^5 - (1 / 7680 : ℝ) * L^6 - (1610183 / 1290240 : ℝ) * L^7 + (96409 / 34560 : ℝ) * L^8 - (8370619 / 9676800 : ℝ) * L^9 + (1319 / 1620 : ℝ) * L^10 - (227614159 / 48988800 : ℝ) * L^11 + (837319 / 243000 : ℝ) * L^12 - (257702747 / 944784000 : ℝ) * L^13 + (7521583 / 14762250 : ℝ) * L^14 - (734561761 / 1062882000 : ℝ) * L^15 + (166114997 / 996451875 : ℝ) * L^16 - (1501866911 / 167403915000 : ℝ) * L^17

noncomputable def coeff13 (L : ℝ) : ℝ :=
  (1 / 61440 : ℝ) * L^6 - (763 / 2880 : ℝ) * L^7 + (190699 / 345600 : ℝ) * L^8 - (583 / 25920 : ℝ) * L^9 + (8389 / 26880 : ℝ) * L^10 - (30086 / 18225 : ℝ) * L^11 + (3183307 / 3402000 : ℝ) * L^12 + (42949 / 328050 : ℝ) * L^13 + (16822847 / 39366000 : ℝ) * L^14 - (3862604 / 7381125 : ℝ) * L^15 + (184254947 / 1992903750 : ℝ) * L^16 + (919844 / 332150625 : ℝ) * L^17 + (39297593 / 8968066875 : ℝ) * L^18

noncomputable def coeff14 (L : ℝ) : ℝ :=
  (1 / 245760 : ℝ) * L^6 - (8261 / 184320 : ℝ) * L^7 + (2573 / 30720 : ℝ) * L^8 + (30091 / 1036800 : ℝ) * L^9 + (14951 / 138240 : ℝ) * L^10 - (2074687 / 4665600 : ℝ) * L^11 + (19895 / 139968 : ℝ) * L^12 + (105709 / 1224720 : ℝ) * L^13 + (42458263 / 157464000 : ℝ) * L^14 - (444005933 / 1771470000 : ℝ) * L^15 + (9661 / 2187000 : ℝ) * L^16 + (3562019 / 664301250 : ℝ) * L^17 + (59018381 / 3985807500 : ℝ) * L^18 - (1911549017 / 672605015625 : ℝ) * L^19

noncomputable def coeff15 (L : ℝ) : ℝ :=
  (1 / 3440640 : ℝ) * L^6 - (145 / 24576 : ℝ) * L^7 + (10199 / 1105920 : ℝ) * L^8 + (6121 / 691200 : ℝ) * L^9 + (361351 / 12441600 : ℝ) * L^10 - (6143 / 69120 : ℝ) * L^11 - (40441 / 27993600 : ℝ) * L^12 + (6071 / 349920 : ℝ) * L^13 + (110140423 / 944784000 : ℝ) * L^14 - (16889393 / 236196000 : ℝ) * L^15 - (16162163 / 708588000 : ℝ) * L^16 - (7058453 / 1328602500 : ℝ) * L^17 + (146730581 / 7971615000 : ℝ) * L^18 - (20020951 / 5978711250 : ℝ) * L^19 - (938000303 / 9416470218750 : ℝ) * L^20

noncomputable def coeff16 (L : ℝ) : ℝ :=
  - (65 / 114688 : ℝ) * L^7 + (47 / 73728 : ℝ) * L^8 + (5623 / 4147200 : ℝ) * L^9 + (2383 / 414720 : ℝ) * L^10 - (77467 / 6220800 : ℝ) * L^11 - (60743 / 9331200 : ℝ) * L^12 - (509 / 349920 : ℝ) * L^13 + (19957 / 583200 : ℝ) * L^14 - (4400653 / 472392000 : ℝ) * L^15 - (8723209 / 708588000 : ℝ) * L^16 - (25122949 / 2657205000 : ℝ) * L^17 + (43403897 / 3985807500 : ℝ) * L^18 + (1141769 / 11957422500 : ℝ) * L^19 - (309433067 / 448403343750 : ℝ) * L^20 - (408704068 / 4708235109375 : ℝ) * L^21

noncomputable def coeff17 (L : ℝ) : ℝ :=
  - (47 / 1376256 : ℝ) * L^7 + (5 / 258048 : ℝ) * L^8 + (47 / 442368 : ℝ) * L^9 + (7 / 9216 : ℝ) * L^10 - (1739 / 1658880 : ℝ) * L^11 - (35617 / 23328000 : ℝ) * L^12 - (6467 / 3732480 : ℝ) * L^13 + (7663 / 1166400 : ℝ) * L^14 + (2170627 / 1889568000 : ℝ) * L^15 - (326323 / 118098000 : ℝ) * L^16 - (868463 / 157464000 : ℝ) * L^17 + (12626047 / 3985807500 : ℝ) * L^18 + (21205921 / 15943230000 : ℝ) * L^19 - (39213173 / 224201671875 : ℝ) * L^20 - (7258423787 / 18832940437500 : ℝ) * L^21 + (805237156 / 14124705328125 : ℝ) * L^22

noncomputable def coeff18 (L : ℝ) : ℝ :=
  - (5 / 5505024 : ℝ) * L^7 + (5 / 1548288 : ℝ) * L^9 + (47 / 829440 : ℝ) * L^10 - (37 / 995328 : ℝ) * L^11 - (47 / 311040 : ℝ) * L^12 - (2279 / 5598720 : ℝ) * L^13 + (329 / 466560 : ℝ) * L^14 + (2510113 / 3779136000 : ℝ) * L^15 - (167 / 11809800 : ℝ) * L^16 - (3588013 / 2125764000 : ℝ) * L^17 + (526237 / 2657205000 : ℝ) * L^18 + (1357033 / 1913187600 : ℝ) * L^19 + (258221 / 996451875 : ℝ) * L^20 - (2944575353 / 9416470218750 : ℝ) * L^21 + (1457558 / 672605015625 : ℝ) * L^22 + (27900521879 / 2542446959062500 : ℝ) * L^23

noncomputable def coeff19 (L : ℝ) : ℝ :=
  (1 / 580608 : ℝ) * L^10 - (1 / 186624 : ℝ) * L^12 - (47 / 1166400 : ℝ) * L^13 + (7 / 233280 : ℝ) * L^14 + (47 / 524880 : ℝ) * L^15 + (503 / 4723920 : ℝ) * L^16 - (2209 / 8857350 : ℝ) * L^17 - (530497 / 3985807500 : ℝ) * L^18 + (21578 / 199290375 : ℝ) * L^19 + (619597 / 2989355625 : ℝ) * L^20 - (18054596 / 224201671875 : ℝ) * L^21 - (33785116 / 672605015625 : ℝ) * L^22 + (7133168 / 672605015625 : ℝ) * L^23 + (645398576 / 211870579921875 : ℝ) * L^24

noncomputable def coeff20 (L : ℝ) : ℝ :=
  - (1 / 699840 : ℝ) * L^13 + (1 / 262440 : ℝ) * L^15 + (47 / 2952450 : ℝ) * L^16 - (47 / 3542940 : ℝ) * L^17 - (376 / 13286025 : ℝ) * L^18 - (476 / 39858075 : ℝ) * L^19 + (9776 / 199290375 : ℝ) * L^20 + (2211476 / 224201671875 : ℝ) * L^21 - (62336 / 2989355625 : ℝ) * L^22 - (5776736 / 672605015625 : ℝ) * L^23 + (597905536 / 90801677109375 : ℝ) * L^24 - (92135104 / 272405031328125 : ℝ) * L^25

noncomputable def coeff21 (L : ℝ) : ℝ :=
  (1 / 1476225 : ℝ) * L^16 - (4 / 2657205 : ℝ) * L^18 - (752 / 199290375 : ℝ) * L^19 + (416 / 119574225 : ℝ) * L^20 + (3008 / 597871125 : ℝ) * L^21 - (6784 / 26904200625 : ℝ) * L^22 - (228608 / 44840334375 : ℝ) * L^23 + (35072768 / 90801677109375 : ℝ) * L^24 + (2550784 / 2017815046875 : ℝ) * L^25 - (153500672 / 817215093984375 : ℝ) * L^26

noncomputable def coeff22 (L : ℝ) : ℝ :=
  - (8 / 39858075 : ℝ) * L^19 + (128 / 358722675 : ℝ) * L^21 + (24064 / 44840334375 : ℝ) * L^22 - (4864 / 8968066875 : ℝ) * L^23 - (192512 / 403563009375 : ℝ) * L^24 + (649216 / 3632067084375 : ℝ) * L^25 + (11935744 / 54481006265625 : ℝ) * L^26 - (5834008576 / 85807584868359375 : ℝ) * L^27

noncomputable def coeff23 (L : ℝ) : ℝ :=
  (1024 / 26904200625 : ℝ) * L^22 - (4096 / 80712601875 : ℝ) * L^24 - (770048 / 18160335421875 : ℝ) * L^25 + (507904 / 10896201253125 : ℝ) * L^26 + (3080192 / 163443018796875 : ℝ) * L^27 - (39780352 / 3432303394734375 : ℝ) * L^28

noncomputable def coeff24 (L : ℝ) : ℝ :=
  - (16384 / 3632067084375 : ℝ) * L^25 + (131072 / 32688603759375 : ℝ) * L^27 + (24641536 / 17161516973671875 : ℝ) * L^28 - (17563648 / 10296910184203125 : ℝ) * L^29

noncomputable def coeff25 (L : ℝ) : ℝ :=
  (1048576 / 3432303394734375 : ℝ) * L^28 - (4194304 / 30890730552609375 : ℝ) * L^30

noncomputable def coeff26 (L : ℝ) : ℝ :=
  - (4194304 / 463360958289140625 : ℝ) * L^31

private theorem lowerPower (L : ℝ) (h : 69/100 ≤ L) (j : ℕ) :
    (69/100 : ℝ)^j ≤ L^j := pow_le_pow_left₀ (by norm_num) h j

private theorem upperPower (L : ℝ) (hl : 69/100 ≤ L) (h : L ≤ 7/10) (j : ℕ) :
    L^j ≤ (7/10 : ℝ)^j := pow_le_pow_left₀ (by linarith) h j

private theorem coeff0_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (1 / 50 : ℝ) ≤ coeff0 L := by
  unfold coeff0
  linarith only [upperPower L hl hu 1, lowerPower L hl 3, upperPower L hl hu 5]

private theorem coeff1_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    0 ≤ coeff1 L := by
  unfold coeff1
  linarith only [lowerPower L hl 2, lowerPower L hl 4, lowerPower L hl 6]

private theorem coeff2_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff2 L := by
  unfold coeff2
  linarith only [lowerPower L hl 2, upperPower L hl hu 4, lowerPower L hl 5, lowerPower L hl 6, upperPower L hl hu 7]

private theorem coeff3_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff3 L := by
  unfold coeff3
  linarith only [lowerPower L hl 2, lowerPower L hl 3, lowerPower L hl 4, upperPower L hl hu 5, lowerPower L hl 6, upperPower L hl hu 7, lowerPower L hl 8]

private theorem coeff4_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff4 L := by
  unfold coeff4
  linarith only [lowerPower L hl 3, lowerPower L hl 4, upperPower L hl hu 5, upperPower L hl hu 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9]

private theorem coeff5_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff5 L := by
  unfold coeff5
  linarith only [lowerPower L hl 3, lowerPower L hl 4, upperPower L hl hu 5, upperPower L hl hu 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10]

private theorem coeff6_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff6 L := by
  unfold coeff6
  linarith only [lowerPower L hl 3, lowerPower L hl 5, lowerPower L hl 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10, upperPower L hl hu 11]

private theorem coeff7_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff7 L := by
  unfold coeff7
  linarith only [lowerPower L hl 4, upperPower L hl hu 5, upperPower L hl hu 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10, upperPower L hl hu 11, lowerPower L hl 12]

private theorem coeff8_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff8 L := by
  unfold coeff8
  linarith only [lowerPower L hl 4, upperPower L hl hu 5, upperPower L hl hu 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10, upperPower L hl hu 11, lowerPower L hl 12, upperPower L hl hu 13]

private theorem coeff9_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff9 L := by
  unfold coeff9
  linarith only [lowerPower L hl 4, upperPower L hl hu 5, upperPower L hl hu 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10, upperPower L hl hu 11, lowerPower L hl 12, upperPower L hl hu 13, lowerPower L hl 14]

private theorem coeff10_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff10 L := by
  unfold coeff10
  linarith only [lowerPower L hl 5, lowerPower L hl 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10, upperPower L hl hu 11, lowerPower L hl 12, upperPower L hl hu 13, lowerPower L hl 14, upperPower L hl hu 15]

private theorem coeff11_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff11 L := by
  unfold coeff11
  linarith only [lowerPower L hl 5, upperPower L hl hu 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10, upperPower L hl hu 11, lowerPower L hl 12, upperPower L hl hu 13, lowerPower L hl 14, upperPower L hl hu 15, lowerPower L hl 16]

private theorem coeff12_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff12 L := by
  unfold coeff12
  linarith only [lowerPower L hl 5, upperPower L hl hu 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10, upperPower L hl hu 11, lowerPower L hl 12, upperPower L hl hu 13, lowerPower L hl 14, upperPower L hl hu 15, lowerPower L hl 16, upperPower L hl hu 17]

private theorem coeff13_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff13 L := by
  unfold coeff13
  linarith only [lowerPower L hl 6, upperPower L hl hu 7, lowerPower L hl 8, upperPower L hl hu 9, lowerPower L hl 10, upperPower L hl hu 11, lowerPower L hl 12, lowerPower L hl 13, lowerPower L hl 14, upperPower L hl hu 15, lowerPower L hl 16, lowerPower L hl 17, lowerPower L hl 18]

private theorem coeff14_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff14 L := by
  unfold coeff14
  linarith only [lowerPower L hl 6, upperPower L hl hu 7, lowerPower L hl 8, lowerPower L hl 9, lowerPower L hl 10, upperPower L hl hu 11, lowerPower L hl 12, lowerPower L hl 13, lowerPower L hl 14, upperPower L hl hu 15, lowerPower L hl 16, lowerPower L hl 17, lowerPower L hl 18, upperPower L hl hu 19]

private theorem coeff15_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff15 L := by
  unfold coeff15
  linarith only [lowerPower L hl 6, upperPower L hl hu 7, lowerPower L hl 8, lowerPower L hl 9, lowerPower L hl 10, upperPower L hl hu 11, upperPower L hl hu 12, lowerPower L hl 13, lowerPower L hl 14, upperPower L hl hu 15, upperPower L hl hu 16, upperPower L hl hu 17, lowerPower L hl 18, upperPower L hl hu 19, upperPower L hl hu 20]

private theorem coeff16_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff16 L := by
  unfold coeff16
  linarith only [upperPower L hl hu 7, lowerPower L hl 8, lowerPower L hl 9, lowerPower L hl 10, upperPower L hl hu 11, upperPower L hl hu 12, upperPower L hl hu 13, lowerPower L hl 14, upperPower L hl hu 15, upperPower L hl hu 16, upperPower L hl hu 17, lowerPower L hl 18, lowerPower L hl 19, upperPower L hl hu 20, upperPower L hl hu 21]

private theorem coeff17_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff17 L := by
  unfold coeff17
  linarith only [upperPower L hl hu 7, lowerPower L hl 8, lowerPower L hl 9, lowerPower L hl 10, upperPower L hl hu 11, upperPower L hl hu 12, upperPower L hl hu 13, lowerPower L hl 14, lowerPower L hl 15, upperPower L hl hu 16, upperPower L hl hu 17, lowerPower L hl 18, lowerPower L hl 19, upperPower L hl hu 20, upperPower L hl hu 21, lowerPower L hl 22]

private theorem coeff18_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff18 L := by
  unfold coeff18
  linarith only [upperPower L hl hu 7, lowerPower L hl 9, lowerPower L hl 10, upperPower L hl hu 11, upperPower L hl hu 12, upperPower L hl hu 13, lowerPower L hl 14, lowerPower L hl 15, upperPower L hl hu 16, upperPower L hl hu 17, lowerPower L hl 18, lowerPower L hl 19, lowerPower L hl 20, upperPower L hl hu 21, lowerPower L hl 22, lowerPower L hl 23]

private theorem coeff19_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff19 L := by
  unfold coeff19
  linarith only [lowerPower L hl 10, upperPower L hl hu 12, upperPower L hl hu 13, lowerPower L hl 14, lowerPower L hl 15, lowerPower L hl 16, upperPower L hl hu 17, upperPower L hl hu 18, lowerPower L hl 19, lowerPower L hl 20, upperPower L hl hu 21, upperPower L hl hu 22, lowerPower L hl 23, lowerPower L hl 24]

private theorem coeff20_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff20 L := by
  unfold coeff20
  linarith only [upperPower L hl hu 13, lowerPower L hl 15, lowerPower L hl 16, upperPower L hl hu 17, upperPower L hl hu 18, upperPower L hl hu 19, lowerPower L hl 20, lowerPower L hl 21, upperPower L hl hu 22, upperPower L hl hu 23, lowerPower L hl 24, upperPower L hl hu 25]

private theorem coeff21_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff21 L := by
  unfold coeff21
  linarith only [lowerPower L hl 16, upperPower L hl hu 18, upperPower L hl hu 19, lowerPower L hl 20, lowerPower L hl 21, upperPower L hl hu 22, upperPower L hl hu 23, lowerPower L hl 24, lowerPower L hl 25, upperPower L hl hu 26]

private theorem coeff22_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff22 L := by
  unfold coeff22
  linarith only [upperPower L hl hu 19, lowerPower L hl 21, lowerPower L hl 22, upperPower L hl hu 23, upperPower L hl hu 24, lowerPower L hl 25, lowerPower L hl 26, upperPower L hl hu 27]

private theorem coeff23_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff23 L := by
  unfold coeff23
  linarith only [lowerPower L hl 22, upperPower L hl hu 24, upperPower L hl hu 25, lowerPower L hl 26, lowerPower L hl 27, upperPower L hl hu 28]

private theorem coeff24_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff24 L := by
  unfold coeff24
  linarith only [upperPower L hl hu 25, lowerPower L hl 27, lowerPower L hl 28, upperPower L hl hu 29]

private theorem coeff25_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff25 L := by
  unfold coeff25
  linarith only [lowerPower L hl 28, upperPower L hl hu 30]

private theorem coeff26_bound (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    -6 ≤ coeff26 L := by
  unfold coeff26
  linarith only [upperPower L hl hu 31]

private theorem tailStep (c x h : ℝ) (hc : -6 ≤ c) (hx : 0 < x)
    (hx' : x ≤ 1/37) (hh : -7 ≤ h) : -7 ≤ c + x*h := by
  have hmul := mul_nonneg hx.le (show 0 ≤ h+7 by linarith)
  nlinarith only [hc, hx', hmul]

noncomputable def normalized (L x : ℝ) : ℝ :=
  coeff0 L + x*(coeff1 L + x*(coeff2 L + x*(coeff3 L + x*(coeff4 L + x*(coeff5 L + x*(coeff6 L + x*(coeff7 L + x*(coeff8 L + x*(coeff9 L + x*(coeff10 L + x*(coeff11 L + x*(coeff12 L + x*(coeff13 L + x*(coeff14 L + x*(coeff15 L + x*(coeff16 L + x*(coeff17 L + x*(coeff18 L + x*(coeff19 L + x*(coeff20 L + x*(coeff21 L + x*(coeff22 L + x*(coeff23 L + x*(coeff24 L + x*(coeff25 L + x*(coeff26 L))))))))))))))))))))))))))

theorem normalized_pos (L x : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10)
    (hx : 0 < x) (hx' : x ≤ 1/37) : 0 < normalized L x := by
  have h26 := coeff26_bound L hl hu
  have r26 : -7 ≤ coeff26 L := by linarith only [h26]
  have r25 := tailStep _ _ _ (coeff25_bound L hl hu) hx hx' r26
  have r24 := tailStep _ _ _ (coeff24_bound L hl hu) hx hx' r25
  have r23 := tailStep _ _ _ (coeff23_bound L hl hu) hx hx' r24
  have r22 := tailStep _ _ _ (coeff22_bound L hl hu) hx hx' r23
  have r21 := tailStep _ _ _ (coeff21_bound L hl hu) hx hx' r22
  have r20 := tailStep _ _ _ (coeff20_bound L hl hu) hx hx' r21
  have r19 := tailStep _ _ _ (coeff19_bound L hl hu) hx hx' r20
  have r18 := tailStep _ _ _ (coeff18_bound L hl hu) hx hx' r19
  have r17 := tailStep _ _ _ (coeff17_bound L hl hu) hx hx' r18
  have r16 := tailStep _ _ _ (coeff16_bound L hl hu) hx hx' r17
  have r15 := tailStep _ _ _ (coeff15_bound L hl hu) hx hx' r16
  have r14 := tailStep _ _ _ (coeff14_bound L hl hu) hx hx' r15
  have r13 := tailStep _ _ _ (coeff13_bound L hl hu) hx hx' r14
  have r12 := tailStep _ _ _ (coeff12_bound L hl hu) hx hx' r13
  have r11 := tailStep _ _ _ (coeff11_bound L hl hu) hx hx' r12
  have r10 := tailStep _ _ _ (coeff10_bound L hl hu) hx hx' r11
  have r9 := tailStep _ _ _ (coeff9_bound L hl hu) hx hx' r10
  have r8 := tailStep _ _ _ (coeff8_bound L hl hu) hx hx' r9
  have r7 := tailStep _ _ _ (coeff7_bound L hl hu) hx hx' r8
  have r6 := tailStep _ _ _ (coeff6_bound L hl hu) hx hx' r7
  have r5 := tailStep _ _ _ (coeff5_bound L hl hu) hx hx' r6
  have r4 := tailStep _ _ _ (coeff4_bound L hl hu) hx hx' r5
  have r3 := tailStep _ _ _ (coeff3_bound L hl hu) hx hx' r4
  have r2 := tailStep _ _ _ (coeff2_bound L hl hu) hx hx' r3
  have r1 := mul_le_mul_of_nonneg_left r2 hx.le
  have h1 := coeff1_bound L hl hu
  have h0 := coeff0_bound L hl hu
  have r0 := mul_le_mul_of_nonneg_left (add_le_add h1 r1) hx.le
  have hsq := mul_self_le_mul_self hx.le hx'
  unfold normalized
  nlinarith only [r0, h0, hsq]

end BrinkSign

namespace BrinkSign

noncomputable def shape (L x : ℝ) : ℝ :=
  1 + (3-2*L)/6*x + (9-4*L^2)/72*x^2 - (4*L^3/135)*x^3

noncomputable def body (L x y : ℝ) : ℝ :=
  (2*L) * (y^2 - y*x) / 2 +
  (2*L)^2 * (2*y^3*x - 3*y^2*x^2 + y*x^3) / 12 +
  (2*L)^3 * (y^4*x^2 - 2*y^3*x^3 + y^2*x^4) / 12 +
  (2*L)^4 * (6*y^5*x^3 - 15*y^4*x^4 + 10*y^3*x^5 - y*x^7) / 120 +
  (2*L)^5 * (2*y^6*x^4 - 6*y^5*x^5 + 5*y^4*x^6 - y^2*x^8) / 60 +
  (2*L)^6 * (6*y^7*x^5 - 21*y^6*x^6 + 21*y^5*x^7 - 7*y^3*x^9 + y*x^11) / 252

noncomputable def scaledGap (L x y : ℝ) : ℝ :=
  (L - body L x y)*(1-2*L*x*y) - (2*L)^7*y^8*x^6/7

set_option maxHeartbeats 1200000 in
theorem scale_identity (L x d b y : ℝ)
    (hL : 0 < L) (hx : 0 < x) (hd : d = 1/(2*L*x^2)) (hy : b = y/x)
    (hbd : b < d) :
    (L-majorant b d)*(1-b/d) = scaledGap L x y := by
  have hdpos : 0 < d := by rw [hd]; positivity
  have hfactor : 0 < 1-b/d := sub_pos.mpr ((div_lt_one₀ hdpos).mpr hbd)
  have htail : b^8/(7*d^7*(1-b/d)) * (1-b/d) = b^8/(7*d^7) := by
    rw [← div_div, div_mul_cancel₀ _ hfactor.ne']
  unfold majorant
  rw [← sub_sub, sub_mul, htail]
  subst b
  subst d
  simp only [scaledGap, body, moment]
  field_simp [hx.ne', hL.ne'] <;> ring

end BrinkSign

namespace BrinkSign

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem expanded (L x : ℝ) :
    normalized L x * x^4 = scaledGap L x (shape L x) := by
  unfold scaledGap body shape normalized
  unfold coeff0 coeff1 coeff2 coeff3 coeff4 coeff5 coeff6 coeff7 coeff8 coeff9 coeff10 coeff11 coeff12 coeff13 coeff14 coeff15 coeff16 coeff17 coeff18 coeff19 coeff20 coeff21 coeff22 coeff23 coeff24 coeff25 coeff26
  ring

theorem certified (L x d b : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10)
    (hx : 0 < x) (hx' : x ≤ 1/37) (hd : d = 1/(2*L*x^2))
    (hb : b = 1/x+(3-2*L)/6+(9-4*L^2)*x/72-4*L^3*x^2/135)
    (hbd : b < d) : majorant b d < L := by
  have hL : 0 < L := by linarith
  have hdpos : 0 < d := by rw [hd]; positivity
  have hfactor : 0 < 1-b/d := sub_pos.mpr ((div_lt_one₀ hdpos).mpr hbd)
  have hy : b = shape L x / x := by
    rw [hb, shape]; field_simp [hx.ne'] <;> ring
  have h : 0 < scaledGap L x (shape L x) := by
    rw [← expanded]
    exact mul_pos (normalized_pos _ _ hl hu hx hx') (pow_pos hx _)
  rw [← scale_identity L x d b _ hL hx hd hy hbd] at h
  exact sub_pos.mp (pos_of_mul_pos_left h hfactor.le)

end BrinkSign

namespace BrinkDomain

theorem log_bounds : (69 : ℝ)/100 ≤ Real.log 2 ∧ Real.log 2 ≤ 7/10 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

noncomputable def center (d L : ℝ) : ℝ :=
  Real.sqrt (2*d*L) + (3-2*L)/6 +
    (9-4*L^2)/(72*Real.sqrt (2*d*L)) - 2*L^2/(135*d)

theorem range_bounds (d L : ℝ) (hd : 1000 ≤ d)
    (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    let x := 1 / Real.sqrt (2*d*L)
    let b := center d L
    0 < x ∧ x ≤ 1/37 ∧ d = 1/(2*L*x^2) ∧
      b = 1/x+(3-2*L)/6+(9-4*L^2)*x/72-4*L^3*x^2/135 ∧
      3 ≤ b ∧ b < d := by
  let s := Real.sqrt (2*d*L)
  have hp : 0 < d := by linarith
  have hL : 0 < L := by linarith
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hss : s^2 = 2*d*L := Real.sq_sqrt (by positivity)
  have hs37 : 37 ≤ s := by
    by_contra! h
    have h' := mul_pos (sub_pos.mpr h) (show 0 < 37+s by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hL.le]
  have hsd : s+2 < d := by
    by_contra! h
    have h' : d-2 ≤ s := by linarith
    have h'' := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ s+(d-2) by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hp.le, mul_le_mul_of_nonneg_left hu hp.le]
  have h1 : (1/s) ≤ 1/37 := (div_le_div_iff₀ hs (by norm_num : (0:ℝ)<37)).mpr (by linarith)
  have hval : d = 1/(2*L*(1/s)^2) := by
    field_simp [ne_of_gt hs, ne_of_gt hL]
    nlinarith
  have hcenter : center d L = 1/(1/s)+(3-2*L)/6+
      (9-4*L^2)*(1/s)/72-4*L^3*(1/s)^2/135 := by
    change s + _ + _ / (72*s) - _ = _
    have hcorr : 2*L^2/(135*d) = 4*L^3*(1/s)^2/135 := by
      field_simp [ne_of_gt hs, ne_of_gt hp]
      rw [hss]
      ring
    rw [hcorr]
    field_simp [ne_of_gt hs]
  have hL2 : L^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-L by linarith) (show 0 ≤ 1+L by linarith)]
  have ht : 0 ≤ (9-4*L^2)/(72*s) := div_nonneg (by linarith) (by positivity)
  have ht' : (9-4*L^2)/(72*s) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg L])
  have hc : 0 ≤ 2*L^2/(135*d) := by positivity
  have hc' : 2*L^2/(135*d) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨by change 0 < 1/s; positivity, h1, hval, hcenter, ?_, ?_⟩
  · change 3 ≤ s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*d)
    linarith
  · change s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*d) < d
    linarith

theorem round_bounds (b : ℝ) (hb : 3 ≤ b) :
    2 ≤ ((Int.ceil b).toNat - 1) ∧ ((((Int.ceil b).toNat - 1 : ℕ) : ℝ) < b) := by
  have hc : (3 : ℤ) ≤ ⌈b⌉ := by exact_mod_cast (show (3 : ℝ) ≤ (⌈b⌉ : ℝ) from hb.trans (Int.le_ceil b))
  have hn : 1 ≤ (⌈b⌉).toNat := by omega
  have h0 : 0 ≤ ⌈b⌉ := by omega
  constructor
  · omega
  · rw [Nat.cast_sub hn]
    have hc' : ((⌈b⌉).toNat : ℝ) = (⌈b⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    rw [hc', Nat.cast_one]
    linarith [Int.ceil_lt_add_one b]

end BrinkDomain

theorem OMA.solution : OMA.R_oeis_a033810_R1.H2 := by
  intro d hd
  let L := Real.log 2
  let b := BrinkDomain.center d L
  let x := 1 / Real.sqrt (2*(d:ℝ)*L)
  let k := (Int.ceil b).toNat - 1
  obtain ⟨hl, hu⟩ := BrinkDomain.log_bounds
  obtain ⟨hx, hxm, hd', hb, hb3, hbd⟩ :=
    BrinkDomain.range_bounds d L (by exact_mod_cast hd) hl hu
  obtain ⟨hk, hkb⟩ := BrinkDomain.round_bounds b hb3
  have hm := BrinkSign.certified L x d b hl hu hx hxm hd' hb hbd
  exact BrinkSign.below_of_majorant d k b hk hkb.le hbd hm
