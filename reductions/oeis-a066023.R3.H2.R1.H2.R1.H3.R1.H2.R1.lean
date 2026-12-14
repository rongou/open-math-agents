import OMAReductions.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1
import Mathlib

/- The centered bracket uses the method of @sashaMSU in PR #239788,
   and the exact cubic and center from the merged reduction #235426.
   A uniform width-five bracket uses the multiples of twelve. -/

namespace OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1_H2_R1

open OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1
open private Chart Cofactor SecondCarry shiftU from OMAReductions.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1

/-- The exact second-carry polynomial from merged PR 235426. -/
private def cubic (k s L : ℤ) : ℤ :=
  k*L^3-(6*s^2+2)*L^2-(4*s^3+9*s+2*k)*L-s^4-(4*s+k)^2

private def center (s k : ℤ) : ℤ := 648*s^2+72*k*s+216-5*k^2

private def monic (a b c x : ℤ) : ℤ := x^3-a*x^2-b*x-c

private def scaled (s k x : ℤ) : ℤ :=
  monic (108*(6*s^2+2)) (11664*k*(4*s^3+9*s+2*k))
    (1259712*k^2*(s^4+(4*s+k)^2)) x

private def centerNumerator (d q k : ℤ) : ℤ := 648*q^2+72*d*k*q+d^2*(216-5*k^2)

private def scaledNumerator (d q k y : ℤ) : ℤ :=
  monic (108*(6*q^2+2*d^2)) (11664*k*(4*d*q^3+9*d^3*q+2*d^4*k))
    (1259712*k^2*(d^2*q^4+d^4*(4*q+d*k)^2)) y

private theorem scaled_center (d s k : ℤ) : centerNumerator d (d*s) k=d^2*center s k := by
  unfold centerNumerator center
  ring

private theorem scaled_polynomial (d s k y : ℤ) :
    scaledNumerator d (d*s) k (d^2*y)=d^6*scaled s k y := by
  unfold scaledNumerator scaled monic
  ring

/-- The two sign certificates use a width-five bracket even when the
second carry is unbounded. -/
private theorem sharp_tail_signs {s k : ℤ} (hk : 0<k) (hs : 7*k^3+1260*k≤45*s) :
    0<center s k ∧ scaled s k (center s k)<0 ∧
      0<scaled s k (center s k+5) := by
  let r := 45*s-7*k^3-1260*k
  let v := k-1
  have hr : 0≤r := by unfold r; omega
  have hv : 0≤v := by unfold v; omega
  have hkV : k=1+v := by unfold v; omega
  have hsR : 45*s=7*(1+v)^3+1260*(1+v)+r := by
    rw [←hkV]
    unfold r
    ring
  have hExpanded :
      let q := 7*(1+v)^3+1260*(1+v)+r
      let b := centerNumerator 45 q (1+v)
      0<b ∧ scaledNumerator 45 q (1+v) b<0 ∧
        0<scaledNumerator 45 q (1+v) (b+5*45^2) := by
    dsimp only
    unfold centerNumerator scaledNumerator monic
    refine ⟨?_,?_,?_⟩
    · ring_nf
      positivity
    · rw [←neg_pos]
      ring_nf
      positivity
    · ring_nf
      positivity
  dsimp only at hExpanded
  rw [←hsR,←hkV,scaled_center,show (45:ℤ)^2*center s k+5*45^2=45^2*(center s k+5) by ring,
    scaled_polynomial,scaled_polynomial] at hExpanded
  norm_num at hExpanded
  exact ⟨by omega,by omega,by omega⟩

private theorem relative_sign {a b c x y : ℤ} (hx : 0<x) (hy : 0<y)
    (hb : 0≤b) (hc : 0≤c) (hRoot : monic a b c x=0) :
    (monic a b c y < 0 → y < x) ∧ (0 < monic a b c y → x < y) := by
  have hEq : x^2*monic a b c y=(y-x)*(x^2*y^2+b*x*y+c*(x+y)) := by
    unfold monic at *
    linear_combination y^2*hRoot
  have hF : 0<x^2*y^2+b*x*y+c*(x+y) := by positivity
  have hx2 : 0<x^2 := by positivity
  constructor
  · intro hNeg
    by_contra! hBad
    have h := mul_nonneg (sub_nonneg.mpr hBad) hF.le
    have hProd := mul_neg_of_pos_of_neg hx2 hNeg
    linarith only [h,hProd,hEq]
  · intro hPos
    by_contra! hBad
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hBad) hF.le
    have hProd := mul_pos hx2 hPos
    linarith only [h,hProd,hEq]

/-- No multiple of twelve is strictly within the width-five interval. -/
private theorem bracket_mod_twelve {s k x : ℤ} (hx : (12:ℤ)∣x)
    (hLow : center s k<x) (hHigh : x<center s k+5) : False := by
  let d := x-center s k
  have hdLo : 1≤d := by unfold d; omega
  have hdHi : d≤4 := by unfold d; omega
  have hZx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mpr hx
  have hZd : (d:ZMod 12)=5*(k:ZMod 12)^2 := by
    unfold d center
    push_cast
    rw [hZx,zero_sub]
    exact (show ∀ a z : ZMod 12, -(648*a^2+72*z*a+216-5*z^2)=5*z^2 by decide)
      (s:ZMod 12) (k:ZMod 12)
  interval_cases d
  · exact (show ∀ z : ZMod 12, (1:ZMod 12)≠5*z^2 by decide) (k:ZMod 12) hZd
  · exact (show ∀ z : ZMod 12, (2:ZMod 12)≠5*z^2 by decide) (k:ZMod 12) hZd
  · exact (show ∀ z : ZMod 12, (3:ZMod 12)≠5*z^2 by decide) (k:ZMod 12) hZd
  · exact (show ∀ z : ZMod 12, (4:ZMod 12)≠5*z^2 by decide) (k:ZMod 12) hZd

/-- Every positive solution of the merged cubic has deficit below
the width-five tail threshold. -/
private theorem sharp_carry_bound {k s L : ℤ} (hk : 0<k) (hs : 0<s) (hL : 0<L)
    (hRoot : cubic k s L=0) : 45*s<7*k^3+1260*k := by
  by_contra! hLarge
  obtain ⟨hB,hNeg,hPos⟩ := sharp_tail_signs hk hLarge
  let x := 108*k*L
  have hx : 0<x := by unfold x; positivity
  have hScaled : scaled s k x=0 := by
    unfold cubic at hRoot
    unfold x scaled monic
    linear_combination 1259712*k^2*hRoot
  have hb : 0≤11664*k*(4*s^3+9*s+2*k) := by positivity
  have hc : 0≤1259712*k^2*(s^4+(4*s+k)^2) := by positivity
  have hHalf₁ := (relative_sign hx hB hb hc hScaled).1 hNeg
  have hHalf₂ := (relative_sign hx (show 0<center s k+5 by omega) hb hc hScaled).2 hPos
  exact bracket_mod_twelve (x := x) ⟨9*k*L,by unfold x; ring⟩ hHalf₁ hHalf₂

/-- Second carries through 128 retain every inherited assumption and the sharper deficit bound. -/
def H1 : Prop :=
  ∀ (n m p e h A L : ℕ) (s k : ℤ), Chart n m p e h A L → Cofactor n m A L 1 →
    A^2 ≤ 2*n → 1 < shiftU n m → ¬(n+1).Prime → SecondCarry n A L s k →
    8 ≤ k → k ≤ 128 → 45*s < 7*k^3+1260*k → False

/-- Carries above 128 retain the same exact assumptions and sharper deficit bound. -/
def H2 : Prop :=
  ∀ (n m p e h A L : ℕ) (s k : ℤ), Chart n m p e h A L → Cofactor n m A L 1 →
    A^2 ≤ 2*n → 1 < shiftU n m → ¬(n+1).Prime → SecondCarry n A L s k →
    8 ≤ k → 128 < k → 45*s < 7*k^3+1260*k → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro small large n m p e h A L s k chart cofactor hHeight hFraction hComposite carry hk
  have hLength : 0 < L ∧ L < A := by
    rcases chart with ⟨_, _, _, _, _, _, _, _, _, hL, hLA, _, _, _, _, _, _, _, _⟩
    exact ⟨hL,hLA⟩
  have hCarry : 0 < s ∧ cubic k s L=0 := by
    rcases carry with ⟨hDef, _, _, _, _, hCub, _, _, _, _, _, _⟩
    constructor
    · rw [hDef]
      exact sub_pos.mpr (by exact_mod_cast hLength.2)
    · unfold cubic
      linear_combination hCub
  have hNew := sharp_carry_bound (by omega) hCarry.1 (by exact_mod_cast hLength.1) hCarry.2
  by_cases hSmall : k ≤ 128
  · exact small n m p e h A L s k chart cofactor hHeight hFraction hComposite carry hk hSmall hNew
  · exact large n m p e h A L s k chart cofactor hHeight hFraction hComposite carry hk (by omega) hNew

end OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1_H2_R1
