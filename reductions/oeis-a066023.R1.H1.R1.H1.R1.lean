import OMAReductions.R_oeis_a066023_R1_H1_R1
import Mathlib

-- The linear gap follows the Forge's checked three-cover argument.

namespace LittleMimir.A066023.ShiftedSquareGap

private def F (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def H (n : ℤ) : ℤ := n^2-n+1

/-- The shifted square cannot be a cyclotomic factor. -/
theorem shifted_square_not_dvd {n : ℤ} (hn : 2 ≤ n) : ¬ H n ∣ F n := by
  intro hd
  have hEq : F n=H n*(n^4-n)+1 := by unfold F H; ring
  have h1 : H n ∣ (1:ℤ) := by rw [hEq] at hd; exact (dvd_add_left (dvd_mul_right (H n) (n^4-n))).mp (by simpa [add_comm] using hd)
  have hm := Int.le_of_dvd (by decide : (0:ℤ)<1) h1
  unfold H at hm
  nlinarith only [hn,hm,sq_nonneg (n-1)]

end LittleMimir.A066023.ShiftedSquareGap

namespace LittleMimir.A066023.NearSquareFactors

private def F (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private theorem dvd_shifted_remainder {n s : ℤ} (hF : n^2+s ∣ F n) :
    n^2+s ∣ s^3+(n-1)*(s^2-s+1) := by
  have h :
      F n + (s^3+(n-1)*(s^2-s+1)) =
        (n^2+s)*(n^4-n^3+(1-s)*n^2+(s-1)*n+s^2-s+1) := by
    unfold F
    ring
  have h1 : n^2+s ∣ F n + (s^3+(n-1)*(s^2-s+1)) := ⟨_, h⟩
  have h2 := dvd_sub h1 hF
  rwa [add_sub_cancel_left] at h2

private theorem shifted_remainder_carry {n s k : ℤ}
    (h : s^3+(n-1)*(s^2-s+1) = (n^2+s)*k) :
    (s^2-k*n+(k-1)*(s-1)-k*(k-1))*(n+s-k) =
      1+k*(k-1)*(k+1-2*s) := by
  linear_combination h

private theorem square_does_not_divide {n : ℤ} (hn : 2 ≤ n) : ¬ n^2 ∣ F n := by
  intro h
  have h0 : n^2+(0:ℤ) ∣ F n := by simpa using h
  have hdvd : n^2 ∣ n-1 := by simpa using dvd_shifted_remainder h0
  have hz : n^2 ≤ n-1 := Int.le_of_dvd (by omega) hdvd
  nlinarith only [hz, mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega)]

private theorem shifted_quotient_bounds {n s k : ℤ} (hn : 2 ≤ n) (hd : 1 ≤ |s|)
    (hSmall : 8*|s| ≤ n) (hk : s^3+(n-1)*(s^2-s+1) = (n^2+s)*k) :
    0 < k ∧ k*n ≤ 8*|s|^2 ∧ k ≤ |s| := by
  let d := |s|
  have hn0 : 0 < n := by omega
  have hsL : -d ≤ s := neg_abs_le s
  have hsU : s ≤ d := le_abs_self s
  have hq : 0 < n^2+s := by
    nlinarith only [hsL,hSmall,hn,mul_nonneg hn0.le (show 0 ≤ n-1 by omega)]
  have hds : d^2=s^2 := sq_abs s
  have hCubeLow : -d^3 ≤ s^3 := by
    calc
      -d^3 = -d*s^2 := by rw [←hds]; ring
      _ ≤ s*s^2 := mul_le_mul_of_nonneg_right hsL (sq_nonneg s)
      _ = s^3 := by ring
  have hCubeHigh : s^3 ≤ d^3 := by
    calc
      s^3 = s*s^2 := by ring
      _ ≤ d*s^2 := mul_le_mul_of_nonneg_right hsU (sq_nonneg s)
      _ = d^3 := by rw [←hds]; ring
  have hCpos : 0 < s^3+(n-1)*(s^2-s+1) := by
    have h1 := mul_nonneg (show 0 ≤ n-1-2*d by omega) (sq_nonneg s)
    have h2 := mul_nonneg (show 0 ≤ n-1 by omega) (sq_nonneg (s-1))
    have h3 : d*s^2=d^3 := by rw [←hds]; ring
    nlinarith only [h1,h2,h3,hCubeLow,hn]
  have hk0 : 0 < k := by
    exact ((mul_pos_iff.mp (hk ▸ hCpos)).resolve_right (by omega)).2
  have hdSq : d ≤ d^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d-1 by omega)]
  have hB : s^2-s+1 ≤ 3*d^2 := by
    nlinarith only [hds,hsL,hd,hdSq]
  have h1 := mul_le_mul_of_nonneg_left hB (show 0 ≤ n-1 by omega)
  have h2 := mul_le_mul_of_nonneg_right (show d ≤ n by omega) (sq_nonneg d)
  have h3 := mul_le_mul_of_nonneg_right (show n-1 ≤ n by omega) (sq_nonneg d)
  have hCUpper : s^3+(n-1)*(s^2-s+1) ≤ 4*n*d^2 := by
    nlinarith only [h1,h2,h3,hCubeHigh]
  have hQ : n^2 ≤ 2*(n^2+s) := by
    nlinarith only [hsL,hSmall,mul_nonneg hn0.le (show 0 ≤ n-1 by omega)]
  have hMul := mul_le_mul_of_nonneg_right hQ hk0.le
  have hkn : k*n ≤ 8*d^2 := le_of_mul_le_mul_right
    (show (k*n)*n ≤ (8*d^2)*n by nlinarith only [hMul,hk,hCUpper]) hn0
  have hkD : k ≤ d := le_of_mul_le_mul_right
    (show k*n ≤ d*n by
      exact hkn.trans (by
        nlinarith only [mul_le_mul_of_nonneg_left hSmall (show 0 ≤ d by omega)])) hn0
  exact ⟨hk0,hkn,hkD⟩


private theorem cube_amgm_of_min {a b c : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c) :
    27*(a*b*c) ≤ (a+b+c)^3 := by
  have h1 : 0 ≤ (b-a)^2-(b-a)*(c-a)+(c-a)^2 := by
    nlinarith only [sq_nonneg (b-a),sq_nonneg (c-a),sq_nonneg ((b-a)-(c-a))]
  have h2 := mul_nonneg ha h1
  have h3 : 0 ≤ ((b-a)+(c-a))^3 := pow_nonneg (by omega) _
  nlinarith only [h2,h3]

private theorem cube_amgm {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*(a*b*c) ≤ (a+b+c)^3 := by
  by_cases hab : a ≤ b
  · by_cases hac : a ≤ c
    · exact cube_amgm_of_min ha hab hac
    · have hca : c ≤ a := by omega
      nlinarith only [cube_amgm_of_min hc hca (hca.trans hab)]
  · by_cases hbc : b ≤ c
    · nlinarith only [cube_amgm_of_min hb (show b ≤ a by omega) hbc]
    · nlinarith only [cube_amgm_of_min hc (show c ≤ b by omega) (show c ≤ a by omega)]

private theorem sum_of_triple {n a b c : ℤ} (hn : 2 ≤ n) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hprod : a*b*c=F n) : 3*n^2-n+1 ≤ a+b+c := by
  have hPos : 0 < 27*F n-(3*n^2-n)^3 := by
    unfold F
    have h1 := mul_nonneg (pow_nonneg (show 0 ≤ n by omega) 3) (show 0 ≤ 18*n-26 by omega)
    have h2 := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega)
    nlinarith only [h1,h2]
  have hAMGM := cube_amgm ha.le hb.le hc.le
  by_contra! hbad
  have hbad' : a+b+c ≤ 3*n^2-n := by omega
  have hf := pow_le_pow_left₀ (show 0 ≤ a+b+c by omega) hbad' 3
  nlinarith only [hAMGM,hprod,hf,hPos]

/-- In a triple factorization, at least one of the factors exceeds `n²`. -/
theorem triple_has_factor_above_square {n a b c : ℤ} (hn : 2 ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hprod : a*b*c = F n) :
    n^2 < a ∨ n^2 < b ∨ n^2 < c := by
  by_contra! h
  obtain ⟨ha2,hb2,hc2⟩ := h
  have hS' := sum_of_triple hn ha hb hc hprod
  have hL : n^4*(a+b+c-2*n^2) ≤ a*b*c := by
    have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2)) hc.le
    have h2 := mul_nonneg (mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hc2))
      (show 0 ≤ 2*n^2-a-b by omega)
    nlinarith only [h1,h2]
  have hLow := mul_le_mul_of_nonneg_left hS' (pow_nonneg (show 0 ≤ n by omega) 4)
  have hHigh : F n < n^4*(n^2-n+1) := by
    have h1 := mul_pos (show 0<n-1 by omega) (show 0<n^2+1 by positivity)
    unfold F
    nlinarith only [h1]
  nlinarith only [hLow,hL,hprod,hHigh]

theorem tight_sorted_triple_shape {n a b c : ℤ}
    (hn : 2 ≤ n) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : b ≤ a) (hbc : c ≤ b)
    (hprod : a*b*c=F n) (hSize : 10*(a-n^2) ≤ n) :
    n^2<a ∧ b<n^2 ∧ n^2-b ≤ 4*(a-n^2) ∧
    ∃ δ : ℤ, 0<δ ∧ c=n^2-n+1+δ ∧ n^2-n+1+δ ∣ F n ∧ n*δ ≤ 2*(a-n^2)^2 := by
  let s := a-n^2
  let d := n^2-b
  let e := n^2-c
  have has : a=n^2+s := by dsimp [s]; ring
  have hbd : b=n^2-d := by dsimp [d]; ring
  have hce : c=n^2-e := by dsimp [e]; ring
  have hs : 1 ≤ s := by
    have h := triple_has_factor_above_square hn ha hb hc hprod
    change 1 ≤ a-n^2
    omega
  have hn0 : 0<n := by omega
  have hs0 : 0 ≤ s := by omega
  have hNS : 10*s ≤ n := hSize
  have hnS : s ≤ n := by omega
  have hdE : d ≤ e := by omega
  have hdS : -s ≤ d := by omega
  have heS : -s ≤ e := by omega
  have hSupper : d+e-s ≤ n-1 := by
    have h := sum_of_triple hn ha hb hc hprod
    omega
  have hdN : d ≤ 2*n := by omega
  have heN : e ≤ 2*n := by omega
  have hdeLower : -2*s*n ≤ d*e := by
    by_cases he0 : 0 ≤ e
    · have h1 := mul_le_mul_of_nonneg_right hdS he0
      have h2 := mul_le_mul_of_nonneg_left heN hs0
      nlinarith only [h1,h2]
    · have h1 := mul_nonneg_of_nonpos_of_nonpos (show d ≤ 0 by omega) (show e ≤ 0 by omega)
      nlinarith only [h1,mul_nonneg hs0 hn0.le]
  have hp : -6*s*n ≤ d*e-s*d-s*e := by
    have h1 := mul_le_mul_of_nonneg_left hdN hs0
    have h2 := mul_le_mul_of_nonneg_left heN hs0
    nlinarith only [hdeLower,h1,h2]
  have hProd : (n^2+s)*(n^2-d)*(n^2-e) = F n := by
    rw [←has,←hbd,←hce]
    exact hprod
  have hExpand : (d+e-s-(n-1))*n^4 =
      (d*e-s*d-s*e)*n^2+s*d*e+(n-1)*(n^2+1) := by
    unfold F at hProd
    linear_combination -hProd
  have hS : d+e=n-1+s := by
    by_contra! hnS'
    have hSum : d+e-s-(n-1) ≤ -1 := by omega
    have hSumScaled := mul_le_mul_of_nonneg_right hSum (pow_nonneg hn0.le 4)
    have hpScaled := mul_le_mul_of_nonneg_right hp (sq_nonneg n)
    have hdeScaled := mul_le_mul_of_nonneg_left hdeLower hs0
    have hsn := mul_le_mul_of_nonneg_right hnS (show 0 ≤ 2*s*n by positivity)
    have hLow : -6*s*n^3-2*s*n^2 ≤ (d*e-s*d-s*e)*n^2+s*d*e+(n-1)*(n^2+1) := by
      have h := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n^2+1 by positivity)
      nlinarith only [hpScaled,hdeScaled,hsn,h]
    have hBridge := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ n by omega)
      (show 0 ≤ 2*s*n^2 by positivity)
    have hCap := mul_le_mul_of_nonneg_right hNS (pow_nonneg hn0.le 3)
    have hStrict : 6*s*n^3+2*s*n^2<n^4 := by
      nlinarith only [hBridge,hCap,pow_pos hn0 4]
    nlinarith only [hStrict,hLow,hSumScaled,hExpand]
  have hExact : (d*e-s*d-s*e)*n^2+s*d*e= -(n-1)*(n^2+1) := by
    have hZero : d+e-s-(n-1)=0 := by omega
    rw [hZero,zero_mul] at hExpand
    nlinarith only [hExpand]
  have hDdvd : n^2-d ∣ F n := by
    refine ⟨a*c,?_⟩
    rw [←hbd,←hprod]
    ring
  have hd0 : 0<d := by
    by_contra! hD0
    have hne : d≠0 := by
      intro hdZ
      rw [hdZ,sub_zero] at hDdvd
      exact square_does_not_divide hn hDdvd
    have hdL : d ≤ -1 := by omega
    have he0 : 0 ≤ e := by omega
    have hpAlt : d*e-s*d-s*e=(d-s)*(n-1)-s^2+s*d-d^2 := by
      linear_combination (d-s)*hS
    have h1 := mul_le_mul_of_nonneg_right (show d-s ≤ -2 by omega) (show 0 ≤ n-1 by omega)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hs0 hD0
    have hPneg : d*e-s*d-s*e ≤ -2*(n-1) := by
      nlinarith only [hpAlt,h1,h2,sq_nonneg s,sq_nonneg d]
    have hPscaled := mul_le_mul_of_nonneg_right hPneg (sq_nonneg n)
    have hEneg := mul_nonpos_of_nonpos_of_nonneg h2 he0
    have hStrict := mul_pos (show 0<n-1 by omega)
      (show 0<n^2-1 by nlinarith only [hn, mul_nonneg hn0.le (show 0 ≤ n-1 by omega)])
    nlinarith only [hExact,hPscaled,hEneg,hStrict]
  have he0 : 0<e := by omega
  have hDe : d*e*(n^2+s)=n^2*((n-1)*(s-1)+s^2)-(n-1) := by
    linear_combination hExact+(s*n^2)*hS
  have hnSq : 0<n^2 := sq_pos_of_pos hn0
  have hDe0 : 0 ≤ d*e := mul_nonneg hd0.le he0.le
  have hDeUpper : d*e ≤ n*s+s^2 := by
    have h1 := mul_le_mul_of_nonneg_left (show n^2 ≤ n^2+s by omega) hDe0
    have h2 := mul_le_mul_of_nonneg_left (show (n-1)*(s-1) ≤ n*s by nlinarith only [hn,hs])
      hnSq.le
    apply le_of_mul_le_mul_right _ hnSq
    nlinarith only [hDe,h1,h2,hn]
  have hdS4 : d ≤ 4*s := by
    have hen : n ≤ 2*e := by omega
    have h1 := mul_le_mul_of_nonneg_left hen hd0.le
    have h2 := mul_le_mul_of_nonneg_right hnS hs0
    apply le_of_mul_le_mul_right _ hn0
    nlinarith only [hDeUpper,h1,h2]
  have hSdvd : n^2+s ∣ F n := by
    refine ⟨b*c,?_⟩
    rw [←has,←hprod]
    ring
  obtain ⟨k,hk⟩ := dvd_shifted_remainder hSdvd
  have hSsmall : 8*|s| ≤ n := by rw [abs_of_pos (by omega : 0<s)]; omega
  have hSone : 1 ≤ |s| := by simpa [abs_of_pos (by omega : 0<s)] using hs
  obtain ⟨hk0,hkn,_⟩ := shifted_quotient_bounds hn hSone hSsmall hk
  rw [abs_of_pos (by omega : 0<s)] at hkn
  have hklt : k < s := by
    have h1 := mul_le_mul_of_nonneg_right hNS hs0
    have h2 := sq_pos_of_pos (show 0<s by omega)
    have h : k*n < s*n := by nlinarith only [h1,h2,hkn]
    exact lt_of_mul_lt_mul_right h hn0.le
  have hDeExact : d*e = s^2+(n-1)*(s-1)-k := by
    have h : (n^2+s)*(d*e-(s^2+(n-1)*(s-1)-k)) = 0 := by
      linear_combination hDe-hk
    have hz := (mul_eq_zero.mp h).resolve_left (by positivity : n^2+s ≠ 0)
    linear_combination hz
  let δ := d-s
  have hdEq : d=s+δ := by dsimp [δ]; ring
  have heEq : e=n-1-δ := by omega
  have hKeq : k=s^2-(n-1)*(1+δ)+d*δ := by
    dsimp [δ]
    linear_combination hDeExact-d*hS
  have hδ0 : 0 ≤ δ := by
    by_contra! hneg
    have h1 := mul_le_mul_of_nonneg_left (show 1-s ≤ δ by omega) hd0.le
    have h2 := mul_le_mul_of_nonneg_right (show d ≤ s by omega) (show 0 ≤ s-1 by omega)
    have h3 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n-1 by omega) (show 1+δ ≤ 0 by omega)
    nlinarith only [hKeq,h1,h2,h3,hklt]
  have hcδ : c=n^2-n+1+δ := by omega
  have hDiv : n^2-n+1+δ ∣ F n := by
    refine ⟨a*b,?_⟩
    rw [←hcδ,←hprod]
    ring
  have hδ : 0 < δ := by
    by_contra! hZ
    have hEq : δ=0 := by omega
    rw [hEq,add_zero] at hDiv
    exact ShiftedSquareGap.shifted_square_not_dvd hn
      (show ShiftedSquareGap.H n ∣ ShiftedSquareGap.F n from hDiv)
  have hDeltaExact : (n-1-d)*δ=s^2-(n-1)-k := by linear_combination hKeq
  have hDeltaN : n*δ ≤ 2*s^2 := by
    have hDen : n ≤ 2*(n-1-d) := by omega
    have h1 := mul_le_mul_of_nonneg_right hDen hδ.le
    nlinarith only [h1,hDeltaExact,hn,hk0]
  exact ⟨by omega,by omega,hdS4,δ,hδ,hcδ,hDiv,hDeltaN⟩


/-- The smallest factor in this near-square region is above the shifted
square by a positive displacement with an explicit upper bound. -/
theorem shifted_factor_of_tight_triple {n a b c : ℤ}
    (hn : 2 ≤ n) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : b ≤ a) (hbc : c ≤ b)
    (hprod : a*b*c=F n) (hSize : 10*(a-n^2) ≤ n) :
    ∃ δ : ℤ, 0<δ ∧ c=n^2-n+1+δ ∧ n^2-n+1+δ ∣ F n ∧ n*δ ≤ 2*(a-n^2)^2 :=
  (tight_sorted_triple_shape hn ha hb hc hab hbc hprod hSize).2.2.2

/-- A tight near-square factor cannot pair with the smallest shifted factor
under the product relation forced by the fourth and sixth witnesses. -/
theorem tight_shifted_factor_excludes_product {n s δ : ℤ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hNS : 10*s ≤ n) (hδ : 0<δ) (hδN : n*δ ≤ 2*s^2)
    (hDiv : n^2-n+1+δ ∣ F n) (hProduct : s*δ=n-1) : False := by
  have hn0 : 0<n := by omega
  have hs0 : 0<s := by omega
  have hδnine : 9 ≤ δ := by
    have h : s*9 ≤ s*δ := by omega
    exact le_of_mul_le_mul_left h hs0
  have hδSq : δ^2 ≤ 2*s := by
    have h1 := congrArg (fun z : ℤ => z*δ) hProduct
    have h : (δ^2)*s ≤ (2*s)*s := by nlinarith only [h1,hδN,hδ]
    exact le_of_mul_le_mul_right h hs0
  have hδn : δ ≤ n := by
    have h1 := mul_le_mul_of_nonneg_right hNS hs0.le
    have h2 := mul_le_mul_of_nonneg_left hNS hn0.le
    have h3 : n*δ ≤ n*n := by
      nlinarith only [h1,h2,hδN,sq_nonneg s]
    exact le_of_mul_le_mul_left h3 hn0
  let R := δ*(δ+1)*(2*n-δ)+1
  have hRPos : 0<R := by
    dsimp [R]
    have h := mul_nonneg (show 0 ≤ δ*(δ+1) by positivity) (show 0 ≤ 2*n-δ by omega)
    omega
  have hrEq : F n-R=(n^2-n+1+δ)*((n^4-n)-δ*(n^2+n-δ)) := by
    unfold F
    dsimp [R]
    ring
  have hrDvd : n^2-n+1+δ ∣ R := by
    have hrF : n^2-n+1+δ ∣ F n-R := ⟨_,hrEq⟩
    have hrEq' : F n-(F n-R)=R := by ring
    have h := dvd_sub hDiv hrF
    rwa [hrEq'] at h
  have hrLower := Int.le_of_dvd hRPos hrDvd
  have hrUpper : R ≤ 2*n*δ*(δ+1)+1 := by
    dsimp [R]
    nlinarith only [mul_nonneg (sq_nonneg δ) (show 0≤δ+1 by omega)]
  have hnLower : n-1 ≤ 2*δ*(δ+1) := by
    have h : (n-1)*n ≤ (2*δ*(δ+1))*n := by
      nlinarith only [hrLower,hrUpper,hδ]
    exact le_of_mul_le_mul_right h hn0
  have hsUpper : s ≤ 2*(δ+1) := by
    have h : s*δ ≤ (2*(δ+1))*δ := by nlinarith only [hnLower,hProduct]
    exact le_of_mul_le_mul_right h hδ
  have hh := mul_nonneg (show 0 ≤ δ-5 by omega) (show 0 ≤ δ+1 by omega)
  nlinarith only [hδSq,hsUpper,hh]

/-- The fourth/sixth witness relation cannot hold among the three factors
in the tight near-square region. -/
theorem tight_sorted_triple_excludes_pair46_relation {n a b c x z : ℤ}
    (hn : 2 ≤ n) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : b ≤ a) (hbc : c ≤ b)
    (hprod : a*b*c=F n) (hTight : 10*(a-n^2) ≤ n)
    (hx : x=a ∨ x=b ∨ x=c) (hz : z=a ∨ z=b ∨ z=c)
    (hxSq : x<n^2) (hzSq : n^2<z)
    (hRelation : (n-(n^2-x)-1)*(z-n^2)=n-1) : False := by
  obtain ⟨haSq,hbSq,hbGap,δ,hδ,hcδ,hDiv,hδN⟩ :=
    tight_sorted_triple_shape hn ha hb hc hab hbc hprod hTight
  let s := a-n^2
  let d := n^2-x
  have hs0 : 0<s := by dsimp [s]; omega
  have hd0 : 0<d := by dsimp [d]; omega
  have hNS : 10*s ≤ n := hTight
  have hbBound : n^2-b ≤ 4*s := hbGap
  have hzEq : z=a := by rcases hz with h | h | h <;> omega
  rw [hzEq] at hRelation
  change (n-d-1)*s=n-1 at hRelation
  have hs2 : 2 ≤ s := by
    by_contra! hsmall
    have hs1 : s=1 := by omega
    rw [hs1,mul_one] at hRelation
    omega
  have hCoefficient : 0<n-d-1 := by
    by_contra! hbad
    have h := mul_nonpos_of_nonpos_of_nonneg hbad hs0.le
    omega
  have hdLarge : 4*s<d := by
    have h := mul_le_mul_of_nonneg_left hs2 hCoefficient.le
    rw [hRelation] at h
    omega
  have hxEq : x=c := by
    rcases hx with hx | hx | hx
    · omega
    · have h : d=n^2-b := by simp [d,hx]
      omega
    · exact hx
  have hdEq : n-d-1=δ := by dsimp [d]; omega
  rw [hdEq,mul_comm] at hRelation
  exact tight_shifted_factor_excludes_product hn hs2 hNS hδ hδN hDiv hRelation

/-- Every member of a descending triple with a sufficiently small largest
displacement exceeds the shifted square. -/
theorem tight_sorted_triple_above_shifted_square {n a b c : ℤ}
    (hn : 2 ≤ n) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : b ≤ a) (hbc : c ≤ b)
    (hprod : a*b*c=F n) (hSize : 10*(a-n^2) ≤ n) :
    n^2-n+1<a ∧ n^2-n+1<b ∧ n^2-n+1<c := by
  obtain ⟨δ,hδ,hcδ,_,_⟩ := shifted_factor_of_tight_triple hn ha hb hc hab hbc hprod hSize
  omega


end LittleMimir.A066023.NearSquareFactors

namespace LittleMimir.A066023.Cover

private def cyclo {R : Type*} [Ring R] (n : R) : R := n^6-n^5+n^4-n^3+n^2-n+1

private def witness {R : Type*} [Ring R] (n t : R) (i : Fin 7) : R :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1
end LittleMimir.A066023.Cover

namespace LittleMimir.A066023.WitnessLinearGap

private theorem quotient_lt_bounds {x q A B : ℤ} (hq : 0 < q) (h : q ∣ x)
    (hA : A*q < x) (hB : x < B*q) : ∃ u : ℤ, A<u ∧ u<B ∧ x=q*u := by
  obtain ⟨u,hu⟩ := h
  rw [hu,mul_comm q u] at hA hB
  exact ⟨u,lt_of_mul_lt_mul_right hA hq.le,lt_of_mul_lt_mul_right hB hq.le,hu⟩

private theorem no_quotient {x q A : ℤ} (hq : 0 < q) (hA : A*q < x) (hB : x < (A+1)*q) :
    ¬ q ∣ x := by
  intro h
  obtain ⟨u,h1,h2,_⟩ := quotient_lt_bounds hq h hA hB
  omega

/-- In the small upper gap, label 4 cannot divide its witness when the
shift from the cube is less than `n-1`. -/
theorem no_four_near_upper {n h s q : ℤ} (hs : 0<s) (hn : 10*s≤n) (hh : 0<h) (hhN : h<n-1)
    (hqL : n^2-n+1<q) (hqU : q≤n^2+s) : ¬ q ∣ n^3-h := by
  have hn0 : 0 < n := by omega
  have hn1 : 0 ≤ n-1 := by omega
  have hNN : n ≤ n^2 := by nlinarith only [mul_nonneg hn1 hn0.le]
  have hq : 0 < q := by linarith only [hNN,hqL]
  by_cases hqS : q<n^2
  · apply no_quotient hq (A := n)
    · have hb := mul_le_mul_of_nonneg_left (show q≤n^2-1 by omega) hn0.le
      nlinarith only [hb,hhN]
    · have hb := mul_lt_mul_of_pos_left hqL (show 0<n+1 by omega)
      nlinarith only [hb,hh]
  · apply no_quotient hq (A := n-1)
    · have hb := mul_le_mul_of_nonneg_left hqU hn1
      have hm := mul_le_mul_of_nonneg_left hn hn1
      nlinarith only [hb,hm,hhN,hNN,hn0]
    · have hb := mul_le_mul_of_nonneg_left (le_of_not_gt hqS) hn0.le
      nlinarith only [hb,hh]

/-- In the same upper gap, the two possible small quotients at label 6
fail the congruences modulo `n-1` and `n`. -/
theorem no_six_near_upper {n h s q : ℤ} (hs : 0<s) (hn : 10*s≤n) (hh : 0<h) (hhN : h<n-1)
    (hqL : n^2-n+1<q) (hqU : q≤n^2+s) : ¬ q ∣ n*(n^2-n+1-h)-1 := by
  intro hd
  have hn0 : 0 < n := by omega
  have hNN : n ≤ n^2 := by nlinarith only [mul_nonneg (show 0≤n-1 by omega) hn0.le]
  have hq : 0 < q := by linarith only [hNN,hqL]
  have hLower : (n-3)*q<n*(n^2-n+1-h)-1 := by
    have hb := mul_le_mul_of_nonneg_left hqU (show 0≤n-3 by omega)
    have hm := mul_le_mul_of_nonneg_left hn (show 0≤n-3 by omega)
    have hH := mul_le_mul_of_nonneg_left (show h≤n-2 by omega) hn0.le
    nlinarith only [hb,hm,hH,hNN,hn0]
  have hUpper : n*(n^2-n+1-h)-1<n*q := by
    have hb := mul_lt_mul_of_pos_left hqL hn0
    nlinarith only [hb,mul_pos hn0 hh]
  obtain ⟨u,hL,hU,he⟩ := quotient_lt_bounds hq hd hLower hUpper
  have hu : u=n-1 ∨ u=n-2 := by omega
  rcases hu with hu | hu
  · rw [hu] at he
    have hhdiv : n-1 ∣ h := ⟨n^2-n+1-h+n-q,by linear_combination -he⟩
    have hnle := Int.le_of_dvd hh hhdiv
    omega
  · rw [hu] at he
    have hqS : n^2<q := by
      by_contra! hnq
      have h1 := mul_le_mul_of_nonneg_left hnq (show 0≤n-2 by omega)
      have hH := mul_le_mul_of_nonneg_left (show h≤n-2 by omega) hn0.le
      nlinarith only [he,h1,hH,hn0]
    have hLin : n ∣ 2*(q-n^2)-1 := ⟨q-(n^2-n+1-h)-2*n,by linear_combination he⟩
    have hnle := Int.le_of_dvd (by omega : 0<2*(q-n^2)-1) hLin
    linarith only [hnle,hqU,hn,hs]

/-- In a tight three-factor partition, occupied high labels four and six
force the smaller factor onto four and an exact product of displacements. -/
theorem high_pair_forces_layout {n t s p q : ℤ} (hs : 0<s) (hn : 10*s≤n)
    (ht : 1<t) (htN : t≤n^2-n)
    (hpL : n^2-n+1<p) (hpU : p≤n^2+s)
    (hqL : n^2-n+1<q) (hqU : q≤n^2+s)
    (hp : p ∣ t+n^3-n^2+n-1) (hq : q ∣ n*t-1) :
    p<n^2 ∧ n^2<q ∧ (p-(n^2-n+1))*(q-n^2)=n-1 := by
  have hn0 : 0<n := by omega
  have hNN : n≤n^2 := by nlinarith only [mul_nonneg hn0.le (show 0≤n-1 by omega)]
  have hp0 : 0<p := by linarith only [hpL,hNN]
  have hq0 : 0<q := by linarith only [hqL,hNN]
  let h := n^2-n+1-t
  have hh : 0<h := by dsimp [h]; omega
  have hhN : h≤n^2-n := by dsimp [h]; omega
  have hpd : p ∣ n^3-h := by
    convert hp using 1
    dsimp [h]
    ring
  have hpS : p<n^2 := by
    by_contra! hps
    have hpLo : (n-2)*p<n^3-h := by
      have ha := mul_le_mul_of_nonneg_left hpU (show 0≤n-2 by omega)
      have hb := mul_le_mul_of_nonneg_left hn (show 0≤n-2 by omega)
      nlinarith only [ha,hb,hhN,hNN,hn0]
    have hpHi : n^3-h<n*p := by
      nlinarith only [mul_le_mul_of_nonneg_left hps hn0.le,hh]
    obtain ⟨u,huLo,huHi,hpEq⟩ := quotient_lt_bounds hp0 hpd hpLo hpHi
    have hu : u=n-1 := by omega
    rw [hu] at hpEq
    let z := p-n^2
    have hzS : z ≤ s := by dsimp [z]; omega
    have htZ : t=(n-1)*(z-1) := by dsimp [z,h] at hpEq ⊢; linear_combination hpEq
    have hz2 : 2≤z := by
      by_contra! hz
      have hh0 := mul_nonpos_of_nonneg_of_nonpos (show 0≤n-1 by omega) (show z-1≤0 by omega)
      linarith only [htZ,ht,hh0]
    have hqLo : (z-2)*q<n*t-1 := by
      have ha := mul_le_mul_of_nonneg_left hqU (show 0≤z-2 by omega)
      have hb := mul_le_mul_of_nonneg_right (show z-2 ≤ s by omega) hs.le
      have hc := mul_le_mul_of_nonneg_right (show z-1 ≤ s by omega) hn0.le
      have hd := mul_le_mul_of_nonneg_right hn hn0.le
      have he := mul_le_mul_of_nonneg_right (show s≤n by omega) hs.le
      nlinarith only [ha,hb,hc,hd,he,congrArg (n*·) htZ,hNN,(show 10≤n by omega)]
    have hqHi : n*t-1<(z-1)*q := by
      have ha := mul_lt_mul_of_pos_left hqL (show 0<z-1 by omega)
      have hb := mul_pos (show 0<z-1 by omega) (show 0<(1:ℤ) by decide)
      nlinarith only [ha,hb,congrArg (n*·) htZ]
    exact no_quotient hq0 hqLo (by simpa only [show z-2+1=z-1 by ring] using hqHi) hq
  have hpLo : (n-1)*p<n^3-h := by
    have hb := mul_le_mul_of_nonneg_left hpS.le (show 0≤n-1 by omega)
    nlinarith only [hb,hhN,hn0]
  have hpHi : n^3-h<(n+1)*p := by
    have hb := mul_lt_mul_of_pos_left hpL (show 0<n+1 by omega)
    nlinarith only [hb,hh]
  obtain ⟨u,huLo,huHi,hpEq⟩ := quotient_lt_bounds hp0 hpd hpLo hpHi
  have hu : u=n := by omega
  rw [hu] at hpEq
  let r := n^2-p+1
  have hrL : 2≤r := by dsimp [r]; omega
  have hrU : r≤n-1 := by dsimp [r]; omega
  have hR : t=n^2-n*r+1 := by dsimp [r,h] at hpEq ⊢; linear_combination hpEq
  have hQW : n*t-1=(n-r)*n^2+n-1 := by linear_combination n*hR
  have hqS : n^2<q := by
    by_contra! hqs
    have hLower : (n-r)*q<n*t-1 := by
      have hb := mul_le_mul_of_nonneg_left hqs (show 0≤n-r by omega)
      nlinarith only [hb,hQW,(show 0<n-1 by omega)]
    have hUpper : n*t-1<(n-r+1)*q := by
      have hb := mul_lt_mul_of_pos_left hqL (show 0<n-r+1 by omega)
      have hc := mul_le_mul_of_nonneg_right (show n-r+1≤n-1 by omega) (show 0≤n-1 by omega)
      nlinarith only [hb,hc,hQW,hn0]
    exact no_quotient hq0 hLower hUpper hq
  have hLower : (n-r-1)*q<n*t-1 := by
    have ha := mul_le_mul_of_nonneg_left hqU (show 0≤n-r-1 by omega)
    have hb := mul_le_mul_of_nonneg_right (show n-r-1≤n by omega) hs.le
    have hc := mul_le_mul_of_nonneg_right hn hn0.le
    nlinarith only [ha,hb,hc,hQW,hNN,hn0]
  have hUpper : n*t-1<(n-r+1)*q := by
    have hb := mul_lt_mul_of_pos_left hqS (show 0<n-r+1 by omega)
    nlinarith only [hb,hQW,hNN]
  obtain ⟨v,hvLo,hvHi,hqEq⟩ := quotient_lt_bounds hq0 hq hLower hUpper
  have hv : v=n-r := by omega
  rw [hv] at hqEq
  refine ⟨hpS,hqS,?_⟩
  dsimp [r] at hQW hqEq
  linear_combination hQW-hqEq

end LittleMimir.A066023.WitnessLinearGap

namespace LittleMimir.A066023.Cover

set_option maxHeartbeats 2500000 in
/-- A three-label integral cover listed in descending factor order has a
linear gap above the square at its largest factor. -/
theorem three_cover_linear_gap_sorted {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htN : t ≤ n^2-n) (q : Fin 7 → ℤ) (hq : ∀ u, 0 < q u)
    (hd : ∀ u, q u ∣ witness n t u) {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hijQ : q j ≤ q i) (hjkQ : q k ≤ q j) (hprod : q i*q j*q k = cyclo n) :
    n < 10*(q i-n^2) := by
  by_contra! hTight
  have hπ : q i*q j*q k = NearSquareFactors.F n := hprod
  obtain ⟨hiH,hjH,hkH⟩ := NearSquareFactors.tight_sorted_triple_above_shifted_square
    hn (hq i) (hq j) (hq k) hijQ hjkQ hπ hTight
  let s := q i-n^2
  have hs : 0 < s := by
    have h := NearSquareFactors.triple_has_factor_above_square hn (hq i) (hq j) (hq k) hπ
    dsimp [s]
    omega
  have hsN : 10*s ≤ n := hTight
  let M (l : Fin 7) : Prop := l=i ∨ l=j ∨ l=k
  have hMin (l : Fin 7) (hm : M l) : n^2-n+1 < q l := by
    dsimp [M] at hm
    rcases hm with rfl | rfl | rfl
    · exact hiH
    · exact hjH
    · exact hkH
  have hMax (l : Fin 7) (hm : M l) : q l ≤ n^2+s := by
    dsimp [M] at hm
    dsimp [s]
    rcases hm with rfl | rfl | rfl <;> omega
  have hLabel (l : Fin 7) (hm : M l) : l=2 ∨ 4 ≤ l.val := by
    by_cases hHigh : 4 ≤ l.val
    · exact Or.inr hHigh
    · left
      have hCases : l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by omega
      have hW := hMin l hm
      have hD := hd l
      rcases hCases with rfl | rfl | rfl | rfl
      · have hW0 : 0 < witness n t 0 := by simp [witness]; omega
        have hh := Int.le_of_dvd hW0 hD
        simp [witness] at hh
        omega
      · have hW0 : 0 < witness n t 1 := by simp [witness]; omega
        have hh := Int.le_of_dvd hW0 hD
        simp [witness] at hh
        omega
      · rfl
      · have hW0 : 0 < witness n t 3 := by simp [witness]; omega
        have hh := Int.le_of_dvd hW0 hD
        simp [witness] at hh
        omega
  have hil := hLabel i (Or.inl rfl)
  have hjl := hLabel j (Or.inr (Or.inl rfl))
  have hkl := hLabel k (Or.inr (Or.inr rfl))
  have h2Not : ¬ M 2 := by
    intro h2
    let h := n^2-n+1-t
    have hh : 0<h := by dsimp [h]; omega
    have h2w : 0 < witness n t 2 := by simp [witness]; omega
    have hw := Int.le_of_dvd h2w (hd 2)
    simp [witness] at hw
    have h2q := hMin 2 h2
    have hhN : h<n-1 := by dsimp [h]; omega
    have hChoices : M 4 ∨ M 6 := by
      by_contra! hz
      have hz4 : ¬ M 4 := hz.1
      have hz6 : ¬ M 6 := hz.2
      dsimp [M] at hz4 hz6
      omega
    rcases hChoices with h4 | h6
    · have he : witness n t 4 = n^3-h := by simp [witness,h]; ring
      have hD := hd 4
      rw [he] at hD
      exact WitnessLinearGap.no_four_near_upper hs hsN hh hhN (hMin 4 h4) (hMax 4 h4) hD
    · have he : witness n t 6 = n*(n^2-n+1-h)-1 := by simp [witness,h]
      have hD := hd 6
      rw [he] at hD
      exact WitnessLinearGap.no_six_near_upper hs hsN hh hhN (hMin 6 h6) (hMax 6 h6) hD
  have hiHigh : 4 ≤ i.val := hil.resolve_left (fun h => h2Not (Or.inl h.symm))
  have hjHigh : 4 ≤ j.val := hjl.resolve_left (fun h => h2Not (Or.inr (Or.inl h.symm)))
  have hkHigh : 4 ≤ k.val := hkl.resolve_left (fun h => h2Not (Or.inr (Or.inr h.symm)))
  have h4 : M 4 := by dsimp [M]; omega
  have h6 : M 6 := by dsimp [M]; omega
  have hD4 : q 4 ∣ t+n^3-n^2+n-1 := by
    simpa [witness,add_comm,add_assoc,add_left_comm,sub_eq_add_neg] using hd 4
  have hD6 : q 6 ∣ n*t-1 := by simpa [witness] using hd 6
  obtain ⟨h4S,h6S,hR⟩ := WitnessLinearGap.high_pair_forces_layout hs hsN ht htN
    (hMin 4 h4) (hMax 4 h4) (hMin 6 h6) (hMax 6 h6) hD4 hD6
  have hR' : (n-(n^2-q 4)-1)*(q 6-n^2)=n-1 := by linear_combination hR
  have hMember (l : Fin 7) (hm : M l) : q l=q i ∨ q l=q j ∨ q l=q k := by
    dsimp [M] at hm
    rcases hm with rfl | rfl | rfl <;> simp
  exact NearSquareFactors.tight_sorted_triple_excludes_pair46_relation
    hn (hq i) (hq j) (hq k) hijQ hjkQ hπ hTight (hMember 4 h4) (hMember 6 h6)
    h4S h6S hR'

/-- Every exact three-label integral cover has a largest factor strictly more
than n/10 above the square. -/
theorem three_cover_linear_gap_for_labels {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htN : t ≤ n^2-n) (q : Fin 7 → ℤ) (hq : ∀ u, 0 < q u)
    (hd : ∀ u, q u ∣ witness n t u) {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hprod : q i*q j*q k = cyclo n) :
    n < 10*(max (max (q i) (q j)) (q k)-n^2) := by
  by_cases hijQ : q j ≤ q i
  · rw [max_eq_left hijQ]
    by_cases hikQ : q k ≤ q i
    · rw [max_eq_left hikQ]
      by_cases hjkQ : q k ≤ q j
      · exact three_cover_linear_gap_sorted hn ht htN q hq hd hij hik hjk hijQ hjkQ hprod
      · exact three_cover_linear_gap_sorted hn ht htN q hq hd hik hij hjk.symm hikQ (by omega)
          (by linear_combination hprod)
    · have hkiQ : q i ≤ q k := by omega
      rw [max_eq_right hkiQ]
      exact three_cover_linear_gap_sorted hn ht htN q hq hd hik.symm hjk.symm hij
        hkiQ hijQ (by linear_combination hprod)
  · have hjiQ : q i ≤ q j := by omega
    rw [max_eq_right hjiQ]
    by_cases hjkQ : q k ≤ q j
    · rw [max_eq_left hjkQ]
      by_cases hikQ : q k ≤ q i
      · exact three_cover_linear_gap_sorted hn ht htN q hq hd hij.symm hjk hik hjiQ hikQ
          (by linear_combination hprod)
      · exact three_cover_linear_gap_sorted hn ht htN q hq hd hjk hij.symm hik.symm hjkQ
          (by omega) (by linear_combination hprod)
    · have hkjQ : q j ≤ q k := by omega
      rw [max_eq_right hkjQ]
      exact three_cover_linear_gap_sorted hn ht htN q hq hd hjk.symm hik.symm hij.symm
        hkjQ hjiQ (by linear_combination hprod)


/-- A cover with exactly three occupied labels has an occupied largest
factor whose displacement above the square exceeds n/10. -/
theorem three_cover_linear_gap {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htN : t ≤ n^2-n) {q : Fin 7 → ℤ} (hq : ∀ u, 0 < q u)
    (hd : ∀ u, q u ∣ witness n t u) (hprod : (∏ u, q u) = cyclo n)
    (hthree : (Finset.univ.filter (fun u => q u ≠ 1)).card = 3) :
    ∃ l : Fin 7, q l ≠ 1 ∧ (∀ u, q u ≤ q l) ∧ n < 10*(q l-n^2) := by
  classical
  let S := Finset.univ.filter (fun u => q u ≠ 1)
  obtain ⟨i,j,k,hij,hik,hjk,hS⟩ := Finset.card_eq_three.mp (show S.card=3 from hthree)
  have hprod3 : q i*q j*q k=cyclo n := by
    rw [←hprod,←Finset.prod_filter_ne_one]
    change _ = ∏ u ∈ S, q u
    rw [hS,Finset.prod_insert (by simp [hij,hik]),Finset.prod_insert (by simp [hjk]),
      Finset.prod_singleton,mul_assoc]
  have hGap := three_cover_linear_gap_for_labels hn ht htN q hq hd hij hik hjk hprod3
  have hUpper (u : Fin 7) : q u ≤ max (max (q i) (q j)) (q k) := by
    have hI := (le_max_left (q i) (q j)).trans (le_max_left (max (q i) (q j)) (q k))
    have hJ := (le_max_right (q i) (q j)).trans (le_max_left (max (q i) (q j)) (q k))
    have hK := le_max_right (max (q i) (q j)) (q k)
    by_cases hu : q u=1
    · have hOne : 1 ≤ q i := by have := hq i; omega
      rw [hu]
      exact hOne.trans hI
    · have huS : u ∈ S := by simp [S,hu]
      rw [hS] at huS
      have huCases : u=i ∨ u=j ∨ u=k := by simpa using huS
      rcases huCases with rfl | rfl | rfl
      · exact hI
      · exact hJ
      · exact hK
  have hex : ∃ l : Fin 7, max (max (q i) (q j)) (q k)=q l := by
    rcases le_total (max (q i) (q j)) (q k) with h | h
    · exact ⟨k,max_eq_right h⟩
    · rw [max_eq_left h]
      rcases le_total (q i) (q j) with h' | h'
      · exact ⟨j,max_eq_right h'⟩
      · exact ⟨i,max_eq_left h'⟩
  obtain ⟨l,hl⟩ := hex
  rw [hl] at hGap hUpper
  refine ⟨l,?_,hUpper,hGap⟩
  intro h
  rw [h] at hGap
  have hSq := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hn 2
  nlinarith only [hSq,hGap,hn]

end LittleMimir.A066023.Cover

namespace LittleMimir.A066023.PrimitiveSupport

/-- Three occupied labels cannot include a block consisting solely of seven.
Otherwise the two other witnesses, with seven supplied separately, cover the full factor. -/
theorem no_pure_seven_of_three {F : ℤ} {Q W : Fin 7 → ℤ}
    (hprod : (∏ i, Q i) = F) (hdvd : ∀ i, Q i ∣ W i)
    (hpairs : ∀ i j, i.val < j.val → ¬ F ∣ 7 * W i * W j)
    (hcard : (Finset.univ.filter fun i => Q i ≠ 1).card = 3) :
    ∀ i, Q i ≠ 7 := by
  classical
  intro i hi
  let S := Finset.univ.filter fun j => Q j ≠ 1
  have hiS : i ∈ S := by simp [S, hi]
  have htwo : (S.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem hiS]
    change S.card = 3 at hcard
    omega
  obtain ⟨j,k,hjk,hset⟩ := Finset.card_eq_two.mp htwo
  have hSprod : (∏ j ∈ S, Q j) = F := by
    unfold S
    rw [Finset.prod_filter_ne_one]
    exact hprod
  have heq := Finset.mul_prod_erase S Q hiS
  rw [hSprod, hset, Finset.prod_insert (by simpa using hjk), Finset.prod_singleton, hi] at heq
  have hd : F ∣ 7 * W j * W k := by
    rw [← heq, mul_assoc]
    exact mul_dvd_mul_left _ (mul_dvd_mul (hdvd j) (hdvd k))
  have hjkv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  rcases lt_or_gt_of_ne hjkv with h | h
  · exact hpairs j k h hd
  · exact hpairs k j h (by simpa only [mul_assoc, mul_comm (W k) (W j)] using hd)

end LittleMimir.A066023.PrimitiveSupport

namespace LittleMimir.A066023.Cover

private theorem witness_positive {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htN : t ≤ n^2-n) (i : Fin 7) : 0 < witness n t i := by
  have hn0 : 0 ≤ n := by omega
  have ht2 : 2 ≤ t := by omega
  have h1 := mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)
  have h2 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg n)
  have h3 := mul_le_mul_of_nonneg_left ht2 hn0
  fin_cases i <;> norm_num [witness] <;> nlinarith only [hn,ht2,htN,h1,h2,h3]

private theorem low_factor_bound {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htN : t ≤ n^2-n) {i : Fin 7} (hi : i.val < 4) {q : ℤ}
    (hd : q ∣ witness n t i) : q ≤ n^2-1 := by
  have h := Int.le_of_dvd (witness_positive hn ht htN i) hd
  fin_cases i <;> norm_num [witness] at h hi <;> omega

private theorem below_cube_except_five {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htN : t ≤ n^2-n) {i : Fin 7} (hi : i ≠ 5) {q : ℤ}
    (hd : q ∣ witness n t i) : q < n^3 := by
  have h := Int.le_of_dvd (witness_positive hn ht htN i) hd
  have hsq : n^2 ≤ n^3 := by
    nlinarith only [mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)]
  have hnt := mul_le_mul_of_nonneg_left htN (show 0 ≤ n by omega)
  have hival : i.val ≠ 5 := fun he => hi (Fin.ext he)
  fin_cases i <;> norm_num at hival
  all_goals
    norm_num [witness] at h
    nlinarith only [h,hn,ht,htN,hsq,hnt,sq_nonneg n]

private theorem seven_divides_shift {n : ℤ} (h : (7:ℤ) ∣ cyclo n) :
    7 ∣ n+1 := by
  have ht : ∀ x : ZMod 7, cyclo x=0 → x+1=0 := by decide +kernel
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1
  push_cast
  apply ht
  simpa [cyclo] using hz

private theorem three_blocks_ne_seven {n t : ℤ} {Q : Fin 7 → ℤ}
    (hprod : (∏ i, Q i) = cyclo n) (hdvd : ∀ i, Q i ∣ witness n t i)
    (hpair : 7 ∣ n+1 → ∀ i j, i.val < j.val → ¬ cyclo n ∣ 7*witness n t i*witness n t j)
    (hthree : (Finset.univ.filter fun i => Q i ≠ 1).card=3) :
    ∀ i, Q i ≠ 7 := by
  by_cases h7 : (7:ℤ) ∣ n+1
  · exact LittleMimir.A066023.PrimitiveSupport.no_pure_seven_of_three
      hprod hdvd (hpair h7) hthree
  · intro i hi
    have hd : Q i ∣ cyclo n := hprod ▸ Finset.dvd_prod_of_mem Q (Finset.mem_univ i)
    rw [hi] at hd
    exact h7 (seven_divides_shift hd)

private theorem dominant_five_carries {n t : ℤ} {Q : Fin 7 → ℤ}
    (hn : 2 ≤ n) (ht : 1 < t) (htN : t ≤ n^2-n)
    (hpos : ∀ i, 0 < Q i) (hdvd : ∀ i, Q i ∣ witness n t i)
    (hprod : (∏ i, Q i) = cyclo n) (h5 : n^3 < Q 5) :
    let R := ∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i
    n < t ∧ n^2 < R ∧ R ≤ n^3-n^2+n-1 ∧
      ∃ A L : ℤ, 0 < L ∧ L < A ∧ A < n ∧
        R = n^2*A+L ∧ n^2*t-n+1 = Q 5*L ∧
        n^4-n^3+n^2-n+1-t = Q 5*A ∧
        R ∣ n*L^3-A^3 ∧ A^3 ≤ n*L^3 := by
  classical
  dsimp only
  let R := ∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i
  let G := n^4-n^3+n^2-n+1
  have hn0 : 0 < n := by omega
  have hR : 0 < R := Finset.prod_pos (fun i _ => hpos i)
  have hF : Q 5*R = cyclo n := by
    simpa only [R,hprod] using Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ (5 : Fin 7))
  have hW : 0 < n^2*t-n+1 := witness_positive hn ht htN 5
  have hqle : Q 5 ≤ n^2*t-n+1 := Int.le_of_dvd hW (hdvd 5)
  have htn : n < t := by
    by_contra! h
    have hr := mul_le_mul_of_nonneg_left h (sq_nonneg n)
    nlinarith only [hr,h5,hqle,hn]
  have h5cap : Q 5 ≤ n^4-n^3-n+1 := by
    have h := mul_le_mul_of_nonneg_left htN (sq_nonneg n)
    nlinarith only [h,hqle]
  have hRmin : n^2 < R := by
    by_contra! h
    have hz := mul_le_mul h5cap h hR.le (le_trans (hpos 5).le h5cap)
    have hstrict : 0 < n^4-n+1 := by
      obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=j+2 := ⟨n-2,by omega,by omega⟩
      ring_nf
      positivity
    unfold cyclo at hF
    nlinarith only [hz,hF,hstrict]
  have hRmax : R ≤ n^3-n^2+n-1 := by
    have hq := mul_lt_mul_of_pos_right h5 hR
    have hC : cyclo n < n^3*(n^3-n^2+n) := by
      have hposN := mul_pos (show 0 < n-1 by omega) (show 0 < n^2+1 by positivity)
      unfold cyclo
      nlinarith only [hposN]
    have hlt : n^3*R < n^3*(n^3-n^2+n) := hq.trans (hF.symm ▸ hC)
    have := lt_of_mul_lt_mul_left hlt (pow_nonneg hn0.le 3)
    omega
  obtain ⟨L,hL'⟩ := hdvd 5
  change n^2*t-n+1=Q 5*L at hL'
  have hL : 0 < L := (mul_pos_iff_of_pos_left (hpos 5)).mp (hL' ▸ hW)
  have hqn : IsCoprime (Q 5) n := by
    refine ⟨R,-(n^5-n^4+n^3-n^2+n-1),?_⟩
    have he : R*Q 5=cyclo n := by rw [mul_comm,hF]
    rw [he]
    unfold cyclo
    ring
  have hA' : Q 5 ∣ G-t := by
    have he : n^2*(G-t)=Q 5*(R-L) := by
      unfold cyclo at hF
      dsimp [G]
      linear_combination -hL'-hF
    exact (hqn.pow_right : IsCoprime (Q 5) (n^2)).dvd_of_dvd_mul_left ⟨_,he⟩
  obtain ⟨A,hA'⟩ := hA'
  have hAL : L < A := by
    have hz : n^2*t-n+1 < G-t := by
      have hh := mul_le_mul_of_nonneg_left htN (show 0 ≤ n^2+1 by positivity)
      dsimp [G]
      nlinarith only [hh,hn]
    rw [hL',hA'] at hz
    exact lt_of_mul_lt_mul_left hz (hpos 5).le
  have hA : A<n := by
    have hlarge := mul_lt_mul_of_pos_right h5 (show 0 < A by omega)
    have hlt : G-t < n^4 := by
      have hc := mul_pos (show 0 < n-1 by omega) (show 0 < n^2+1 by positivity)
      dsimp [G]
      nlinarith only [ht,hc]
    have h := hlarge.trans (hA' ▸ hlt)
    have he : n^3*A<n^3*n := by linear_combination h
    exact lt_of_mul_lt_mul_left he (pow_nonneg hn0.le 3)
  have hR' : R=n^2*A+L := by
    apply mul_left_cancel₀ (a := Q 5) (hpos 5).ne'
    unfold cyclo at hF
    dsimp [G] at hA'
    linear_combination hF+n^2*hA'+hL'
  have hRd : R ∣ cyclo n := ⟨Q 5,by rw [← hF,mul_comm]⟩
  have hN : R ∣ n^7+1 := by
    rw [show n^7+1=(n+1)*cyclo n by unfold cyclo; ring]
    exact dvd_mul_of_dvd_right hRd _
  have hcSum : R ∣ (n^2*A)^3+L^3 := by
    refine ⟨(n^2*A)^2-n^2*A*L+L^2,?_⟩
    rw [hR']
    ring
  have hc : R ∣ n*L^3-A^3 := by
    have h := dvd_sub (dvd_mul_of_dvd_right hcSum n) (dvd_mul_of_dvd_right hN (A^3))
    have he : n*((n^2*A)^3+L^3)-A^3*(n^7+1) = n*L^3-A^3 := by ring
    simpa only [he] using h
  have hMass : A^3 ≤ n*L^3 := by
    by_contra! h
    have ha0 : 0 < A := by omega
    have hsq : A^2<n^2 := pow_lt_pow_left₀ hA ha0.le (by decide)
    have hlt : A^3<R := by
      have hprodA := mul_lt_mul_of_pos_right hsq ha0
      nlinarith only [hprodA,hR',hL]
    have hDiv : R ∣ A^3-n*L^3 := by
      simpa only [neg_sub] using dvd_neg.mpr hc
    have hle := Int.le_of_dvd (sub_pos.mpr h) hDiv
    have hPos : 0 < n*L^3 := by positivity
    linarith only [hle,hlt,hPos]
  exact ⟨htn,hRmin,hRmax,A,L,hL,hAL,hA,hR',hL',hA',hc,hMass⟩

end LittleMimir.A066023.Cover

namespace OMA.R_oeis_a066023_R1_H1_R1_H1_R1

open LittleMimir.A066023.Cover

/-- The capped three-label chart, with a high maximal block separated
linearly from the square and with a primitive prime in each occupied block. -/
def H1 : Prop :=
  ∀ (n t : ℤ) (Q : Fin 7 → ℤ) (i : Fin 7), 2 ≤ n → 1 < t → t ≤ n^2-n →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ cyclo n → (p:ℤ)^e < 2*n^4) →
    cyclo n ∣ t*cyclo ((n+1)*t-1) →
    (7 ∣ n+1 → ∀ j k, j.val < k.val → ¬ cyclo n ∣ 7*witness n t j*witness n t k) →
    (∀ j, 0 < Q j) → (∀ j, Q j ∣ witness n t j) →
    (∏ j, Q j) = cyclo n → (∀ j k, j ≠ k → IsCoprime (Q j) (Q k)) →
    (∀ j, Q j ≠ 7) → (Finset.univ.filter fun j => Q j ≠ 1).card = 3 →
    Q i ≠ 1 → 4 ≤ i.val → (∀ j, Q j ≤ Q i) →
    n < 10*(Q i-n^2) → Q i ≤ n^3 → False

/-- The remaining three-label chart, with the large fifth block and the two
positive carries of its complementary modulus. -/
def H2 : Prop :=
  ∀ (n t : ℤ) (Q : Fin 7 → ℤ) (A L : ℤ), 2 ≤ n → n < t → t ≤ n^2-n →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ cyclo n → (p:ℤ)^e < 2*n^4) →
    cyclo n ∣ t*cyclo ((n+1)*t-1) →
    (7 ∣ n+1 → ∀ i j, i.val < j.val → ¬ cyclo n ∣ 7*witness n t i*witness n t j) →
    (∀ i, 0 < Q i) → (∀ i, Q i ∣ witness n t i) →
    (∏ i, Q i) = cyclo n → (∀ i j, i ≠ j → IsCoprime (Q i) (Q j)) →
    (∀ i, Q i ≠ 7) → (Finset.univ.filter fun i => Q i ≠ 1).card = 3 →
    n^3 < Q 5 → 0 < L → L < A → A < n →
    (∏ i ∈ Finset.univ.erase (5 : Fin 7), Q i) = n^2*A+L →
    n^2 < n^2*A+L → n^2*A+L ≤ n^3-n^2+n-1 →
    n^2*t-n+1 = Q 5*L → n^4-n^3+n^2-n+1-t = Q 5*A →
    n^2*A+L ∣ n*L^3-A^3 → A^3 ≤ n*L^3 → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a066023_R1_H1_R1.H1
  dsimp only
  intro n t Q hn ht htN hprime hD hpair hpos hdvd hprod hcop hthree _
  have h7 := three_blocks_ne_seven hprod hdvd hpair hthree
  obtain ⟨i,hi,hmax,hgap⟩ := three_cover_linear_gap hn ht htN hpos hdvd hprod hthree
  by_cases hcap : Q i ≤ n^3
  · have hhigh : 4 ≤ i.val := by
      by_contra! h
      have hsmall := low_factor_bound hn ht htN h (hdvd i)
      omega
    exact h1 n t Q i hn ht htN hprime hD hpair hpos hdvd hprod hcop h7 hthree
      hi hhigh hmax hgap hcap
  · have hi5 : i=5 := by
      by_contra h
      exact hcap (below_cube_except_five hn ht htN h (hdvd i)).le
    subst i
    obtain ⟨htn,hRlo,hRhi,A,L,hL,hAL,hA,hR,hL',hA',hc,hMass⟩ :=
      dominant_five_carries hn ht htN hpos hdvd hprod (lt_of_not_ge hcap)
    rw [hR] at hRlo hRhi hc
    exact h2 n t Q A L hn htn htN hprime hD hpair hpos hdvd hprod hcop h7 hthree
      (lt_of_not_ge hcap) hL hAL hA hR hRlo hRhi hL' hA' hc hMass

end OMA.R_oeis_a066023_R1_H1_R1_H1_R1
