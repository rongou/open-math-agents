import OMAReductions.R_oeis_a066023_R4_H2_R1
import Mathlib


namespace LittleMimir.A066023.TwoRemainders

private def first (n s : ℤ) : ℤ :=
  -168*n^5*s^3+126*n^3*s^4-3*n^2*s^8+49*n^2*s-42*n*s^5+s^9-119*s^2

private def second (n s : ℤ) : ℤ :=
  700*n^6*s-1512*n^4*s^2-308*n^3*s^6+1932*n^2*s^3+110*n*s^7+s^11-1099*s^4

private theorem remainders {n s : ℤ} (hd : n^7+1 ∣ (n^2-s)^7-1) :
    n^7+1 ∣ first n s ∧ n^7+1 ∣ second n s := by
  let R := 7*n^5*s-21*n^3*s^2+35*n*s^3+35*n^6*s^4-21*n^4*s^5+7*n^2*s^6-s^7
  have he : (n^2-s)^7-1 =
      (n^7+1)*(n^7-1-7*n^5*s+21*n^3*s^2-35*n*s^3)+R := by dsimp [R]; ring
  rw [he] at hd
  have hdR := (dvd_add_right (dvd_mul_right _ _)).mp hd
  constructor
  · have hh := hdR.mul_left (-7*n^4-4*n^2*s-s^2)
    have he₁ : (-7*n^4-4*n^2*s-s^2)*R =
        (n^7+1)*(-245*n^3*s^4-49*n^2*s+7*n*s^5+119*s^2)+first n s := by
      dsimp [R,first]; ring
    rw [he₁] at hh
    exact (dvd_add_right (dvd_mul_right _ _)).mp hh
  · have hh := hdR.mul_left (-84*n^6*s-28*n^4*s^2-7*n^2*s^3+100*n-s^4)
    have he₂ : (-84*n^6*s-28*n^4*s^2-7*n^2*s^3+100*n-s^4)*R =
        (n^7+1)*(-2940*n^5*s^5-588*n^4*s^2+784*n^3*s^6+
          1568*n^2*s^3-245*n*s^7+1099*s^4)+second n s := by
      dsimp [R,second]; ring
    rw [he₂] at hh
    exact (dvd_add_right (dvd_mul_right _ _)).mp hh

private theorem zero_second {n s : ℤ} (hn : 10000000 ≤ n) (hs : 0 < s)
    (h : (8*s)^11 ≤ n^7) (hd : n^7+1 ∣ second n s) :
    second n s = 0 := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hsmall : 1000*s ≤ n := by
    apply le_of_pow_le_pow_left₀ (n := 11) (by decide) hn0.le
    have hpow := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 10000000) hn 4
    calc
      (1000*s)^11 = 125^11*(8*s)^11 := by ring
      _ ≤ 125^11*n^7 := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ n^4*n^7 := mul_le_mul_of_nonneg_right
        (by norm_num at hpow ⊢; linarith only [hpow]) (by positivity)
      _ = n^11 := by ring
  have hsn : s ≤ n := by omega
  have h6 : (8*s)^6 ≤ n^4 := by
    apply le_of_pow_le_pow_left₀ (n := 11) (by decide) (by positivity)
    calc
      ((8*s)^6)^11 = ((8*s)^11)^6 := by ring
      _ ≤ (n^7)^6 := pow_le_pow_left₀ (by positivity) h 6
      _ = n^42 := by ring
      _ ≤ n^44 := pow_le_pow_right₀ hn1 (by decide)
      _ = (n^4)^11 := by ring
  have hs6 : s^6 ≤ n^4 := by nlinarith only [h6, show 0 ≤ s^6 by positivity]
  have hs7 : s^7 ≤ n^5 := by
    have hh := mul_le_mul hsn hs6 (show 0 ≤ s^6 by positivity) hn0.le
    nlinarith only [hh]
  have hs2 := pow_le_pow_left₀ hs.le hsn 2
  have hs3 := pow_le_pow_left₀ hs.le hsn 3
  have hs4 := pow_le_pow_left₀ hs.le hsn 4
  have hn46 : n^4 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have hn56 : n^5 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have hmargin := mul_le_mul_of_nonneg_right hn (show 0 ≤ n^6 by positivity)
  have h7pos : 0 < n^7 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ n^6 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ n^4 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hs3 (show 0 ≤ n^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ n^3 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hs7 hn0.le
  have hpositive : 700*n^6*s + 1932*n^2*s^3 + 110*n*s^7 + s^11 < n^7+1 := by
    nlinarith only [h,h1,h3,h5,hn56,hmargin,h7pos]
  have hnegative : 1512*n^4*s^2+308*n^3*s^6+1099*s^4 < n^7+1 := by
    nlinarith only [h2,h4,hs4,hn46,hmargin,h7pos]
  apply Int.eq_zero_of_abs_lt_dvd hd
  rw [abs_lt]
  unfold second
  constructor
  · nlinarith only [hnegative, show 0 ≤ 700*n^6*s+1932*n^2*s^3+110*n*s^7+s^11 by positivity]
  · nlinarith only [hpositive, show 0 ≤ 1512*n^4*s^2+308*n^3*s^6+1099*s^4 by positivity]

private theorem second_window {n s : ℤ} (hn : 10000000 ≤ n) (hs : 0 < s)
    (hsn : s ≤ n) (hz : second n s = 0) : n^3 < s^5 ∧ s^5 < 400*n^3 := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hns : 0 < n^5*s := by positivity
  have h2 := mul_le_mul_of_nonneg_left hsn (show 0 ≤ n^4*s by positivity)
  have hs3 := pow_le_pow_left₀ hs.le hsn 3
  have h4 := mul_le_mul_of_nonneg_right hs3 hs.le
  have hn35 : n^3 ≤ n^5 := pow_le_pow_right₀ hn1 (by decide)
  have hn35' := mul_le_mul_of_nonneg_right hn35 hs.le
  have hmargin := mul_le_mul_of_nonneg_right hn hns.le
  have hneg : 1512*n^4*s^2+1099*s^4 < 392*n^6*s := by
    nlinarith only [h2,h4,hn35',hmargin,hns]
  unfold second at hz
  have hother : 0 ≤ 1932*n^2*s^3+110*n*s^7+s^11 := by positivity
  constructor
  · by_contra! hsmall
    have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ n^3*s by positivity)
    nlinarith only [hneg,hh,hz,hother]
  · by_contra! hlarge
    have hh := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ s^6 by positivity)
    nlinarith only [hneg,hh,hz,show 0 ≤ n^3*s^6 by positivity,
      show 0 ≤ 1932*n^2*s^3+110*n*s^7 by positivity, show 0 < n^6*s by positivity]

private theorem first_contradiction {n s : ℤ} (hn : 3000000000000000000000000 ≤ n)
    (hs : 0 < s) (hsn : s ≤ n) (hs5 : s^5 < 400*n^3) (hd : n^7+1 ∣ first n s) :
    False := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have h2000 : 2000*s^3 ≤ n^2 := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    have hthree := pow_le_pow_left₀ (show 0 ≤ s^5 by positivity) hs5.le 3
    calc
      (2000*s^3)^5 = 2000^5*(s^5)^3 := by ring
      _ ≤ 2000^5*(400*n^3)^3 := mul_le_mul_of_nonneg_left hthree (by positivity)
      _ = 2048000000000000000000000*n^9 := by ring
      _ ≤ n*n^9 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = (n^2)^5 := by ring
  have hs2 := pow_le_pow_left₀ hs.le hsn 2
  have h1 := mul_le_mul_of_nonneg_left h2000 (show 0 ≤ n^5 by positivity)
  have h2 := mul_le_mul h2000 hs5.le (show 0 ≤ s^5 by positivity) (show 0 ≤ n^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ n^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hs5.le hn0.le
  have hn24 : n^2 ≤ n^4 := pow_le_pow_right₀ hn1 (by decide)
  have hmargin := mul_le_mul_of_nonneg_right hn (show 0 ≤ n^4 by positivity)
  have h4n7 : n^5 ≤ n^7 := pow_le_pow_right₀ hn1 (by decide)
  have hn7 : 0 < n^7 := by positivity
  have hlow : - (n^7+1) < first n s := by
    unfold first
    have hplus : 0 ≤ 126*n^3*s^4+49*n^2*s+s^9 := by positivity
    nlinarith only [h1,h3,h4,hs2,hn24,hmargin,h4n7,hn7,hplus]
  have hup : first n s < 0 := by
    unfold first
    have hs1 : 1 ≤ s := by omega
    have hsn2 : s ≤ n^2 := by
      exact hsn.trans (by simpa using
        (pow_le_pow_right₀ hn1 (by decide : 1 ≤ 2) : n^1 ≤ n^2))
    have hh := mul_le_mul_of_nonneg_right hsn2 (show 0 ≤ s^8 by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hsn (show 0 ≤ n^3*s^3 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hs1 (by decide : 1 ≤ 3)) (show 0 ≤ n^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hn24 (show 0 ≤ s^3 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right (show 2 ≤ n by omega) (show 0 ≤ n^4*s^3 by positivity)
    have hz : 0 < n^4*s^3 := by positivity
    nlinarith only [hh,h₁,h₂,h₃,h₄,hz,show 0 ≤ 42*n*s^5+119*s^2 by positivity,
      show 0 ≤ n^2*s^8 by positivity]
  have hz : first n s = 0 :=
    Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨hlow, by linarith only [hup,hn7]⟩)
  linarith only [hup,hz]

/-- A unit residue below n² must stay at least an eighth of n^(7/11)
below the endpoint. -/
private theorem scaled_deficit {n s : ℤ} (hn : 10000000 ≤ n) (hs : 0 < s)
    (hd : n^7+1 ∣ (n^2-s)^7-1) : n^7 < (8*s)^11 := by
  by_contra! h
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hsn : s ≤ n := by
    apply le_of_pow_le_pow_left₀ (n := 11) (by decide) hn0.le
    have hh : s^11 ≤ n^7 := by nlinarith only [h,show 0 ≤ s^11 by positivity]
    exact hh.trans (pow_le_pow_right₀ hn1 (by decide))
  obtain ⟨hp,hq⟩ := remainders hd
  have hz := zero_second hn hs h hq
  obtain ⟨hlo,hhi⟩ := second_window hn hs hsn hz
  have hlarge : 3000000000000000000000000 ≤ n := by
    have hx := pow_lt_pow_left₀ hlo (show 0 ≤ n^3 by positivity) (by decide : 11 ≠ 0)
    have ht := pow_le_pow_left₀ (show 0 ≤ (8*s)^11 by positivity) h 5
    have hmain : 8^55*n^33 < n^35 := by
      calc
        8^55*n^33 = 8^55*(n^3)^11 := by ring
        _ < 8^55*(s^5)^11 := mul_lt_mul_of_pos_left hx (by positivity)
        _ = ((8*s)^11)^5 := by ring
        _ ≤ (n^7)^5 := ht
        _ = n^35 := by ring
    have hsquare : 8^55 < n^2 := by
      apply lt_of_mul_lt_mul_right (a := n^33) _ (by positivity)
      have hh : n^35 = n^2*n^33 := by ring
      rw [hh] at hmain
      exact hmain
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hn0.le
    exact (show (3000000000000000000000000 : ℤ)^2 ≤ 8^55 by decide).trans hsquare.le
  exact first_contradiction hlarge hs hsn hhi hp

/-- In the divisible branch the original gap grows as n^(18/11). -/
private theorem original_gap {n m : ℕ} (hn : 10000000 ≤ n) (hcap : m < n^3)
    (hdiv : n ∣ m) (hd : n^7+1 ∣ m^7+1) : n^18 < (8*(n^3-m))^11 := by
  obtain ⟨t, rfl⟩ := hdiv
  have ht2 : t<n^2 := by
    apply Nat.lt_of_mul_lt_mul_left
    convert hcap using 1
    ring
  have hdn : (n:ℤ)^7+1 ∣ ((n:ℤ)*t)^7+1 := by exact_mod_cast hd
  obtain ⟨q,hq⟩ := hdn
  have hunit : (n:ℤ)^7+1 ∣ (t:ℤ)^7-1 := by
    refine ⟨(t:ℤ)^7-q,?_⟩
    linear_combination -hq
  have hnZ : (10000000:ℤ) ≤ n := by exact_mod_cast hn
  have htZ : (t:ℤ)<(n:ℤ)^2 := by exact_mod_cast ht2
  have hshift : (n:ℤ)^7+1 ∣ ((n:ℤ)^2-((n:ℤ)^2-t))^7-1 := by
    convert hunit using 2; ring
  have hh := scaled_deficit hnZ (sub_pos.mpr htZ) hshift
  have hscaled : (n:ℤ)^18 < (8*((n:ℤ)^3-n*t))^11 := by
    calc
      (n:ℤ)^18 = (n:ℤ)^11*(n:ℤ)^7 := by ring
      _ < (n:ℤ)^11*(8*((n:ℤ)^2-t))^11 :=
        mul_lt_mul_of_pos_left hh (show 0 < (n:ℤ)^11 by positivity)
      _ = (8*((n:ℤ)^3-n*t))^11 := by ring
  have hsub : ((n^3-n*t:ℕ):ℤ) = (n:ℤ)^3-n*t := by
    rw [Nat.cast_sub hcap.le]
    push_cast
    rfl
  rw [←hsub] at hscaled
  exact_mod_cast hscaled


end LittleMimir.A066023.TwoRemainders

namespace LittleMimir.A066023.GCDRemainders

private def first (n s : ℤ) : ℤ :=
  -168*n^5*s^2+126*n^3*s^3-3*n^2*s^7+49*n^2-42*n*s^4+s^8-119*s

private def second (n s : ℤ) : ℤ :=
  700*n^6-1512*n^4*s-308*n^3*s^5+1932*n^2*s^2+110*n*s^6+s^10-1099*s^3

private theorem remainders {n s : ℤ} (hd : n^7+1 ∣ (n^2-s)^7-1) :
    n^7+1 ∣ s*first n s ∧ n^7+1 ∣ s*second n s := by
  let R := 7*n^5*s-21*n^3*s^2+35*n*s^3+35*n^6*s^4-21*n^4*s^5+7*n^2*s^6-s^7
  have he : (n^2-s)^7-1 =
      (n^7+1)*(n^7-1-7*n^5*s+21*n^3*s^2-35*n*s^3)+R := by dsimp [R]; ring
  rw [he] at hd
  have hdR := (dvd_add_right (dvd_mul_right _ _)).mp hd
  constructor
  · have hh := hdR.mul_left (-7*n^4-4*n^2*s-s^2)
    have he₁ : (-7*n^4-4*n^2*s-s^2)*R =
        (n^7+1)*(-245*n^3*s^4-49*n^2*s+7*n*s^5+119*s^2)+s*first n s := by
      dsimp [R,first]; ring
    rw [he₁] at hh
    exact (dvd_add_right (dvd_mul_right _ _)).mp hh
  · have hh := hdR.mul_left (-84*n^6*s-28*n^4*s^2-7*n^2*s^3+100*n-s^4)
    have he₂ : (-84*n^6*s-28*n^4*s^2-7*n^2*s^3+100*n-s^4)*R =
        (n^7+1)*(-2940*n^5*s^5-588*n^4*s^2+784*n^3*s^6+
          1568*n^2*s^3-245*n*s^7+1099*s^4)+s*second n s := by
      dsimp [R,second]; ring
    rw [he₂] at hh
    exact (dvd_add_right (dvd_mul_right _ _)).mp hh

private theorem gcd_dvd {N s w : ℤ} (hd : N ∣ s*w) :
    N ∣ (Int.gcd N s : ℤ)*w := by
  rw [Int.gcd_eq_gcd_ab, add_mul]
  exact dvd_add ((dvd_mul_right N (Int.gcdA N s)).mul_right w)
    (by simpa only [mul_assoc, mul_left_comm] using hd.mul_left (Int.gcdB N s))

private theorem first_neg {n s : ℤ} (hn : 2 ≤ n) (hs : 0 < s) (hsn : s ≤ n) :
    first n s < 0 := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hs1 : 1 ≤ s := by omega
  have hsn2 : s ≤ n^2 := by
    exact hsn.trans (by simpa using
      (pow_le_pow_right₀ hn1 (by decide : 1 ≤ 2) : n^1 ≤ n^2))
  have hh := mul_le_mul_of_nonneg_right hsn2 (show 0 ≤ s^7 by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hsn (show 0 ≤ n^3*s^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ s^2 by nlinarith only [hs1, sq_nonneg (s-1)])
    (show 0 ≤ n^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (show n^2 ≤ n^4 from pow_le_pow_right₀ hn1 (by decide)) (show 0 ≤ s^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hn (show 0 ≤ n^4*s^2 by positivity)
  unfold first
  nlinarith only [hh,h₁,h₂,h₃,h₄,show 0 < n^4*s^2 by positivity,
    show 0 ≤ n^2*s^7 by positivity,show 0 ≤ 42*n*s^4+119*s by positivity]

/-- The common divisor version strengthens the gap when the candidate's
scaled deficit is nearly coprime to the seventh-power modulus. -/
private theorem scaled_deficit_gcd {n s : ℤ} (hn : 10000000 ≤ n) (hs : 0 < s)
    (hd : n^7+1 ∣ (n^2-s)^7-1) :
    n^7 < (Int.gcd (n^7+1) s : ℤ)*(8*s)^10 := by
  let d : ℤ := Int.gcd (n^7+1) s
  change n^7 < d*(8*s)^10
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hd0 : 0 < d := by
    dsimp [d]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left s (show n^7+1 ≠ 0 by positivity)
  have hd1 : 1 ≤ d := by omega
  have hds : d ≤ s := Int.le_of_dvd hs (Int.gcd_dvd_right _ _)
  by_contra! h
  have hs10 : (8*s)^10 ≤ n^7 := by
    have hh := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ (8*s)^10 by positivity)
    nlinarith only [h,hh]
  have hsmall : 1000*s ≤ n := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) hn0.le
    have hh := pow_le_pow_left₀ (by decide : (0:ℤ)≤10000000) hn 3
    calc
      (1000*s)^10 = 125^10*(8*s)^10 := by ring
      _ ≤ 125^10*n^7 := mul_le_mul_of_nonneg_left hs10 (by positivity)
      _ ≤ n^3*n^7 := mul_le_mul_of_nonneg_right (by norm_num at hh ⊢; linarith only [hh])
        (by positivity)
      _ = n^10 := by ring
  have hsn : s ≤ n := by omega
  have hdn : d ≤ n := hds.trans hsn
  have hmiddle : 8^5*d*s^5 ≤ n^4 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      (8^5*d*s^5)^2 = d*(d*(8*s)^10) := by ring
      _ ≤ n*n^7 := mul_le_mul hdn h (by positivity) hn0.le
      _ = (n^4)^2 := by ring
  have hds5 : d*s^5 ≤ n^4 := by
    nlinarith only [hmiddle,show 0 ≤ d*s^5 by positivity]
  have hds6 : d*s^6 ≤ n^5 := by
    have hh := mul_le_mul hds5 hsn hs.le (show 0 ≤ n^4 by positivity)
    nlinarith only [hh]
  obtain ⟨hP,hQ⟩ := remainders hd
  have hP' : n^7+1 ∣ d*first n s := gcd_dvd hP
  have hQ' : n^7+1 ∣ d*second n s := gcd_dvd hQ
  have hn2 : 2 ≤ n := by omega
  have hmargin := mul_le_mul_of_nonneg_right hn (show 0 ≤ n^6 by positivity)
  have hn7 : 0 < n^7 := by positivity
  have h1 : 1000*d ≤ n := by omega
  have h1' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ n^6 by positivity)
  have hs2 := pow_le_pow_left₀ hs.le hsn 2
  have hs3 := pow_le_pow_left₀ hs.le hsn 3
  have h2 := mul_le_mul hdn hs2 (show 0 ≤ s^2 by positivity) hn0.le
  have h2' := mul_le_mul_of_nonneg_right h2 (show 0 ≤ n^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hds6 hn0.le
  have h4 := mul_le_mul_of_nonneg_right hmiddle (show 0 ≤ n^3 by positivity)
  have h5 := mul_le_mul hdn hsn hs.le hn0.le
  have h5' := mul_le_mul_of_nonneg_right h5 (show 0 ≤ n^4 by positivity)
  have h6 := mul_le_mul hdn hs3 (show 0 ≤ s^3 by positivity) hn0.le
  have hn46 : n^4 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have hn56 : n^5 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have hpos : d*(700*n^6+1932*n^2*s^2+110*n*s^6+s^10) < n^7+1 := by
    nlinarith only [h,h1',h2',h3,hn56,hmargin,hn7]
  have hneg : d*(1512*n^4*s+308*n^3*s^5+1099*s^3) < n^7+1 := by
    nlinarith only [h4,h5',h6,hn46,hmargin,hn7]
  have hz : d*second n s = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hQ'
    rw [abs_lt]
    unfold second
    constructor
    · have hh : 0 ≤ d*(700*n^6+1932*n^2*s^2+110*n*s^6+s^10) := by positivity
      nlinarith only [hneg,hh]
    · have hh : 0 ≤ d*(1512*n^4*s+308*n^3*s^5+1099*s^3) := by positivity
      nlinarith only [hpos,hh]
  have hq : second n s = 0 := (mul_eq_zero.mp hz).resolve_left hd0.ne'
  have hn36 : n^3 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have hmarg : 1512*n^4*s+1099*s^3 < 392*n^6 := by
    have hh := mul_le_mul_of_nonneg_left hsn (show 0 ≤ n^4 by positivity)
    nlinarith only [hh,hs3,hn36,hn56,hmargin,show 0 < n^6 by positivity]
  unfold second at hq
  have hwin1 : n^3 < s^5 := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ n^3 by positivity)
    nlinarith only [hh',hq,hmarg,show 0 ≤ 1932*n^2*s^2+110*n*s^6+s^10 by positivity]
  have hwin2 : s^5 < 400*n^3 := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ s^5 by positivity)
    nlinarith only [hh',hq,hmarg,show 0 ≤ 1932*n^2*s^2+110*n*s^6 by positivity,
      show 0 ≤ n^3*s^5 by positivity,show 0 < n^6 by positivity]
  have hdn' : 8^10*d ≤ n := by
    have hh := pow_lt_pow_left₀ hwin1 (show 0 ≤ n^3 by positivity) (by decide : 2 ≠ 0)
    have hh' := mul_lt_mul_of_pos_right hh (show 0 < 8^10*d by positivity)
    have hcomp : (8^10*d)*n^6 < n*n^6 := by nlinarith only [h,hh']
    exact (lt_of_mul_lt_mul_right hcomp (by positivity)).le
  have h1500 : 1500*d*s^2 ≤ n^2 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    have he := mul_le_mul_of_nonneg_right hdn' (show 0 ≤ d*s^4 by positivity)
    have he' := mul_le_mul_of_nonneg_right hds (show 0 ≤ n*s^4 by positivity)
    have he'' := mul_le_mul_of_nonneg_left hwin2.le hn0.le
    have hpow := pow_nonneg (show 0 ≤ d*s^2 by positivity) 2
    nlinarith only [he,he',he'',hpow]
  have hp1 := mul_le_mul_of_nonneg_right h1500 (show 0 ≤ n^5 by positivity)
  have hp2 := mul_le_mul h1500 hwin2.le (show 0 ≤ s^5 by positivity) (show 0 ≤ n^2 by positivity)
  have hp2' := mul_le_mul_of_nonneg_right hp2 (show 0 ≤ n^2 by positivity)
  have hs4 := pow_le_pow_left₀ hs.le hsn 4
  have hp3 := mul_le_mul hdn hs4 (show 0 ≤ s^4 by positivity) hn0.le
  have hp3' := mul_le_mul_of_nonneg_right hp3 hn0.le
  have hn26 : n^2 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have hpneg : d*(168*n^5*s^2+3*n^2*s^7+42*n*s^4+119*s) < n^7+1 := by
    nlinarith only [hp1,hp2',hp3',h5,hn26,hmargin,hn7]
  have hplow : -(n^7+1) < d*first n s := by
    unfold first
    have hh : 0 ≤ d*(126*n^3*s^3+49*n^2+s^8) := by positivity
    nlinarith only [hpneg,hh]
  have hpup := mul_neg_of_pos_of_neg hd0 (first_neg hn2 hs hsn)
  have hh := Int.eq_zero_of_abs_lt_dvd hP' (abs_lt.mpr ⟨hplow, by linarith only [hpup,hn7]⟩)
  linarith only [hpup,hh]

private theorem original_gap_gcd {n m : ℕ} (hn : 10000000 ≤ n) (hcap : m < n^3)
    (hdiv : n ∣ m) (hd : n^7+1 ∣ m^7+1) :
    n^17 < (n^7+1).gcd ((n^3-m)/n)*(8*(n^3-m))^10 := by
  obtain ⟨t, rfl⟩ := hdiv
  have hn0 : 0 < n := by omega
  have ht2 : t < n^2 := by
    apply Nat.lt_of_mul_lt_mul_left
    convert hcap using 1
    ring
  have hdn : (n:ℤ)^7+1 ∣ ((n:ℤ)*t)^7+1 := by exact_mod_cast hd
  obtain ⟨q,hq⟩ := hdn
  have hunit : (n:ℤ)^7+1 ∣ (t:ℤ)^7-1 := by
    refine ⟨(t:ℤ)^7-q,?_⟩
    linear_combination -hq
  have hnZ : (10000000:ℤ) ≤ n := by exact_mod_cast hn
  have htZ : (t:ℤ)<(n:ℤ)^2 := by exact_mod_cast ht2
  have hshift : (n:ℤ)^7+1 ∣ ((n:ℤ)^2-((n:ℤ)^2-t))^7-1 := by
    convert hunit using 2; ring
  have hh := scaled_deficit_gcd hnZ (sub_pos.mpr htZ) hshift
  have hsub : ((n^2-t:ℕ):ℤ) = (n:ℤ)^2-t := by
    rw [Nat.cast_sub ht2.le]
    push_cast
    rfl
  have hN : (n:ℤ)^7+1 = ((n^7+1:ℕ):ℤ) := by push_cast; rfl
  rw [←hsub,hN,Int.gcd_natCast_natCast] at hh
  have hh' : n^7 < (n^7+1).gcd (n^2-t)*(8*(n^2-t))^10 := by exact_mod_cast hh
  have hgap : n^3-n*t=n*(n^2-t) := by
    rw [Nat.mul_sub_left_distrib]
    congr 1
    ring
  have hquot : (n^3-n*t)/n=n^2-t := by
    rw [hgap,Nat.mul_div_cancel_left _ hn0]
  have hfin := Nat.mul_lt_mul_of_pos_left hh' (show 0 < n^10 by positivity)
  have e₁ : n^10*n^7=n^17 := by ring
  have e₂ : n^10*((n^7+1).gcd (n^2-t)*(8*(n^2-t))^10) =
      (n^7+1).gcd (n^2-t)*(8*(n*(n^2-t)))^10 := by ring
  rw [e₁,e₂] at hfin
  rw [hquot,hgap]
  exact hfin


end LittleMimir.A066023.GCDRemainders
namespace A066023.DivisibleInterval

private theorem shifted_above_base {n t : ℤ} (_hn : 2 ≤ n) (ht : 1 < t)
    (hd : n^7+1 ∣ t^7-1) : n < t := by
  have htpos := pow_lt_pow_left₀ ht (by norm_num : (0:ℤ) ≤ 1) (by decide : 7≠0)
  norm_num at htpos
  have hle := Int.le_of_dvd (show 0<t^7-1 by omega) hd
  by_contra! h
  have hPow := pow_le_pow_left₀ (show 0≤t by omega) h 7
  omega

private theorem adjacent_power {n : ℤ} (hn : 2≤n) : n^7+2 < (n+1)^7 := by
  have hn0 : 0≤n := (by norm_num : (0:ℤ)≤2).trans hn
  have hp : 0 ≤ 7*n^6+21*n^5+35*n^4+35*n^3+21*n^2 := by positivity
  have he : (n+1)^7-(n^7+2)=7*n^6+21*n^5+35*n^4+35*n^3+21*n^2+7*n-1 := by ring
  omega

private theorem twice_adjacent_power {n : ℤ} (hn : 2≤n) :
    128*(n^7+1)+1 < (2*n+1)^7 := by
  have hN2 : 4≤n^2 := by
    nlinarith only [mul_nonneg (show 0≤n-2 by omega) (show 0≤n+2 by omega)]
  have hn0 : 0≤n := by omega
  have hp : 0≤448*n^6+672*n^5+560*n^4+280*n^3+14*n := by positivity
  have he : (2*n+1)^7-(128*(n^7+1)+1)=
      448*n^6+672*n^5+560*n^4+280*n^3+84*n^2+14*n-128 := by ring
  omega

private theorem cofactor_range {n t k : ℤ} (hn : 2≤n) (hBase : n<t) (hTop : t<n^2)
    (he : t^7=k*(n^7+1)+1) : 2≤k ∧ k<n^7-1 := by
  have hn0 : 0≤n := by omega
  have hnN : 0<n^7+1 := by positivity
  have hLow := pow_le_pow_left₀ (show 0≤n+1 by omega) (show n+1≤t by omega) 7
  have hHigh := pow_lt_pow_left₀ hTop (show 0≤t by omega) (by decide : 7≠0)
  constructor
  · by_contra! h
    have hMul := mul_le_mul_of_nonneg_right (show k≤1 by omega) hnN.le
    linarith only [hLow,adjacent_power hn,he,hMul]
  · apply lt_of_mul_lt_mul_right _ hnN.le
    have ident : (n^7-1)*(n^7+1)=(n^2)^7-1 := by ring
    linarith only [he,hHigh,ident]

private theorem cofactor_below_twice {n t k : ℤ} (hn : 2≤n) (ht : 1<t)
    (hLow : t≤2*n) (he : t^7=k*(n^7+1)+1) : k≤127 := by
  have hn0 : 0≤n := by omega
  have hnN : 0<n^7+1 := by positivity
  have hPow := pow_le_pow_left₀ (show 0≤t by omega) hLow 7
  by_contra! h
  have hMul := mul_le_mul_of_nonneg_right (show 128≤k by omega) hnN.le
  nlinarith only [hMul,hPow,he]

private theorem cofactor_above_twice {n t k : ℤ} (hn : 2≤n)
    (hHigh : 2*n<t) (he : t^7=k*(n^7+1)+1) : 128<k := by
  have hn0 : 0≤n := by omega
  have hnN : 0<n^7+1 := by positivity
  by_contra! h
  have hPow := pow_le_pow_left₀ (show 0≤2*n+1 by omega) (show 2*n+1≤t by omega) 7
  have hMul := mul_le_mul_of_nonneg_right h hnN.le
  linarith only [hPow,hMul,he,twice_adjacent_power hn]

private theorem cofactor_not_seventh_power {n t k a : ℤ} (hn : 2≤n)
    (ht : n<t) (hk : 2≤k) (hkn : k<n^7-1) (ha0 : 0≤a)
    (he : t^7=k*(n^7+1)+1) : k≠a^7 := by
  intro ha7
  have ha : 0<a := by
    by_contra! h
    have heq : a=0 := by omega
    rw [heq] at ha7
    norm_num at ha7
    omega
  have hn0 : 0<n := by omega
  have hAn : a<n := by
    by_contra! h
    have hh := pow_le_pow_left₀ hn0.le h 7
    omega
  have ht0 : 0≤t := by omega
  let b := a*n
  have hb0 : 0≤b := by unfold b; positivity
  have hEq : t^7=b^7+a^7+1 := by
    rw [ha7] at he
    unfold b
    linear_combination he
  have hbT : b<t := by
    by_contra! h
    have hp := pow_le_pow_left₀ ht0 h 7
    have hA7 : 0<a^7 := by positivity
    omega
  have hN6 : n≤n^6 := by
    have h5 : 1≤n^5 := one_le_pow₀ (by omega : (1:ℤ)≤n)
    nlinarith only [mul_le_mul_of_nonneg_right h5 hn0.le]
  have hSmall : a^7<b^6 := by
    have h := mul_lt_mul_of_pos_left (hAn.trans_le hN6) (pow_pos ha 6)
    unfold b
    nlinarith only [h]
  have hStep : b^7+b^6+1≤(b+1)^7 := by
    have h₁ : 0≤6*b^6+21*b^5+35*b^4+35*b^3+21*b^2+7*b := by positivity
    nlinarith only [h₁]
  have hPow := pow_le_pow_left₀ (show 0≤b+1 by omega) (show b+1≤t by omega) 7
  linarith only [hEq,hSmall,hStep,hPow]

private theorem carry_residue {n B L D t : ℕ} (hB : B*D+t=n^4) (hL : L*D=t*n^3+1) :
    D∣t^2+n := by
  have hB' : (B:ℤ)*D+t=(n:ℤ)^4 := by exact_mod_cast hB
  have hL' : (L:ℤ)*D=(t:ℤ)*(n:ℤ)^3+1 := by exact_mod_cast hL
  have h : (D:ℤ)∣(t:ℤ)^2+n := by
    refine ⟨(n:ℤ)*L-(t:ℤ)*B,?_⟩
    linear_combination (t:ℤ)*hB'-(n:ℤ)*hL'
  exact_mod_cast h

private theorem base_at_least_sixteen {n t : ℕ} (hn : 1<n) (hBase : n<t)
    (ht : t<n^2) (hd : n^7+1∣t^7-1) : 16≤n := by
  by_contra! hsmall
  have hn15 : n≤15 := by omega
  have hPow : n^2≤225 := by
    simpa using pow_le_pow_left₀ (Nat.zero_le n) hn15 2
  let i : Fin 16 := ⟨n,hsmall⟩
  let j : Fin 225 := ⟨t,ht.trans_le hPow⟩
  have check : ∀ i : Fin 16, ∀ j : Fin 225,
      1 < i.val → i.val < j.val → j.val < i.val^2 →
      (j.val^7-1)%(i.val^7+1)≠0 := by decide +kernel
  exact check i j hn hBase ht (Nat.mod_eq_zero_of_dvd hd)

private structure Chart (n B L D t k : ℕ) : Prop where
  base : 16≤n
  BSize : 2≤B
  ldPos : 0<L
  primitive : (n*B).Coprime L
  leftCarry : B*D+t=n^4
  rightCarry : L*D=t*n^3+1
  aboveBase : n<t
  upperScale : t<n^2
  homogeneous : (n*B*n^2+L)∣(n*B)^7+L^7
  shiftDivisibility : n^7+1∣t^7-1
  carryResidue : D∣t^2+n
  quotient : t^7=k*(n^7+1)+1
  quotientRange : 2≤k ∧ k<n^7-1
  nonSeventhPower : ∀ a : ℕ, k≠a^7

end A066023.DivisibleInterval

namespace OMA.R_oeis_a066023_R4_H2_R1_H1_R1

open A066023.DivisibleInterval

/-- When the scaled value lies at most twice the base, each possible
quotient gives a single explicit binomial seventh-power equation. -/
def H1 : Prop :=
  ∀ (n B L D t k : ℕ), Chart n B L D t k → t≤2*n → k≤127 → False

/-- Above twice the base the quotient exceeds 128. Two remainder identities
supply different lower bounds on the distance from the squared endpoint. -/
def H2 : Prop :=
  ∀ (n B L D t k : ℕ), Chart n B L D t k → 2*n<t → 128<k →
    (10000000≤n → n^7<(8*(n^2-t))^11 ∧
      n^7<Nat.gcd (n^7+1) (n^2-t)*(8*(n^2-t))^10) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H2_R1.H1 := by
  intro low high n B L D t hn hB hL hPrim hLeft hRight ht hTop hHom hDiv
  have htPow : 1≤t^7 := by
    have h : 0<t^7 := pow_pos (by omega) _
    omega
  have hDivCopy := hDiv
  obtain ⟨k,hk⟩ := hDivCopy
  have he : t^7=k*(n^7+1)+1 := by
    have h := Nat.sub_add_cancel htPow
    rw [hk,mul_comm (n^7+1) k] at h
    exact h.symm
  have hnZ : (2:ℤ)≤n := by exact_mod_cast (show 2≤n by omega)
  have htZ : (1:ℤ)<t := by exact_mod_cast ht
  have hTopZ : (t:ℤ)<(n:ℤ)^2 := by exact_mod_cast hTop
  have hEqZ : (t:ℤ)^7=(k:ℤ)*((n:ℤ)^7+1)+1 := by exact_mod_cast he
  have hDivZ : (n:ℤ)^7+1∣(t:ℤ)^7-1 := ⟨k,by linear_combination hEqZ⟩
  have hBaseZ := shifted_above_base hnZ htZ hDivZ
  have hBase : n<t := by exact_mod_cast hBaseZ
  have ⟨hLoZ,hHiZ⟩ := cofactor_range hnZ hBaseZ hTopZ hEqZ
  have hLo : 2≤k := by exact_mod_cast hLoZ
  have hNs : 1≤n^7 := by
    have h : 0<n^7 := pow_pos (by omega) _
    omega
  have hHi : k<n^7-1 := by
    have h : (k:ℤ)<(n^7-1:ℕ) := by
      rw [Nat.cast_sub hNs]
      push_cast
      exact hHiZ
    exact_mod_cast h
  have hPower : ∀ a : ℕ, k≠a^7 := by
    intro a h
    apply cofactor_not_seventh_power hnZ hBaseZ hLoZ hHiZ
      (show 0≤(a:ℤ) by positivity) hEqZ
    exact_mod_cast h
  have chart : Chart n B L D t k :=
    ⟨base_at_least_sixteen hn hBase hTop hDiv,hB,hL,hPrim,hLeft,hRight,hBase,hTop,
      hHom,hDiv,carry_residue hLeft hRight,he,⟨hLo,hHi⟩,hPower⟩
  by_cases h : t≤2*n
  · have hh := cofactor_below_twice hnZ htZ (by exact_mod_cast h) hEqZ
    exact low n B L D t k chart h (by exact_mod_cast hh)
  · have hHigh : 2*n<t := Nat.lt_of_not_ge h
    have hh := cofactor_above_twice hnZ (by exact_mod_cast hHigh) hEqZ
    apply high n B L D t k chart hHigh (by exact_mod_cast hh)
    intro hBig
    have hBigZ : (10000000:ℤ)≤n := by exact_mod_cast hBig
    let s : ℤ := (n:ℤ)^2-t
    have hs : 0<s := sub_pos.mpr hTopZ
    have hd : (n:ℤ)^7+1∣((n:ℤ)^2-s)^7-1 := by
      convert hDivZ using 2
      dsimp [s]
      ring
    have hGap := LittleMimir.A066023.TwoRemainders.scaled_deficit hBigZ hs hd
    have hGcd := LittleMimir.A066023.GCDRemainders.scaled_deficit_gcd hBigZ hs hd
    have hCast : ((n^2-t:ℕ):ℤ)=s := by rw [Nat.cast_sub hTop.le]; push_cast; rfl
    rw [←hCast] at hGap hGcd
    constructor
    · exact_mod_cast hGap
    · have hN : (n:ℤ)^7+1=((n^7+1:ℕ):ℤ) := by push_cast; rfl
      rw [hN,Int.gcd_natCast_natCast] at hGcd
      exact_mod_cast hGcd

end OMA.R_oeis_a066023_R4_H2_R1_H1_R1
