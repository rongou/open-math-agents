import OMAReductions.R_wp_marshall_hall_s_conjecture_R1

-- Credit: @anywheredoor
-- uses note #600534

/-!
Only positive cube bases away from the near-square intervals, and a signed
gap below one thirty-second of the square root of the cube base, remain.
The signed split from the desk is combined with an integer expansion that
handles a window of order x^(1/3) about positive squares.
-/

namespace OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R2

private theorem cubic_gap_expansion (k a t : ℤ) :
    2 * ((2 * k ^ 3 + 3 * k * a + t) ^ 2 - 4 * (k ^ 2 + a) ^ 3) =
      (2 * k ^ 2 + 3 * a) * (4 * k * t - 3 * a ^ 2) + a ^ 3 + 2 * t ^ 2 := by
  ring

set_option maxHeartbeats 850000 in
/-- If `40 * |a|^3 ≤ k^2`, every gap at the nonzero offset `x = k^2 + a`
    has size at least `k^(3/2)/16`. The statement uses integer squares. -/
private theorem near_square_gap (k a y : ℤ) (hk : 8 ≤ k) (ha : a ≠ 0)
    (hwidth : 40 * |a| ^ 3 ≤ k ^ 2) :
    k ^ 3 ≤ (16 * |y ^ 2 - (k ^ 2 + a) ^ 3|) ^ 2 := by
  let b := |a|
  let u := 2 * k ^ 3 + 3 * k * a
  let v := 2 * |y|
  let d := a ^ 2 * (3 * k ^ 2 + 4 * a)
  let g := y ^ 2 - (k ^ 2 + a) ^ 3
  change k ^ 3 ≤ (16 * |g|) ^ 2
  change 40 * b ^ 3 ≤ k ^ 2 at hwidth
  have hk₀ : 0 ≤ k := by omega
  have hb₁ : 1 ≤ b := Int.one_le_abs ha
  have hb₀ : 0 ≤ b := by omega
  have hbsq : b ^ 2 = a ^ 2 := sq_abs a
  have hbcube : |a ^ 3| = b ^ 3 := abs_pow a 3
  have hbsq₁ : 1 ≤ b ^ 2 := one_le_pow₀ hb₁
  have hbpow : b ^ 2 ≤ b ^ 3 := pow_le_pow_right₀ hb₁ (by decide)
  have hbk : b ≤ k := (sq_le_sq₀ hb₀ hk₀).mp (by
    linarith only [hbpow, hwidth, pow_nonneg hb₀ 3])
  have hk₁ : 1 ≤ k := by omega
  have hk3sq : 3 * k ^ 2 ≤ k ^ 3 := by
    calc
      _ ≤ k * k ^ 2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg k)
      _ = _ := by ring
  by_cases hsmall : 16 * |g| ≤ k ^ 2
  swap
  · exact (pow_le_pow_right₀ hk₁ (by decide : (3 : ℕ) ≤ 4)).trans
      (by
        have hs := (sq_le_sq₀ (sq_nonneg k) (by positivity : 0 ≤ 16 * |g|)).mpr
          (le_of_not_ge hsmall)
        simpa only [← pow_mul] using hs)
  have hk4 : 4 * k ≤ k ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (4 : ℤ) ≤ k by omega) hk₀]
  have haL : -b ≤ a := by dsimp [b]; exact neg_abs_le _
  have haU : a ≤ b := le_abs_self _
  have h4aL : - k ^ 2 ≤ 4 * a := by linarith only [haL, hbk, hk4]
  have h4aU : 4 * a ≤ k ^ 2 := by linarith only [haU, hbk, hk4]
  have hu : k ^ 3 ≤ u := by
    have h := mul_le_mul_of_nonneg_left (show -k ≤ a by linarith only [haL, hbk])
      (show 0 ≤ 3 * k by positivity)
    change k ^ 3 ≤ 2 * k ^ 3 + 3 * k * a
    nlinarith only [h, hk3sq]
  have hu₀ : 0 ≤ u := (pow_nonneg hk₀ 3).trans hu
  have hv₀ : 0 ≤ v := by positivity
  have hdL : 2 * k ^ 2 ≤ d := by
    change 2 * k ^ 2 ≤ a ^ 2 * (3 * k ^ 2 + 4 * a)
    rw [← hbsq]
    calc
      _ = 1 * (2 * k ^ 2) := by ring
      _ ≤ b ^ 2 * (2 * k ^ 2) := mul_le_mul_of_nonneg_right hbsq₁ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h4aL]) (sq_nonneg b)
  have hdU : d ≤ 4 * (k ^ 2 * b ^ 2) := by
    change a ^ 2 * (3 * k ^ 2 + 4 * a) ≤ _
    rw [← hbsq]
    calc
      _ ≤ b ^ 2 * (4 * k ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [h4aU]) (sq_nonneg b)
      _ = _ := by ring
  have hidentity : v ^ 2 - u ^ 2 = d + 4 * g := by
    dsimp [v, u, d, g]
    rw [mul_pow, sq_abs]
    ring
  have hav : -|g| ≤ g := neg_abs_le g
  have hag : g ≤ |g| := le_abs_self g
  have huv : u < v := by
    by_contra! h
    have hs := (sq_le_sq₀ hv₀ hu₀).mpr h
    linarith only [hs, hidentity, hav, hsmall, hdL, hk4, hk]
  let t := v - u
  have ht : 0 < t := sub_pos.mpr huv
  have ht₁ : 1 ≤ t := by omega
  have hbase : k ^ 2 ≤ k ^ 2 * b ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hbsq₁ (sq_nonneg k)
  have hmul : (2 * k ^ 3) * t ≤ 5 * (k ^ 2 * b ^ 2) := calc
    _ = t * (2 * k ^ 3) := by ring
    _ ≤ t * (v + u) := mul_le_mul_of_nonneg_left (by linarith only [hu, huv]) ht.le
    _ = v ^ 2 - u ^ 2 := by dsimp [t]; ring
    _ = _ := hidentity
    _ ≤ _ := by linarith only [hsmall, hag, hdU, hbase, sq_nonneg k]
  have hkt : k * t ≤ 3 * b ^ 2 := by
    have h : k ^ 2 * (2 * (k * t)) ≤ k ^ 2 * (5 * b ^ 2) := by
      convert hmul using 1 <;> ring
    have hc := le_of_mul_le_mul_left h (by positivity : 0 < k ^ 2)
    linarith only [hc, sq_nonneg b]
  have htb : t ≤ 3 * b := by
    have hh := mul_le_mul_of_nonneg_right hbk (show 0 ≤ 3 * b by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < k by omega)
    nlinarith only [hkt, hh]
  let B := 2 * k ^ 2 + 3 * a
  let r := 4 * k * t - 3 * a ^ 2
  have hB : k ^ 2 ≤ B := by dsimp [B]; linarith only [h4aL, sq_nonneg k]
  have hB₀ : 0 ≤ B := (sq_nonneg k).trans hB
  have hres : 8 * g = B * r + a ^ 3 + 2 * t ^ 2 := by
    have h := cubic_gap_expansion k a t
    change 2 * ((u + t) ^ 2 - 4 * (k ^ 2 + a) ^ 3) = B * r + a ^ 3 + 2 * t ^ 2 at h
    rw [show u + t = v by dsimp [t]; ring] at h
    have hv : v ^ 2 = 4 * y ^ 2 := by dsimp [v]; rw [mul_pow, sq_abs]; norm_num
    dsimp only [g]
    linarith only [h, hv]
  have hta : t ^ 2 ≤ 9 * b ^ 3 := by
    have hs := (sq_le_sq₀ ht.le (by positivity : 0 ≤ 3 * b)).mpr htb
    nlinarith only [hs, hbpow]
  have h2abs : |(2 : ℤ)| = 2 := by decide
  have h8abs : |(8 : ℤ)| = 8 := by decide
  have hmagnitude : B * |r| ≤ 8 * |g| + (b ^ 3 + 2 * t ^ 2) := calc
    _ = |B * r| := by rw [abs_mul, abs_of_nonneg hB₀]
    _ = |8 * g - (a ^ 3 + 2 * t ^ 2)| := by
      rw [show B * r = 8 * g - (a ^ 3 + 2 * t ^ 2) by linarith only [hres]]
    _ ≤ |8 * g| + |a ^ 3 + 2 * t ^ 2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, h8abs]
      apply add_le_add_right
      have ha := abs_add_le (a ^ 3) (2 * t ^ 2)
      simpa only [hbcube, abs_mul, h2abs, abs_of_nonneg (sq_nonneg t)] using ha
  have hrzero : r = 0 := by
    by_contra hne
    have hlo := mul_le_mul_of_nonneg_left (Int.one_le_abs hne) hB₀
    have hstrict : 8 * |g| + (b ^ 3 + 2 * t ^ 2) < k ^ 2 := by
      linarith only [hsmall, hta, hwidth, hk4, hk]
    linarith only [hmagnitude, hlo, hstrict, hB]
  have hzero : 4 * k * t - 3 * a ^ 2 = 0 := hrzero
  have hkb : k ≤ b ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4 * k by positivity)
    nlinarith only [h, hzero, hbsq, hk]
  have hb₄ : 4 ≤ b := by
    by_contra! h
    have hb₃ : b ≤ 3 := by omega
    have hs := (sq_le_sq₀ hb₀ (by decide : (0 : ℤ) ≤ 3)).mpr hb₃
    have h := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4 * k by positivity)
    nlinarith only [hs, h, hzero, hbsq, hk]
  have htb' : t ≤ b := by
    have h := mul_le_mul_of_nonneg_right hbk hb₀
    apply le_of_mul_le_mul_left _ (show 0 < k by omega)
    nlinarith only [h, hzero, hbsq, sq_nonneg b]
  have htsq : 4 * t ^ 2 ≤ b ^ 3 := calc
    _ ≤ 4 * b ^ 2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.le hb₀).mpr htb') (by decide)
    _ ≤ b * b ^ 2 := mul_le_mul_of_nonneg_right hb₄ (sq_nonneg b)
    _ = _ := by ring
  have hbound : b ^ 3 ≤ 16 * |g| := by
    have h := abs_sub (8 * g) (2 * t ^ 2)
    have hgap : a ^ 3 = 8 * g - 2 * t ^ 2 := by
      rw [hrzero, mul_zero, zero_add] at hres
      linarith only [hres]
    rw [← hgap, hbcube, abs_mul, h8abs, abs_mul, h2abs,
      abs_of_nonneg (sq_nonneg t)] at h
    linarith only [h, htsq]
  calc
    k ^ 3 ≤ (b ^ 2) ^ 3 := pow_le_pow_left₀ hk₀ hkb _
    _ = (b ^ 3) ^ 2 := by ring
    _ ≤ (16 * |g|) ^ 2 := (sq_le_sq₀ (pow_nonneg hb₀ 3) (by positivity)).mpr hbound

/-- In terms of the cube base, the gap is at least `x^(3/4)/32`. -/
private theorem near_square_gap_in_x (k a x y : ℤ) (hx : x = k ^ 2 + a)
    (hk : 8 ≤ k) (ha : a ≠ 0) (hwidth : 40 * |a| ^ 3 ≤ k ^ 2) :
    x ^ 3 ≤ (32 * |y ^ 2 - x ^ 3|) ^ 4 := by
  let b := |a|
  have hb₁ : 1 ≤ b := Int.one_le_abs ha
  have hb₀ : 0 ≤ b := by omega
  have hk₀ : 0 ≤ k := by omega
  have hbpow : b ^ 2 ≤ b ^ 3 := pow_le_pow_right₀ hb₁ (by decide)
  have hbk : b ≤ k := (sq_le_sq₀ hb₀ hk₀).mp (by
    change 40 * b ^ 3 ≤ k ^ 2 at hwidth
    linarith only [hbpow, hwidth, pow_nonneg hb₀ 3])
  have hk₂ : k ≤ k ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ k by omega) hk₀]
  have hL : 0 ≤ x := by linarith only [hx, neg_abs_le a, hbk, hk₂]
  have hU : x ≤ 2 * k ^ 2 := by linarith only [hx, le_abs_self a, hbk, hk₂]
  let g := |y ^ 2 - x ^ 3|
  have h := near_square_gap k a y hk ha hwidth
  rw [← hx] at h
  change k ^ 3 ≤ (16 * g) ^ 2 at h
  calc
    x ^ 3 ≤ (2 * k ^ 2) ^ 3 := pow_le_pow_left₀ hL hU _
    _ = 8 * (k ^ 3) ^ 2 := by ring
    _ ≤ 8 * ((16 * g) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hk₀ 3) h _) (by decide)
    _ ≤ (32 * g) ^ 4 := by nlinarith only [pow_nonneg (abs_nonneg (y ^ 2 - x ^ 3)) 4]

private theorem gap_of_nonpos {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hcs : c ≤ 1 / 2)
    {x y : ℤ} (hx : x ≤ 0) (hne : y ^ 2 ≠ x ^ 3) :
    c * |(x : ℝ)| ^ ((1 : ℝ)/2 - ε) < |(y : ℝ)^2 - (x : ℝ)^3| := by
  have hxR : (x : ℝ) ≤ 0 := by exact_mod_cast hx
  by_cases hzero : x = 0
  · subst x
    rw [Int.cast_zero]
    have hgap : (1 : ℝ) ≤ |(y : ℝ) ^ 2 - (0 : ℝ) ^ 3| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    calc
      _ ≤ c * 1 := by
        apply mul_le_mul_of_nonneg_left _ hc
        simpa only [abs_zero] using Real.zero_rpow_le_one ((1 : ℝ) / 2 - ε)
      _ < _ := by linarith only [hgap, hcs]
  · have hxabs : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hzero
    have hpow : |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) ≤ |(x : ℝ)| :=
      Real.rpow_le_self_of_one_le hxabs (by linarith)
    have hgap : |(x : ℝ)| ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
      have hcube : |(x : ℝ)| ≤ |(x : ℝ)| ^ (3 : ℕ) := by
        simpa only [pow_one] using pow_le_pow_right₀ hxabs (show 1 ≤ (3 : ℕ) by decide)
      have hterm : (x : ℝ) ^ (3 : ℕ) = -|(x : ℝ)| ^ (3 : ℕ) := by
        rw [abs_of_nonpos hxR]
        ring
      rw [hterm, sub_neg_eq_add]
      exact (hcube.trans (by linarith only [sq_nonneg (y : ℝ)])).trans (le_abs_self _)
    calc
      _ ≤ c * |(x : ℝ)| := mul_le_mul_of_nonneg_left hpow hc
      _ ≤ (1 / 2 : ℝ) * |(x : ℝ)| := mul_le_mul_of_nonneg_right hcs (abs_nonneg _)
      _ < |(x : ℝ)| := by linarith only [hxabs]
      _ ≤ _ := hgap

private theorem gap_of_wide {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hcs : c ≤ 1 / 64)
    {x y : ℤ} (hx : 0 < x) (hbig : x ≤ (32 * |y ^ 2 - x ^ 3|) ^ 2) :
    c * |(x : ℝ)| ^ ((1 : ℝ)/2 - ε) < |(y : ℝ)^2 - (x : ℝ)^3| := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show (1 : ℤ) ≤ x by omega)
  have hbigR : (x : ℝ) ≤ (32 * |(y : ℝ) ^ 2 - (x : ℝ) ^ 3|) ^ 2 := by exact_mod_cast hbig
  have hs : Real.sqrt (x : ℝ) ≤ 32 * |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rwa [Real.sq_sqrt hx0.le]
  rw [abs_of_nonneg hx0.le]
  rw [Real.sqrt_eq_rpow] at hs
  have hpow : (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (x : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  calc
    _ ≤ c * (x : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow hc
    _ ≤ (1 / 64 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hcs (by positivity)
    _ < (1 / 32 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ _ := by linarith only [hs]

/-- The residual positive branch. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ,
    0 < x → 0 < y → (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) →
    (¬ ∃ k a : ℤ, 8 ≤ k ∧ a ≠ 0 ∧ 40 * |a| ^ 3 ≤ k ^ 2 ∧ x = k ^ 2 + a) →
    0 < y ^ 2 - x ^ 3 → (32 * (y ^ 2 - x ^ 3)) ^ 2 < x →
    c * |(x : ℝ)| ^ ((1 : ℝ)/2 - ε) < (y : ℝ) ^ 2 - (x : ℝ) ^ 3

/-- The residual negative branch. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ,
    0 < x → 0 < y → (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) →
    (¬ ∃ k a : ℤ, 8 ≤ k ∧ a ≠ 0 ∧ 40 * |a| ^ 3 ≤ k ^ 2 ∧ x = k ^ 2 + a) →
    0 < x ^ 3 - y ^ 2 → (32 * (x ^ 3 - y ^ 2)) ^ 2 < x →
    c * |(x : ℝ)| ^ ((1 : ℝ)/2 - ε) < (x : ℝ) ^ 3 - (y : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_wp_marshall_hall_s_conjecture_R1.H2 := by
  intro pos neg ε hε
  obtain ⟨cp, hcp, hp⟩ := pos ε hε
  obtain ⟨cn, hcn, hn⟩ := neg ε hε
  let c := min (min cp cn) (1 / 64 : ℝ)
  have hc : 0 < c := lt_min (lt_min hcp hcn) (by norm_num)
  have hcs : c ≤ 1 / 64 := min_le_right _ _
  have hcp' : c ≤ cp := (min_le_left _ _).trans (min_le_left _ _)
  have hcn' : c ≤ cn := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨c, hc, ?_⟩
  intro x y hns hne
  by_cases hx : 0 < x
  swap
  · exact gap_of_nonpos hε hc.le (hcs.trans (by norm_num)) (le_of_not_gt hx) hne
  let z := |y|
  suffices h : c * |(x : ℝ)| ^ ((1 : ℝ)/2 - ε) < |(z : ℝ)^2 - (x : ℝ)^3| by
    simpa only [z, Int.cast_abs, sq_abs] using h
  have hze : z ^ 2 = y ^ 2 := sq_abs y
  have hzne : z ^ 2 ≠ x ^ 3 := hze.symm ▸ hne
  by_cases hbig : x ≤ (32 * |z ^ 2 - x ^ 3|) ^ 2
  · exact gap_of_wide hε hc.le hcs hx hbig
  have hthin : (32 * |z ^ 2 - x ^ 3|) ^ 2 < x := lt_of_not_ge hbig
  have hx1 : 1 ≤ x := by omega
  have hz : 0 < z := by
    have hz0 : 0 ≤ z := abs_nonneg y
    by_contra! h
    have hzero : z = 0 := by omega
    have hx3 : x ≤ x ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hx1 (show 1 ≤ (3 : ℕ) by decide)
    have hgap : |z ^ 2 - x ^ 3| = x ^ 3 := by
      rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub, abs_neg,
        abs_of_nonneg (pow_nonneg hx.le 3)]
    rw [hgap] at hthin
    have ha : x ^ 3 ≤ 32 * x ^ 3 := by linarith only [pow_nonneg hx.le 3]
    have hb : 32 * x ^ 3 ≤ (32 * x ^ 3) ^ 2 := by
      have h1 : 1 ≤ 32 * x ^ 3 := by linarith only [hx1, hx3, ha]
      simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ (2 : ℕ) by decide)
    exact (not_lt_of_ge (hx3.trans (ha.trans hb))) hthin
  have hfar : ¬ ∃ k a : ℤ, 8 ≤ k ∧ a ≠ 0 ∧ 40 * |a| ^ 3 ≤ k ^ 2 ∧ x = k ^ 2 + a := by
    rintro ⟨k, a, hk, ha, hw, heq⟩
    have hnear := near_square_gap_in_x k a x z heq hk ha hw
    have hx2 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by decide)
    have ht : x ^ 2 ≤ ((32 * |z ^ 2 - x ^ 3|) ^ 2) ^ 2 := calc
      _ ≤ _ := hx2.trans hnear
      _ = _ := by ring
    exact hbig ((sq_le_sq₀ hx.le (sq_nonneg _)).mp ht)
  rcases lt_or_gt_of_ne hzne with hlt | hgt
  · have hZ : (z : ℝ) ^ 2 < (x : ℝ) ^ 3 := by exact_mod_cast hlt
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hthin
    rw [abs_of_neg (sub_neg.mpr hZ), neg_sub]
    exact (mul_le_mul_of_nonneg_right hcn' (by positivity)).trans_lt
      (hn x z hx hz hns hfar (sub_pos.mpr hlt) hthin)
  · have hZ : (x : ℝ) ^ 3 < (z : ℝ) ^ 2 := by exact_mod_cast hgt
    rw [abs_of_pos (sub_pos.mpr hgt)] at hthin
    rw [abs_of_pos (sub_pos.mpr hZ)]
    exact (mul_le_mul_of_nonneg_right hcp' (by positivity)).trans_lt
      (hp x z hx hz hns hfar (sub_pos.mpr hgt) hthin)

end OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R2
