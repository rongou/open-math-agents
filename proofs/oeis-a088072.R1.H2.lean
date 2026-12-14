import OMAReductions.R_oeis_a088072_R1

-- The Euclidean-domain construction follows the norm-and-rounding method in
-- Mathlib.NumberTheory.Zsqrtd.GaussianInt, by Chris Hughes, Apache-2.0.

namespace OMA.H2Support

abbrev Quad := Zsqrtd (-2)

theorem quad_norm_nonneg (z : Quad) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by norm_num) z

theorem quad_norm_pos {z : Quad} (hz : z ≠ 0) : 0 < z.norm := by
  have h := Zsqrtd.norm_eq_zero_iff (by norm_num : (-2 : ℤ) < 0) z
  exact lt_of_le_of_ne (quad_norm_nonneg z) (Ne.symm (h.not.mpr hz))

def quotient (x y : Quad) : Quad :=
  ⟨round ((x * star y).re / (y.norm : ℚ)),
    round ((x * star y).im / (y.norm : ℚ))⟩

def remainder (x y : Quad) : Quad := x - y * quotient x y

theorem rational_round_bound (a b c : ℚ) (hc : 0 < c) :
    (a - c * round (a / c)) ^ 2 +
      2 * (b - c * round (b / c)) ^ 2 < c ^ 2 := by
  have ha := abs_sub_round (a / c)
  have hb := abs_sub_round (b / c)
  have hsa : (a / c - round (a / c)) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
    sq_le_sq.mpr (by simpa using ha)
  have hsb : (b / c - round (b / c)) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
    sq_le_sq.mpr (by simpa using hb)
  have hsum : (a / c - round (a / c)) ^ 2 +
      2 * (b / c - round (b / c)) ^ 2 < 1 := by nlinarith
  have hm := mul_lt_mul_of_pos_right hsum (sq_pos_of_pos hc)
  have hac : (a / c - round (a / c)) * c = a - c * round (a / c) := by
    rw [sub_mul, div_mul_cancel₀ _ hc.ne']
    ring
  have hbc : (b / c - round (b / c)) * c = b - c * round (b / c) := by
    rw [sub_mul, div_mul_cancel₀ _ hc.ne']
    ring
  calc
    (a - c * round (a / c)) ^ 2 + 2 * (b - c * round (b / c)) ^ 2 =
        ((a / c - round (a / c)) * c) ^ 2 +
          2 * ((b / c - round (b / c)) * c) ^ 2 := by rw [hac, hbc]
    _ = ((a / c - round (a / c)) ^ 2 +
          2 * (b / c - round (b / c)) ^ 2) * c ^ 2 := by ring
    _ < c ^ 2 := by simpa using hm

theorem quad_norm_remainder_lt (x : Quad) {y : Quad} (hy : y ≠ 0) :
    (remainder x y).norm < y.norm := by
  have hnorm : 0 < y.norm := quad_norm_pos hy
  have hid : remainder x y * star y =
      x * star y - (y.norm : Quad) * quotient x y := by
    rw [Zsqrtd.norm_eq_mul_conj, remainder]
    ring
  have hn : (remainder x y).norm * y.norm =
      ((x * star y).re - y.norm * (quotient x y).re) ^ 2 +
      2 * ((x * star y).im - y.norm * (quotient x y).im) ^ 2 := by
    calc
      (remainder x y).norm * y.norm = (remainder x y * star y).norm := by
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
      _ = (x * star y - (y.norm : Quad) * quotient x y).norm := congrArg Zsqrtd.norm hid
      _ = _ := by simp [Zsqrtd.norm]; ring
  have hq := rational_round_bound ((x * star y).re : ℚ)
    ((x * star y).im : ℚ) (y.norm : ℚ) (by exact_mod_cast hnorm)
  have hi : ((x * star y).re - y.norm * (quotient x y).re) ^ 2 +
      2 * ((x * star y).im - y.norm * (quotient x y).im) ^ 2 < y.norm ^ 2 := by
    dsimp [quotient]
    exact_mod_cast hq
  rw [← hn] at hi
  nlinarith

theorem quad_norm_natAbs (x : Quad) : (x.norm.natAbs : ℤ) = x.norm :=
  Int.natAbs_of_nonneg (quad_norm_nonneg x)

theorem quad_norm_mul_ge (x : Quad) {y : Quad} (hy : y ≠ 0) :
    x.norm.natAbs ≤ (x * y).norm.natAbs := by
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  have hn : 1 ≤ y.norm.natAbs := by
    have hp := quad_norm_pos hy
    have hcast := quad_norm_natAbs y
    omega
  exact le_mul_of_one_le_right (Nat.zero_le _) hn

instance quadEuclideanDomain : EuclideanDomain Quad :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := quotient
    remainder := remainder
    quotient_zero := by intro x; simp [quotient]; rfl
    quotient_mul_add_remainder_eq := by intro a b; dsimp [remainder]; ring
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (fun x : Quad => x.norm.natAbs)).wf
    remainder_lt := by
      intro a b hb
      have h := quad_norm_remainder_lt a hb
      have ha := quad_norm_natAbs (remainder a b)
      have hb := quad_norm_natAbs b
      omega
    mul_left_not_lt := by
      intro a b hb
      exact not_lt_of_ge (quad_norm_mul_ge a hb) }

theorem quad_unit_eq_one_or_neg_one (u : Quadˣ) :
    (u : Quad) = 1 ∨ (u : Quad) = -1 := by
  have hn : (u : Quad).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-2 : ℤ) ≤ 0) _).mpr u.isUnit
  have him : (u : Quad).im = 0 := by
    have hsq := sq_nonneg (u : Quad).re
    simp only [Zsqrtd.norm] at hn
    nlinarith [sq_nonneg (u : Quad).im]
  have hre : (u : Quad).re = 1 ∨ (u : Quad).re = -1 := by
    simp [Zsqrtd.norm, him] at hn
    have hp : ((u : Quad).re - 1) * ((u : Quad).re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h | h
    · left; omega
    · right; omega
  rcases hre with h | h
  · left; ext <;> simp [h, him]
  · right; ext <;> simp [h, him]

theorem conjugate_coprime (x : ℕ) (hxo : Odd x) :
    IsCoprime (⟨(x : ℤ), 1⟩ : Quad) (⟨(x : ℤ), -1⟩ : Quad) := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨h, _⟩
    have hi := congrArg Zsqrtd.im h
    norm_num at hi
  · intro p hp hleft hright
    have hdiff := dvd_sub hleft hright
    have hcube : p ∣ (⟨0, 1⟩ : Quad) ^ 3 := by
      have hid : (⟨0, 1⟩ : Quad) ^ 3 =
          -((⟨(x : ℤ), 1⟩ : Quad) - ⟨(x : ℤ), -1⟩) := by
        ext <;> norm_num [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
      rw [hid]
      exact dvd_neg.mpr hdiff
    have hd : p ∣ (⟨0, 1⟩ : Quad) := hp.dvd_of_dvd_pow hcube
    have htwo : p ∣ (2 : Quad) := by
      have hsq := dvd_mul_of_dvd_left hd (⟨0, 1⟩ : Quad)
      have hid : (⟨0, 1⟩ : Quad) * ⟨0, 1⟩ = -2 := by
        ext <;> norm_num [Zsqrtd.re_mul, Zsqrtd.im_mul]
      rw [hid] at hsq
      exact dvd_neg.mp hsq
    have hx : p ∣ (x : Quad) := by
      have hs := dvd_sub hleft hd
      have hid : (⟨(x : ℤ), 1⟩ : Quad) - ⟨0, 1⟩ = x := by ext <;> simp
      rwa [hid] at hs
    obtain ⟨k, hk⟩ := hxo
    have heq : (x : Quad) = 2 * (k : Quad) + 1 := by exact_mod_cast hk
    have hone : p ∣ (1 : Quad) := by
      have ht := dvd_sub hx (dvd_mul_of_dvd_left htwo (k : Quad))
      rw [heq] at ht
      simpa using ht
    exact hp.not_dvd_one hone

theorem exists_root {x y e : ℕ} (hxo : Odd x) (hodd : Odd e)
    (hxy : x ^ 2 + 2 = y ^ e) :
    ∃ z : Quad, z ^ e = ⟨(x : ℤ), 1⟩ := by
  have hprod : (⟨(x : ℤ), 1⟩ : Quad) * ⟨(x : ℤ), -1⟩ = (y : Quad) ^ e := by
    have hid : (⟨(x : ℤ), 1⟩ : Quad) * ⟨(x : ℤ), -1⟩ = ((x : Quad) ^ 2 + 2) := by
      ext <;> simp [pow_two]
    rw [hid]
    exact_mod_cast hxy
  obtain ⟨z, hz⟩ := exists_associated_pow_of_mul_eq_pow' (conjugate_coprime x hxo) hprod
  obtain ⟨u, hu⟩ := hz
  rcases quad_unit_eq_one_or_neg_one u with h | h
  · refine ⟨z, ?_⟩
    simpa [h] using hu
  · refine ⟨-z, ?_⟩
    simpa [h, hodd.neg_pow] using hu

end OMA.H2Support

namespace OMA.H2Core

theorem im_dvd_im_pow (z : Zsqrtd (-2)) (e : ℕ) : z.im ∣ (z ^ e).im := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

theorem odd_pow_coeff (u v : ℤ) (hv : v ^ 2 = 1) (k : ℕ) :
    ∃ c d : ℤ,
      ((⟨u, v⟩ : Zsqrtd (-2)) ^ (2 * k + 1)).re =
        u * ((2 * (k : ℤ) + 1) * (-2) ^ k + u ^ 2 * c) ∧
      ((⟨u, v⟩ : Zsqrtd (-2)) ^ (2 * k + 1)).im =
        v * ((-2) ^ k + u ^ 2 * d) := by
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨c, d, hr, hi⟩ := ih
    refine ⟨(2 * (k : ℤ) + 1) * (-2) ^ k + c * (u ^ 2 - 2) - 4 * d,
      (4 * (k : ℤ) + 3) * (-2) ^ k + 2 * u ^ 2 * c + d * (u ^ 2 - 2), ?_, ?_⟩
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, pow_two, hr, hi]
      simp only [Int.natCast_add, Int.natCast_one, pow_succ]
      ring_nf
      simp only [hv]
      ring
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, pow_two, hr, hi]
      simp only [pow_succ]
      have hv3 : v ^ 3 = v := by rw [pow_succ, hv, one_mul]
      ring_nf
      simp only [hv3]
      ring

def beta : Zsqrtd (-2) := ⟨1, 1⟩

theorem beta_four : beta ^ 4 = 1 + 4 * (1 + beta) + 8 * (⟨-2, -1⟩ : Zsqrtd (-2)) := by
  ext <;> norm_num [beta, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem beta_two_pow (t : ℕ) : ∃ z : Zsqrtd (-2),
    beta ^ (2 ^ (t + 2)) =
      1 + (2 : Zsqrtd (-2)) ^ (t + 2) * (1 + beta) +
        2 ^ (t + 3) * z := by
  induction t with
  | zero =>
    refine ⟨⟨-2, -1⟩, ?_⟩
    convert beta_four using 1 <;> norm_num
  | succ t ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + 2 ^ t * (1 + beta + 2 * z) ^ 2, ?_⟩
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ (2 : ℕ), pow_mul,
      hz]
    simp only [pow_succ]
    ring

theorem pow_linear_mod (R : Type*) [CommRing R] (a z : R) (t k : ℕ) :
    ∃ w : R,
      (1 + 2 ^ (t + 2) * a + 2 ^ (t + 3) * z) ^ k =
        1 + (k : R) * 2 ^ (t + 2) * a + 2 ^ (t + 3) * w := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + z + (k : R) * 2 ^ (t + 1) * a ^ 2 +
      (k : R) * 2 ^ (t + 2) * a * z + 2 ^ (t + 2) * w * a +
      2 ^ (t + 3) * w * z, ?_⟩
    rw [pow_succ, hw]
    simp only [Nat.cast_add, Nat.cast_one, pow_add]
    ring

theorem beta_two_pow_mul (t k : ℕ) : ∃ z : Zsqrtd (-2),
    beta ^ (2 ^ (t + 2) * k) =
      1 + (k : Zsqrtd (-2)) * 2 ^ (t + 2) * (1 + beta) +
        2 ^ (t + 3) * z := by
  obtain ⟨z, hz⟩ := beta_two_pow t
  rw [pow_mul, hz]
  exact pow_linear_mod _ _ _ _ _

theorem beta_odd_offset (t k r : ℕ) (hr : r = 1 ∨ r = 3) :
    ∃ c : ℤ, (beta ^ (2 ^ (t + 2) * k + r)).im =
      1 + (2 : ℤ) ^ (t + 2) * ((k : ℤ) + 2 * c) := by
  obtain ⟨z, hz⟩ := beta_two_pow_mul t k
  have hpr (t : ℕ) : ((2 : Zsqrtd (-2)) ^ t).re = (2 : ℤ) ^ t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [pow_succ, Zsqrtd.re_mul, ih]
  have hpi (t : ℕ) : ((2 : Zsqrtd (-2)) ^ t).im = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [pow_succ, Zsqrtd.im_mul, ih]
  rcases hr with rfl | rfl
  · refine ⟨(k : ℤ) + z.re + z.im, ?_⟩
    rw [pow_add, hz]
    simp [beta, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, hpr, hpi]
    ring
  · refine ⟨-2 * (k : ℤ) + z.re - 5 * z.im, ?_⟩
    rw [pow_add, hz]
    simp [beta, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, hpr, hpi]
    ring

theorem beta_no_unit_at_offset (t k r : ℕ) (hk : Odd k) (hr : r = 1 ∨ r = 3) :
    (beta ^ (2 ^ (t + 2) * k + r)).im ≠ 1 ∧
      (beta ^ (2 ^ (t + 2) * k + r)).im ≠ -1 := by
  obtain ⟨c, hc⟩ := beta_odd_offset t k r hr
  have hp : (2 : ℤ) ^ (t + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨j, hj⟩ := hk
  constructor
  · intro h
    have heq : (k : ℤ) + 2 * c = 0 := by
      have : (2 : ℤ) ^ (t + 2) * ((k : ℤ) + 2 * c) = 0 := by omega
      exact (mul_eq_zero.mp this).resolve_left hp
    have hj' : (k : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast hj
    omega
  · intro h
    have hd : (4 : ℤ) ∣ (beta ^ (2 ^ (t + 2) * k + r)).im - 1 := by
      refine ⟨2 ^ t * ((k : ℤ) + 2 * c), ?_⟩
      rw [hc, pow_add]
      ring
    rw [h] at hd
    norm_num at hd

theorem beta_im_unit_exponents (e : ℕ) (he : Odd e)
    (hi : (beta ^ e).im = 1 ∨ (beta ^ e).im = -1) : e = 1 ∨ e = 3 := by
  by_contra hbad
  have he1 : e ≠ 1 := fun h => hbad (Or.inl h)
  have he3 : e ≠ 3 := fun h => hbad (Or.inr h)
  have hemod : e % 4 = 1 ∨ e % 4 = 3 := by
    obtain ⟨k, hk⟩ := he
    omega
  rcases hemod with hr | hr
  · have hpos : 0 < e - 1 := by omega
    obtain ⟨t, k, hk, htk⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
    have ht : 2 ≤ t := by
      by_contra hlt
      interval_cases t <;> norm_num at htk
      · obtain ⟨j, hj⟩ := hk; omega
      · obtain ⟨j, hj⟩ := hk; omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_comm 2 t] at htk
    have heq : e = 2 ^ (t + 2) * k + 1 := by omega
    rw [heq] at hi
    exact hi.elim (beta_no_unit_at_offset t k 1 hk (Or.inl rfl)).1
      (beta_no_unit_at_offset t k 1 hk (Or.inl rfl)).2
  · have hpos : 0 < e - 3 := by omega
    obtain ⟨t, k, hk, htk⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
    have ht : 2 ≤ t := by
      by_contra hlt
      interval_cases t <;> norm_num at htk
      · obtain ⟨j, hj⟩ := hk; omega
      · obtain ⟨j, hj⟩ := hk; omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_comm 2 t] at htk
    have heq : e = 2 ^ (t + 2) * k + 3 := by omega
    rw [heq] at hi
    exact hi.elim (beta_no_unit_at_offset t k 3 hk (Or.inr rfl)).1
      (beta_no_unit_at_offset t k 3 hk (Or.inr rfl)).2

theorem prime_sq_not_dvd (p e : ℕ) (hp : p.Prime) (he : e.Prime) : ¬ p ^ 2 ∣ e := by
  intro h
  rcases he.eq_one_or_self_of_dvd (p ^ 2) h with h1 | h1
  · have := hp.two_le
    nlinarith
  · have : (p ^ 2).Prime := h1.symm ▸ he
    have := this.eq_one_of_pow
    omega

theorem quotient_abs_le (p m e k : ℕ) (u c : ℤ)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : e.Prime)
    (hu : 1 < u.natAbs)
    (hprod : u.natAbs * ((e : ℤ) * (-2) ^ k + u ^ 2 * c).natAbs = p ^ m) :
    ((e : ℤ) * (-2) ^ k + u ^ 2 * c).natAbs ≤ u.natAbs := by
  let C : ℤ := (e : ℤ) * (-2) ^ k + u ^ 2 * c
  obtain ⟨i, hi, hui⟩ := (Nat.dvd_prime_pow hp).mp
    (show u.natAbs ∣ p ^ m from ⟨C.natAbs, hprod.symm⟩)
  have hi0 : i ≠ 0 := by intro h; simp [h] at hui; omega
  have hpuN : p ∣ u.natAbs := hui.symm ▸ dvd_pow_self p hi0
  have hpu : (p : ℤ) ∣ u := Int.natCast_dvd.mpr hpuN
  have hpsq : (p : ℤ) ^ 2 ∣ u ^ 2 := pow_dvd_pow_of_dvd hpu 2
  obtain ⟨j, hj, hCj⟩ := (Nat.dvd_prime_pow hp).mp
    (show C.natAbs ∣ p ^ m from ⟨u.natAbs, by simpa only [C, Nat.mul_comm] using hprod.symm⟩)
  have hj2 : j < 2 := by
    by_contra hj2
    have h2j : 2 ≤ j := by omega
    have hdivN : p ^ 2 ∣ C.natAbs := hCj.symm ▸ pow_dvd_pow p h2j
    have hdiv : (p : ℤ) ^ 2 ∣ C := by
      exact_mod_cast (Int.natCast_dvd.mpr hdivN)
    have hdiff : (p : ℤ) ^ 2 ∣ (e : ℤ) * (-2) ^ k := by
      have := dvd_sub hdiv (dvd_mul_of_dvd_left hpsq c)
      simpa [C] using this
    have hdiffN : p ^ 2 ∣ e * 2 ^ k := by
      have h' : ((p ^ 2 : ℕ) : ℤ) ∣ (e : ℤ) * (-2) ^ k := by
        simpa using hdiff
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h'
    have hpnd : ¬ p ∣ 2 := by
      intro h
      exact hp2 (Nat.prime_two.eq_one_or_self_of_dvd p h |>.resolve_left hp.ne_one)
    have hcop : (p ^ 2).Coprime (2 ^ k) :=
      ((hp.coprime_iff_not_dvd.mpr hpnd).pow_left 2).pow_right k
    exact prime_sq_not_dvd p e hp he (hcop.dvd_of_dvd_mul_right hdiffN)
  have hCup : C.natAbs ≤ p := by
    rw [hCj]
    interval_cases j <;> simp [hp.one_le]
  exact hCup.trans (Nat.le_of_dvd (by omega) hpuN)

theorem norm_pow (z : Zsqrtd (-2)) (e : ℕ) :
    (z ^ e).norm = z.norm ^ e := (@Zsqrtd.normMonoidHom (-2)).map_pow z e

theorem prime_power_root_real_unit (x e : ℕ) (z : Zsqrtd (-2))
    (hx : IsPrimePow x) (hxo : Odd x) (he : e.Prime) (he2 : 2 < e)
    (hz : z ^ e = ⟨(x : ℤ), 1⟩) : z.re = 1 ∨ z.re = -1 := by
  have hvi : z.im ∣ (1 : ℤ) := by simpa [hz] using im_dvd_im_pow z e
  have hv : z.im ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hvi) with h | h <;> simp [h]
  have heodd : Odd e := he.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := heodd
  obtain ⟨c, d, hr, hi⟩ := odd_pow_coeff z.re z.im hv k
  have hre : z.re * ((e : ℤ) * (-2) ^ k + z.re ^ 2 * c) = x := by
    have hcast : (e : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    rw [← hcast] at hr
    simpa [← hk, hz] using hr.symm
  have hprod : z.re.natAbs * ((e : ℤ) * (-2) ^ k + z.re ^ 2 * c).natAbs = x := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hre
  have hu0 : z.re.natAbs ≠ 0 := by
    intro hu0
    have hx0 : x = 0 := by simpa [hu0] using hprod.symm
    exact hx.ne_zero hx0
  have hu1 : z.re.natAbs = 1 := by
    by_contra hu1
    have hu : 1 < z.re.natAbs := by omega
    obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff x).mp hx
    have hp2 : p ≠ 2 := by
      intro hp2
      have h2 : 2 ∣ x := by
        rw [← hpm, hp2]
        exact dvd_pow_self _ hm.ne'
      exact hxo.not_two_dvd_nat h2
    have hC := quotient_abs_le p m e k z.re c hp hp2 he hu (by simpa [hpm] using hprod)
    have hxu : x ≤ z.re.natAbs ^ 2 := by nlinarith [Nat.mul_le_mul_left z.re.natAbs hC]
    have hnorm : (z.re ^ 2 + 2) ^ e = (x : ℤ) ^ 2 + 2 := by
      have := congrArg Zsqrtd.norm hz
      rw [norm_pow] at this
      have hnz : z.norm = z.re ^ 2 + 2 := by
        dsimp [Zsqrtd.norm]
        nlinarith [hv]
      rw [hnz] at this
      simpa [Zsqrtd.norm, pow_two] using this
    have hsq : ((z.re.natAbs : ℤ) ^ 2) = z.re ^ 2 := by simp
    have hnormN : (z.re.natAbs ^ 2 + 2) ^ e = x ^ 2 + 2 := by
      exact_mod_cast (show ((z.re.natAbs : ℤ) ^ 2 + 2) ^ e = (x : ℤ) ^ 2 + 2 by
        simpa [hsq] using hnorm)
    have hlower : (z.re.natAbs ^ 2 + 2) ^ 3 ≤ (z.re.natAbs ^ 2 + 2) ^ e :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hxsq := Nat.pow_le_pow_left hxu 2
    nlinarith
  simpa using Int.natAbs_eq_iff.mp hu1

theorem prime_power_root_classification (x e : ℕ) (z : Zsqrtd (-2))
    (hx : IsPrimePow x) (hxo : Odd x) (he : e.Prime) (he2 : 2 < e)
    (hz : z ^ e = ⟨(x : ℤ), 1⟩) : x = 5 := by
  have hu := prime_power_root_real_unit x e z hx hxo he he2 hz
  have hvi : z.im ∣ (1 : ℤ) := by simpa [hz] using im_dvd_im_pow z e
  have hv := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hvi)
  have heodd : Odd e := he.odd_of_ne_two (by omega)
  have him : (z ^ e).im = 1 := by rw [hz]
  have hbi : (beta ^ e).im = 1 ∨ (beta ^ e).im = -1 := by
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · have hzbeta : z = beta := by ext <;> simp [beta, hu, hv]
      exact Or.inl (by simpa [hzbeta] using him)
    · have hzbeta : z = star beta := by ext <;> simp [beta, hu, hv]
      rw [hzbeta, ← star_pow, Zsqrtd.im_star] at him
      exact Or.inr (by omega)
    · have hzbeta : z = -(star beta) := by ext <;> simp [beta, hu, hv]
      rw [hzbeta, heodd.neg_pow, ← star_pow, Zsqrtd.im_neg, Zsqrtd.im_star] at him
      exact Or.inl (by omega)
    · have hzbeta : z = -beta := by ext <;> simp [beta, hu, hv]
      rw [hzbeta, heodd.neg_pow, Zsqrtd.im_neg] at him
      exact Or.inr (by omega)
  have he3 : e = 3 := (beta_im_unit_exponents e heodd hbi).resolve_left (by omega)
  have hnz : z.norm = 3 := by
    dsimp [Zsqrtd.norm]
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv]
  have hnorm := congrArg Zsqrtd.norm hz
  rw [norm_pow, hnz, he3] at hnorm
  norm_num [Zsqrtd.norm] at hnorm
  have hx0 : (0 : ℤ) ≤ x := by omega
  have : (x : ℤ) = 5 := by nlinarith
  exact_mod_cast this

theorem odd_of_square_add_two_eq_pow {x y e : ℕ}
    (he2 : 2 ≤ e) (hxy : x ^ 2 + 2 = y ^ e) : Odd x := by
  by_contra hx
  have hxe : Even x := Nat.not_odd_iff_even.mp hx
  have hsum : Even (x ^ 2 + 2) :=
    (hxe.pow_of_ne_zero (by norm_num)).add (by decide)
  have hye : Even y := (Nat.even_pow.mp (hxy ▸ hsum)).1
  have hx4 : 4 ∣ x ^ 2 := by simpa using pow_dvd_pow_of_dvd hxe.two_dvd 2
  have hy4 : 4 ∣ y ^ e := by
    have hyy : 4 ∣ y ^ 2 := by simpa using pow_dvd_pow_of_dvd hye.two_dvd 2
    exact hyy.trans (pow_dvd_pow y he2)
  rw [← hxy] at hy4
  have hbad := Nat.dvd_sub hy4 hx4
  norm_num at hbad

end OMA.H2Core
theorem OMA.solution : OMA.R_oeis_a088072_R1.H2 := by
  apply (Set.finite_singleton (26 : ℕ)).subset
  rintro n ⟨a, b, e, ha, hb, hpa, hpb, he, he2, hn1, hn2⟩
  have hap : 0 < a ^ 2 := pow_pos (by omega) 2
  have hxy : a ^ 2 + 2 = b ^ e := by omega
  have hxo := OMA.H2Core.odd_of_square_add_two_eq_pow (by omega) hxy
  have heodd : Odd e := he.odd_of_ne_two (by omega)
  obtain ⟨z, hz⟩ := OMA.H2Support.exists_root hxo heodd hxy
  have ha5 := OMA.H2Core.prime_power_root_classification a e z hpa hxo he he2 hz
  have hn : n = 26 := by
    rw [ha5] at hn1
    norm_num at hn1
    omega
  exact Set.mem_singleton_iff.mpr hn
