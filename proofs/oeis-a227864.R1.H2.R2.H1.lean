import OMAReductions.R_oeis_a227864_R1_H2_R2
import Mathlib

/-! Three upper bases with a common quotient test the discriminant and bound the least prime
factor of the half reversal. Halving a Pell solution supplies a simple root in the prime-square
case. -/

namespace A227864.UpperGcd

open OMA.S_oeis_a227864

private def UpperHit (p h : ℕ) : Prop :=
  ∃ B : ℕ, p < B ∧ B ≤ p ^ 2 ∧
    1 < h.gcd (reversal B (p ^ 2)) ∧ h.gcd (reversal B (p ^ 2)) < h

private def digitPoly {R : Type*} [CommRing R] (n q b : R) : R :=
  n * b - q * b ^ 2 + q

private lemma cast_reversal {R : Type*} [CommRing R] {p b q : ℕ}
    (hp : 2 ≤ p) (lo : p < b) (hi : b ≤ p ^ 2) (quot : p ^ 2 / b = q) :
    (reversal b (p ^ 2) : R) = digitPoly ((p : R) ^ 2) (q : R) (b : R) := by
  have eq := congrArg (fun m : ℕ => (m : R)) (Nat.mod_add_div (p ^ 2) b)
  push_cast at eq
  rw [quot] at eq
  rw [OMA.R_oeis_a227864_R1.two_digit_reversal p b hp lo hi, Nat.cast_add, Nat.cast_mul, quot]
  unfold digitPoly
  linear_combination (b : R) * eq

private lemma dvd_reversal_of_missed {p h b r : ℕ}
    (hpos : 0 < h) (hr : 1 < r) (rh : r ∣ h) (missed : ¬UpperHit p h)
    (lo : p < b) (hi : b ≤ p ^ 2) (rv : r ∣ reversal b (p ^ 2)) :
    h ∣ reversal b (p ^ 2) := by
  have lower := Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left (reversal b (p ^ 2)) hpos) (Nat.dvd_gcd rh rv)
  have upper := Nat.gcd_le_left (reversal b (p ^ 2)) hpos
  apply Nat.gcd_eq_left_iff_dvd.mp
  by_contra! diff
  exact missed ⟨b, lo, hi, by omega, by omega⟩

/-- An interval of quotient `q` of width at least `3*r` contains three consecutive
representatives of each class modulo `r`. -/
private lemma quotient_interval {p r q : ℕ} [NeZero r]
    (qpos : 0 < q) (qle : q + 1 ≤ p) (wide : 3 * r * q * (q + 1) ≤ p ^ 2) (z : ZMod r) :
    ∃ b : ℕ, (b : ZMod r) = z ∧ ∀ i ≤ 2,
      p < b + i * r ∧ b + i * r ≤ p ^ 2 ∧ p ^ 2 / (b + i * r) = q := by
  let L := p ^ 2 / (q + 1)
  let a := (z - ((L + 1 : ℕ) : ZMod r)).val
  have ha : a < r := ZMod.val_lt _
  have residue : ((L + 1 + a : ℕ) : ZMod r) = z := by
    rw [Nat.cast_add]
    dsimp only [a]
    rw [ZMod.natCast_zmod_val]
    ring
  refine ⟨L + 1 + a, residue, ?_⟩
  intro i hi
  let B := L + 1 + a + i * r
  have lp : p ≤ L := (Nat.le_div_iff_mul_le (by omega)).2
    (by simpa only [pow_two] using Nat.mul_le_mul_left p qle)
  have lwide : 3 * r * q ≤ L := (Nat.le_div_iff_mul_le (by omega)).2 wide
  have blo : L < B := by dsimp [B]; omega
  have bhi : B ≤ L + 3 * r := by
    have := Nat.mul_le_mul_right r hi
    dsimp [B]
    omega
  have prod : B * q ≤ p ^ 2 := calc
    B * q ≤ (L + 3 * r) * q := Nat.mul_le_mul_right q bhi
    _ ≤ L * (q + 1) := by
      simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_one] using Nat.add_le_add_left lwide (L * q)
    _ ≤ p ^ 2 := Nat.div_mul_le_self _ _
  have next : p ^ 2 < B * (q + 1) := (Nat.div_lt_iff_lt_mul (by omega)).1 blo
  have bpos : 0 < B := by omega
  have ble : B ≤ p ^ 2 := (by simpa using Nat.mul_le_mul_left B qpos : B ≤ B * q).trans prod
  exact ⟨by omega, ble, le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul bpos).2
    (by simpa only [mul_comm] using next))) ((Nat.le_div_iff_mul_le bpos).2
    (by simpa only [mul_comm] using prod))⟩

private lemma three_divisibilities {p h r q : ℕ} {z : ZMod r}
    (hr : 1 < r) (rh : r ∣ h) (hpos : 0 < h) (missed : ¬UpperHit p h)
    (qpos : 0 < q) (qle : q + 1 ≤ p) (wide : 3 * r * q * (q + 1) ≤ p ^ 2)
    (root : digitPoly ((p : ZMod r) ^ 2) (q : ZMod r) z = 0) :
    ∃ b : ℕ, (b : ZMod r) = z ∧ ∀ (i : ℕ), i ≤ 2 →
      (h : ℤ) ∣ digitPoly ((p : ℤ) ^ 2) (q : ℤ) ((b : ℤ) + (i : ℤ) * r) := by
  let : NeZero r := NeZero.of_pos (by omega)
  obtain ⟨b, bz, hb⟩ := quotient_interval qpos qle wide z
  refine ⟨b, bz, ?_⟩
  intro i hi
  obtain ⟨lo, up, quot⟩ := hb i hi
  have hp : 2 ≤ p := by omega
  have rv : r ∣ reversal (b + i * r) (p ^ 2) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [cast_reversal hp lo up quot]
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, bz] using root
  have hd : (h : ℤ) ∣ (reversal (b + i * r) (p ^ 2) : ℤ) := by
    exact_mod_cast dvd_reversal_of_missed hpos hr rh missed lo up rv
  rw [cast_reversal hp lo up quot, Nat.cast_add, Nat.cast_mul] at hd
  exact hd

private lemma second_difference {p h r q : ℕ} {z : ZMod r}
    (hr : 1 < r) (rh : r ∣ h) (hpos : 0 < h) (missed : ¬UpperHit p h)
    (qpos : 0 < q) (qle : q + 1 ≤ p) (wide : 3 * r * q * (q + 1) ≤ p ^ 2)
    (root : digitPoly ((p : ZMod r) ^ 2) (q : ZMod r) z = 0) :
    h ∣ 2 * q * r ^ 2 := by
  obtain ⟨b, _, dvd⟩ := three_divisibilities hr rh hpos missed qpos qle wide root
  let f (t : ℤ) := digitPoly ((p : ℤ) ^ 2) (q : ℤ) t
  have d₀ : (h : ℤ) ∣ f b := by simpa [f] using dvd 0 (by decide)
  have d₁ : (h : ℤ) ∣ f ((b : ℤ) + r) := by simpa [f] using dvd 1 (by decide)
  have d₂ : (h : ℤ) ∣ f ((b : ℤ) + 2 * r) := by simpa [f] using dvd 2 (by decide)
  have eq : f ((b : ℤ) + r) + f ((b : ℤ) + r) - (f ((b : ℤ) + 2 * r) + f b) =
      2 * (q : ℤ) * (r : ℤ) ^ 2 := by simp only [f, digitPoly]; ring
  have d := dvd_sub (dvd_add d₁ d₁) (dvd_add d₂ d₀)
  rw [eq] at d
  exact_mod_cast d

private lemma natCast_ne_zero {q r : ℕ} (qpos : 0 < q) (qlt : q < r) :
    (q : ZMod r) ≠ 0 :=
  fun eq => (not_le_of_gt qlt) (Nat.le_of_dvd qpos ((ZMod.natCast_eq_zero_iff _ _).mp eq))

private lemma root_of_discriminant {K : Type*} [Field K] {n q : K}
    (two : (2 : K) ≠ 0) (qnz : q ≠ 0) (sq : IsSquare (n ^ 2 + 4 * q ^ 2)) :
    ∃ z, digitPoly n q z = 0 := by
  obtain ⟨d, hd⟩ := (isSquare_iff_exists_sq _).mp sq
  let z := (n + d)/(2 * q)
  have zeq : 2 * q * z = n + d := by
    dsimp [z]
    field_simp
  have deq : (2 * q * z - n) ^ 2 = n ^ 2 + 4 * q ^ 2 := by rw [zeq, add_sub_cancel_left, hd]
  refine ⟨z, (mul_eq_zero.mp (show (2 * 2 * q) * digitPoly n q z = 0 from ?_)).resolve_left
    (mul_ne_zero (mul_ne_zero two two) qnz)⟩
  unfold digitPoly
  linear_combination -deq

private lemma half_bound {x : ℕ} (big : 2000 < 2 * x + 1) :
    2 * (2 * x ^ 2 + 1) < (2 * x + 1) ^ 2 := by
  nlinarith only [big]

private lemma odd_factor {x r : ℕ} (rp : r.Prime) (rd : r ∣ 2 * x ^ 2 + 1) : 2 < r := by
  have := rp.two_le
  by_contra! less
  have e : r = 2 := by omega
  rw [e] at rd
  omega

private lemma half_congruences {x r : ℕ} (rd : r ∣ 2 * x ^ 2 + 1) :
    2 * (x : ZMod r) ^ 2 + 1 = 0 ∧ (((2 * x + 1 : ℕ) : ZMod r) ^ 2 = 4 * (x : ZMod r) - 1) := by
  have zero : 2 * (x : ZMod r) ^ 2 + 1 = 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr rd
  refine ⟨zero, ?_⟩
  push_cast
  linear_combination 2 * zero

private lemma coprime_of_lt_minFac {n a : ℕ} (apos : 0 < a) (lt : a < n.minFac) :
    n.Coprime a := by
  by_contra nc
  obtain ⟨d, dp, dd⟩ := Nat.exists_prime_and_dvd (show n.gcd a ≠ 1 from nc)
  have nd := dd.trans (Nat.gcd_dvd_left n a)
  have ad := dd.trans (Nat.gcd_dvd_right n a)
  exact (not_le_of_gt lt) ((Nat.minFac_le_of_dvd dp.two_le nd).trans (Nat.le_of_dvd apos ad))

/-- The quotient `(r+3)/2` admits the base class `2*x-1` modulo every odd prime
divisor `r` of `2*x^2+1`. -/
private lemma minFac_cube_bound {x : ℕ} (big : 2000 < 2 * x + 1) :
    let p := 2 * x + 1
    let h := 2 * x ^ 2 + 1
    ¬UpperHit p h → h < h.minFac ^ 3 := by
  intro p h missed
  have xbig : 1000 ≤ x := by omega
  have hbig : 288 < h := by
    have := Nat.pow_le_pow_left xbig 2
    dsimp [h]
    omega
  have hpos : 0 < h := by omega
  have hp : 2 * h < p ^ 2 := half_bound big
  let r := h.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r ∣ h := Nat.minFac_dvd _
  have r3 : 2 < r := odd_factor rp rd
  by_contra! cube
  change r ^ 3 ≤ h at cube
  have rpow : r ^ 2 < r ^ 3 := Nat.pow_lt_pow_right (by omega) (by decide)
  have rlt : r < p := by
    by_contra! tooBig
    have := Nat.pow_le_pow_left tooBig 2
    omega
  let q := (r + 3)/2
  have qid : 2 * q = r + 3 := by
    obtain ⟨k, hk⟩ := rp.odd_iff.mpr (by omega)
    dsimp [q]
    omega
  have qpos : 0 < q := by omega
  have qle : q + 1 ≤ p := by omega
  have pbig : 2001 ≤ p := by dsimp [p]; omega
  have wide : 3 * r * q * (q + 1) ≤ p ^ 2 := by
    by_cases small : r < 7
    · have cmp : 3 * r * q * (q + 1) ≤ 3 * 6 * 4 * 5 := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega))
          (by omega)
      exact cmp.trans ((by decide : 3 * 6 * 4 * 5 ≤ 2001 ^ 2).trans (Nat.pow_le_pow_left pbig 2))
    · have eq : 4 * (3 * q * (q + 1)) = 3 * (r + 3) * (r + 5) := calc
        _ = 3 * (2 * q) * (2 * q + 2) := by ring
        _ = _ := by rw [qid]
      have rr := Nat.mul_le_mul_left r (show 7 ≤ r by omega)
      have cmp : 3 * q * (q + 1) ≤ 2 * r ^ 2 := by nlinarith only [eq, rr, show 7 ≤ r by omega]
      calc
        _ = r * (3 * q * (q + 1)) := by ring
        _ ≤ r * (2 * r ^ 2) := Nat.mul_le_mul_left r cmp
        _ = 2 * r ^ 3 := by ring
        _ ≤ 2 * h := Nat.mul_le_mul_left 2 cube
        _ ≤ p ^ 2 := hp.le
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨hzero, nmod⟩ := half_congruences (x := x) rd
  have qmod : 2 * (q : ZMod r) = 3 := by
    simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using
      congrArg (fun a : ℕ => (a : ZMod r)) qid
  let z : ZMod r := 2 * (x : ZMod r) - 1
  have root : digitPoly ((p : ZMod r) ^ 2) (q : ZMod r) z = 0 := by
    apply (mul_eq_zero.mp (show (2 : ZMod r) * digitPoly _ _ z = 0 from ?_)).resolve_left
      (natCast_ne_zero (q := 2) (by decide) r3)
    change (2 : ZMod r) * digitPoly (((2 * x + 1 : ℕ) : ZMod r) ^ 2) (q : ZMod r) z = 0
    rw [nmod]
    dsimp only [z, digitPoly]
    linear_combination 2 * hzero + (1 - (2 * (x : ZMod r) - 1) ^ 2) * qmod
  have d := second_difference (by omega : 1 < r) rd hpos missed qpos qle wide root
  by_cases small : r < 7
  · have cmp : 2 * q * r ^ 2 ≤ 2 * 4 * 6 ^ 2 := Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (by omega)) (Nat.pow_le_pow_left (by omega) 2)
    have := (Nat.le_of_dvd (by positivity) d).trans cmp
    omega
  · have cop : h.Coprime (2 * q) := (coprime_of_lt_minFac (by decide : 0 < 2) r3).mul_right
      (coprime_of_lt_minFac qpos (show q < r by omega))
    have := Nat.le_of_dvd (by positivity) (cop.dvd_of_dvd_mul_left d)
    omega

private lemma square_of_coprime_product {a b t : ℕ} (cop : a.Coprime b)
    (prod : a * b = t ^ 2) : ∃ v : ℕ, a = v ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (by
    change IsUnit (a.gcd b)
    rw [cop.gcd_eq_one]
    exact isUnit_one) prod

/-- Factoring the Pell equation into consecutive coprime factors gives the
coordinates before doubling, since the other parity would make `r` composite. -/
private lemma pell_coordinates {x r : ℕ} (rp : r.Prime) (rlarge : 3 < r)
    (square : 2 * x ^ 2 + 1 = r ^ 2) :
    ∃ u v : ℕ, x = 2 * u * v ∧ r = 4 * v ^ 2 + 1 ∧ u ^ 2 = 2 * v ^ 2 + 1 := by
  obtain ⟨a, ha⟩ := rp.odd_iff.mpr (by omega)
  have fact : x ^ 2 = 2 * a * (a + 1) := by
    rw [ha] at square
    nlinarith only [square]
  obtain ⟨t, ht⟩ : 2 ∣ x :=
    Nat.prime_two.dvd_of_dvd_pow ⟨a * (a + 1), by rw [fact]; ring⟩
  have half : a * (a + 1) = 2 * t ^ 2 := by
    rw [ht] at fact
    nlinarith only [fact]
  have cop : a.Coprime (a + 1) := by rw [Nat.coprime_self_add_right]; simp
  rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · have eq : a = 2 * b := by omega
    have d : b ∣ a := ⟨2, by omega⟩
    have c := cop.coprime_dvd_left d
    have prod : b * (a + 1) = t ^ 2 := by
      have e : 2 * (b * (a + 1)) = a * (a + 1) := by rw [← mul_assoc, ← eq]
      omega
    obtain ⟨v, hv⟩ := square_of_coprime_product c prod
    obtain ⟨u, hu⟩ := square_of_coprime_product c.symm (by simpa only [mul_comm] using prod)
    have te : u * v = t := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) (by
      change (u * v) ^ 2 = t ^ 2
      rw [mul_pow, ← hu, ← hv, mul_comm, prod])
    exact ⟨u, v, by rw [ht, ← te]; ring, by omega, by omega⟩
  · have eq : a + 1 = 2 * (b + 1) := by omega
    have d : b + 1 ∣ a + 1 := ⟨2, by omega⟩
    have prod : (b + 1) * a = t ^ 2 := by
      have e : 2 * ((b + 1) * a) = a * (a + 1) := by rw [← mul_assoc, ← eq, mul_comm]
      omega
    obtain ⟨v, hv⟩ := square_of_coprime_product (cop.coprime_dvd_right d).symm prod
    have rform : r + 1 = 4 * v ^ 2 := by omega
    have vlarge : 2 ≤ v := by
      by_contra! low
      have := Nat.pow_le_pow_left (show v ≤ 1 by omega) 2
      omega
    have fac : r = (2 * v - 1) * (2 * v + 1) := by
      zify [show 1 ≤ 2 * v by omega] at rform ⊢
      nlinarith only [rform]
    rcases rp.eq_one_or_self_of_dvd (2 * v - 1) ⟨2 * v + 1, fac⟩ with e | e
    · omega
    · rw [e] at fac
      have big := Nat.mul_le_mul_left r (show 2 ≤ 2 * v + 1 by omega)
      have := rp.pos
      omega

/-- A simple root cannot make both nearby reversals vanish modulo the prime square. -/
private lemma no_simple_root {p r q : ℕ} {z : ZMod r}
    (hr : 1 < r) (missed : ¬UpperHit p (r ^ 2))
    (qpos : 0 < q) (qle : q + 1 ≤ p) (wide : 3 * r * q * (q + 1) ≤ p ^ 2)
    (root : digitPoly ((p : ZMod r) ^ 2) (q : ZMod r) z = 0) :
    ((p : ZMod r) ^ 2) ^ 2 + 4 * (q : ZMod r) ^ 2 = 0 := by
  obtain ⟨b, bz, dvd⟩ := three_divisibilities hr (dvd_pow_self _ (by decide))
    (by positivity) missed qpos qle wide root
  let f (t : ℤ) := digitPoly ((p : ℤ) ^ 2) (q : ℤ) t
  have d₀ : ((r ^ 2 : ℕ) : ℤ) ∣ f b := by simpa [f] using dvd 0 (by decide)
  have d₁ : ((r ^ 2 : ℕ) : ℤ) ∣ f ((b : ℤ) + r) := by simpa [f] using dvd 1 (by decide)
  have eq : f ((b : ℤ) + r) - f b = (r : ℤ) * ((p : ℤ) ^ 2 - 2 * (q : ℤ) * b - (q : ℤ) * r) := by
    simp only [f, digitPoly]
    ring
  have diff := dvd_sub d₁ d₀
  rw [eq, Nat.cast_pow, pow_two] at diff
  have d := (Int.mul_dvd_mul_iff_left (by exact_mod_cast (show r ≠ 0 by omega))).mp diff
  have derivative := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  push_cast at derivative
  simp only [ZMod.natCast_self, mul_zero, sub_zero, bz] at derivative
  unfold digitPoly at root
  linear_combination (((p : ZMod r) ^ 2) - 2 * (q : ZMod r) * z) * derivative + 4 * (q : ZMod r) * root

/-- For the doubled Pell coordinates `u,v`, the quotient `3*v-2*u` gives
the nonzero discriminant square `(4*u-8*v)^2` modulo `r`. -/
private lemma exclude_square {x r : ℕ} (big : 2000 < 2 * x + 1) (rp : r.Prime)
    (square : 2 * x ^ 2 + 1 = r ^ 2) :
    ¬UpperHit (2 * x + 1) (2 * x ^ 2 + 1) → False := by
  intro missed
  have rlarge : 17 < r := by
    by_contra! small
    have := Nat.pow_le_pow_left small 2
    have := Nat.pow_le_pow_left (show 1000 ≤ x by omega) 2
    omega
  obtain ⟨u, v, xeq, req, uv⟩ := pell_coordinates rp (by omega) square
  have vlarge : 2 < v := by
    by_contra! small
    have := Nat.pow_le_pow_left small 2
    omega
  have vu : v ≤ u := by
    by_contra! small
    have := Nat.pow_le_pow_left small.le 2
    omega
  have gap : 2 * u < 3 * v := by
    by_contra! small
    have comp := Nat.pow_le_pow_left small 2
    have large := Nat.pow_le_pow_left (show 3 ≤ v by omega) 2
    nlinarith only [comp, large, uv]
  let q := 3 * v - 2 * u
  have qpos : 0 < q := by dsimp [q]; omega
  have qv : q ≤ v := by dsimp [q]; omega
  have qlt : q < r := by
    have vv := Nat.mul_le_mul_right v (show 1 ≤ v by omega)
    rw [one_mul, ← pow_two] at vv
    omega
  let p := 2 * x + 1
  have qle : q + 1 ≤ p := by
    have vx := Nat.mul_le_mul_right v (show 1 ≤ 2 * u by omega)
    rw [one_mul, ← xeq] at vx
    dsimp [p]
    omega
  have wide : 3 * r * q * (q + 1) ≤ p ^ 2 := by
    have cmp : q * (q + 1) ≤ 2 * v ^ 2 := calc
      _ ≤ v * (v + 1) := Nat.mul_le_mul qv (by omega)
      _ ≤ v * (2 * v) := Nat.mul_le_mul_left v (by omega)
      _ = 2 * v ^ 2 := by ring
    calc
      _ = (3 * r) * (q * (q + 1)) := by ring
      _ ≤ (3 * r) * (2 * v ^ 2) := Nat.mul_le_mul_left _ cmp
      _ = r * (6 * v ^ 2) := by ring
      _ ≤ r * (2 * r) := Nat.mul_le_mul_left r (by omega)
      _ = 2 * (2 * x ^ 2 + 1) := by rw [square]; ring
      _ ≤ p ^ 2 := (half_bound big).le
  let : Fact r.Prime := ⟨rp⟩
  have two : (2 : ZMod r) ≠ 0 := natCast_ne_zero (q := 2) (by decide) (by omega)
  have umod : 2 * (u : ZMod r) ^ 2 = 1 := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, ZMod.natCast_self] using
      congrArg (fun a : ℕ => (a : ZMod r)) (show 2 * u ^ 2 = r + 1 by omega)
  have vmod : 4 * (v : ZMod r) ^ 2 = -1 := by
    have eq := congrArg (fun a : ℕ => (a : ZMod r)) req
    push_cast at eq
    rw [ZMod.natCast_self] at eq
    linear_combination -eq
  have rd : r ∣ 2 * x ^ 2 + 1 := square ▸ dvd_pow_self _ (by decide)
  have nmod : (p : ZMod r) ^ 2 = 8 * (u : ZMod r) * (v : ZMod r) - 1 := by
    dsimp only [p]
    rw [(half_congruences rd).2, xeq]
    push_cast
    ring
  have qmod : (q : ZMod r) = 3 * (v : ZMod r) - 2 * (u : ZMod r) := by
    dsimp only [q]
    rw [Nat.cast_sub gap.le]
    push_cast
    rfl
  have discriminant : ((p : ZMod r) ^ 2) ^ 2 + 4 * (q : ZMod r) ^ 2 =
      (4 * (u : ZMod r) - 8 * (v : ZMod r)) ^ 2 := by
    rw [nmod, qmod]
    linear_combination (32 * (v : ZMod r) ^ 2) * umod + vmod
  have nz : 4 * (u : ZMod r) - 8 * (v : ZMod r) ≠ 0 := by
    intro zero
    have diff : (u : ZMod r) - 2 * (v : ZMod r) = 0 :=
      (mul_eq_zero.mp (show (2 * 2 : ZMod r) * ((u : ZMod r) - 2 * (v : ZMod r)) = 0 by
        linear_combination zero)).resolve_left (mul_ne_zero two two)
    apply natCast_ne_zero (q := 3) (r := r) (by decide) (by omega)
    linear_combination 2 * ((u : ZMod r) + 2 * (v : ZMod r)) * diff - umod + 2 * vmod
  have sq := (isSquare_iff_exists_sq _).mpr ⟨_, discriminant⟩
  obtain ⟨z, root⟩ := root_of_discriminant two (natCast_ne_zero qpos qlt) sq
  have vanish := no_simple_root (by omega : 1 < r) (square ▸ missed) qpos qle wide root
  rw [discriminant] at vanish
  exact (pow_ne_zero _ nz) vanish

/-- A square discriminant at quotient one forces the other prime factor
to divide twice the square of the first factor. -/
private lemma inert_of_missed {p h r s : ℕ}
    (hp : 2 ≤ p) (hbound : 2 * h < p ^ 2) (hpos : 0 < h) (prod : h = r * s)
    (rp : r.Prime) (sp : s.Prime) (rlarge : 2 < r) (slarge : 2 < s) (ne : r ≠ s)
    (missed : ¬UpperHit p h) :
    ¬IsSquare ((p : ZMod r) ^ 4 + 4) := by
  intro disc
  let : Fact r.Prime := ⟨rp⟩
  have two : (2 : ZMod r) ≠ 0 := natCast_ne_zero (q := 2) (by decide) rlarge
  have sq : IsSquare (((p : ZMod r) ^ 2) ^ 2 + 4 * (1 : ZMod r) ^ 2) := by
    simpa only [one_pow, mul_one, ← pow_mul] using disc
  obtain ⟨z, root⟩ := root_of_discriminant two one_ne_zero sq
  have wide : 3 * r * 1 * (1 + 1) ≤ p ^ 2 := calc
    _ = 2 * (r * 3) := by ring
    _ ≤ 2 * (r * s) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r slarge)
    _ = 2 * h := by rw [prod]
    _ ≤ p ^ 2 := hbound.le
  have rd : r ∣ h := ⟨s, prod⟩
  have sd : s ∣ h := ⟨r, by rw [prod, mul_comm]⟩
  have d := second_difference (q := 1) (by omega : 1 < r) rd hpos missed
    (by decide) hp wide (by simpa only [Nat.cast_one] using root)
  have ds : s ∣ 2 * r ^ 2 := by simpa using sd.trans d
  have powdiv := (sp.dvd_mul.mp ds).resolve_left (fun e => by
    have := Nat.le_of_dvd (by decide : 0 < 2) e
    omega)
  exact ne (((rp.eq_one_or_self_of_dvd s (sp.dvd_of_dvd_pow powdiv)).resolve_left sp.ne_one).symm)

private theorem classify : OMA.R_oeis_a227864_R1_H2_R2.H1 := by
  intro x p h big _ composite
  change UpperHit p h ∨ _
  by_cases hit : UpperHit p h
  · exact Or.inl hit
  have xbig : 1000 ≤ x := by dsimp [p] at big; omega
  have hlarge : 2 ≤ h := by
    have := Nat.pow_le_pow_left xbig 2
    dsimp [h]
    omega
  have hpos : 0 < h := by omega
  let r := h.minFac
  let s := h/r
  have cube : h < r ^ 3 := minFac_cube_bound big hit
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r ∣ h := Nat.minFac_dvd _
  have prod : h = r * s := (Nat.mul_div_cancel' rd).symm
  have rs : r ≤ s := Nat.minFac_le_div hpos composite
  have sd : s ∣ h := ⟨r, by rw [prod, mul_comm]⟩
  have slarge : 2 ≤ s := rp.two_le.trans rs
  have sp : s.Prime := by
    by_contra sc
    let t := s.minFac
    have tp : t.Prime := Nat.minFac_prime (by omega)
    have td : t ∣ s := Nat.minFac_dvd _
    have rt : r ≤ t := Nat.minFac_le_of_dvd tp.two_le (td.trans sd)
    have tu : t ≤ s/t := Nat.minFac_le_div (by omega) sc
    have le : r * r ≤ s := calc
      _ ≤ t * (s/t) := Nat.mul_le_mul rt (rt.trans tu)
      _ = s := Nat.mul_div_cancel' td
    exact (not_le_of_gt cube) (calc
      r ^ 3 = r * (r * r) := by ring
      _ ≤ r * s := Nat.mul_le_mul_left r le
      _ = h := prod.symm)
  have ne : r ≠ s := by
    intro eq
    apply exclude_square big rp _ hit
    change h = r ^ 2
    simpa only [← eq, pow_two] using prod
  have rlarge : 2 < r := odd_factor rp rd
  have slarge : 2 < s := odd_factor sp sd
  have hp : 2 ≤ p := by omega
  have hbound : 2 * h < p ^ 2 := half_bound big
  exact Or.inr ⟨r, s, rp, sp, ne, prod, cube, cube.trans_le (Nat.pow_le_pow_left rs 3),
    inert_of_missed hp hbound hpos prod rp sp rlarge slarge ne hit,
    inert_of_missed hp hbound hpos (by rw [prod, mul_comm]) sp rp slarge rlarge ne.symm hit⟩

end A227864.UpperGcd

theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R2.H1 :=
  A227864.UpperGcd.classify
