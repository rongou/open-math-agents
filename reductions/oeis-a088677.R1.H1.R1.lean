import OMAReductions.R_oeis_a088677_R1

/-!
# All-odd collisions of two sixth-power sums

Write h=c-a and k=b-d. When h/k is a rational fifth power, a centered
expansion bounds both starting points in terms of the gaps alone.
Twelve modular residue tables eliminate (h,k)=(64,2) over the full range.
For other ratios, the signed gaps must have the same dyadic valuation and
a pair of unit bases can be constrained modulo 243.
For gaps (64m,2m), the scale must have a prime divisor congruent to one
modulo five. Primes dividing a common gap factor also impose a fifth-power
residue test on the ratio of the remaining factors.
-/

namespace A088677Arch

/-- When the two gap sizes are in the ratio (q/p)^5, a collision bounds
the smaller doubled midpoint. In particular each fixed such gap pair
requires only a finite search. -/
theorem fifth_ratio_bounds (a d h k p q : ℤ)
    (ha : 0 < a) (hd : 0 < d) (hk : 0 < k) (hkh : k < h)
    (hp : 0 < p) (hpq : p < q) (hr : p^5*h = q^5*k)
    (he : a^6 + (d+k)^6 = (a+h)^6 + d^6) :
    2*a+h < q*h^2 ∧ q*(2*a+h) < p*(2*d+k) ∧ p*(2*d+k) < 2*q*(a+h) := by
  let F := fun x g : ℤ => 3*x^5 + 10*x^3*g^2 + 3*x*g^4
  let x := 2*a+h
  let y := 2*d+k
  have hh : 0 < h := lt_trans hk hkh
  have hq : 0 < q := lt_trans hp hpq
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have he0 : h*F x h = k*F y k := by
    dsimp [F,x,y]
    linear_combination -16 * he
  have hc : k*(q^5*F x h) = k*(p^5*F y k) := by
    linear_combination p^5 * he0 - (F x h) * hr
  have hcancel := mul_left_cancel₀ hk.ne' hc
  have hscale (s u v : ℤ) : F (s*u) (s*v) = s^5*F u v := by dsimp [F]; ring
  have heq : F (q*x) (q*h) = F (p*y) (p*k) := by simpa only [hscale] using hcancel
  let X := q*x
  let Y := p*y
  let H := q*h
  let K := p*k
  change F X H = F Y K at heq
  have hX : 0 < X := mul_pos hq hx
  have hY : 0 < Y := mul_pos hp hy
  have hK : 0 < K := mul_pos hp hk
  have hH : 0 < H := mul_pos hq hh
  have hKH : K < H := by
    dsimp [K,H]
    exact lt_trans (mul_lt_mul_of_pos_left hkh hp) (mul_lt_mul_of_pos_right hpq hh)
  have hXY : X < Y := by
    by_contra! hYX
    have ltG : F Y K < F Y H := by
      dsimp [F]
      have h2 : K^2 < H^2 := by gcongr
      have h4 : K^4 ≤ H^4 := by gcongr
      nlinarith only [mul_pos (show 0 < Y^3 by positivity) (sub_pos.mpr h2),
        mul_nonneg hY.le (sub_nonneg.mpr h4)]
    have leX : F Y H ≤ F X H := by dsimp [F]; gcongr
    exact (lt_of_lt_of_le ltG leX).ne heq.symm
  have hbase : 3*Y^5 ≤ F Y K := by
    dsimp [F]
    linarith only [show 0 ≤ 10*Y^3*K^2 by positivity, show 0 ≤ 3*Y*K^4 by positivity]
  have hupper : Y < X+H := by
    by_contra! hlarge
    have hm : 3*(X+H)^5 ≤ 3*Y^5 := by gcongr
    have ht : F X H < 3*(X+H)^5 := by
      dsimp [F]
      nlinarith only [show 0 < X^4*H by positivity, show 0 < X^3*H^2 by positivity,
        show 0 < X^2*H^3 by positivity, show 0 < X*H^4 by positivity, show 0 < H^5 by positivity]
    exact (lt_of_lt_of_le ht (le_trans hm hbase)).ne heq
  have hsmall : X < H^2 := by
    by_contra! hb
    have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ X^3 by positivity)
    have h2 : H^4 ≤ X^2 := by
      rw [show H^4 = (H^2)^2 by ring]
      gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 hX.le
    have h4 : F X H < 3*(X+1)^5 := by
      dsimp [F]
      nlinarith only [h1,h3,hX, sq_nonneg X, show 0 ≤ X^3 by positivity,
        show 0 ≤ X^4 by positivity]
    have h5 : 3*(X+1)^5 ≤ 3*Y^5 := by
      have : X+1 ≤ Y := by omega
      gcongr
    exact (lt_of_lt_of_le h4 (le_trans h5 hbase)).ne heq
  change q*(2*a+h) < (q*h)^2 at hsmall
  refine ⟨?_, hXY, ?_⟩
  · by_contra! h
    nlinarith only [hsmall, mul_nonneg hq.le (sub_nonneg.mpr h)]
  · change p*(2*d+k) < q*(2*a+h)+q*h at hupper
    linarith only [hupper, show q*(2*a+h)+q*h = 2*q*(a+h) by ring]

end A088677Arch

namespace A088677AllOdd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- With the two gaps fixed, the shorter-gap difference lies in a short
list of residues for each modulus. The tables are verified on all residues,
and every admissible starting point fails at least one modulus. -/
theorem bounded_fixed_gaps {a d : ℕ} (ha : Odd a) (hbound : a < 4096) :
    a^6+(d+2)^6 ≠ (a+64)^6+d^6 := by
  let inc (n h : ℕ) := (n+h)^6-n^6
  let masks : List (ℕ × ℕ) := [
    (59, 0x6faf8d492b1f5f7), (17, 0x77b9), (101, 0x1fbb8d235f489e44beb12c777f),
    (83, 0x4922fc52fffff4a3f4493), (71, 0x59bb2acf7ef354dd9b), (79, 0x7ba556de13c87b6aa5df),
    (103, 0x4f9da7599fe17e87f99ae5b9f3), (107, 0x38f6d7baa0bae675d055deb6f1d), (23, 0x5fa5fb),
    (97, 0x398735b37fdb6ffb36b38671), (29, 0x1cdedecf), (73, 0x1ebc3d66b7b59af0f5f)]
  have split (n h : ℕ) : (n+h)^6 = n^6+inc n h := by
    have hle : n^6 ≤ (n+h)^6 := Nat.pow_le_pow_left (Nat.le_add_right n h) 6
    dsimp [inc]
    omega
  have periodic (n h m : ℕ) : inc (n%m) h ≡ inc n h [MOD m] := by
    have hmod := Nat.mod_modEq n m
    have hs := (hmod.add_right h).pow 6
    rw [split (n%m) h, split n h] at hs
    exact (hmod.pow 6).add_left_cancel hs
  have valid : masks.all (fun f => decide (0 < f.1) &&
      (List.range f.1).all (fun j => f.2.testBit (inc j 2 % f.1))) = true := by
    decide
  have covered : (List.range 2048).all (fun k => masks.any
      (fun f => !f.2.testBit (inc (2*k+1) 64 % f.1))) = true := by
    decide
  obtain ⟨k, hk⟩ := ha
  have hindex : k ∈ List.range 2048 := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp covered k hindex
  obtain ⟨f, hf, hbad⟩ := List.any_eq_true.mp hb
  have hcert := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid f hf)
  have hm : 0 < f.1 := of_decide_eq_true hcert.1
  have hgood := List.all_eq_true.mp hcert.2 (d%f.1) (List.mem_range.mpr (Nat.mod_lt d hm))
  intro he
  rw [split d 2, split a 64] at he
  have hinc : inc a 64 = inc d 2 := by omega
  have hr := periodic d 2 f.1
  change inc (d%f.1) 2 % f.1 = inc d 2 % f.1 at hr
  rw [hr, ← hinc, hk] at hgood
  simp [hgood] at hbad

end A088677AllOdd

namespace A088677AllOdd

/-- At an odd base a shift divisible by four contributes precisely one
additional factor of two on taking sixth powers. -/
private theorem sixth_gap_factor {x y : ℤ} (hx : Odd x) (h4 : 4 ∣ y-x) :
    ∃ u : ℤ, Odd u ∧ y^6-x^6 = 2*((y-x)*u) := by
  obtain ⟨j, hj⟩ := h4
  have hy : y = x+4*j := by omega
  have hxo := Int.odd_iff.mp hx
  have hyo : Odd y := Int.odd_iff.mpr (by omega)
  have hmid : Odd (x+2*j) := Int.odd_iff.mpr (by omega)
  have hfac : Odd (y^4+y^2*x^2+x^4) :=
    (hyo.pow.add_odd (hyo.pow.mul hx.pow)).add_odd hx.pow
  refine ⟨(x+2*j)*(y^4+y^2*x^2+x^4), hmid.mul hfac, ?_⟩
  rw [hy]
  ring

private theorem balanced_odd_cofactors {a c d b : ℤ} (ha : Odd a) (hd : Odd d)
    (hl : 4 ∣ c-a) (hr : 4 ∣ b-d) (he : a^6+b^6=c^6+d^6) :
    ∃ u v : ℤ, Odd u ∧ Odd v ∧ (c-a)*u = (b-d)*v := by
  obtain ⟨u, hu, hf⟩ := sixth_gap_factor ha hl
  obtain ⟨v, hv, hg⟩ := sixth_gap_factor hd hr
  refine ⟨u, v, hu, hv, mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) ?_⟩
  rw [← hf, ← hg]
  linear_combination -he

/-- A collision at two odd bases with shifts divisible by four forces the
same powers of two to divide the two shifts. Applies to signed bases as well. -/
theorem balanced_dyadic_gaps {a c d b : ℤ} (ha : Odd a) (hd : Odd d)
    (hl : 4 ∣ c-a) (hr : 4 ∣ b-d) (he : a^6+b^6=c^6+d^6) (r : ℕ) :
    (2:ℤ)^r ∣ c-a ↔ (2:ℤ)^r ∣ b-d := by
  obtain ⟨u, v, hu, hv, h⟩ := balanced_odd_cofactors ha hd hl hr he
  have hcu := (Int.isCoprime_two_left.mpr hu).pow_left (m := r)
  have hcv := (Int.isCoprime_two_left.mpr hv).pow_left (m := r)
  constructor
  · intro hl'
    apply hcv.dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_mul_of_dvd_left hl' _
  · intro hr'
    apply hcu.dvd_of_dvd_mul_right
    rw [h]
    exact dvd_mul_of_dvd_left hr' _

/-- If an integral ratio of the gaps exists and the denominator is a
nonzero multiple of four, the ratio must be odd. -/
theorem integral_gap_ratio_odd {a c d b q : ℤ} (ha : Odd a) (hd : Odd d)
    (hbd : b ≠ d) (hr : 4 ∣ b-d) (hq : c-a=q*(b-d))
    (he : a^6+b^6=c^6+d^6) : Odd q := by
  have hl : 4 ∣ c-a := hq ▸ dvd_mul_of_dvd_right hr q
  obtain ⟨u, v, _, hv, h⟩ := balanced_odd_cofactors ha hd hl hr he
  rw [hq] at h
  have hz : q*u=v := mul_left_cancel₀ (sub_ne_zero.mpr hbd)
    (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
  exact (Int.odd_mul.mp (hz ▸ hv)).1

private theorem choose_signed_base {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    ∃ X : ℤ, Odd X ∧ 4 ∣ y-X ∧ X^6=x^6 ∧
      (if 4 ∣ y-x then y-x else y+x) = y-X := by
  by_cases h : 4 ∣ y-x
  · exact ⟨x, hx, h, rfl, if_pos h⟩
  · refine ⟨-x, by simpa using hx, ?_, by ring, by simp [h]⟩
    have hx' := Int.odd_iff.mp hx
    have hy' := Int.odd_iff.mp hy
    omega

/-- Choose the unique sum or difference divisible by four in each pair.
The two selected signed gaps have identical divisibility by every power of two. -/
theorem signed_gap_profile {a c d b : ℤ} (ha : Odd a) (hc : Odd c) (hd : Odd d)
    (hb : Odd b) (he : a^6+b^6=c^6+d^6) (r : ℕ) :
    ((2:ℤ)^r ∣ (if 4 ∣ c-a then c-a else c+a)) ↔
      ((2:ℤ)^r ∣ (if 4 ∣ b-d then b-d else b+d)) := by
  obtain ⟨A, hA, hl, hA6, hL⟩ := choose_signed_base ha hc
  obtain ⟨D, hD, hr, hD6, hR⟩ := choose_signed_base hd hb
  rw [hL, hR]
  apply balanced_dyadic_gaps hA hD hl hr _ r
  simpa only [hA6, hD6] using he

end A088677AllOdd

namespace A088677Three

private lemma sixth_mod_three (n : ℕ) : n^6 % 3 = if 3 ∣ n then 0 else 1 := by
  rw [Nat.pow_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have hn := Nat.mod_lt n (by decide : 0 < 3)
  generalize n % 3 = r at *
  interval_cases r <;> decide

/-- The numbers of bases divisible by three in the two representations agree. -/
theorem equal_three_counts {a b c d : ℕ} (he : a^6+b^6 = c^6+d^6) :
    (if 3 ∣ a then 1 else 0 : ℕ) + (if 3 ∣ b then 1 else 0) =
    (if 3 ∣ c then 1 else 0 : ℕ) + (if 3 ∣ d then 1 else 0) := by
  have h := congrArg (· % 3) he
  change (a^6+b^6) % 3 = (c^6+d^6) % 3 at h
  rw [Nat.add_mod, Nat.add_mod (c^6), sixth_mod_three, sixth_mod_three,
    sixth_mod_three, sixth_mod_three] at h
  split_ifs at * <;> omega

/-- For units agreeing modulo three, the exponent six contributes exactly
one extra factor of three to every difference. -/
theorem lift_sixth_three (x y : ℤ) (k : ℕ) (hxy : 3 ∣ x-y) (hu : ¬3 ∣ x) :
    (3 : ℤ)^(k+1) ∣ x^6-y^6 ↔ (3 : ℤ)^k ∣ x-y := by
  have h6 : emultiplicity (3 : ℕ) 6 = (1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (k := 1) (by decide) (by decide)
  have h := Int.emultiplicity_pow_sub_pow (p := 3) (by decide) (by decide) hxy hu 6
  change emultiplicity (3 : ℤ) (x^6-y^6) =
    emultiplicity (3 : ℤ) (x-y) + emultiplicity (3 : ℕ) 6 at h
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, h, h6, Nat.cast_add,
    Nat.cast_one]
  exact ENat.add_le_add_iff_right (by simp)

/-- Two pairs of units aligned modulo three must have gaps with the same
three-adic divisibility at every exponent. Individual signs may be changed
before applying the lemma, since the sixth power is even. -/
theorem unit_gap_profile {u w v z : ℤ} (hu : ¬3 ∣ u) (hz : ¬3 ∣ z)
    (huw : 3 ∣ u-w) (hzv : 3 ∣ z-v) (he : u^6+v^6 = w^6+z^6) (r : ℕ) :
    (3 : ℤ)^r ∣ u-w ↔ (3 : ℤ)^r ∣ z-v := by
  rw [← lift_sixth_three u w r huw hu, ← lift_sixth_three z v r hzv hz]
  rw [show u^6-w^6 = z^6-v^6 by linarith]

/-- Once the sign is fixed modulo three, every common power of three in the
two complementary bases lifts the same sign to the stated modulus. -/
theorem fixed_three_sign {u w v z : ℤ} (hu : ¬3 ∣ u) (hw : ¬3 ∣ w)
    (he : u^6+v^6 = w^6+z^6) :
    (∀ t : ℕ, 1 ≤ t → (3 : ℤ)^t ∣ v → (3 : ℤ)^t ∣ z → (3 : ℤ)^(6*t-1) ∣ u-w) ∨
    (∀ t : ℕ, 1 ≤ t → (3 : ℤ)^t ∣ v → (3 : ℤ)^t ∣ z → (3 : ℤ)^(6*t-1) ∣ u+w) := by
  have hl (t : ℕ) (hv : (3 : ℤ)^t ∣ v) (hz : (3 : ℤ)^t ∣ z) :
      (3 : ℤ)^(6*t) ∣ u^6-w^6 := by
    rw [show u^6-w^6 = z^6-v^6 by linarith, Nat.mul_comm 6 t, pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd hz 6) (pow_dvd_pow_of_dvd hv 6)
  by_cases hg : 3 ∣ u-w
  · left
    intro t ht hv hz
    apply (lift_sixth_three u w _ hg hu).mp
    simpa only [show 6*t-1+1 = 6*t by omega] using hl t hv hz
  · right
    have hg' : 3 ∣ u - (-w) := by
      have ru : u % 3 = 1 ∨ u % 3 = 2 := by omega
      have rw' : w % 3 = 1 ∨ w % 3 = 2 := by omega
      rcases ru with ru | ru <;> rcases rw' with rw' | rw' <;> omega
    intro t ht hv hz
    rw [← sub_neg_eq_add]
    apply (lift_sixth_three u (-w) _ hg' hu).mp
    simpa only [show 6*t-1+1 = 6*t by omega, show (-w)^6 = w^6 by ring] using hl t hv hz

private lemma orient_unit (x y : ℕ)
    (hone : (if 3 ∣ x then 1 else 0 : ℕ) + (if 3 ∣ y then 1 else 0) = 1) :
    let u := if 3 ∣ x then y else x
    let v := if 3 ∣ x then x else y
    ¬3 ∣ u ∧ 3 ∣ v ∧ u^6+v^6 = x^6+y^6 := by
  by_cases hx : 3 ∣ x <;> by_cases hy : 3 ∣ y <;> simp_all [Nat.add_comm]

/-- In a primitive collision, both representations contain the same number
of multiples of three. If either left base is a multiple of three, the
two complementary units agree up to sign modulo 243. -/
theorem ternary_filter {a b c d : ℕ} (hg : Nat.gcd (Nat.gcd a c) (Nat.gcd d b) = 1)
    (he : a^6+b^6 = c^6+d^6) :
    ((if 3 ∣ a then 1 else 0 : ℕ) + (if 3 ∣ b then 1 else 0) =
     (if 3 ∣ c then 1 else 0 : ℕ) + (if 3 ∣ d then 1 else 0)) ∧
    ((3 ∣ a ∨ 3 ∣ b) →
      let u := if 3 ∣ a then b else a
      let w := if 3 ∣ c then d else c
      u ≡ w [MOD 243] ∨ 243 ∣ u+w) := by
  have hcount := equal_three_counts he
  refine ⟨hcount, ?_⟩
  intro hor
  have hn : ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d) := by
    rintro ⟨ha, hb, hc, hd⟩
    have hh := Nat.dvd_gcd (Nat.dvd_gcd ha hc) (Nat.dvd_gcd hd hb)
    rw [hg] at hh
    omega
  have hleft : (if 3 ∣ a then 1 else 0 : ℕ) + (if 3 ∣ b then 1 else 0) = 1 := by
    by_cases ha : 3 ∣ a <;> by_cases hb : 3 ∣ b <;>
      by_cases hc : 3 ∣ c <;> by_cases hd : 3 ∣ d <;> simp_all
  let u := if 3 ∣ a then b else a
  let v := if 3 ∣ a then a else b
  let w := if 3 ∣ c then d else c
  let z := if 3 ∣ c then c else d
  obtain ⟨hu,hv,hp⟩ : ¬3 ∣ u ∧ 3 ∣ v ∧ u^6+v^6 = a^6+b^6 := orient_unit a b hleft
  obtain ⟨hw,hz,hq⟩ : ¬3 ∣ w ∧ 3 ∣ z ∧ w^6+z^6 = c^6+d^6 :=
    orient_unit c d (hcount.symm.trans hleft)
  have hi : (u : ℤ)^6+(v : ℤ)^6 = (w : ℤ)^6+(z : ℤ)^6 := by
    exact_mod_cast hp.trans (he.trans hq.symm)
  have hvi : (3 : ℤ)^1 ∣ (v : ℤ) := by exact_mod_cast (show 3^1 ∣ v by simpa using hv)
  have hzi : (3 : ℤ)^1 ∣ (z : ℤ) := by exact_mod_cast (show 3^1 ∣ z by simpa using hz)
  rcases fixed_three_sign (by exact_mod_cast hu) (by exact_mod_cast hw) hi with hs | hs
  · left
    exact (Nat.modEq_of_dvd (n := 243) (a := w) (b := u) (hs 1 (by decide) hvi hzi)).symm
  · right
    have hh : (243 : ℤ) ∣ (u : ℤ) + (w : ℤ) := hs 1 (by decide) hvi hzi
    exact_mod_cast hh

end A088677Three

namespace A088677Scaled

/-- Fifth powering reflects congruences for units when five is coprime to
the order of the unit group modulo the square of the scale. -/
theorem fifth_mod_square_injective {m X Y : ℕ} (hm : 0 < m)
    (hX : Nat.Coprime X m) (hY : Nat.Coprime Y m)
    (hfive : Nat.Coprime 5 (Nat.totient (m^2)))
    (he : X^5 ≡ Y^5 [MOD m^2]) : X ≡ Y [MOD m^2] := by
  let : NeZero (m^2) := ⟨by positivity⟩
  let U := ZMod.unitOfCoprime X (hX.pow_right 2)
  let V := ZMod.unitOfCoprime Y (hY.pow_right 2)
  have hcard : (Nat.card (ZMod (m^2))ˣ).Coprime 5 := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.coprime_comm]
  have hez := (ZMod.natCast_eq_natCast_iff _ _ _).2 he
  push_cast at hez
  have heuv : U^5 = V^5 := by
    apply Units.ext
    simpa [U,V] using hez
  have huv : U = V := hcard.pow_left_bijective.1 heuv
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (congrArg Units.val huv)

/-- A large prime outside the residue class one modulo five gives an
admissible modulus for the fifth-power congruence. -/
theorem prime_five_coprime_totient_square {p : ℕ} (hp : p.Prime) (hlarge : 5 < p)
    (hmod : p % 5 ≠ 1) : Nat.Coprime 5 (Nat.totient (p^2)) := by
  rw [Nat.totient_prime_pow_succ hp 1, pow_one]
  have h5 : Nat.Prime 5 := by decide
  apply h5.coprime_iff_not_dvd.mpr
  intro h
  rcases h5.dvd_mul.mp h with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq h5 hp).mp h
    omega
  · omega

/-- A power of a prime other than five, outside the class one modulo five,
remains admissible when the scale is squared. -/
theorem prime_power_five_coprime_totient_square {p n : ℕ} (hp : p.Prime)
    (hne : p ≠ 5) (hmod : p % 5 ≠ 1) :
    Nat.Coprime 5 (Nat.totient ((p^n)^2)) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← pow_mul, Nat.totient_prime_pow hp (by omega : 0 < n*2)]
  have h5 : Nat.Prime 5 := by decide
  have hP : Nat.Coprime 5 p := h5.coprime_iff_not_dvd.mpr (fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h).symm)
  have hP' : Nat.Coprime 5 (p-1) := by
    apply h5.coprime_iff_not_dvd.mpr
    have := hp.two_le
    omega
  exact Nat.coprime_mul_iff_right.mpr ⟨hP.pow_right _, hP'⟩

theorem seven_power_five_coprime_totient_square (n : ℕ) :
    Nat.Coprime 5 (Nat.totient (((7:ℕ)^n)^2)) :=
  prime_power_five_coprime_totient_square (by decide) (by decide) (by decide)

end A088677Scaled

namespace A088677Scaled

/-- In a centered difference polynomial the terms after its leading term
are all multiples of the square of the gap. -/
theorem centered_mod_square {X Y H K m : ℕ} (hm3 : m.Coprime 3)
    (hh : m ∣ H) (hk : m ∣ K)
    (he : 3*X^5 + 10*X^3*H^2 + 3*X*H^4 =
      3*Y^5 + 10*Y^3*K^2 + 3*Y*K^4) : X^5 ≡ Y^5 [MOD m^2] := by
  have drop (u g : ℕ) (hg : m ∣ g) :
      3*u^5 + 10*u^3*g^2 + 3*u*g^4 ≡ 3*u^5 [MOD m^2] := by
    obtain ⟨v,rfl⟩ := hg
    rw [show 3*u^5 + 10*u^3*(m*v)^2 + 3*u*(m*v)^4 =
      m^2*(10*u^3*v^2 + 3*u*m^2*v^4) + 3*u^5 by ring]
    exact Nat.ModEq.modulus_mul_add
  apply Nat.ModEq.cancel_left_of_coprime (hm3.pow_left 2)
  exact (drop X H hh).symm.trans (he ▸ drop Y K hk)

/-- The centered identity for lower gap 64m and upper gap 2m. -/
theorem scaled_center_identity (a d m : ℕ) (hm : 0 < m)
    (he : a^6+(d+2*m)^6 = (a+64*m)^6+d^6) :
    let X := 2*(2*a+64*m)
    let Y := 2*d+2*m
    3*X^5 + 10*X^3*(128*m)^2 + 3*X*(128*m)^4 =
    3*Y^5 + 10*Y^3*(2*m)^2 + 3*Y*(2*m)^4 := by
  let X := 2*(2*a+64*m)
  let Y := 2*d+2*m
  let F := fun x g : ℕ => 3*x^5 + 10*x^3*g^2 + 3*x*g^4
  have hident : m * F X (128*m) + 8*(a^6+d^6) = m * F Y (2*m) + 8*(a^6+d^6) := by
    calc
      _ = 8*((a+64*m)^6+d^6) := by dsimp [F,X]; ring
      _ = 8*(a^6+(d+2*m)^6) := by rw [he]
      _ = _ := by dsimp [F,Y]; ring
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hident)

/-- For any divisor s of the gap scale coprime to six, the centers have
congruent fifth powers modulo s² and both are coprime to s. -/
theorem collision_centers_divisor (a d m s : ℕ) (hm : 0 < m) (hsm : s ∣ m)
    (hs6 : s.Coprime 6)
    (hg : Nat.gcd (Nat.gcd a (a+64*m)) (Nat.gcd d (d+2*m)) = 1)
    (he : a^6+(d+2*m)^6 = (a+64*m)^6+d^6) :
    let X := 2*(2*a+64*m)
    let Y := 2*d+2*m
    X^5 ≡ Y^5 [MOD s^2] ∧ X.Coprime s ∧ Y.Coprime s := by
  let X := 2*(2*a+64*m)
  let Y := 2*d+2*m
  change X^5 ≡ Y^5 [MOD s^2] ∧ X.Coprime s ∧ Y.Coprime s
  have hpow : X^5 ≡ Y^5 [MOD s^2] := centered_mod_square
    (hs6.coprime_dvd_right (by decide)) (hsm.trans (dvd_mul_left m 128))
    (hsm.trans (dvd_mul_left m 2)) (scaled_center_identity a d m hm he)
  have hpow_dvd {p : ℕ} (hp : p.Prime) (hps : p ∣ s) : p ∣ X ↔ p ∣ Y := by
    have eqp := hpow.dvd_iff (hps.trans (dvd_pow_self s (by decide : 2 ≠ 0)))
    constructor
    · intro hx
      exact hp.dvd_of_dvd_pow (eqp.mp (hx.trans (dvd_pow_self X (by decide))))
    · intro hy
      exact hp.dvd_of_dvd_pow (eqp.mpr (hy.trans (dvd_pow_self Y (by decide))))
  have impossible {p : ℕ} (hps : p ∣ s) (hx : p ∣ X) (hy : p ∣ Y) : p ∣ 1 := by
    have hpm := hps.trans hsm
    have cp2 : p.Coprime 2 :=
      (hs6.coprime_dvd_left hps).coprime_dvd_right (by decide)
    have h64 : p ∣ 64*m := dvd_mul_of_dvd_right hpm 64
    have h2 : p ∣ 2*m := dvd_mul_of_dvd_right hpm 2
    have ha : p ∣ a := cp2.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left h64).mpr (cp2.dvd_of_dvd_mul_left hx))
    have hd : p ∣ d := cp2.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left h2).mpr hy)
    rw [← hg]
    exact Nat.dvd_gcd (Nat.dvd_gcd ha (Nat.dvd_add ha h64)) (Nat.dvd_gcd hd (Nat.dvd_add hd h2))
  exact ⟨hpow, Nat.coprime_of_dvd' (fun p hp hx hps =>
    impossible hps hx ((hpow_dvd hp hps).mp hx)), Nat.coprime_of_dvd' (fun p hp hy hps =>
    impossible hps ((hpow_dvd hp hps).mpr hy) hy)⟩

theorem collision_centers (a d m : ℕ) (hm : 0 < m) (hm6 : m.Coprime 6)
    (hg : Nat.gcd (Nat.gcd a (a+64*m)) (Nat.gcd d (d+2*m)) = 1)
    (he : a^6+(d+2*m)^6 = (a+64*m)^6+d^6) :
    let X := 2*(2*a+64*m)
    let Y := 2*d+2*m
    X^5 ≡ Y^5 [MOD m^2] ∧ X.Coprime m ∧ Y.Coprime m :=
  collision_centers_divisor a d m m hm (dvd_refl m) hm6 hg he

end A088677Scaled

namespace A088677Scaled

private theorem scaled_weighted_congr (a d m : ℕ) (hm : 0 < m)
    (he : a^6+(d+2*m)^6 = (a+64*m)^6+d^6) :
    let X := 2*(2*a+64*m)
    let Y := 2*d+2*m
    3*X^5 ≡ 3*Y^5 [MOD m^2] := by
  let X := 2*(2*a+64*m)
  let Y := 2*d+2*m
  let F := fun u g : ℕ => 3*u^5 + 10*u^3*g^2 + 3*u*g^4
  have drop (u j : ℕ) : F u (j*m) ≡ 3*u^5 [MOD m^2] := by
    rw [show F u (j*m) = m^2*(10*u^3*j^2 + 3*u*j^4*m^2) + 3*u^5 by dsimp [F]; ring]
    exact Nat.ModEq.modulus_mul_add
  have h : F X (128*m) = F Y (2*m) := scaled_center_identity a d m hm he
  exact (drop X 128).symm.trans (h ▸ drop Y 2)

/-- The square of the scale divides three times the natural difference
of the fifth powers of the centers, even when three divides the scale. -/
theorem weighted_center_gap (a d m : ℕ) (hm : 0 < m)
    (he : a^6+(d+2*m)^6 = (a+64*m)^6+d^6) :
    let X := 2*(2*a+64*m)
    let Y := 2*d+2*m
    m^2 ∣ 3*(Y^5-X^5) := by
  simpa only [Nat.mul_sub] using (scaled_weighted_congr a d m hm he).dvd'

/-- Reducing the weighted congruence modulo the scale always cancels
three. Primitivity then makes both centers units at every odd scale. -/
theorem odd_scale_centers (a d m : ℕ) (hm : 0 < m) (hodd : Odd m)
    (hg : Nat.gcd (Nat.gcd a (a+64*m)) (Nat.gcd d (d+2*m)) = 1)
    (he : a^6+(d+2*m)^6 = (a+64*m)^6+d^6) :
    let X := 2*(2*a+64*m)
    let Y := 2*d+2*m
    X^5 ≡ Y^5 [MOD m] ∧ X.Coprime m ∧ Y.Coprime m := by
  let X := 2*(2*a+64*m)
  let Y := 2*d+2*m
  have hw : 3*X^5 ≡ 3*Y^5 [MOD m^2] := scaled_weighted_congr a d m hm he
  have hpow : X^5 ≡ Y^5 [MOD m] := by
    by_cases h3 : 3 ∣ m
    · have div : 3*m ∣ m^2 := by
        obtain ⟨u,hu⟩ := h3
        exact ⟨u, by rw [hu]; ring⟩
      exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (hw.of_dvd div)
    · exact Nat.ModEq.cancel_left_of_coprime (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
        (hw.of_dvd (dvd_pow_self m (by decide)))
  have iff_dvd {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : p ∣ X ↔ p ∣ Y := by
    have iff' := hpow.dvd_iff hpm
    constructor
    · intro hx
      exact hp.dvd_of_dvd_pow (iff'.mp (hx.trans (dvd_pow_self X (by decide))))
    · intro hy
      exact hp.dvd_of_dvd_pow (iff'.mpr (hy.trans (dvd_pow_self Y (by decide))))
  have common {p : ℕ} (hpm : p ∣ m) (hx : p ∣ X) (hy : p ∣ Y) : p ∣ 1 := by
    have cp2 : p.Coprime 2 := hodd.coprime_two_right.coprime_dvd_left hpm
    have hh : p ∣ 64*m := dvd_mul_of_dvd_right hpm 64
    have hk : p ∣ 2*m := dvd_mul_of_dvd_right hpm 2
    have ha : p ∣ a := cp2.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left hh).mpr (cp2.dvd_of_dvd_mul_left hx))
    have hd : p ∣ d := cp2.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left hk).mpr hy)
    rw [← hg]
    exact Nat.dvd_gcd (Nat.dvd_gcd ha (Nat.dvd_add ha hh)) (Nat.dvd_gcd hd (Nat.dvd_add hd hk))
  exact ⟨hpow, Nat.coprime_of_dvd' (fun p hp hx hpm =>
    common hpm hx ((iff_dvd hp hpm).mp hx)), Nat.coprime_of_dvd' (fun p hp hy hpm =>
    common hpm ((iff_dvd hp hpm).mpr hy) hy)⟩

end A088677Scaled

namespace A088677Scaled

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- On the narrow interval between the rescaled midpoints, no integer
multiple of four times the common scale can be their difference. -/
theorem good_scale_projective {X m j : ℕ} (hm : 0 < m)
    (hX : 128*m < X) (hcop : X.Coprime m) (hj : 0 < j) (hjb : j < 128)
    (hj4 : 4 ∣ j) :
    3*X^5 + 10*X^3*(128*m)^2 + 3*X*(128*m)^4 ≠
      3*(X+j*m)^5 + 10*(X+j*m)^3*(2*m)^2 + 3*(X+j*m)*(2*m)^4 := by
  intro he
  by_cases h60 : j=60
  · subst j
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hX.le
    nlinarith only [he, show 0 < m^5 by positivity, show 0 ≤ u*m^4 by positivity,
      show 0 ≤ u^2*m^3 by positivity, show 0 ≤ u^3*m^2 by positivity,
      show 0 ≤ u^4*m by positivity]
  let L (x v s : ℕ) := 15*s*x^4 + (30*s^2+40)*x^3*v +
    (30*s^3+120*s)*x^2*v^2 + (15*s^4+120*s^2+48)*x*v^3 +
    (3*s^5+40*s^3+48*s)*v^4
  let R (x v : ℕ) := 163840*x^3*v + 805306368*x*v^3
  have hcancel : 3*X^5 + m*L X m j = 3*X^5 + m*R X m := by
    convert he.symm using 1 <;> dsimp [L,R] <;> ring
  have he' : L X m j = R X m := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel hcancel)
  let certs : List (ℕ × ℕ) := [
    (4,17),(8,23),(12,17),(16,17),(20,13),(24,17),(28,17),(32,13),(36,29),
    (40,17),(44,17),(48,17),(52,17),(56,17),(64,17),(68,23),(72,13),
    (76,23),(80,17),(84,13),(88,17),(92,17),(96,17),(100,23),(104,59),
    (108,17),(112,17),(116,17),(120,17),(124,13)]
  have cover : (List.range 32).all (fun s =>
      decide (s=0 ∨ s=15) || certs.any (fun f => decide (f.1=4*s))) = true := by decide
  have valid : certs.all (fun f => decide (1<f.2) &&
      (List.range f.2).all (fun x => (List.range f.2).all (fun v =>
        decide ((x=0 ∧ v=0) ∨ L x v f.1 % f.2 ≠ R x v % f.2)))) = true := by decide
  obtain ⟨s, rfl⟩ := hj4
  have hit := List.all_eq_true.mp cover s (List.mem_range.mpr (by omega))
  have hs : ¬(s=0 ∨ s=15) := by omega
  simp only [show decide (s=0 ∨ s=15) = false from decide_eq_false hs,
    Bool.false_or] at hit
  obtain ⟨f, hf, hs'⟩ := List.any_eq_true.mp hit
  have hfid : f.1 = 4*s := of_decide_eq_true hs'
  have ht := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid f hf)
  have hp : 1 < f.2 := of_decide_eq_true ht.1
  have hr := List.all_eq_true.mp (List.all_eq_true.mp ht.2 (X%f.2)
    (List.mem_range.mpr (Nat.mod_lt _ (by omega)))) (m%f.2)
    (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hmod : L (X%f.2) (m%f.2) f.1 % f.2 = R (X%f.2) (m%f.2) % f.2 := by
    rw [hfid]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
    have hz := congrArg (fun n : ℕ => (n : ZMod f.2)) he'
    dsimp [L,R] at hz ⊢
    push_cast at hz ⊢
    simpa only [ZMod.natCast_mod] using hz
  rcases of_decide_eq_true hr with ⟨h0,h1⟩ | hbad
  · have hg := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_of_mod_eq_zero h1)
    rw [hcop.gcd_eq_one] at hg
    have := Nat.le_of_dvd (by decide : 0<1) hg
    omega
  · exact hbad hmod

end A088677Scaled

namespace A088677Scaled

theorem fifth_mod_injective {N X Y : ℕ} (hn : 0 < N)
    (hX : X.Coprime N) (hY : Y.Coprime N) (hf : Nat.Coprime 5 (Nat.totient N))
    (he : X^5 ≡ Y^5 [MOD N]) : X ≡ Y [MOD N] := by
  let : NeZero N := ⟨hn.ne'⟩
  let U := ZMod.unitOfCoprime X hX
  let V := ZMod.unitOfCoprime Y hY
  have hcard : (Nat.card (ZMod N)ˣ).Coprime 5 := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.coprime_comm]
  have hez := (ZMod.natCast_eq_natCast_iff _ _ _).2 he
  push_cast at hez
  have huv : U^5 = V^5 := by
    apply Units.ext
    simpa [U,V] using hez
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (congrArg Units.val (hcard.pow_left_bijective.1 huv))

/-- At the prime five, the fifth power loses exactly one factor of five
for units already congruent modulo five. -/
theorem lift_at_five {e X Y : ℕ} (hX : X.Coprime 5) (hY : Y.Coprime 5) (hle : X ≤ Y)
    (hd : 5^(e+1) ∣ Y^5-X^5) : 5^e ∣ Y-X := by
  have h5d : 5 ∣ Y^5-X^5 := (dvd_pow_self 5 (by omega : e+1 ≠ 0)).trans hd
  have h5eq := Nat.modEq_of_dvd' (Nat.pow_le_pow_left hle 5) h5d
  have hxy := (fifth_mod_injective (by decide : 0<5) hX hY (by decide) h5eq).dvd'
  have hp : Nat.Prime 5 := by decide
  have hn : ¬ 5 ∣ Y := hp.coprime_iff_not_dvd.mp hY.symm
  have h := Nat.emultiplicity_pow_sub_pow hp (by decide) hxy hn 5
  have hV : emultiplicity (5 : ℕ) 5 = (1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (k := 1) (by decide) (by decide)
  rw [pow_dvd_iff_le_emultiplicity, h, hV, Nat.cast_add, Nat.cast_one] at hd
  exact pow_dvd_iff_le_emultiplicity.mpr ((ENat.add_le_add_iff_right (by simp)).mp hd)

/-- A common scale with no prime divisor congruent to one modulo five
divides the difference of the rescaled midpoints. The multiplier three
and the exponent five are allowed to divide the scale. -/
theorem scale_dvd_center_gap {m X Y : ℕ}
    (hXY : X ≤ Y) (hX : X.Coprime m) (hY : Y.Coprime m)
    (hpmod : ∀ p : ℕ, p.Prime → p ∣ m → p%5 ≠ 1)
    (hc : m^2 ∣ 3*(Y^5-X^5)) : m ∣ Y-X := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpe
  by_cases he : e=0
  · simp [he]
  have hep : 0<e := by omega
  have hpm : p ∣ m := (dvd_pow_self p he).trans hpe
  have hlead : p^(e*2) ∣ 3*(Y^5-X^5) := by
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hpe 2).trans hc
  have hd : p^e ∣ Y^5-X^5 := by
    by_cases h3 : p=3
    · subst p
      have h := (pow_dvd_pow 3 (by omega : e+1≤e*2)).trans hlead
      rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0<3)] at h
      exact h
    · have hp3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr h3
      exact (pow_dvd_pow p (by omega : e≤e*2)).trans ((hp3.pow_left _).dvd_of_dvd_mul_left hlead)
  by_cases h5 : p=5
  · subst p
    have h53 : Nat.Coprime 5 3 := by decide
    have huge := (h53.pow_left (e*2)).dvd_of_dvd_mul_left hlead
    exact lift_at_five (hX.coprime_dvd_right hpm) (hY.coprime_dvd_right hpm) hXY
      ((pow_dvd_pow 5 (by omega : e+1≤e*2)).trans huge)
  · have hpf := hpmod p hp hpm
    have h5p : Nat.Coprime 5 p := (Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (Ne.symm h5)
    have h5prev : Nat.Coprime 5 (p-1) := by
      apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
      have := hp.two_le
      omega
    have hf : Nat.Coprime 5 (Nat.totient (p^e)) := by
      rw [Nat.totient_prime_pow hp hep]
      exact Nat.coprime_mul_iff_right.mpr ⟨h5p.pow_right _, h5prev⟩
    exact (fifth_mod_injective (pow_pos hp.pos _) (hX.coprime_dvd_right hpe)
      (hY.coprime_dvd_right hpe) hf (Nat.modEq_of_dvd' (Nat.pow_le_pow_left hXY 5) hd)).dvd'

end A088677Scaled

namespace A088677Scaled

theorem scale_odd {a d m : ℕ} (hm : 0 < m) (hoa : Odd a) (hod : Odd d)
    (he : a^6+(d+2*m)^6=(a+64*m)^6+d^6) : Odd m := by
  by_contra hn
  have hi : (a:ℤ)^6+((d:ℤ)+2*m)^6=((a:ℤ)+64*m)^6+(d:ℤ)^6 := by exact_mod_cast he
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have heven := Nat.not_odd_iff_even.mp hn
  obtain ⟨u, hu⟩ := heven
  have hue : (m:ℤ) = (u:ℤ)+u := by exact_mod_cast hu
  have ho := A088677AllOdd.integral_gap_ratio_odd (a := (a:ℤ)) (d := (d:ℤ))
    (c := (a:ℤ)+64*m) (b := (d:ℤ)+2*m) (q := 32)
    (by exact_mod_cast hoa) (by exact_mod_cast hod) (by omega)
    (by exact ⟨(u:ℤ), by omega⟩) (by ring) hi
  have := Int.odd_iff.mp ho
  omega

theorem scaled_midpoints {a d m : ℕ} (ha : 0 < a) (hd : 0 < d) (hm : 0 < m)
    (he : a^6+(d+2*m)^6=(a+64*m)^6+d^6) :
    let X := 2*(2*a+64*m)
    let Y := 2*d+2*m
    X < Y ∧ Y < X+128*m := by
  have hz : a^6+(d+2*(m:ℤ))^6=(a+64*(m:ℤ))^6+d^6 := by exact_mod_cast he
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have h := A088677Arch.fifth_ratio_bounds a d (64*(m:ℤ)) (2*(m:ℤ)) 1 2
    (by exact_mod_cast ha) (by exact_mod_cast hd)
    (by omega) (by omega)
    (by decide) (by decide) (by ring) hz
  have loZ : 2*(2*(a:ℤ)+64*m) < 2*(d:ℤ)+2*m := by simpa using h.2.1
  have upZ : 2*(d:ℤ)+2*m < 4*((a:ℤ)+64*m) := by
    simpa only [one_mul, show (2:ℤ)*2=4 by decide] using h.2.2
  have lo : 2*(2*a+64*m) < 2*d+2*m := by exact_mod_cast loZ
  have up : 2*d+2*m < 4*(a+64*m) := by exact_mod_cast upZ
  exact ⟨lo, by omega⟩

/-- A divisor on which taking fifth powers is injective bounds the scale
of a hypothetical collision through its square. -/
theorem scale_divisor_bound {a d m s : ℕ} (ha : 0 < a) (hd : 0 < d) (hm : 0 < m)
    (hoa : Odd a) (hod : Odd d)
    (hg : Nat.gcd (Nat.gcd a (a+64*m)) (Nat.gcd d (d+2*m)) = 1)
    (hsm : s ∣ m) (hs6 : s.Coprime 6) (hf : Nat.Coprime 5 (Nat.totient (s^2)))
    (he : a^6+(d+2*m)^6=(a+64*m)^6+d^6) : s^2 < 32*m := by
  let X := 2*(2*a+64*m)
  let Y := 2*d+2*m
  obtain ⟨hpow,hx,hy⟩ := collision_centers_divisor a d m s hm hsm hs6 hg he
  have hs : 0 < s := Nat.pos_of_dvd_of_pos hsm hm
  have eqm : X ≡ Y [MOD s^2] := fifth_mod_square_injective hs hx hy hf hpow
  obtain ⟨hlo,hup⟩ : X < Y ∧ Y < X+128*m := scaled_midpoints ha hd hm he
  have hom := Nat.odd_iff.mp (scale_odd hm hoa hod he)
  have hod' := Nat.odd_iff.mp hod
  have hd4 : 4 ∣ Y-X := by dsimp [X,Y]; omega
  have c2 : Nat.Coprime 2 s := (hs6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have c4 : Nat.Coprime 4 (s^2) := (c2.pow_left 2).pow_right 2
  have hb := Nat.le_of_dvd (show 0 < Y-X by omega)
    (c4.mul_dvd_of_dvd_of_dvd hd4 eqm.dvd')
  omega

theorem prime_scaled_gaps {a d p : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hoa : Odd a) (hod : Odd d) (hp : p.Prime) (hlarge : 37 ≤ p) (hres : p%5 ≠ 1)
    (hg : Nat.gcd (Nat.gcd a (a+64*p)) (Nat.gcd d (d+2*p)) = 1) :
    a^6+(d+2*p)^6 ≠ (a+64*p)^6+d^6 := by
  intro he
  have hs : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (by
    intro hdv
    have := Nat.le_of_dvd (by decide : 0 < 6) hdv
    omega)
  have hb := scale_divisor_bound ha hd hp.pos hoa hod hg (dvd_refl p) hs
    (prime_five_coprime_totient_square hp (by omega) hres) he
  have hl := Nat.mul_le_mul_right p (show 32 ≤ p by omega)
  nlinarith only [hb, hl]

end A088677Scaled

namespace A088677Scaled

/-- Center separation cannot be an integer multiple of the gap scale when
the first center is a unit modulo that scale. -/
theorem midpoint_separation_not_divisible {a d m : ℕ} (ha : 0 < a) (hd : 0 < d) (hm : 0 < m)
    (hoa : Odd a) (hod : Odd d) (hcop : (2*(2*a+64*m)).Coprime m)
    (he : a^6+(d+2*m)^6=(a+64*m)^6+d^6) :
    ¬ m ∣ (2*d+2*m) - 2*(2*a+64*m) := by
  let X := 2*(2*a+64*m)
  let Y := 2*d+2*m
  change ¬ m ∣ Y-X
  rintro ⟨j, hj⟩
  obtain ⟨hlo,hup⟩ : X < Y ∧ Y < X+128*m := scaled_midpoints ha hd hm he
  have hY : Y=X+j*m := by rw [Nat.mul_comm j m]; omega
  have hjpos : 0 < j := by
    by_contra! h
    have hj0 : j = 0 := by omega
    rw [hj0, Nat.zero_mul, Nat.add_zero] at hY
    omega
  have hjs : j < 128 := by
    by_contra! hjge
    have := Nat.mul_le_mul_right m hjge
    omega
  have hom := scale_odd hm hoa hod he
  have h4 : 4 ∣ Y-X := by
    have hmo := Nat.odd_iff.mp hom
    have hdo := Nat.odd_iff.mp hod
    dsimp [X,Y]
    omega
  rw [hj] at h4
  have hc4 : Nat.Coprime 4 m := hom.coprime_two_left.pow_left 2
  have hj4 : 4 ∣ j := hc4.dvd_of_dvd_mul_left h4
  have hh := scaled_center_identity a d m hm he
  change 3*X^5+10*X^3*(128*m)^2+3*X*(128*m)^4 =
    3*Y^5+10*Y^3*(2*m)^2+3*Y*(2*m)^4 at hh
  rw [hY] at hh
  exact good_scale_projective hm (show 128*m < X by dsimp [X]; omega) hcop hjpos hjs hj4 hh

end A088677Scaled

namespace A088677Scaled

/-- Any surviving scale has a prime divisor congruent to one modulo five.
In particular the primes 3 and 5 may occur to arbitrary powers in a scale
excluded by this test. -/
theorem scale_needs_fifth_root_prime {a d m : ℕ} (ha : 0 < a) (hd : 0 < d) (hm : 0 < m)
    (hoa : Odd a) (hod : Odd d)
    (hg : Nat.gcd (Nat.gcd a (a+64*m)) (Nat.gcd d (d+2*m)) = 1)
    (he : a^6+(d+2*m)^6=(a+64*m)^6+d^6) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 5 = 1 := by
  by_contra! hn
  let X := 2*(2*a+64*m)
  let Y := 2*d+2*m
  have hodd := scale_odd hm hoa hod he
  obtain ⟨_, hu, hv⟩ := odd_scale_centers a d m hm hodd hg he
  have hXY : X < Y := (scaled_midpoints ha hd hm he).1
  have hdiv : m ∣ Y-X :=
    scale_dvd_center_gap hXY.le hu hv hn (weighted_center_gap a d m hm he)
  exact midpoint_separation_not_divisible ha hd hm hoa hod hu he hdiv

/-- The prime-scale exclusion also holds for small primes, including 3 and 5. -/
theorem all_prime_scales {a d p : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hoa : Odd a) (hod : Odd d) (hp : p.Prime) (hres : p%5 ≠ 1)
    (hg : Nat.gcd (Nat.gcd a (a+64*p)) (Nat.gcd d (d+2*p)) = 1) :
    a^6+(d+2*p)^6 ≠ (a+64*p)^6+d^6 := by
  intro he
  obtain ⟨s,hs,hsp,hs1⟩ := scale_needs_fifth_root_prime ha hd hp.pos hoa hod hg he
  have eq := (Nat.prime_dvd_prime_iff_eq hs hp).mp hsp
  exact hres (eq ▸ hs1)

end A088677Scaled

namespace A088677GapPrime

/-- At any prime dividing the common gap scale but coprime to six and both
gap factors, the ratio of the factors is a fifth power in the residue field. -/
theorem fifth_power_residue {a d s H K p : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hps : p ∣ s) (hp6 : ¬ p ∣ 6) (hpH : ¬ p ∣ H) (hpK : ¬ p ∣ K)
    (hg : Nat.gcd (Nat.gcd a (a+s*H)) (Nat.gcd d (d+s*K)) = 1)
    (he : a^6+(d+s*K)^6 = (a+s*H)^6+d^6) :
    ∃ w : ZMod p, w ≠ 0 ∧ w^5*(K : ZMod p) = H := by
  let _ : Fact p.Prime := ⟨hp⟩
  let F (x t : ℕ) := 6*x^5+15*x^4*t+20*x^3*t^2+15*x^2*t^3+6*x*t^4+t^5
  have expand (x t : ℕ) : (x+t)^6 = x^6+t*F x t := by dsimp [F]; ring
  rw [expand d (s*K), expand a (s*H)] at he
  have hc : (s*H)*F a (s*H) = (s*K)*F d (s*K) := by omega
  have hc' : H*F a (s*H) = K*F d (s*K) :=
    Nat.eq_of_mul_eq_mul_left hs (by simpa only [Nat.mul_assoc] using hc)
  have hs0 := (ZMod.natCast_eq_zero_iff s p).2 hps
  have hz6 : (6 : ZMod p) ≠ 0 := fun h => hp6 ((ZMod.natCast_eq_zero_iff 6 p).1 h)
  have nK : (K : ZMod p) ≠ 0 := fun h => hpK ((ZMod.natCast_eq_zero_iff K p).1 h)
  have nH : (H : ZMod p) ≠ 0 := fun h => hpH ((ZMod.natCast_eq_zero_iff H p).1 h)
  have hh := congrArg (fun n : ℕ => (n : ZMod p)) hc'
  dsimp [F] at hh
  push_cast at hh
  simp only [hs0, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_pow (by decide : 5 ≠ 0), add_zero] at hh
  have hz : (H : ZMod p)*(a : ZMod p)^5 = (K : ZMod p)*(d : ZMod p)^5 := by
    apply mul_left_cancel₀ hz6
    linear_combination hh
  have na : (a : ZMod p) ≠ 0 := by
    intro ha
    have hd : (d : ZMod p) = 0 := by simpa [ha, nK] using hz.symm
    have ha' := (ZMod.natCast_eq_zero_iff _ _).1 ha
    have hd' := (ZMod.natCast_eq_zero_iff _ _).1 hd
    have h := Nat.dvd_gcd (Nat.dvd_gcd ha' (dvd_add ha' (dvd_mul_of_dvd_left hps H)))
      (Nat.dvd_gcd hd' (dvd_add hd' (dvd_mul_of_dvd_left hps K)))
    rw [hg] at h
    exact hp.not_dvd_one h
  have nd : (d : ZMod p) ≠ 0 := by
    intro hd
    have ha : (a : ZMod p) = 0 := by simpa [hd, nH] using hz
    exact na ha
  refine ⟨(d : ZMod p)/(a : ZMod p), div_ne_zero nd na, ?_⟩
  rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 5 na)]
  simpa only [mul_comm] using hz.symm

end A088677GapPrime

namespace A088677Eleven

/-- The nonzero fifth powers modulo eleven are exactly 1 and -1. -/
theorem unit_gap_factors {a d s H K : ℕ} (hs : 0 < s) (hs11 : 11 ∣ s)
    (hH : ¬11 ∣ H) (hK : ¬11 ∣ K)
    (hg : Nat.gcd (Nat.gcd a (a+s*H)) (Nat.gcd d (d+s*K)) = 1)
    (he : a^6+(d+s*K)^6 = (a+s*H)^6+d^6) :
    H ≡ K [MOD 11] ∨ 11 ∣ H+K := by
  obtain ⟨w,hw,heq⟩ := A088677GapPrime.fifth_power_residue (by decide : Nat.Prime 11)
    hs hs11 (by decide) hH hK hg he
  have vals : ∀ x : ZMod 11, x ≠ 0 → x^5=1 ∨ x^5= -1 := by decide
  rcases vals w hw with h|h
  · left
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa [h] using heq.symm
  · right
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rw [← heq, h]
    simp

end A088677Eleven

namespace A088677Eleven

/-- In particular no primitive representation collision can have gaps
(44t,22t), for any positive t and regardless of base parity. -/
theorem double_gap_family {a d t : ℕ} (ht : 0 < t)
    (hg : Nat.gcd (Nat.gcd a (a+44*t)) (Nat.gcd d (d+22*t)) = 1) :
    a^6+(d+22*t)^6 ≠ (a+44*t)^6+d^6 := by
  intro he
  have hH : 22*t*2 = 44*t := by ring
  have hK : 22*t*1 = 22*t := by ring
  have hz := unit_gap_factors (a := a) (d := d) (s := 22*t) (H := 2) (K := 1)
    (by omega) (by exact ⟨2*t, by ring⟩) (by decide) (by decide)
    (by simpa only [hH,hK] using hg) (by simpa only [hH,hK] using he)
  exact (by decide : ¬ ((2:ℕ) ≡ 1 [MOD 11] ∨ 11 ∣ (2:ℕ)+1)) hz

end A088677Eleven

namespace OMA.R_oeis_a088677_R1_H1_R1

theorem fifth_ratio_bounds_nat (a d h k p q : ℕ)
    (ha : 0 < a) (hd : 0 < d) (hk : 0 < k) (hkh : k < h)
    (hp : 0 < p) (hpq : p < q) (hr : p^5*h = q^5*k)
    (he : a^6+(d+k)^6 = (a+h)^6+d^6) :
    2*a+h < q*h^2 ∧ q*(2*a+h) < p*(2*d+k) ∧ p*(2*d+k) < 2*q*(a+h) := by
  have hZ := A088677Arch.fifth_ratio_bounds a d h k p q
    (by exact_mod_cast ha) (by exact_mod_cast hd) (by exact_mod_cast hk)
    (by exact_mod_cast hkh) (by exact_mod_cast hp) (by exact_mod_cast hpq)
    (by exact_mod_cast hr) (by exact_mod_cast he)
  exact_mod_cast hZ

/-- The gaps 64 and 2 are excluded at every positive starting point with odd a. -/
theorem fixed_gaps_64_2 {a d : ℕ} (ha : 0 < a) (hao : Odd a) (hd : 0 < d) :
    a^6+(d+2)^6 ≠ (a+64)^6+d^6 := by
  intro he
  have hb := (fifth_ratio_bounds_nat a d 64 2 1 2 ha hd (by decide) (by decide)
    (by decide) (by decide) (by decide) he).1
  norm_num at hb
  exact A088677AllOdd.bounded_fixed_gaps hao (by omega) he

/-- For each fixed pair of gaps in a rational fifth-power ratio both midpoints
are bounded. For (64m,2m) there are further necessary restrictions on
the prime factors of the scale and the size of its divisors. -/
def H1 : Prop :=
  ∀ a d h k : ℕ, 0 < a → a+h < d → 0 < k → k+2 ≤ h →
    Nat.gcd (Nat.gcd a (a+h)) (Nat.gcd d (d+k)) = 1 →
    Odd a → Odd (a+h) → Odd d → Odd (d+k) →
    ∀ p q : ℕ, 0 < p → p < q → Nat.Coprime p q → p^5*h = q^5*k →
    2*a+h < q*h^2 → q*(2*a+h) < p*(2*d+k) → p*(2*d+k) < 2*q*(a+h) →
    (∀ m : ℕ, h=64*m → k=2*m →
      (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 5 = 1) ∧
      (∀ s : ℕ, s ∣ m → s.Coprime 6 → Nat.Coprime 5 (Nat.totient (s^2)) →
        s^2 < 32*m)) → a^6+(d+k)^6 ≠ (a+h)^6+d^6

/-- For other gap ratios impose the exact signed-gap profile at two
and three, and a fifth-power residue test at primes dividing both gaps. -/
def H2 : Prop :=
  ∀ a d h k : ℕ, 0 < a → a+h < d → 0 < k → k+2 ≤ h →
    Nat.gcd (Nat.gcd a (a+h)) (Nat.gcd d (d+k)) = 1 →
    Odd a → Odd (a+h) → Odd d → Odd (d+k) →
    (∀ p q : ℕ, 0 < p → p < q → Nat.Coprime p q → p^5*h ≠ q^5*k) →
    (∀ r : ℕ, (2:ℤ)^r ∣ (if 4 ∣ (h:ℤ) then (h:ℤ) else 2*(a:ℤ)+h) ↔
      (2:ℤ)^r ∣ (if 4 ∣ (k:ℤ) then (k:ℤ) else 2*(d:ℤ)+k)) →
    ((if 3 ∣ a then 1 else 0 : ℕ) + (if 3 ∣ d+k then 1 else 0) =
      (if 3 ∣ a+h then 1 else 0 : ℕ) + (if 3 ∣ d then 1 else 0)) →
    ((3 ∣ a ∨ 3 ∣ d+k) →
      let u := if 3 ∣ a then d+k else a
      let w := if 3 ∣ a+h then d else a+h
      u ≡ w [MOD 243] ∨ 243 ∣ u+w) →
    (∀ s H K p : ℕ, 0 < s → h=s*H → k=s*K → p.Prime → p ∣ s →
      ¬p ∣ 6 → ¬p ∣ H → ¬p ∣ K →
      ∃ w : ZMod p, w ≠ 0 ∧ w^5*(K : ZMod p) = (H : ZMod p)) →
    a^6+(d+k)^6 ≠ (a+h)^6+d^6

theorem main : H1 → H2 → OMA.R_oeis_a088677_R1.H1 := by
  intro hpow hother a c d b ha hac hcd hdb hg hgap hao hco hdo hbo he
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hac.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdb.le
  have hk : 0 < k := by omega
  have hd : 0 < d := by omega
  have hh : k+2 ≤ h := by omega
  have oa := Nat.odd_iff.mpr hao
  have oc := Nat.odd_iff.mpr hco
  have od := Nat.odd_iff.mpr hdo
  have ob := Nat.odd_iff.mpr hbo
  by_cases hr : ∃ p q : ℕ, 0 < p ∧ p < q ∧ Nat.Coprime p q ∧ p^5*h = q^5*k
  · obtain ⟨p,q,hp,hpq,hcop,hr⟩ := hr
    obtain ⟨hb,hl,hu⟩ := fifth_ratio_bounds_nat a d h k p q ha hd hk (by omega) hp hpq hr he
    refine hpow a d h k ha hcd hk hh hg oa oc od ob p q hp hpq hcop hr hb hl hu ?_ he
    intro m hscale kscale
    subst h
    subst k
    have hm : 0 < m := by omega
    exact ⟨A088677Scaled.scale_needs_fifth_root_prime ha hd hm oa od hg he,
      fun _ hs hs6 hf => A088677Scaled.scale_divisor_bound ha hd hm oa od hg hs hs6 hf he⟩
  · have signed (r : ℕ) :
        (2:ℤ)^r ∣ (if 4 ∣ (h:ℤ) then (h:ℤ) else 2*(a:ℤ)+h) ↔
        (2:ℤ)^r ∣ (if 4 ∣ (k:ℤ) then (k:ℤ) else 2*(d:ℤ)+k) := by
      have s := A088677AllOdd.signed_gap_profile
        (a := (a:ℤ)) (c := (a:ℤ)+h) (d := (d:ℤ)) (b := (d:ℤ)+k)
        (by exact_mod_cast oa) (by exact_mod_cast oc) (by exact_mod_cast od)
        (by exact_mod_cast ob) (by exact_mod_cast he) r
      simpa only [add_sub_cancel_left, show (a:ℤ)+h+a = 2*a+h by ring,
        show (d:ℤ)+k+d = 2*d+k by ring] using s
    obtain ⟨count, units⟩ := A088677Three.ternary_filter hg he
    refine hother a d h k ha hcd hk hh hg oa oc od ob
      (fun p q hp hpq hcop eq => hr ⟨p,q,hp,hpq,hcop,eq⟩) signed count units ?_ he
    intro s H K p hs hH kK hp hps hp6 hpH hpK
    subst h
    subst k
    exact A088677GapPrime.fifth_power_residue hp hs hps hp6 hpH hpK hg he

end OMA.R_oeis_a088677_R1_H1_R1
