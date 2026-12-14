import OMAReductions.R_oeis_a308394_R2

-- Reduction oeis-a308394.R2.H2.R1 of step oeis-a308394.R2.H2
-- Credit: @Eloitor

/-!
# Prime collisions in A308394

Eliminating h gives p^(r+1) + q = q^(s+1) + p. In the following
description, cube, quartic and quintic refer to the exponent s+1 of q.

* Let k be the order of p² modulo q. Then k divides r. Write r = k*n.
  The odd number p^k exceeds q and is congruent to ±1 modulo q.
  Growth gives n ≤ s. At equality the two-term binomial expansion
  in first_order leaves only the collision of value 2184.
* If r is even, p^r = (1+tq)² for a signed integer t. Writing the
  right power as z*q^4 gives an integer L = z*q² - p*t² satisfying
      (L² - 4pz) q² = 2L(q - 2p) - 1.
  For z = 1 the right side is too small. For z = q the extra input
  is that L² - 4pq has absolute value at least three, by reduction
  modulo eight. This removes every quartic and all quintics with r even.
* For cubes and quintics with r odd, reduction modulo 24 gives p ≥ 73.
  In both cases n must equal one. For cubes the two roots ±1 of
  X³ - X modulo p lift to a congruence modulo p⁴, forcing 10q ≥ p⁴.
  In particular the next possible exponent r+1 is at least fourteen.

The four remaining hypotheses concern cubes, quintics and the two
divisibility cases for s ≥ 5. Their statements use only p, q and
exponents. Each excludes a family of collisions.
-/

namespace OMA.R_oeis_a308394_R2_H2_R1

/- If r = k*s, put m = p^k. For m = jq ± 1 the first two terms
   of the binomial expansion modulo q² already force q ≤ psj + 1.
   The equation q^s = ph + 1 gives the opposite inequality, with
   one exceptional cube. Compare Mackenzie, Integers 18 (2018), A33. -/

lemma first_order {p q h : ℕ} {t : ℤ} {s u : ℕ} (hq : 0 < q) (hs : 2 ≤ u)
    (e : (1 + t*q)^s = (q:ℤ)*h + 1) (e' : q^u = p*h + 1) :
    (q:ℤ) ∣ (p:ℤ)*s*t + 1 := by
  obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub (t*q) (1:ℤ) s
  rw [e, one_pow, one_pow] at hw
  have hn : (q:ℤ) ≠ 0 := by positivity
  have hh : (h:ℤ) = s*t + q*t^2*w := by
    apply mul_left_cancel₀ hn
    linear_combination hw
  have hd : q ∣ p*h + 1 := e' ▸ dvd_pow_self q (by omega : u ≠ 0)
  obtain ⟨z, hz⟩ := hd
  refine ⟨(z:ℤ) - p*t^2*w, ?_⟩
  zify at hz
  linear_combination hz - (p:ℤ) * hh

lemma plus_bound {p q m h j s : ℕ} (hq : 0 < q) (hs : 2 ≤ s)
    (hm : m = j*q+1) (e : m^s = q*h+1) (e' : q^s = p*h+1) :
    q ≤ p*s*j+1 := by
  have ee : (1 + (j:ℤ)*q)^s = (q:ℤ)*h + 1 := by
    rw [add_comm]
    exact_mod_cast (hm ▸ e : (j*q+1)^s = q*h+1)
  have hd := first_order hq hs ee e'
  exact Nat.le_of_dvd (by positivity) (by exact_mod_cast hd)

lemma minus_bound {p q m h j s : ℕ} (hp : 2 < p) (hq : 0 < q) (hj : 2 ≤ j)
    (hs : 2 ≤ s) (hev : Even s) (hm : m+1 = j*q)
    (e : m^s = q*h+1) (e' : q^s = p*h+1) :
    q+1 ≤ p*s*j := by
  have ee : (1 + -(j:ℤ)*q)^s = (q:ℤ)*h + 1 := by
    have hh : 1 + -(j:ℤ)*q = -(m:ℤ) := by zify at hm; linarith
    rw [hh, hev.neg_pow]
    exact_mod_cast e
  have hd := (first_order hq hs ee e').neg_right
  have hlo : 1 < p*s*j := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 3 ≤ p by omega) hs) hj
    omega
  have hl : (0:ℤ) < -((p:ℤ)*s*(-(j:ℤ))+1) := by
    zify at hlo
    linarith
  have hb := Int.le_of_dvd hl hd
  zify
  linarith

lemma scale_lt {p q m h s a : ℕ} (hpq : p < q) (e : m^s = q*h+1)
    (e' : q^s = p*h+1) (ha : a*q^s ≤ m^s) : p*a < q := by
  by_contra! h
  have hh := Nat.mul_le_mul_right (q^s) h
  have ht := Nat.mul_le_mul_left p ha
  rw [e, e'] at ht
  rw [e'] at hh
  nlinarith only [hh, ht, hpq]

lemma plus_growth {j s : ℕ} (hj : 2 ≤ j) (hs : 2 ≤ s)
    (hex : s ≠ 2 ∨ j ≠ 2) : s*j+1 ≤ j^s := by
  by_cases h : s = 2
  · subst s
    have : 3 ≤ j := by omega
    nlinarith
  have hs' : 3 ≤ s := by omega
  clear hs hex h
  induction s, hs' using Nat.le_induction with
  | base =>
    have h2 := Nat.mul_le_mul_right j (show 4 ≤ j^2 by nlinarith)
    nlinarith
  | succ n hn ih =>
    rw [pow_succ]
    have h2 := Nat.mul_le_mul ih hj
    nlinarith [Nat.mul_le_mul_right j hn]

lemma minus_growth {m q j s : ℕ} (hq : 4 ≤ q) (hj : 2 ≤ j)
    (hm : m+1 = j*q) (hs : 2 ≤ s) (hev : Even s)
    (hex : s ≠ 2 ∨ j ≠ 2) : s*j*q^s ≤ m^s := by
  have h8 : 7*(j*q) ≤ 8*m := by
    have := Nat.mul_le_mul hj hq
    omega
  by_cases h : s = 2
  · subst s
    have hj3 : 3 ≤ j := by omega
    have h2 := Nat.pow_le_pow_left h8 2
    have h3 := Nat.mul_le_mul_right (j*q^2) hj3
    nlinarith only [h2, h3, Nat.zero_le (j*q^2)]
  have hs' : 4 ≤ s := by obtain ⟨k,hk⟩ := hev; omega
  clear h hex hev hs
  induction s, hs' using Nat.le_induction with
  | base =>
    have h4 := Nat.pow_le_pow_left h8 4
    have h3 := Nat.mul_le_mul_right (j*q^4) (Nat.pow_le_pow_left hj 3)
    nlinarith only [h4, h3, Nat.zero_le (j*q^4)]
  | succ n hn ih =>
    have hmq : 3*q ≤ 2*m := by
      have := Nat.mul_le_mul_right q hj
      omega
    have hstep : (n+1)*q ≤ n*m := by
      nlinarith [Nat.mul_le_mul_left n hmq, Nat.mul_le_mul_right q hn]
    rw [pow_succ, pow_succ]
    nlinarith only [Nat.mul_le_mul_right (j*q^n) hstep, Nat.mul_le_mul_right m ih]

lemma plus_case {p q m h j s : ℕ} (hp : 2 < p) (hpq : p < q) (hj : 2 ≤ j)
    (hs : 2 ≤ s) (hm : m = j*q+1) (hd : p ∣ m)
    (e : m^s = q*h+1) (e' : q^s = p*h+1) : p*q*h = 2184 := by
  have hb := plus_bound (by omega) hs hm e e'
  have hg : j^s*q^s ≤ m^s := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) s
  have hl := scale_lt hpq e e' hg
  by_cases hex : s ≠ 2 ∨ j ≠ 2
  · have := Nat.mul_le_mul_left p (plus_growth hj hs hex)
    nlinarith
  push Not at hex
  obtain ⟨rfl, rfl⟩ := hex
  have hq : q = 4*p+1 := by nlinarith
  have hd3 : p ∣ 3 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left p 8)).mpr
    rwa [show 8*p+3 = m by omega]
  have hp3 : p = 3 := by have := Nat.le_of_dvd (by decide : 0 < 3) hd3; omega
  subst p
  subst q
  norm_num at e' ⊢
  omega

lemma minus_case {p q m h j s : ℕ} (hp : 2 < p) (hpq : p < q) (hj : 2 ≤ j)
    (hs : 2 ≤ s) (hev : Even s) (hm : m+1 = j*q) (hd : p^2 ∣ m)
    (e : m^s = q*h+1) (e' : q^s = p*h+1) : False := by
  have hb := minus_bound hp (by omega) hj hs hev hm e e'
  by_cases hex : s ≠ 2 ∨ j ≠ 2
  · have hl := scale_lt hpq e e' (minus_growth (by omega) hj hm hs hev hex)
    nlinarith
  push Not at hex
  obtain ⟨rfl,rfl⟩ := hex
  have hh : h+4 = 4*q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    nlinarith [congrArg (fun x : ℕ => x^2) hm]
  have hq : q+1 = 4*p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q-1 by omega)
    zify [show 1 ≤ q by omega] at e' hh ⊢
    linear_combination e' + (p:ℤ)*hh
  have hd3 : p ∣ 3 := by
    have d := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
    apply (Nat.dvd_add_iff_right d).mpr
    rw [show m+3 = 8*p by omega]
    exact dvd_mul_left _ _
  have hp3 : p = 3 := by have := Nat.le_of_dvd (by decide : 0 < 3) hd3; omega
  rw [hp3, show m = 21 by omega] at hd
  norm_num at hd

lemma signs {p q m h s : ℕ} (hp : 2 < p) (hpq : p < q) (hq : q.Prime)
    (hs : 2 ≤ s) (hm : q < m) (hodd : Odd m) (hd : p^2 ∣ m)
    (e : m^s = q*h+1) (e' : q^s = p*h+1) (hsq : (m : ZMod q)^2 = 1) :
    p*q*h = 2184 := by
  let : Fact q.Prime := ⟨hq⟩
  rcases sq_eq_one_iff.mp hsq with hplus | hminus
  · have hdq : q ∣ m-1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ m)]
      simp [hplus]
    obtain ⟨j,hj⟩ := hdq
    have hmj : m = j*q+1 := by rw [mul_comm] at hj; omega
    have hj2 : 2 ≤ j := by
      have ho := hq.odd_of_ne_two (by omega)
      by_contra! h
      interval_cases j <;> simp only [zero_mul, one_mul] at hmj <;>
        simp only [Nat.odd_iff] at ho hodd <;> omega
    exact plus_case hp hpq hj2 hs hmj (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd) e e'
  · have hdq : q ∣ m+1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp [hminus]
    obtain ⟨j,hj⟩ := hdq
    rw [mul_comm] at hj
    have hj2 : 2 ≤ j := by
      by_contra! h
      interval_cases j <;> simp only [zero_mul, one_mul] at hj <;> omega
    have hev : Even s := by
      rcases Nat.even_or_odd s with hv | ho
      · exact hv
      have h1 : (m : ZMod q)^s = 1 := by
        rw [← Nat.cast_pow, e]
        simp
      rw [hminus, ho.neg_pow, one_pow] at h1
      have h2 : q ∣ 2 := by
        rw [← ZMod.natCast_eq_zero_iff]
        norm_num
        linear_combination -h1
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    exact (minus_case hp hpq hj2 hs hev hj hd e e').elim

lemma large_order {m q s h : ℕ} (hq : q.Prime) (hs : 2 ≤ s)
    (e : m^s = q*h+1) (hsq : (m : ZMod q)^2 ≠ 1) :
    2 < Nat.gcd s (q-1) := by
  let : Fact q.Prime := ⟨hq⟩
  have he : (m : ZMod q)^s = 1 := by rw [← Nat.cast_pow, e]; simp
  have hn : (m : ZMod q) ≠ 0 := by
    intro hm
    rw [hm, zero_pow (by omega : s ≠ 0)] at he
    exact zero_ne_one he
  have hdiv := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr he)
    (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hn))
  have hg := Nat.gcd_pos_of_pos_left (q-1) (by omega : 0 < s)
  by_contra! hle
  apply hsq
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply dvd_trans hdiv
  rcases (show Nat.gcd s (q-1) = 1 ∨ Nat.gcd s (q-1) = 2 by omega) with hh | hh
  · rw [hh]; decide
  · rw [hh]

/-- For any other collision the index of the first power congruent to
    either sign modulo q must exceed r/s. -/
lemma order_bound {p q r s h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 2 < p) (hpq : p < q) (hr : 0 < r) (hs : 2 ≤ s)
    (e : p^r = q*h+1) (e' : q^s = p*h+1) (hne : p*q*h ≠ 2184) :
    ∃ k n : ℕ, k = orderOf ((p : ZMod q)^2) ∧ r = k*n ∧
      0 < n ∧ n < s ∧ 2*k ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let k := orderOf ((p : ZMod q)^2)
  have he : (p : ZMod q)^r = 1 := by rw [← Nat.cast_pow, e]; simp
  have hn : (p : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hr.ne'] at he
    exact zero_ne_one he
  have hkr : k ∣ r := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
  have hk := Nat.pos_of_dvd_of_pos hkr hr
  have hkq : 2*k ∣ q-1 := by
    obtain ⟨a,ha⟩ := hq.odd_of_ne_two (by omega)
    rw [show q-1 = 2*a by omega]
    apply Nat.mul_dvd_mul_left
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [← pow_mul, ← show q-1 = 2*a by omega]
    exact ZMod.pow_card_sub_one_eq_one hn
  obtain ⟨n,hrn⟩ := hkr
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left (hrn ▸ hr : 0 < k*n)
  refine ⟨k,n,rfl,hrn,hn0,?_,hkq⟩
  have hsq : ((p^k : ℕ) : ZMod q)^2 = 1 := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
    exact pow_orderOf_eq_one _
  have hm : q < p^k := by
    have hm1 : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
    have ho : Odd (p^k) := (hp.odd_of_ne_two (by omega)).pow
    have hoq := hq.odd_of_ne_two (by omega)
    rcases sq_eq_one_iff.mp hsq with h1 | h2
    · have hd : q ∣ p^k-1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm1.le]
        simp [h1]
      have := Nat.le_of_dvd (by omega : 0 < p^k-1) hd
      omega
    · have hd : q ∣ p^k+1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        simp [h2]
      have := Nat.le_of_dvd (by omega : 0 < p^k+1) hd
      have hne' : q ≠ p^k := by
        intro hh
        rw [← hh] at hd
        have := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_iff_right (dvd_refl q)).mpr hd)
        omega
      simp only [Nat.odd_iff] at ho hoq
      omega
  rw [hrn, pow_mul] at e
  have hk2 : 2 ≤ k := by
    by_contra! h
    rw [show k = 1 by omega, pow_one] at hm
    omega
  by_contra! hsn
  rcases hsn.eq_or_lt with heq | hlt
  · rw [← heq] at e
    exact hne (signs hp3 hpq hq hs hm (hp.odd_of_ne_two (by omega)).pow
      (pow_dvd_pow p hk2) e e' hsq)
  · have hlo := (Nat.pow_le_pow_left hm.le (s+1)).trans
      (Nat.pow_le_pow_right (by omega : 0 < p^k) hlt)
    rw [e, pow_succ, e'] at hlo
    have hh : 0 < h := by
      have hh1 : 1 < q^s := one_lt_pow₀ hq.one_lt (by omega)
      nlinarith
    nlinarith [Nat.mul_le_mul_right (q*h) (show 2 ≤ p by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/reductions/oeis-a308324.R1.lean#L38-L69 (via LTS Wiki)
theorem power_gap {a b d : ℕ} (hba : b < a) (hd : 2 ≤ d) :
    b^d+a ≤ a^d := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have he : e ≠ 0 := by omega
  have hab := Nat.pow_le_pow_left hba.le e
  have ha : a ≤ a^e := Nat.le_self_pow he a
  calc
    b^(e+1)+a ≤ a^e*b + a^e := by
      rw [pow_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) ha
    _ = a^e*(b+1) := by ring
    _ ≤ a^e*a := Nat.mul_le_mul_left _ hba
    _ = a^(e+1) := (pow_succ _ _).symm

private theorem coprime_exponents {p q k l : ℕ} (hq : 0 < q) (hpq : q < p)
    (hk : 1 < k) (he : p^k = q^l + (p-q)) : Nat.Coprime k l := by
  by_contra hn
  change k.gcd l ≠ 1 at hn
  let d := k.gcd l
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left l (by omega)
  have hd : 2 ≤ d := by change 2 ≤ k.gcd l; dsimp [d] at hdpos; omega
  obtain ⟨u,hu⟩ : d ∣ k := Nat.gcd_dvd_left k l
  obtain ⟨v,hv⟩ : d ∣ l := Nat.gcd_dvd_right k l
  have hun : u ≠ 0 := by intro h; rw [h,Nat.mul_zero] at hu; omega
  have hpu : p ≤ p^u := Nat.le_self_pow hun p
  have he' : (p^u)^d = (q^v)^d + (p-q) := by
    simpa only [← pow_mul, Nat.mul_comm u d, Nat.mul_comm v d, ← hu, ← hv] using he
  have hvu : q^v < p^u := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h d
    omega
  have gap := power_gap hvu hd
  omega

lemma odd_cube_mod (x : ℕ) (ho : Odd x) : x^3 ≡ x [MOD 24] := by
  rw [Nat.ModEq, Nat.pow_mod]
  rw [Nat.odd_iff] at ho
  have hh : x%24%2 = 1 := by omega
  have hl := Nat.mod_lt x (by decide : 0 < 24)
  generalize x%24 = z at hh hl ⊢
  interval_cases z <;> first | decide | omega

lemma odd_power_mod {x : ℕ} (ho : Odd x) (t : ℕ) : x^(2*t+1) ≡ x [MOD 24] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add]
    apply (ih.mul_right (x^2)).trans
    rw [show x*x^2 = x^3 by ring]
    exact odd_cube_mod x ho

lemma even_power_mod {x : ℕ} (hx : x.Prime) (hx3 : 3 < x) (t : ℕ) :
    x^(2*t) ≡ 1 [MOD 24] := by
  have ho := hx.odd_of_ne_two (by omega)
  have hc : Nat.Coprime x 24 := hx.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 24) hd
    interval_cases x <;> contradiction)
  have he := odd_power_mod ho t
  rw [pow_succ] at he
  exact Nat.ModEq.cancel_right_of_coprime hc.symm (by simpa using he)

/-- A nonzero multiple of q² would have to be too small.
    The parity of the right hand side excludes zero. -/
lemma quartic_gap {p q L : ℤ} (hp : 2 < p) (hpq : p < q) (hq : 25 ≤ q)
    (he : (L^2 - 4*p)*q^2 = 2*L*(q-2*p)-1) : False := by
  have ha : |q-2*p| ≤ q-2 := by rw [abs_le]; omega
  have hL : 0 ≤ |L| := abs_nonneg _
  have hb : |L^2-4*p| * q^2 ≤ 2*|L| * (q-2)+1 := by
    rw [← abs_of_nonneg (sq_nonneg q), ← abs_mul, he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℤ) < 2 by decide), abs_one]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ha (by positivity)) _
  have hd : 1 ≤ |L^2-4*p| := by
    have hn : L^2 - 4*p ≠ 0 := by
      intro hz
      rw [hz, zero_mul, mul_assoc] at he
      omega
    have := abs_pos.mpr hn
    omega
  have hl : q < 2*|L| := by
    by_contra! h
    nlinarith only [hb, mul_le_mul_of_nonneg_right hd (sq_nonneg q),
      mul_le_mul_of_nonneg_right h (show 0 ≤ q-2 by omega), hq]
  have hbig : |L| < |L^2-4*p| := by
    apply lt_of_lt_of_le _ (le_abs_self _)
    have h13 : 13 ≤ |L| := by omega
    nlinarith only [sq_abs L, mul_le_mul_of_nonneg_right h13 hL, hl, hpq, hL]
  have hl1 : 1 ≤ |L| := by omega
  have hq2 : 2*(q-2)+2 ≤ q^2 := by nlinarith
  nlinarith only [hb, mul_le_mul_of_nonneg_right hbig.le (sq_nonneg q),
    mul_le_mul_of_nonneg_left hq2 hL, hl1]

lemma shifted_identity {p q t z : ℤ} (hq : 0 < q)
    (he : p*(1+t*q)^2 + q = z*q^4+p) :
    ∃ L : ℤ, (L^2 - 4*p*z)*q^2 = 2*L*(q-2*p)-1 := by
  let L := z*q^2-p*t^2
  have hL : L*q = 2*p*t+1 := by
    apply mul_left_cancel₀ hq.ne'
    dsimp [L]
    linear_combination -he
  refine ⟨L, ?_⟩
  have heq : L = z*q^2-p*t^2 := rfl
  linear_combination (L*q + 2*p*t - 1)*hL + 4*p*heq

lemma square_shift {p q r h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : Even r) (e : p^r = q*h+1) :
    ∃ t : ℤ, (p:ℤ)^r = (1 + t*q)^2 := by
  obtain ⟨k,hk⟩ := hr
  rw [show r = 2*k by omega] at e ⊢
  have hdiv : q ∣ (p^k-1)*(p^k+1) := by
    rw [mul_comm, ← Nat.sq_sub_sq, one_pow, ← pow_mul, mul_comm k, e]
    simp
  have hm : ∃ t : ℤ, (p:ℤ)^(2*k) = (1 + t*q)^2 := by
    rw [mul_comm 2, pow_mul]
    rcases hq.dvd_mul.mp hdiv with d | d
    · obtain ⟨t,ht⟩ := d
      have h1 := Nat.one_le_pow k p hp.pos
      zify [h1] at ht
      refine ⟨t, ?_⟩
      rw [show (p:ℤ)^k = 1 + (t:ℤ)*q by linarith]
    · obtain ⟨t,ht⟩ := d
      zify at ht
      refine ⟨-(t:ℤ), ?_⟩
      rw [show 1 + -(t:ℤ)*q = -(p:ℤ)^k by linarith, neg_sq]
  exact hm

lemma no_quartic {p q r h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 2 < p) (hpq : p < q) (e : p^r = q*h+1)
    (he : p^(r+1)+q = q^4+p) (hc : Nat.Coprime 4 (r+1)) : False := by
  have hr : Even r := by
    rcases Nat.even_or_odd r with heven | hodd
    · exact heven
    obtain ⟨t,ht⟩ := hodd
    have d := Nat.dvd_gcd (by decide : 2 ∣ 4) (show 2 ∣ r+1 from ⟨t+1, by omega⟩)
    rw [hc.gcd_eq_one] at d
    contradiction
  obtain ⟨t,ht⟩ := square_shift hp hq hr e
  obtain ⟨k,hk⟩ := hr
  rw [show r = 2*k by omega] at ht he
  have hq25 : 25 ≤ q := by
    have h1 := odd_power_mod (hp.odd_of_ne_two (by omega)) k
    have h2 := even_power_mod hq (by omega) 2
    change q^4 % 24 = 1 % 24 at h2
    change p^(2*k+1) % 24 = p % 24 at h1
    omega

  zify at he hp3 hpq hq25
  rw [pow_succ', ht] at he
  obtain ⟨L,hL⟩ := shifted_identity (z := 1) (by omega : (0:ℤ) < q) (by simpa using he : (p:ℤ)*(1+t*q)^2 + q = 1*(q:ℤ)^4+p)
  rw [mul_one] at hL
  exact quartic_gap hp3 hpq hq25 hL

lemma quintic_gap {p q L : ℤ} (hq : 5 ≤ q) (hp : 2 < p)
    (hrel : 4*p ≤ 3*q) (ho : Odd (p*q))
    (he : (L^2 - 4*p*q)*q^2 = 2*L*(q-2*p)-1) : False := by
  let D := L^2 - 4*p*q
  have hd : 3 ≤ |D| := by
    have hn : D ≠ 0 := by
      intro hz
      change D*q^2 = _ at he
      rw [hz, zero_mul, mul_assoc] at he
      omega
    have hs : L^2%8 = 0 ∨ L^2%8 = 1 ∨ L^2%8 = 4 := by
      rw [sq, Int.mul_emod]
      have h := Int.emod_nonneg L (by decide : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos L (by decide : (0:ℤ) < 8)
      generalize L % 8 = x at *
      interval_cases x <;> decide
    obtain ⟨u,hu⟩ := ho
    have hD : D = L^2 - 4*(p*q) := by dsimp [D]; ring
    rcases le_total 0 D with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hb : |D| * q^2 ≤ 2*|L| * |q-2*p| + 1 := by
    change D*q^2 = _ at he
    rw [← abs_of_nonneg (sq_nonneg q), ← abs_mul, he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℤ) < 2 by decide), abs_one]
  have ha : |q-2*p| ≤ q := by rw [abs_le]; omega
  have hL := abs_nonneg L
  have hb' : |D| * q^2 ≤ 2*|L| * q + 1 :=
    hb.trans (by gcongr)
  have hu : L^2 ≤ 4*p*q + |L| + 1 := by
    have h : |D| ≤ |L|+1 := by
      by_contra! h
      have hh : 2*q+1 ≤ q^2 := by nlinarith
      nlinarith only [hb', hL, hq, mul_le_mul_of_nonneg_right h.le (sq_nonneg q),
        mul_le_mul_of_nonneg_left hh (show 0 ≤ |L|+1 by omega)]
    have := le_abs_self D
    dsimp [D] at *
    omega
  have hlo := mul_le_mul_of_nonneg_right hd (sq_nonneg q)
  by_cases h : 4*p ≤ q
  · have hl : |L| ≤ q := by
      by_contra! hl
      have hprod := mul_nonneg (show 0 ≤ |L|-q-1 by omega) (show 0 ≤ |L|+q by omega)
      nlinarith only [hprod, hu, sq_abs L, hq, mul_le_mul_of_nonneg_right h (by omega : 0 ≤ q)]
    nlinarith only [hb', hlo, hq, mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ q)]
  · have hl : |L| ≤ 2*q := by
      by_contra! hl
      have hprod := mul_nonneg (show 0 ≤ |L|-2*q-1 by omega) (show 0 ≤ |L|+2*q by omega)
      nlinarith only [hprod, hu, sq_abs L, hq, mul_le_mul_of_nonneg_right hrel (by omega : 0 ≤ q)]
    have ha' : 2*|q-2*p| ≤ q := by
      rcases le_total 0 (q-2*p) with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_nonpos h0]; omega
    nlinarith only [hb, hlo, hq, mul_le_mul_of_nonneg_left ha' hL,
      mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ q)]

lemma no_even_quintic {p q r h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 2 < p) (hpq : p < q) (hr : 4 < r) (hev : Even r)
    (e : p^r = q*h+1) (he : p^(r+1)+q = q^5+p) : False := by
  have hoq := hq.odd_of_ne_two (by omega)
  have hq5 : 5 ≤ q := by obtain ⟨u,hu⟩ := hoq; omega
  have hopq := (hp.odd_of_ne_two (by omega)).mul hoq
  have ho : Odd ((p:ℤ)*q) := by exact_mod_cast hopq
  have hr6 : 6 ≤ r := by obtain ⟨u,hu⟩ := hev; omega
  have hrel : 4*p ≤ 3*q := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h.le 5
    have h7 : p^7 ≤ q^5 := by
      have := Nat.pow_le_pow_right hp.pos (show 7 ≤ r+1 by omega)
      omega
    have ht := Nat.mul_le_mul_right (p^5) (show 9 ≤ p^2 by nlinarith)
    nlinarith only [hh, h7, ht, pow_pos hp.pos 5]
  obtain ⟨t,ht⟩ := square_shift hp hq hev e
  zify at he hq5 hp3 hrel
  rw [pow_succ', ht, pow_succ' (q:ℤ) 4] at he
  obtain ⟨L,hL⟩ := shifted_identity (by omega) he
  exact quintic_gap hq5 hp3 hrel ho hL

/-- If the index n is three in the quintic case, then p^k ≡ 1 modulo q.
    The first-order bound gives q² < 4p^(k+1), hence q < 64p². -/
lemma no_index_three {p q k h : ℕ} (hp : 73 ≤ p) (hpq : p < q)
    (hk : k = orderOf ((p : ZMod q)^2)) (hk4 : 4 < k*3) (ho : Odd (k*3))
    (hc : Nat.Coprime 5 (k*3+1)) (e : p^(k*3) = q*h+1)
    (e' : q^4 = p*h+1) (he : p^(k*3+1)+q = q^5+p) : False := by
  have h15 : 15 ≤ k*3 := by
    obtain ⟨t,ht⟩ := ho
    have hne : k*3+1 ≠ 10 := by intro hh; rw [hh] at hc; contradiction
    omega
  have hs : ((p^k : ℕ) : ZMod q)^2 = 1 := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul, hk]
    exact pow_orderOf_eq_one _
  rw [pow_mul] at e
  have h1 : ((p^k : ℕ) : ZMod q)^3 = 1 := by rw [← Nat.cast_pow, e]; simp
  rw [pow_succ, hs, one_mul] at h1
  have hm : 1 < p^k := one_lt_pow₀ (by omega) (by omega)
  have hd : q ∣ p^k-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm.le]
    simp [h1]
  obtain ⟨j,hj⟩ := hd
  have hmj : p^k = j*q+1 := by rw [mul_comm] at hj; omega
  have ee : (1 + (j:ℤ)*q)^3 = (q:ℤ)*h + 1 := by
    rw [add_comm]
    exact_mod_cast (hmj ▸ e : (j*q+1)^3 = q*h+1)
  have hq : q ≤ p*3*j+1 := by
    apply Nat.le_of_dvd (by positivity)
    exact_mod_cast first_order (by omega) (by decide : 2 ≤ 4) ee e'
  have hj1 : 1 ≤ j := by
    by_contra! h
    rw [show j = 0 by omega, zero_mul] at hmj
    omega
  have hb : q^2 < 4*p*p^k := by
    rw [hmj]
    nlinarith only [Nat.mul_le_mul_right q hq, Nat.mul_le_mul_right q
      (Nat.mul_le_mul hp hj1), hp, hpq, Nat.zero_le q]
  have hq5 : p*(p^k)^3 < q^5 := by rw [pow_succ', pow_mul] at he; omega
  have hu : q < 64*p^2 := by
    suffices H : q*q^5 < 64*p^2*q^5 from Nat.lt_of_mul_lt_mul_right H
    nlinarith only [Nat.pow_le_pow_left hb.le 3, Nat.mul_lt_mul_of_pos_left hq5
      (show 0 < 64*p^2 by positivity)]
  have hh : q < p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
  have hpow := Nat.pow_le_pow_right (by omega : 0 < p) (show 15 ≤ k*3+1 by omega)
  nlinarith only [Nat.pow_le_pow_left hh.le 5, he, hpq, hpow]

/-- Lift the two nonzero roots of X³ - X + p modulo p to modulus p⁴.
    Squaring removes the choice of sign. -/
lemma cube_lift {p q h a : ℕ} (ha : 4 ≤ a) (e : p^a+q = q^3+p)
    (e' : q^2 = p*h+1) :
    (p:ℤ)^4 ∣ (8*(q:ℤ)+4*p+4*(p:ℤ)^3)^2 - (8-3*(p:ℤ)^2)^2 := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  let x : ZMod (p^4) := (q : ZMod (p^4))^2-1
  have hx : x^4 = 0 := by
    dsimp [x]
    rw [← Nat.cast_pow, e']
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← Nat.cast_pow,
      ZMod.natCast_eq_zero_iff, mul_pow]
    exact dvd_mul_right _ _
  have hp0 : (p : ZMod (p^4))^a = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p ha
  have hp1 : (p : ZMod (p^4)) = -(q : ZMod (p^4))*x := by
    have hh := congrArg (fun n : ℕ => (n : ZMod (p^4))) e
    push_cast at hh
    rw [hp0] at hh
    dsimp [x]
    linear_combination -hh
  rw [hp1]
  calc
    _ = x^4 * (-105 - 18*x + 39*x^2 + 48*x^3 + 48*x^4 + 16*x^5) := by
      dsimp [x]
      ring
    _ = 0 := by rw [hx, zero_mul]

lemma cube_bound {p q h a : ℕ} (hp : p.Prime) (hp73 : 73 ≤ p)
    (ha : 4 ≤ a) (e : p^a+q = q^3+p) (e' : q^2 = p*h+1) :
    p^4 ≤ 10*q := by
  let A : ℤ := 8*(q:ℤ)+4*p+4*(p:ℤ)^3
  let B : ℤ := 8-3*(p:ℤ)^2
  have hd : (p:ℤ)^4 ∣ (A+B)*(A-B) := by
    rw [← sq_sub_sq]
    exact cube_lift ha e e'
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hd' : (p:ℤ)^4 ∣ A-B ∨ (p:ℤ)^4 ∣ A+B := by
    by_cases h1 : (p:ℤ) ∣ A+B
    · right
      apply hpi.pow_dvd_of_dvd_mul_right 4 _ hd
      intro h2
      have h16 : (p:ℤ) ∣ 16 := by
        rw [show (16:ℤ) = A+B-(A-B)+(p:ℤ)*(6*p) by dsimp [B]; ring]
        exact dvd_add (dvd_sub h1 h2) (dvd_mul_right _ _)
      have := Int.le_of_dvd (by decide : (0:ℤ) < 16) h16
      omega
    · exact Or.inl (hpi.pow_dvd_of_dvd_mul_left 4 h1 hd)
  have hl : (p:ℤ)^4 ≤ A-B := by
    have hpz : (73:ℤ) ≤ p := by exact_mod_cast hp73
    have hb : B < 0 := by dsimp [B]; nlinarith
    have hab : 0 < A+B := by
      dsimp [A,B]
      nlinarith [mul_le_mul_of_nonneg_right hpz (sq_nonneg (p:ℤ))]
    rcases hd' with d | d
    · exact Int.le_of_dvd (by omega) d
    · have := Int.le_of_dvd hab d
      omega
  zify at hp73 ⊢
  dsimp [A,B] at hl
  nlinarith only [hl, hp73, mul_le_mul_of_nonneg_right hp73 (show 0 ≤ (p:ℤ)^3 by positivity),
    mul_le_mul_of_nonneg_right hp73 (sq_nonneg (p:ℤ)),
    mul_le_mul_of_nonneg_right hp73 (show 0 ≤ (p:ℤ) by positivity)]

lemma even_residue {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 2 < p) (hpq : p < q) (ha : Even a) (ha4 : 4 ≤ a)
    (he : p^a+q = q^(2*b+1)+p) : p%24 = 1 ∧ 73 ≤ p := by
  obtain ⟨k,hk⟩ := ha
  have hh := odd_power_mod (hq.odd_of_ne_two (by omega)) b
  change q^(2*b+1)%24 = q%24 at hh
  have h3 : 3 < p := by
    by_contra! h
    have h1 := (odd_power_mod (hp.odd_of_ne_two (by omega)) (k-1)).mul_right p
    rw [← pow_succ, show 2*(k-1)+1+1 = a by omega, show p*p = 9 by
      rw [show p = 3 by omega]] at h1
    change p^a%24 = 9%24 at h1
    omega
  have hr := even_power_mod hp h3 k
  rw [show 2*k = a by omega] at hr
  change p^a%24 = 1%24 at hr
  have hm : p%24 = 1 := by omega
  refine ⟨hm, ?_⟩
  have hn25 : p ≠ 25 := by intro h; rw [h] at hp; contradiction
  have hn49 : p ≠ 49 := by intro h; rw [h] at hp; contradiction
  omega

lemma cube_exponent {p q h r : ℕ} (hp : p.Prime) (hp73 : 73 ≤ p)
    (hr : 2 < r) (ho : Odd r) (hh : 1 < h) (e : p^r = q*h+1)
    (he : p^(r+1)+q = q^3+p) (e' : q^2 = p*h+1)
    (hc : Nat.Coprime 3 (r+1)) : 13 ≤ r := by
  have h10 : 10 < r+1 := by
    by_contra! h
    have hl := cube_bound hp hp73 (by omega) he e'
    have hq : q ≤ p^(r+1) := by
      apply le_trans _ (Nat.pow_le_pow_right hp.pos (Nat.le_succ r))
      rw [e]
      nlinarith
    have hu := Nat.pow_le_pow_right hp.pos h
    have hs : 2000 < p^2 := by nlinarith
    have ht := Nat.mul_lt_mul_of_pos_right hs (pow_pos hp.pos 10)
    nlinarith only [Nat.pow_le_pow_left hl 3, he, hq, hu, ht]
  have hn12 : r+1 ≠ 12 := by intro heq; rw [heq] at hc; contradiction
  obtain ⟨t,ht⟩ := ho
  omega

/-- Cubes against even powers. The prime q has to support the full
    order r of p², and the lift at p gives a fourth-power lower bound. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → 73 ≤ p → p%24 = 1 → p < q →
    13 ≤ r → Odd r → Nat.Coprime 3 (r+1) → p^4 ≤ 10*q →
    orderOf ((p : ZMod q)^2) = r → 2*r ∣ q-1 →
    p^(r+1)+q = q^3+p → False

/-- Quintics against even powers. The smaller prime is again one
    modulo 24, and p² must have order exactly r modulo q. -/
def H2 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → 73 ≤ p → p%24 = 1 → p < q →
    4 < r → Odd r → Nat.Coprime 5 (r+1) →
    orderOf ((p : ZMod q)^2) = r → 2*r ∣ q-1 →
    p^(r+1)+q = q^5+p → False

/-- When s divides r, only nontrivial roots of unity of order
    greater than two modulo q remain. -/
def H3 : Prop :=
  ∀ p q k s : ℕ, p.Prime → q.Prime → 2 < p → p < q → 2 ≤ k →
    5 ≤ s → 2 < Nat.gcd s (q-1) → ((p^k : ℕ) : ZMod q)^2 ≠ 1 →
    Nat.Coprime (s+1) (k*s+1) → p^(k*s+1)+q = q^(s+1)+p → False

/-- In the nondivisible case, write r = k*n using the first exponent
    k for which p^k is a sign modulo q. The quotient is strictly below s. -/
def H4 : Prop :=
  ∀ p q k n s : ℕ, p.Prime → q.Prime → 2 < p → p < q → 5 ≤ s →
    k = orderOf ((p : ZMod q)^2) → 2*k ∣ q-1 → 0 < n → n < s →
    s < k*n → ¬ s ∣ k*n → Nat.Coprime (s+1) (k*n+1) →
    p^(k*n+1)+q = q^(s+1)+p → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a308394_R2.H2 := by
  intro cube fifth roots other p q r s h hp hq hp3 hpq hh _ hr hs e e'
  have he : p^(r+1)+q = q^(s+1)+p := by
    rw [pow_succ', pow_succ' q, e, e']
    ring
  have hc := coprime_exponents (k := s+1) (l := r+1) hp.pos hpq (by omega) (by omega)
  have hsr : s < r := by
    by_contra! hle
    have hpow : p^(r+1) ≤ p^(s+1) := Nat.pow_le_pow_right hp.pos (by omega)
    have := power_gap hpq (show 2 ≤ s+1 by omega)
    omega
  by_contra hne
  obtain ⟨k,n,hk,hrn,hn,hns,hkq⟩ := order_bound hp hq hp3 hpq hr hs e e' hne
  by_cases hs2 : s = 2
  · subst s
    have hk' : r = k := by simpa [show n = 1 by omega] using hrn
    rw [← hk'] at hk hkq
    have ho : Odd r := by
      rcases Nat.even_or_odd r with hev | ho
      · obtain ⟨u,hu⟩ := hev
        have hpp : (p : ZMod q)^r = 1 := by rw [← Nat.cast_pow, e]; simp
        have hdiv : orderOf ((p : ZMod q)^2) ∣ u := by
          apply orderOf_dvd_iff_pow_eq_one.mpr
          rw [← pow_mul, two_mul, ← hu, hpp]
        rw [← hk] at hdiv
        have := Nat.le_of_dvd (by omega : 0 < u) hdiv
        omega
      · exact ho
    have hev : Even (r+1) := by obtain ⟨t,ht⟩ := ho; exact ⟨t+1, by omega⟩
    obtain ⟨h24,h73⟩ := even_residue (b := 1) hp hq hp3 hpq hev (by omega) he
    have hr13 := cube_exponent hp h73 hsr ho hh e he e' hc
    exact cube p q r hp hq h73 h24 hpq hr13 ho hc (cube_bound hp h73 (by omega) he e')
      hk.symm hkq he
  by_cases hs3 : s = 3
  · subst s
    exact no_quartic hp hq hp3 hpq e he hc
  by_cases hs4 : s = 4
  · subst s
    rcases Nat.even_or_odd r with hev | ho
    · exact no_even_quintic hp hq hp3 hpq hsr hev e he
    have hev : Even (r+1) := by obtain ⟨t,ht⟩ := ho; exact ⟨t+1, by omega⟩
    obtain ⟨h24,h73⟩ := even_residue (b := 2) hp hq hp3 hpq hev (by omega) he
    have hn1 : n = 1 := by
      by_contra hn1
      have hn2 : n ≠ 2 := by
        intro hn2
        rw [hn2] at hrn
        obtain ⟨t,ht⟩ := ho
        omega
      rw [show n = 3 by omega] at hrn
      rw [hrn] at hsr ho hc e he
      exact no_index_three h73 hpq hk hsr ho hc e e' he
    have hk' : r = k := by simpa [hn1] using hrn
    rw [← hk'] at hk hkq
    exact fifth p q r hp hq h73 h24 hpq hsr ho hc hk.symm hkq he
  by_cases hd : s ∣ r
  · obtain ⟨u,hu⟩ := hd
    rw [mul_comm] at hu
    have hu2 : 2 ≤ u := by
      by_contra! h
      have := Nat.mul_le_mul_right s (show u ≤ 1 by omega)
      omega
    rw [hu, pow_mul] at e
    rw [hu] at hc he
    have hm : q < p^u := by
      by_contra! hle
      have hpow := Nat.pow_le_pow_left hle s
      rw [e, e'] at hpow
      nlinarith
    have hsq : ((p^u : ℕ) : ZMod q)^2 ≠ 1 :=
      fun h1 => hne (signs hp3 hpq hq hs hm (hp.odd_of_ne_two (by omega)).pow
        (pow_dvd_pow p hu2) e e' h1)
    exact roots p q u s hp hq hp3 hpq hu2 (by omega) (large_order hq hs e hsq) hsq hc he
  · rw [hrn] at hsr hd hc he
    exact other p q k n s hp hq hp3 hpq (by omega) hk hkq hn hns hsr hd hc he

end OMA.R_oeis_a308394_R2_H2_R1
