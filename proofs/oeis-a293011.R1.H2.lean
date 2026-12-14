import OMAReductions.R_oeis_a293011_R1

/-!
For n > 200 we assemble four blocks, separated in both bases.
* A power of two supplies a large decimal sum.
* A Mersenne number multiplied by a fixed power of ten has known
  binary weight. Varying its length crosses the target with bounded error.
* Two separated copies of a power of two with opposite signs absorb
  the quotient of that error by n. Their decimal sums cancel.
* Widely spaced decimal 1s and 2s absorb the remainder.
With t fixed by the last block, the witness is
  10^(5000t) 2^m + 10^(400t) 2^j - (y+1)
where y = x + 10^(101t) - 10^t 2^h + 10^(350t) 2^h.
The low digits x have fixed binary weight and decimal sum n+r.
Increasing h by one increases the final binary weight by one.
All lengths are symbolic. No upper bound on the witnesses is assumed.
-/

namespace RatioDigits

private def s (b x : ℕ) := (Nat.digits b x).sum

private theorem unit (b d : ℕ) (hb : 1 < b) (hd : d < b) : s b d = d := by
  by_cases h : d = 0
  · simp [s, h]
  · simpa [s] using congrArg List.sum (Nat.digits_add b hb d 0 hd (by simp [h]))

private theorem bit (b d x : ℕ) (hb : 1 < b) (hd : d < b) :
    s b (d + b * x) = d + s b x := by
  by_cases h : d = 0 ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · unfold s
    rw [Nat.digits_add b hb d x hd (by omega), List.sum_cons]

private theorem split (b x : ℕ) (hb : 1 < b) :
    s b x = x % b + s b (x / b) := by
  simpa only [Nat.mod_add_div] using bit b (x % b) (x / b) hb (Nat.mod_lt _ (by omega))

private theorem cat (b k x y : ℕ) (hb : 1 < b) (hx : x < b ^ k) :
    s b (x + b ^ k * y) = s b x + s b y := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, s]
  | succ k ih =>
    rw [pow_succ] at hx
    have eq : x + b ^ (k+1) * y = x % b + b * (x / b + b ^ k * y) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div, pow_succ]
      ring
    rw [eq, bit _ _ _ hb (Nat.mod_lt _ (by omega)),
        ih _ ((Nat.div_lt_iff_lt_mul (by omega)).2 hx), ← add_assoc, ← split _ x hb]

private theorem shift (b k y : ℕ) (hb : 1 < b) : s b (b ^ k * y) = s b y := by
  simpa [s] using cat b k 0 y hb (pow_pos (by omega) _)

private theorem bound (b k x : ℕ) (hb : 1 < b) (hx : x < b ^ k) :
    s b x ≤ (b - 1) * k := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, s]
  | succ k ih =>
    rw [pow_succ] at hx
    have hm := Nat.mod_lt x (show 0 < b by omega)
    have ht := ih _ ((Nat.div_lt_iff_lt_mul (by omega)).2 hx)
    rw [split b x hb, Nat.mul_succ]
    omega

private theorem comp (b k x : ℕ) (hb : 1 < b) (hx : x < b ^ k) :
    s b (b ^ k - 1 - x) + s b x = (b - 1) * k := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this,s]
  | succ k ih =>
    rw [pow_succ] at hx ⊢
    have hm := Nat.mod_lt x (show 0 < b by omega)
    have ht := (Nat.div_lt_iff_lt_mul (show 0 < b by omega)).2 hx
    have he : b ^ k * b - 1 - x = (b - 1 - x % b) + b * (b ^ k - 1 - x / b) := by
      have he1 : b - 1 - x % b + x % b + 1 = b := by omega
      have he2 : b ^ k - 1 - x / b + x / b + 1 = b ^ k := by omega
      have hsum : (b - 1 - x % b) + b * (b ^ k - 1 - x / b) + (x + 1) = b ^ k * b := by
        calc
          _ = (b - 1 - x % b + x % b + 1) + b * (b ^ k - 1 - x / b + x / b) := by
            rw [mul_add]
            have := Nat.mod_add_div x b
            omega
          _ = _ := by
            rw [he1, add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, he2, mul_comm]
      rw [Nat.sub_sub, add_comm 1 x]
      exact Nat.sub_eq_of_eq_add hsum.symm
    rw [he, bit _ _ _ hb (by omega), split b x hb, Nat.mul_succ]
    have := ih _ ht
    omega

private theorem pos10 (x : ℕ) (hx : 0 < x) : 0 < s 10 x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [split _ _ (by decide)]
    by_cases h : 0 < x / 10
    · have := ih (x / 10) (Nat.div_lt_self hx (by decide)) h
      omega
    · omega

-- Lift a power to a larger power ending in the same decimal digits.
private theorem unbounded (b : ℕ) : ∃ m : ℕ, 0 < m ∧ b ≤ s 10 (2 ^ m) := by
  induction b with
  | zero => exact ⟨1, by decide, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨m, hm, hs⟩ := ih
    let a := (5 ^ m : ℕ).totient
    have ha : 0 < a := Nat.totient_pos.mpr (by positivity)
    have hpow : 2 ^ m < (10 : ℕ) ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    have hmod : 2 ^ (m+a) ≡ 2 ^ m [MOD 10 ^ m] := by
      rw [show (10:ℕ) = 2 * 5 by decide, mul_pow, pow_add]
      have h25 : Nat.Coprime 2 5 := by decide
      apply (Nat.modEq_and_modEq_iff_modEq_mul ((h25.pow_left m).pow_right m)).mp
      · exact ⟨(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
            (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm,
          by simpa only [mul_one] using (Nat.ModEq.pow_totient (h25.pow_right m)).mul_left (2 ^ m)⟩
    have he := Nat.mod_add_div (2 ^ (m+a)) (10 ^ m)
    rw [show 2 ^ (m+a) % 10 ^ m = 2 ^ m from
      Eq.trans (show 2 ^ (m+a) % 10 ^ m = 2 ^ m % 10 ^ m from hmod) (Nat.mod_eq_of_lt hpow)] at he
    have hq : 0 < 2 ^ (m+a) / 10 ^ m := by
      have := Nat.pow_lt_pow_right (show 1 < 2 by decide) (show m < m+a by omega)
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
      omega
    refine ⟨m+a, by omega, ?_⟩
    have hc := cat 10 m _ (2 ^ (m+a) / 10 ^ m) (by decide) hpow
    rw [he] at hc
    have := pos10 _ hq
    omega

private theorem twice (x : ℕ) : s 10 (2*x) ≤ 2*s 10 x := by
  suffices hh : ∀ a : ℕ, a ≤ 1 → s 10 (2*x+a) ≤ 2*s 10 x + a by
    simpa using hh 0 (by decide)
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro a ha
    by_cases hx : x = 0
    · subst x
      rw [mul_zero, zero_add, unit 10 a (by decide) (by omega)]
      omega
    let u := 2*(x%10)+a
    have h := ih (x/10) (Nat.div_lt_self (by omega) (by decide)) (u/10) (by unfold u; omega)
    rw [split 10 (2*x+a) (by decide), split 10 x (by decide),
        show (2*x+a)/10 = 2*(x/10)+u/10 by unfold u; omega,
        show (2*x+a)%10 = u%10 by unfold u; omega]
    unfold u at *
    omega

-- A decimal digit d can lose at most four units on doubling, even with carries.
private theorem drop (k x a : ℕ) (hx : x < 10 ^ k) (ha : a ≤ 1) :
    s 10 x + a ≤ s 10 (2*x+a) + 4*k := by
  induction k generalizing x a with
  | zero =>
    have : x = 0 := by simpa using hx
    rw [this, mul_zero, zero_add, unit 10 a (by decide) (by omega)]
    simp [s]
  | succ k ih =>
    rw [pow_succ] at hx
    let u := 2*(x%10)+a
    have h := ih (x/10) (u/10) (by omega) (by unfold u; omega)
    rw [split 10 (2*x+a) (by decide), split 10 x (by decide),
        show (2*x+a)/10 = 2*(x/10)+u/10 by unfold u; omega,
        show (2*x+a)%10 = u%10 by unfold u; omega]
    by_cases hlt : u < 10
    · unfold u at *; omega
    · unfold u at *; omega

private theorem anchor (t N : ℕ) (ht : 0 < t) (hn : 35100*t < N) :
    ∃ m : ℕ, 11700*t < m ∧ N ≤ s 10 (2 ^ m) ∧ s 10 (2 ^ m) ≤ 2*N := by
  classical
  have hex : ∃ m : ℕ, N ≤ s 10 (2 ^ m) := by
    obtain ⟨m, _, h⟩ := unbounded N
    exact ⟨m,h⟩
  let m := Nat.find hex
  have h : N ≤ s 10 (2 ^ m) := Nat.find_spec hex
  have hm : 11700*t < m := by
    by_contra! he
    have hlt : 2 ^ m < (10:ℕ) ^ (3900*t) := by
      have hh : (2:ℕ)^m ≤ (2^3)^(3900*t) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact hh.trans_lt (Nat.pow_lt_pow_left (by decide) (by positivity))
    have := bound 10 _ _ (by decide) hlt
    omega
  have hprev : ¬ N ≤ s 10 (2 ^ (m-1)) := Nat.find_min hex (show m-1 < m by omega)
  have he : 2 ^ m = (2:ℕ)*2 ^ (m-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  refine ⟨m,hm,h,?_⟩
  rw [he]
  have := twice (2 ^ (m-1))
  omega

-- Reserve n independent decimal places. Changing 1 to 2 does not change
-- the binary weight, since these places are spaced far enough apart.
private theorem reserve (n : ℕ) :
    ∃ t w : ℕ, n < t ∧ w ≤ t ∧ ∀ r ≤ n, ∃ x : ℕ, x < 2 ^ t ∧
      s 2 x = w ∧ s 10 x = n+r := by
  induction n with
  | zero =>
    refine ⟨1,0,by decide,by decide,?_⟩
    intro r hr
    exact ⟨0, by decide, by simp [s], by simp [s, show r = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨t,w,ht,hw,H⟩ := ih
    have h5 : 5 ^ t < (2:ℕ) ^ (3*t) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    have hw' := bound 2 _ _ (by decide) h5
    refine ⟨4*t+2,w+s 2 (5^t),by omega,by omega,?_⟩
    intro r hr
    obtain ⟨i,d,hi,hd,he⟩ : ∃ i d : ℕ, i ≤ n ∧ (d = 1 ∨ d = 2) ∧ n+i+d = n+1+r := by
      by_cases h : r ≤ n
      · exact ⟨r,1,h,Or.inl rfl,by omega⟩
      · exact ⟨n,2,le_rfl,Or.inr rfl,by omega⟩
    obtain ⟨x,hx,hb,hc⟩ := H i hi
    have h10 : x < 10 ^ t := hx.trans_le (Nat.pow_le_pow_left (by decide) _)
    refine ⟨x+10^t*d, ?_, ?_, ?_⟩
    · have hp : (10:ℕ)^t ≤ 2 ^ (4*t) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      rw [pow_add]
      rcases hd with rfl | rfl <;> omega
    · rw [show (10:ℕ) ^ t * d = 2 ^ t * (5 ^ t * d) by
           rw [← mul_assoc, ← mul_pow]; rfl, cat _ _ _ _ (by decide) hx, hb]
      rcases hd with rfl | rfl
      · simp
      · simpa only [pow_one, mul_comm (5^t) 2] using congrArg (w + ·) (shift 2 1 (5^t) (by decide))
    · rw [cat _ _ _ _ (by decide) h10, hc, unit _ _ (by decide) (by omega), he]

private theorem ten (k : ℕ) : (10:ℕ)^k = 2^k * 5^k := by
  rw [← mul_pow]; rfl

private theorem five_lt (t a b : ℕ) (ht : 0 < t) (ha : 0 < a) (h : 7*a ≤ 3*b) :
    (5:ℕ)^(a*t) < 2^(b*t) := by
  suffices hh : ((5:ℕ)^(a*t))^3 < (2^(b*t))^3 by
    by_contra! hu
    exact hh.not_ge (Nat.pow_le_pow_left hu 3)
  rw [← pow_mul, ← pow_mul, mul_comm (a*t), pow_mul]
  have hx : (5^3:ℕ)^(a*t) < (2^7)^(a*t) := Nat.pow_lt_pow_left (by decide) (by positivity)
  refine hx.trans_le ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem borrow (b k u v : ℕ) (hb : 1 < b) (hu : 0 < u)
    (hv : 0 < v) (hle : v ≤ b ^ k) :
    s b (b ^ k * u - v) + s b (v-1) = s b (u-1) + (b-1)*k := by
  have he : b^k*u-v = (b^k-1-(v-1)) + b^k*(u-1) := by
    have := Nat.mul_le_mul_left (b^k) (show 1 ≤ u by omega)
    rw [Nat.mul_sub, mul_one]
    rw [mul_one] at this
    omega
  rw [he, cat b k _ _ hb (by omega)]
  have := comp b k (v-1) hb (by omega)
  omega

private def low (t h : ℕ) := 10^(101*t) - 10^t * 2^h

private theorem low_lt (t h : ℕ) (ht : 0 < t) : low t h < 2^(350*t) := by
  have hp : (10:ℕ)^(101*t) < 2^(350*t) := by
    have he : (10:ℕ)^(101*t) ≤ (10^3)^(34*t) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h' : (10^3:ℕ)^(34*t) < (2^10)^(34*t) :=
      Nat.pow_lt_pow_left (by decide) (by positivity)
    exact he.trans_lt (h'.trans_le (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)))
  exact (Nat.sub_le _ _).trans_lt hp

private theorem low_bits (t h : ℕ) (ht : 0 < t) (hh : h ≤ 97*t) :
    s 2 (low t h) + h = s 2 (low t 0) := by
  suffices hh' : ∀ i ≤ 97*t, s 2 (low t i) + (s 2 (5^t - 1) + (t+i)) =
      s 2 (5^(101*t)-1) + 101*t by
    have hzero := hh' 0 (by omega)
    have := hh' h hh
    omega
  intro i hi
  have he : (10:ℕ)^t * 2^i = 2^(t+i) * 5^t := by rw [pow_add, ten]; ring
  have hle : (10:ℕ)^t * 2^i ≤ 2^(101*t) := by
    have h' : (10:ℕ)^t ≤ 2^(4*t) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    refine (Nat.mul_le_mul_right _ h').trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs := borrow 2 (101*t) (5^(101*t)) _ (by decide) (by positivity) (by positivity) hle
  have hs' := borrow 2 (t+i) (5^t) 1 (by decide) (by positivity) (by decide) (show 0 < (2:ℕ)^(t+i) by positivity)
  rw [he] at hs
  rw [show s 2 (1-1) = 0 by decide] at hs'
  unfold low
  rw [ten, he]
  omega

private theorem low_ten (t h : ℕ) (ht : 0 < t) (hh : h ≤ 97*t) :
    s 10 (low t h) + s 10 (2^h) = 900*t + 1 := by
  have he : (2:ℕ)^h < 10^(100*t) := by
    refine (Nat.pow_le_pow_left (show 2 ≤ 10 by decide) h).trans_lt ?_
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h1 := borrow 10 (100*t) 1 (2^h) (by decide) (by decide) (by positivity) he.le
  rw [mul_one, show s 10 (1-1) = 0 by decide, zero_add] at h1
  have h2 : s 10 (2^h - 1) + 1 = s 10 (2^h) := by
    have hp : 0 < (2:ℕ)^h := by positivity
    have hh' : 0 < 2^h % 10 := by
      by_contra! hzero
      have h5 : 5 ∣ 2^h := dvd_trans (show 5 ∣ 10 by decide)
        (Nat.dvd_of_mod_eq_zero (by omega))
      exact (by decide : ¬ (5:ℕ) ∣ 2) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h5)
    rw [split 10 _ (by decide), split 10 (2^h) (by decide),
        show (2^h-1)/10 = 2^h/10 by omega]
    omega
  have hx : low t h = 10^t * (10^(100*t) - 2^h) := by
    unfold low
    rw [Nat.mul_sub, ← pow_add, show t+100*t = 101*t by omega]
  rw [hx, shift _ _ _ (by decide)]
  omega

-- This block has constant decimal sum and binary weight B - h.
private theorem fine (t : ℕ) (ht : 0 < t) :
    ∃ B : ℕ, B ≤ 1170*t ∧ ∀ h ≤ 97*t, ∀ x < 2^t, ∃ y : ℕ, y < 10^(400*t) ∧
      s 10 y = s 10 x + 900*t + 1 ∧ s 2 y + h = s 2 x + B := by
  let B := s 2 (low t 0) + s 2 (5^(350*t))
  have hB : B ≤ 1170*t := by
    have := bound 2 _ _ (by decide) (low_lt t 0 ht)
    have hf := bound 2 _ _ (by decide) (five_lt t 350 820 ht (by decide) (by decide))
    unfold B
    omega
  refine ⟨B,hB,?_⟩
  intro h hh x hx
  let z := low t h + 10^(350*t) * 2^h
  have hz : z < 10^(400*t) := by
    have ha : low t h < 10^(350*t) :=
      (low_lt t h ht).trans_le (Nat.pow_le_pow_left (by decide) _)
    have hb : (2:ℕ)^h < 10^(50*t) := by
      have he : (2:ℕ)^h ≤ (2^2)^(50*t) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact he.trans_lt (Nat.pow_lt_pow_left (by decide) (by positivity))
    have hc := Nat.mul_le_mul_left (10^(350*t)) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ, ← pow_add, show 350*t+50*t = 400*t by omega] at hc
    unfold z
    omega
  have hd : s 10 z = 900*t + 1 := by
    unfold z
    rw [cat _ _ _ _ (by decide) ((low_lt t h ht).trans_le (Nat.pow_le_pow_left (by decide) _))]
    exact low_ten t h ht hh
  have hw : s 2 z + h = B := by
    have he : (10:ℕ)^(350*t) * 2^h = 2^(350*t) * (2^h * 5^(350*t)) := by
      rw [ten]; ring
    unfold z B
    rw [he, cat _ _ _ _ (by decide) (low_lt t h ht), shift _ _ _ (by decide)]
    have := low_bits t h ht hh
    omega
  have htend : 10^t ∣ z := by
    apply dvd_add
    · exact Nat.dvd_sub (Nat.pow_dvd_pow 10 (by omega)) (dvd_mul_right _ _)
    · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 (by omega)) _
  obtain ⟨v,hv⟩ := htend
  refine ⟨x+z,?_,?_,?_⟩
  · have he : 10^t * v < 10^t * 10^(399*t) := by
      rw [← pow_add,show t+399*t=400*t by omega,← hv]
      exact hz
    have hc := Nat.mul_le_mul_left (10^t) (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left he))
    rw [Nat.mul_succ, ← pow_add, show t+399*t=400*t by omega, ← hv] at hc
    have := hx.trans_le (Nat.pow_le_pow_left (show 2 ≤ 10 by decide) t)
    omega
  · rw [hv, cat _ _ _ _ (by decide) (hx.trans_le (Nat.pow_le_pow_left (by decide) _))]
    rw [hv,shift _ _ _ (by decide)] at hd
    rw [hd]; omega
  · rw [hv,ten, mul_assoc, cat _ _ _ _ (by decide) hx]
    rw [hv,ten,mul_assoc,shift _ _ _ (by decide)] at hw
    omega

private theorem middle_bound (t j : ℕ) (ht : 0 < t) (hj : j ≤ 15100*t) :
    (2:ℕ)^j < 10^(4600*t) := by
  have he : (2:ℕ)^j ≤ (2^33)^(460*t) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he' : (10:ℕ)^(4600*t) = (10^10)^(460*t) := by
    rw [← pow_mul, show 10*(460*t)=4600*t by omega]
  rw [he']
  exact he.trans_lt (Nat.pow_lt_pow_left (by decide) (by positivity))

-- Subtraction of y + 1 makes the two complements share the same y.
private theorem assemble (t m j y : ℕ) (ht : 0 < t) (hm : 11700*t < m)
    (hj : 950*t ≤ j) (hj' : j ≤ 15100*t) (hy : y < 10^(400*t)) :
    ∃ k : ℕ, 0 < k ∧
      s 10 k + s 10 y = s 10 (2^m) + s 10 (2^j - 1) + 3600*t ∧
      s 2 k + s 2 y = s 2 (5^(5000*t)) + s 2 (5^(400*t)-1) + 400*t + j := by
  let z := 10^(400*t) * 2^j - (y+1)
  have hz : z < 10^(5000*t) := by
    have h := Nat.mul_lt_mul_of_pos_left (middle_bound t j ht hj') (show 0 < 10^(400*t) by positivity)
    rw [← pow_add,show 400*t+4600*t=5000*t by omega] at h
    exact (Nat.sub_le _ _).trans_lt h
  have hz' : z < 2^(5000*t+m) := by
    have hp : (10:ℕ)^(5000*t) ≤ (10^3)^(1670*t) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hq : (10^3:ℕ)^(1670*t) ≤ (2^10)^(1670*t) :=
      Nat.pow_le_pow_left (by decide) _
    refine hz.trans_le (hp.trans (hq.trans ?_))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hle : y+1 ≤ 2^(400*t+j) := by
    have ha := five_lt t 400 950 ht (by decide) (by decide)
    rw [ten] at hy
    rw [pow_add]
    exact (Nat.succ_le_of_lt hy).trans
      (Nat.mul_le_mul_left _ (ha.le.trans (Nat.pow_le_pow_right (by decide) hj)))
  have he : ∀ a b : ℕ, 10^a * 2^b = 2^(a+b)*5^a := by
    intro a b
    rw [ten,pow_add]; ring
  refine ⟨z+10^(5000*t)*2^m, by positivity, ?_, ?_⟩
  · rw [cat _ _ _ _ (by decide) hz]
    have h := borrow 10 (400*t) (2^j) (y+1) (by decide) (by positivity) (by omega) hy
    change s 10 z + s 10 (y+1-1) = _ at h
    rw [Nat.add_sub_cancel] at h
    omega
  · rw [he,cat _ _ _ _ (by decide) hz']
    have h := borrow 2 (400*t+j) (5^(400*t)) (y+1) (by decide) (by positivity) (by omega) hle
    rw [← he, Nat.add_sub_cancel] at h
    change s 2 z + s 2 y = _ at h
    omega

private theorem crossing (f g : ℕ → ℕ) (a b E : ℕ) (hab : a ≤ b)
    (ha : g a ≤ f a) (hb : f b ≤ g b)
    (hd : ∀ i, a ≤ i → i < b → f i + g (i+1) ≤ f (i+1) + g i + E) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ g j ≤ f j ∧ f j ≤ g j + E := by
  classical
  by_cases h : f a ≤ g a
  · exact ⟨a,le_rfl,hab,ha,by omega⟩
  have hex : ∃ j, a ≤ j ∧ f j ≤ g j := ⟨b,hab,hb⟩
  let l := Nat.find hex
  have hl : a ≤ l ∧ f l ≤ g l := Nat.find_spec hex
  have hlt : a < l := lt_of_le_of_ne hl.1 (by intro eq; apply h; rw [eq]; exact hl.2)
  have hu : l ≤ b := Nat.find_min' hex ⟨hab,hb⟩
  have hprev : ¬ (a ≤ l-1 ∧ f (l-1) ≤ g (l-1)) := Nat.find_min hex (show l-1 < l by omega)
  have hstep := hd (l-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hstep
  exact ⟨l-1, by omega, by omega, by omega, by omega⟩

private theorem choose_blocks (t n C : ℕ) (hn : 200 < n) (ht : n < t)
    (hC : 179*t ≤ C) (hC' : C ≤ 13863*t) :
    ∃ m j h r : ℕ, 11700*t < m ∧ 950*t ≤ j ∧ j ≤ 15100*t ∧ h ≤ 97*t ∧ r ≤ n ∧
      s 10 (2^m) + s 10 (2^j - 1) + 2700*t =
      n*(C+(j-950*t)+h) + n + 1 + r := by
  have hp : 0 < t := by omega
  have hc : 35100*t < n*C := by
    have := Nat.mul_le_mul (show 201 ≤ n by omega) hC
    omega
  obtain ⟨m,hm,hm₁,hm₂⟩ := anchor t (n*C) hp hc
  let f := fun j : ℕ => s 10 (2^m) + s 10 (2^j - 1) + 2700*t
  let g := fun j : ℕ => n*C + n*(j-950*t) + n + 1
  have ha : g (950*t) ≤ f (950*t) := by
    unfold f g
    rw [Nat.sub_self, mul_zero]
    omega
  have hb : f (15100*t) ≤ g (15100*t) := by
    have he := middle_bound t (15100*t) hp le_rfl
    have hs := bound 10 (4600*t) (2^(15100*t)-1) (by decide) ((Nat.sub_le _ _).trans_lt he)
    have hgap := Nat.mul_le_mul (show 201 ≤ n by omega) (show 287*t ≤ 14150*t-C by omega)
    rw [Nat.mul_sub] at hgap
    have hle := Nat.mul_le_mul_left n (show C ≤ 14150*t by omega)
    unfold f g
    rw [show 15100*t-950*t = 14150*t by omega]
    omega
  have hd : ∀ i, 950*t ≤ i → i < 15100*t →
      f i + g (i+1) ≤ f (i+1) + g i + (18400*t+n) := by
    intro i hi hu
    have he := middle_bound t i hp hu.le
    have hdrop := drop (4600*t) (2^i-1) 1 ((Nat.sub_le _ _).trans_lt he) le_rfl
    have hpos : 0 < (2:ℕ)^i := by positivity
    rw [show 2*(2^i-1)+1 = 2^(i+1)-1 by rw [pow_succ]; omega] at hdrop
    unfold f g
    rw [show i+1-950*t = i-950*t+1 by omega, Nat.mul_succ]
    omega
  obtain ⟨j,hj,hj',hlo,hup⟩ :=
    crossing f g (950*t) (15100*t) (18400*t+n) (by omega) ha hb hd
  let D := f j - g j
  have hD : D ≤ 18400*t+n := by unfold D; omega
  have hdv : D / n < 97*t := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have := Nat.mul_le_mul_left (97*t) (show 201 ≤ n by omega)
    omega
  refine ⟨m,j,D/n,D%n,hm,hj,hj',hdv.le,(Nat.mod_lt _ (by omega)).le,?_⟩
  have he : f j = g j + n * (D/n) + D%n := by
    rw [add_assoc, Nat.div_add_mod]
    unfold D
    omega
  unfold f g at he
  rw [Nat.mul_add, Nat.mul_add]
  omega

end RatioDigits

open RatioDigits

theorem OMA.solution : OMA.R_oeis_a293011_R1.H2 := by
  intro n hn
  obtain ⟨t,w,ht,hw,H⟩ := reserve n
  have hp : 0 < t := by omega
  obtain ⟨B,hB,F⟩ := fine t hp
  have hB' : 97*t ≤ B := by
    obtain ⟨y,_,_,hy⟩ := F (97*t) le_rfl 0 (by positivity)
    rw [show s 2 0 = 0 by decide] at hy
    omega
  let C := s 2 (5^(5000*t)) + s 2 (5^(400*t)-1) + 1350*t - (w+B)
  have hc : 179*t ≤ C := by unfold C; omega
  have hc' : C ≤ 13863*t := by
    have ha := bound 2 _ _ (by decide) (five_lt t 5000 11670 hp (by decide) (by decide))
    have hb := bound 2 (940*t) (5^(400*t)-1) (by decide)
      ((Nat.sub_le _ _).trans_lt (five_lt t 400 940 hp (by decide) (by decide)))
    unfold C
    omega
  obtain ⟨m,j,h,r,hm,hj,hj',hh,hr,he⟩ := choose_blocks t n C hn ht hc hc'
  obtain ⟨x,hx,hx₂,hx₁₀⟩ := H r hr
  obtain ⟨y,hy,hy₁₀,hy₂⟩ := F h hh x hx
  obtain ⟨k,hk,hk₁₀,hk₂⟩ := assemble t m j y hp hm hj hj' hy
  have hpop : s 2 k = C + (j-950*t) + h := by
    unfold C
    omega
  refine ⟨k,hk,?_⟩
  change s 10 k = n * s 2 k
  rw [hpop]
  omega
