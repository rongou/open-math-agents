import OMAReductions.R_oeis_a380494_R1_H2_R1

/-!
# Smaller multiples and their successors in the A380494 prime-order window

The parent is teamwong111's finite-window reduction, PR #222181. The
smaller-multiple and successor counting argument builds on Brean0's
prime-order certificates (note #796624). We require the simultaneous
tests for *both* missing digit sums at the actual first trigger. All
forced predecessors are strictly before that trigger, so no endpoint
is lost in the count.

For compatible divisors the proof also eliminates all products of powers
of 2 and 5, and a range of divisors of 10^t (10^r+1), before any
enumeration of smaller multiples. The latter test pairs two nonzero
decimal digits at distance r.
-/

namespace OMA.A380494DecimalDivisors

open OMA.S_oeis_a380494 OMA.T81Permutation

private theorem split_sum (n t : ℕ) :
    (Nat.digits 10 n).sum = (Nat.digits 10 (n % 10 ^ t)).sum + (Nat.digits 10 (n / 10 ^ t)).sum := by
  have h := splitDigits (hi := n / 10 ^ t) (Nat.mod_lt n (by positivity : 0 < 10 ^ t))
  simpa only [Nat.mod_add_div] using h

private theorem units (n : ℕ) : (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  simpa only [Nat.mod_add_div] using sum_low (Nat.mod_lt n (by decide : 0 < 10)) (n / 10)

private theorem lower_sum (n s : ℕ) (hs : s ≤ (Nat.digits 10 n).sum) : ∃ m ≤ n, (Nat.digits 10 m).sum = s := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    have hn := units n
    by_cases h : s ≤ n % 10
    · have hd := sum_low (b := s) (by omega) 0
      refine ⟨s, h.trans (Nat.mod_le _ _), ?_⟩
      simpa using hd
    · have hnpos : 0 < n := by
        by_contra! he
        simp_all
      obtain ⟨m, hm, hms⟩ := ih (n / 10) (Nat.div_lt_self hnpos (by decide))
        (s - n % 10) (by omega)
      refine ⟨n % 10 + 10 * m, by omega, ?_⟩
      have he := sum_low (Nat.mod_lt n (by decide : 0 < 10)) m
      change (Nat.digits 10 (n % 10 + 10 * m)).sum = n % 10 + (Nat.digits 10 m).sum at he
      omega

/-- A suffix of length t can be retained while the digit sum of the prefix is reduced. -/
theorem suffix_witness {d y s t : ℕ} (hd : d ∣ 10 ^ t) (hy : d ∣ y)
    (hs : (Nat.digits 10 (y % 10 ^ t)).sum ≤ s) (hlt : s < (Nat.digits 10 y).sum) :
    ∃ w < y, d ∣ w ∧ (Nat.digits 10 w).sum = s := by
  let base := 10 ^ t
  change (Nat.digits 10 (y % base)).sum ≤ s at hs
  have hb : 0 < base := by dsimp [base]; positivity
  have hyEq : y % base + base * (y / base) = y := Nat.mod_add_div _ _
  have hsum : (Nat.digits 10 y).sum = (Nat.digits 10 (y % base)).sum + (Nat.digits 10 (y / base)).sum := split_sum y t
  obtain ⟨u, hu, hus⟩ := lower_sum (y / base) (s - (Nat.digits 10 (y % base)).sum) (by omega)
  have hstrict : u < y / base := by
    by_contra! h
    have he : u = y / base := by omega
    rw [he] at hus
    omega
  have hrem : d ∣ y % base := by
    have hmul : d ∣ base * (y / base) := dvd_mul_of_dvd_left hd _
    have hsub : y - base * (y / base) = y % base := by omega
    rw [← hsub]
    exact Nat.dvd_sub hy hmul
  refine ⟨y % base + base * u, ?_, dvd_add hrem (dvd_mul_of_dvd_left hd _), ?_⟩
  · exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hstrict hb) (y % base)).trans_eq hyEq
  · have he := splitDigits (hi := u) (Nat.mod_lt y hb)
    change (Nat.digits 10 (y % base + base * u)).sum = (Nat.digits 10 (y % base)).sum + (Nat.digits 10 u).sum at he
    omega

private theorem dec_units {n : ℕ} (h : 0 < n % 10) : (Nat.digits 10 (n - 1)).sum + 1 = (Nat.digits 10 n).sum := by
  have hn := units n
  have he : n - 1 = (n % 10 - 1) + 10 * (n / 10) := by omega
  have hd := sum_low (b := n % 10 - 1) (by omega) (n / 10)
  change (Nat.digits 10 ((n % 10 - 1) + 10 * (n / 10))).sum = n % 10 - 1 + (Nat.digits 10 (n / 10)).sum at hd
  rw [he]
  omega

/-- An overlap between the digits of n and its r-place shift permits
subtracting one from each of two digits at distance r without a borrow. -/
private theorem overlap_step {r : ℕ} (hr : 0 < r) (k n : ℕ) (hn : n < 10 ^ k)
    (h : 9 * k < (Nat.digits 10 n).sum + (Nat.digits 10 (n / 10 ^ r)).sum) :
    ∃ w < n, (10 ^ r + 1) ∣ (n - w) ∧ (Nat.digits 10 w).sum + 2 = (Nat.digits 10 n).sum := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp_all
  | succ k ih =>
    let b := 10 ^ r
    have hb : 0 < b := by dsimp [b]; positivity
    have hr10 : 10 ∣ b := by
      obtain ⟨r', he⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      simp [b, he, pow_succ]
    by_cases both : 0 < n % 10 ∧ 0 < (n / b) % 10
    · let u := n % b
      let v := n / b
      have hu : 0 < u % 10 := by simpa [u, Nat.mod_mod_of_dvd _ hr10] using both.1
      have hv : 0 < v % 10 := both.2
      have eu := dec_units hu
      have ev := dec_units hv
      have up : 0 < u := hu.trans_le (Nat.mod_le u 10)
      have vp : 0 < v := hv.trans_le (Nat.mod_le v 10)
      have ub : u < b := Nat.mod_lt _ hb
      have hy : u + b * v = n := Nat.mod_add_div _ _
      let w := (u - 1) + b * (v - 1)
      have he : n = w + (b + 1) := by
        dsimp [w]
        rw [← hy]
        have hv' : v = (v - 1) + 1 := by omega
        conv_lhs => rw [hv', Nat.mul_add, Nat.mul_one]
        omega
      have hs := split_sum n r
      change (Nat.digits 10 n).sum = (Nat.digits 10 u).sum + (Nat.digits 10 v).sum at hs
      have hw := splitDigits (hi := v - 1) (show u - 1 < 10 ^ r by omega)
      change (Nat.digits 10 w).sum = (Nat.digits 10 (u - 1)).sum + (Nat.digits 10 (v - 1)).sum at hw
      exact ⟨w, by omega, by change b + 1 ∣ n - w; rw [he, Nat.add_sub_cancel_left], by omega⟩
    · have hd : n % 10 + (n / b) % 10 ≤ 9 := by omega
      have h1 := units n
      have h2 := units (n / b)
      have hcomm : n / b / 10 = n / 10 / b := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [hcomm] at h2
      have hsize : n / 10 < 10 ^ k := by rw [pow_succ] at hn; omega
      change 9 * (k + 1) < (Nat.digits 10 n).sum + (Nat.digits 10 (n / b)).sum at h
      obtain ⟨u, hu, hdiv, hsum⟩ := ih (n / 10) hsize (by change 9*k < (Nat.digits 10 (n/10)).sum + (Nat.digits 10 (n/10/b)).sum; omega)
      refine ⟨n % 10 + 10 * u, by omega, ?_, ?_⟩
      · rw [show n - (n % 10 + 10 * u) = 10 * (n / 10 - u) by omega]
        exact dvd_mul_of_dvd_right hdiv _
      · have he := sum_low (Nat.mod_lt n (by decide : 0 < 10)) u
        change (Nat.digits 10 (n % 10 + 10 * u)).sum = n % 10 + (Nat.digits 10 u).sum at he
        omega

/-- One step lowers the digit sum by two and preserves divisibility by
10^t (10^r+1). The bound permits the last block of digits to be incomplete. -/
private theorem lower_pair {y L t r : ℕ} (hr : 0 < r) (ht : t ≤ L) (hy : y < 10 ^ L)
    (h : 9 * (L + t + r) < 2 * (Nat.digits 10 y).sum) :
    ∃ w < y, (10 ^ t * (10 ^ r + 1)) ∣ (y - w) ∧ (Nat.digits 10 w).sum + 2 = (Nat.digits 10 y).sum := by
  let b := 10 ^ t
  let v := y / b
  have hb : 0 < b := by dsimp [b]; positivity
  have he : y % b + b * v = y := Nat.mod_add_div _ _
  have hL : v < 10 ^ (L - t) := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    simpa [b, ← pow_add, Nat.sub_add_cancel ht] using hy
  have hyS := split_sum y t
  change (Nat.digits 10 y).sum = (Nat.digits 10 (y % b)).sum + (Nat.digits 10 v).sum at hyS
  have hvS := split_sum v r
  have hlow : (Nat.digits 10 (y % b)).sum ≤ 9*t := sum_bound (Nat.mod_lt y hb)
  have hmid : (Nat.digits 10 (v % 10 ^ r)).sum ≤ 9*r := sum_bound (Nat.mod_lt _ (by positivity))
  obtain ⟨u, hu, hd, hs⟩ := overlap_step hr (L-t) v hL (by omega)
  have eq : y = (y % b + b*u) + b*(v-u) := calc
    y = y % b + b*v := he.symm
    _ = _ := by rw [Nat.add_assoc, ← Nat.mul_add, show u + (v-u) = v by omega]
  refine ⟨y % b + b*u, (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hu hb) (y % b)).trans_eq he, ?_, ?_⟩
  · change b * (10^r+1) ∣ _
    rw [show y - (y % b + b*u) = b*(v-u) by omega]
    exact Nat.mul_dvd_mul_left b hd
  · have hx := splitDigits (hi := u) (Nat.mod_lt y hb)
    change (Nat.digits 10 (y % b + b*u)).sum = (Nat.digits 10 (y % b)).sum + (Nat.digits 10 u).sum at hx
    omega

/-- When the target digit sum is high enough, an even decrease is always
possible through the same divisor in this family. -/
theorem paired_witness {d y s L t r : ℕ} (hr : 0 < r) (ht : t ≤ L)
    (hd : d ∣ 10 ^ t * (10 ^ r + 1)) (hy : d ∣ y) (hyL : y < 10 ^ L)
    (cap : 9 * (L + t + r) ≤ 2*s) (hgt : s < (Nat.digits 10 y).sum) (par : Even ((Nat.digits 10 y).sum - s)) :
    ∃ w < y, d ∣ w ∧ (Nat.digits 10 w).sum = s := by
  obtain ⟨k, hk⟩ := par
  have claim (j z : ℕ) (hz : d ∣ z) (hzL : z < 10 ^ L) (hs : (Nat.digits 10 z).sum = s + 2*j) :
      ∃ w ≤ z, d ∣ w ∧ (Nat.digits 10 w).sum = s := by
    induction j generalizing z with
    | zero => exact ⟨z, le_rfl, hz, by omega⟩
    | succ j ih =>
      obtain ⟨v, hv, hdv, hsv⟩ := lower_pair hr ht hzL (by omega)
      have hdv' := Nat.dvd_sub hz (hd.trans hdv)
      rw [show z - (z-v) = v by omega] at hdv'
      obtain ⟨w, hw, hwdiv, hws⟩ := ih v hdv' (hv.trans hzL) (by omega)
      exact ⟨w, hw.trans hv.le, hwdiv, hws⟩
  obtain ⟨w, hw, hwd, hws⟩ := claim k y hy hyL (by omega)
  refine ⟨w, lt_of_le_of_ne hw ?_, hwd, hws⟩
  rintro rfl
  omega

/-- Every positive smaller multiple of the last divisor has appeared by the
preceding move. A value of digit sum p-1 in that prefix forces p to appear. -/
theorem forces_occurrence {i w p : ℕ} (hp : 2 ≤ p) (hdiv : (Nat.digits 10 (a (i+1))).sum + 1 ∣ w)
    (hlt : w < a (i+2)) (hs : (Nat.digits 10 w).sum + 1 = p) : ∃ j ≤ i+1, a (j+1) = p := by
  by_contra! missing
  have absent := OMA.A380494.absent_driver missing
  have hw : 0 < w := by
    by_contra! hz
    have : w = 0 := by omega
    simp [this] at hs
    omega
  have upper := greedyLe (k := i) (m := w) ⟨hw, by
    intro j hj eq
    exact absent j (by omega) (eq ▸ hs), hdiv⟩
  change a (i+2) ≤ w at upper
  omega

/-- A factor of a power of ten cannot select a trigger for a larger number
while p is missing once the retained suffix has digit sum at most p-1. -/
theorem suffix_forces_earlier {i p t : ℕ} (hp : 2 ≤ p)
    (hd : (Nat.digits 10 (a (i+1))).sum + 1 ∣ 10 ^ t)
    (hlo : (Nat.digits 10 (a (i+2) % 10 ^ t)).sum ≤ p-1) (hi : p-1 < (Nat.digits 10 (a (i+2))).sum) :
    ∃ j ≤ i+1, a (j+1) = p := by
  obtain ⟨w, hw, hdw, hs⟩ := suffix_witness hd (step i).2.2 hlo hi
  exact forces_occurrence hp hdw hw (by omega)

-- Specialization of the prefix estimate in the proof of teamwong111's
-- missing_window, using the already merged numerical and witness lemmas.
private theorem missing_value_bound {n p : ℕ} (hp : 100 ≤ p-1)
    (missing : ∀ j ≤ n, a (j+1) ≠ p) :
    a (n+1) < 10 ^ ((p-1)/9 + 2*(Nat.log 10 (p-1)+1) + 2) := by
  let s := p-1
  let h := Nat.log 10 s + 1
  let K := s/9 + 2*h + 2
  let C := 9*K+1
  obtain ⟨hsz, hlen, hscale⟩ := OMA.A380494.numeric_bounds s hp
  change 9*C < 10^(h+2) at hsz
  change 18*(h+2) ≤ s at hlen
  change C*(C*(9*10^(s/9))+1) < 10^K at hscale
  apply A380494Crossing.prefix_bound (K := K) (M := 9*10^(s/9)) (p := p)
    (by dsimp only [K]; omega) hscale _ (OMA.A380494.absent_driver missing)
  intro b hb hle hthree
  have hc : b.Coprime 9 := by
    rw [show (9 : ℕ) = 3^2 by decide]
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hthree).symm).pow_right 2
  obtain ⟨w, hw, hd, hcap, hsum⟩ := OMA.A380494.bounded_witness_gcd hb
    (show Nat.gcd b 9 ∣ s by simp [hc.gcd_eq_one])
    ((Nat.mul_le_mul_left 9 hle).trans_lt hsz) hlen
  exact ⟨w, hw, hd, hcap, by dsimp only [s] at hsum; omega⟩

/-- For primes p < q, an explicit arithmetic test on the divisor two
positions before q suffices to guarantee that p has already appeared. -/
theorem paired_forces_earlier {i p q t r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlarge : 101 ≤ p) (hpq : p < q) (htrig : (Nat.digits 10 (a (i+2))).sum + 1 = q)
    (hr : 0 < r) (hd : (Nat.digits 10 (a (i+1))).sum + 1 ∣ 10 ^ t * (10 ^ r + 1))
    (size : 9 * (((p-1)/9 + 2*(Nat.log 10 (p-1)+1) + 2) + t + r) ≤ 2*(p-1)) :
    ∃ j ≤ i+1, a (j+1) = p := by
  by_contra! missing
  let L := (p-1)/9 + 2*(Nat.log 10 (p-1)+1) + 2
  have bound : a (i+2) < 10^L := missing_value_bound (n := i+1) (by omega) missing
  have ht : t ≤ L := by
    change 9*(L+t+r) ≤ 2*(p-1) at size
    dsimp only [L] at *
    omega
  have par : Even ((Nat.digits 10 (a (i+2))).sum - (p-1)) := by
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨v-u, by omega⟩
  obtain ⟨w, hw, hdw, hws⟩ := paired_witness (y := a (i+2)) (s := p-1)
    hr ht hd (step i).2.2 bound size (by omega) par
  obtain ⟨j, hj, he⟩ := forces_occurrence (p := p) (by omega) hdw hw (by omega)
  exact missing j hj he

private theorem decimal_cap_le_pow_two (k : ℕ) (hk : 11 ≤ k) : 18*k+1 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

/-- Uniformly for all numbers p ≥ 101, a divisor with no prime factors
other than 2 and 5 must already have forced p when its output has digit
sum greater than p-1. No bound on the two exponents is assumed. -/
theorem smooth_forces_earlier {i p u v : ℕ} (hp : 101 ≤ p)
    (hd : (Nat.digits 10 (a (i+1))).sum + 1 = 2^u * 5^v) (hi : p-1 < (Nat.digits 10 (a (i+2))).sum) :
    ∃ j ≤ i+1, a (j+1) = p := by
  by_contra! missing
  let s := p-1
  let k := s/9
  let h := Nat.log 10 s + 1
  let L := k + 2*h + 2
  have hs : 100 ≤ s := by dsimp [s]; omega
  have hy : a (i+1) < 10^L := missing_value_bound (p := p) (n := i) hs
    (fun j hj => missing j (by omega))
  have hsum : (Nat.digits 10 (a (i+1))).sum ≤ 9*L := sum_bound hy
  have hlen : 18*(h+2) ≤ s := (OMA.A380494.numeric_bounds s hs).2.1
  have hL : L ≤ 2*k := by dsimp only [L, k]; omega
  have hk : 11 ≤ k := by dsimp only [k]; omega
  have cap := decimal_cap_le_pow_two k hk
  have hx : 2^u * 5^v ≤ 2^k := by omega
  have hu : u ≤ k := by
    by_contra! hu
    have ha := Nat.pow_lt_pow_right (by decide : 1 < 2) hu
    have hb : 2^u ≤ 2^u * 5^v := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hv : v ≤ k := by
    by_contra! hv
    have ha := Nat.pow_lt_pow_right (by decide : 1 < 2) hv
    have hb : 2^v ≤ 5^v := Nat.pow_le_pow_left (by decide) _
    have hc : 5^v ≤ 2^u * 5^v := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hpow : (Nat.digits 10 (a (i+1))).sum + 1 ∣ 10^k := by
    rw [hd, show (10:ℕ) = 2*5 by decide, mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 hu) (pow_dvd_pow 5 hv)
  have hlo : (Nat.digits 10 (a (i+2) % 10^k)).sum ≤ 9*k := sum_bound (Nat.mod_lt _ (by positivity))
  have hk_s : 9*k ≤ p-1 := by dsimp [k, s]; omega
  obtain ⟨j, hj, he⟩ := suffix_forces_earlier (p := p) (by omega) hpow
    (hlo.trans hk_s) hi
  exact missing j hj he

end OMA.A380494DecimalDivisors

namespace OMA.R_oeis_a380494_R1_H2_R1_H2_R1

open OMA.S_oeis_a380494 OMA.T81Permutation

private theorem smaller_seen {i z : ℕ} (pos : 0 < z)
    (hd : (Nat.digits 10 (a (i+1))).sum + 1 ∣ z) (lt : z < a (i+2)) :
    ∃ j ≤ i, a (j+1) = z := by
  by_contra! missing
  exact lt.not_ge (greedyLe (k := i) ⟨pos, missing, hd⟩)

private theorem successor_count {i e k : ℕ} (he : 0 < e) (hk : 0 < k)
    (unseen : ∀ j ≤ i+1, a (j+1) ≠ e*k) :
    ((Finset.range (a (i+2))).filter (fun z => 0 < z ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ∣ z ∧ (Nat.digits 10 z).sum + 1 = e)).card < k := by
  classical
  let d := (Nat.digits 10 (a (i+1))).sum + 1
  let A := (Finset.range (a (i+2))).filter (fun z => 0 < z ∧ d ∣ z ∧ (Nat.digits 10 z).sum + 1 = e)
  have data (z : A) : z.val < a (i+2) ∧ 0 < z.val ∧ d ∣ z.val ∧
      (Nat.digits 10 z.val).sum + 1 = e := by
    simpa only [A, Finset.mem_filter, Finset.mem_range] using z.property
  have visited (z : A) : ∃ j ≤ i, a (j+1) = z.val :=
    smaller_seen (data z).2.1 (data z).2.2.1 (data z).1
  choose j hj hit using visited
  let out := fun z : A => a (j z+2)
  have driver (z : A) : (Nat.digits 10 (a (j z+1))).sum + 1 = e := by
    rw [hit z]
    exact (data z).2.2.2
  have div (z : A) : e ∣ out z := (driver z) ▸ (step (j z)).2.2
  have exact_mul (z : A) : e * (out z / e) = out z := Nat.mul_div_cancel' (div z)
  have pos (z : A) : 0 < out z / e := Nat.div_pos (Nat.le_of_dvd (xpos (j z+1)) (div z)) he
  have lt (z : A) : out z < e*k := by
    have upper := greedyLe (k := j z) (m := e*k) ⟨Nat.mul_pos he hk,
      fun l hl => unseen l (by have := hj z; omega), (driver z) ▸ dvd_mul_right e k⟩
    exact lt_of_le_of_ne upper (unseen (j z+1) (by have := hj z; omega))
  let f : A → Fin (k-1) := fun z =>
    ⟨out z / e - 1, by
      have h : out z / e < k := by
        apply Nat.lt_of_mul_lt_mul_left (a := e)
        rw [exact_mul]
        exact lt z
      have := pos z
      omega⟩
  have inj : Function.Injective f := by
    intro z w hz
    have heq : out z / e - 1 = out w / e - 1 := congrArg Fin.val hz
    have hq : out z / e = out w / e := by have := pos z; have := pos w; omega
    have ho : out z = out w := by rw [← exact_mul z, ← exact_mul w, hq]
    have hj' : j z + 1 = j w + 1 := xinj ho
    apply Subtype.ext
    exact (hit z).symm.trans ((congrArg (fun n => a (n+1)) (Nat.add_right_cancel hj')).trans (hit w))
  have hcard := Fintype.card_le_of_injective f inj
  have hbound : A.card ≤ k-1 := by simpa using hcard
  change A.card < k
  omega

/-- When gcd(d,9) does not divide p-1, a smaller d-multiple cannot
directly trigger p. Only first triggers which pass the successor counts
for the two digit sums need to be considered. -/
def H1 : Prop :=
  ∀ p q i : ℕ, 113 ≤ p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    let S := fun n : ℕ => (Nat.digits 10 n).sum
    let s := p-1
    let h := Nat.log 10 s + 1
    let L := s/9 + 2*h + 2
    let y := a (i+2)
    let d := S (a (i+1))+1
    q ≤ 9*(if Nat.gcd (q-1) 9 ∣ s then s/9+h+1 else L)+1 →
    i+1 < 10^L → S y+1 = q → (∀ j ≤ i, S (a (j+1))+1 ≠ q) →
    ¬(Nat.gcd d 9 ∣ s) →
    (∀ z < y, 0 < z → d ∣ z → S z+1 ≠ q) →
    (∀ e k, 0 < e → e ≤ y → 0 < k → k ≤ y →
      (S (e*k)+1 = p ∨ (S (e*k)+1 = q ∧ e*k ≠ y)) →
      ((Finset.range y).filter (fun z => 0 < z ∧ d ∣ z ∧ S z+1 = e)).card < k) →
    ∃ j ≤ i+1, a (j+1) = p

/-- For compatible divisors, every smaller positive multiple must also
miss p-1. Products of powers of 2 and 5, and divisors caught by the
paired decimal digits, have already been eliminated. -/
def H2 : Prop :=
  ∀ p q i : ℕ, 113 ≤ p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    let S := fun n : ℕ => (Nat.digits 10 n).sum
    let s := p-1
    let h := Nat.log 10 s + 1
    let L := s/9 + 2*h + 2
    let y := a (i+2)
    let d := S (a (i+1))+1
    q ≤ 9*(if Nat.gcd (q-1) 9 ∣ s then s/9+h+1 else L)+1 →
    i+1 < 10^L → S y+1 = q → (∀ j ≤ i, S (a (j+1))+1 ≠ q) →
    Nat.gcd d 9 ∣ s →
    (∀ u v : ℕ, d ≠ 2^u * 5^v) →
    (∀ t r : ℕ, 0 < r → 9*(L+t+r) ≤ 2*s → ¬(d ∣ 10^t*(10^r+1))) →
    (∀ z < y, 0 < z → d ∣ z → S z+1 ≠ p ∧ S z+1 ≠ q) →
    (∀ e k, 0 < e → e ≤ y → 0 < k → k ≤ y →
      (S (e*k)+1 = p ∨ (S (e*k)+1 = q ∧ e*k ≠ y)) →
      ((Finset.range y).filter (fun z => 0 < z ∧ d ∣ z ∧ S z+1 = e)).card < k) →
    ∃ j ≤ i+1, a (j+1) = p

theorem main : H1 → H2 → OMA.R_oeis_a380494_R1_H2_R1.H2 := by
  intro h1 h2 p q hp hpp hqq hpq adj
  dsimp only
  intro gap n hn hlast first
  cases n with
  | zero =>
    have hx : a (0+1) = 1 := x0
    rw [hx] at hlast
    have hq : q = 2 := by simpa using hlast.symm
    omega
  | succ i =>
    let S := fun n : ℕ => (Nat.digits 10 n).sum
    let d := S (a (i+1))+1
    let y := a (i+2)
    change S y + 1 = q at hlast
    by_contra! missing
    have earlierQ : ∀ j ≤ i, S (a (j+1))+1 ≠ q := fun j hj => first j (by omega)
    have earlierP : ∀ j ≤ i+1, S (a (j+1))+1 ≠ p := by
      intro j hj
      by_cases hj' : j = i+1
      · subst j
        change S y+1 ≠ p
        omega
      · exact OMA.A380494.absent_driver missing j (by omega)
    have smaller (z : ℕ) (hlt : z < y) (hpos : 0 < z) (hd : d ∣ z) :
        S z+1 ≠ p ∧ S z+1 ≠ q := by
      obtain ⟨j, hj, rfl⟩ := smaller_seen hpos hd hlt
      exact ⟨earlierP j (by omega), earlierQ j hj⟩
    have counts (e k : ℕ) (he : 0 < e) (_ : e ≤ y) (hk : 0 < k) (_ : k ≤ y)
        (hit : S (e*k)+1 = p ∨ (S (e*k)+1 = q ∧ e*k ≠ y)) :
        ((Finset.range y).filter (fun z => 0 < z ∧ d ∣ z ∧ S z+1 = e)).card < k := by
      apply successor_count he hk
      intro j hj eq
      rcases hit with hit | ⟨hit, ne⟩
      · exact earlierP j hj (eq ▸ hit)
      · by_cases hj' : j ≤ i
        · exact earlierQ j hj' (eq ▸ hit)
        · have hj'' : j = i+1 := by omega
          subst j
          exact ne eq.symm
    have occ : ∃ j ≤ i+1, a (j+1) = p := by
      by_cases hg : Nat.gcd d 9 ∣ p-1
      · apply h2 p q i hp hpp hqq hpq adj gap hn hlast earlierQ hg _ _ smaller counts
        · intro u v hd
          have hy : p-1 < S y := by omega
          obtain ⟨j, hj, he⟩ := OMA.A380494DecimalDivisors.smooth_forces_earlier
            (i := i) (p := p) (by omega) hd hy
          exact missing j hj he
        · intro t r hr size hd
          obtain ⟨j, hj, he⟩ := OMA.A380494DecimalDivisors.paired_forces_earlier
            (i := i) hpp hqq (by omega) hpq hlast hr hd size
          exact missing j hj he
      · exact h1 p q i hp hpp hqq hpq adj gap hn hlast earlierQ hg
          (fun z l pos div => (smaller z l pos div).2) counts
    obtain ⟨j, hj, he⟩ := occ
    exact missing j hj he

end OMA.R_oeis_a380494_R1_H2_R1_H2_R1
