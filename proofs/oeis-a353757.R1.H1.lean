import OMAReductions.R_oeis_a353757_R1

open OMA.S_oeis_a353757 ArithmeticFunction

private noncomputable def prevP (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.primeCounting p - 2)

private lemma prevP_3 : prevP 3 = 2 := by
  unfold prevP
  have hc : Nat.primeCounting 3 = 2 := by decide
  rw [hc]
  simp only [Nat.sub_self]
  exact Nat.nth_prime_zero_eq_two

private lemma prevP_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : (prevP p).Prime := by
  unfold prevP
  exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

private lemma prevP_lt {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : prevP p < p := by
  unfold prevP
  have h2 : 2 ≤ Nat.primeCounting p := by
    have hle : Nat.primeCounting 3 ≤ Nat.primeCounting p := Nat.monotone_primeCounting hp3
    have h3 : Nat.primeCounting 3 = 2 := by decide
    omega
  have hlt : Nat.primeCounting p - 2 < Nat.primeCounting p - 1 := by omega
  have hmono := Nat.nth_strictMono Nat.infinite_setOf_prime hlt
  have hself : Nat.nth Nat.Prime (Nat.primeCounting p - 1) = p := by
    have hcount : Nat.count Nat.Prime p = Nat.primeCounting p - 1 := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hp]
      omega
    rw [← hcount]
    exact Nat.nth_count hp
  rw [hself] at hmono
  exact hmono

private lemma le_prevP_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    q ≤ prevP p := by
  unfold prevP
  have hmono_c : Nat.primeCounting q ≤ Nat.count Nat.Prime p := by
    rw [Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_monotone Nat.Prime hlt
  have hp_cnt : Nat.primeCounting p = Nat.count Nat.Prime p + 1 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hp]
  have hq_cnt : Nat.primeCounting q = Nat.count Nat.Prime q + 1 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hq]
  have hidx : Nat.count Nat.Prime q ≤ Nat.primeCounting p - 2 := by omega
  have hself : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  rw [← hself]
  exact (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hidx

private lemma prevP_le_of_no_prime {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hno : ∀ m, r < m → m < p → ¬ m.Prime) : prevP p ≤ r := by
  by_contra hgt
  push Not at hgt
  exact hno (prevP p) hgt (prevP_lt hp hp3) (prevP_prime hp hp3)

private lemma prevP_odd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Odd (prevP p) := by
  have hge3 : 3 ≤ prevP p := le_prevP_of_prime_lt hp (by decide : Nat.Prime 3) (by omega)
  exact (prevP_prime hp (by omega)).odd_of_ne_two (by omega)

private lemma shiftDown_one : shiftDown 1 = 1 := by
  simp [shiftDown]

private lemma shiftDown_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hcop : Nat.Coprime x y) :
    shiftDown (x * y) = shiftDown x * shiftDown y := by
  unfold shiftDown
  rw [Nat.factorization_mul hx hy, Finsupp.prod_add_index']
  · intro a; simp
  · intro a b c; ring

private lemma shiftDown_prime_pow {p e : ℕ} (hp : p.Prime) :
    shiftDown (p ^ e) = (if p = 2 then 1 else prevP p) ^ e := by
  unfold shiftDown prevP
  rw [hp.factorization_pow]
  simp

private lemma shiftDown_pos {x : ℕ} (hx : x ≠ 0) : 0 < shiftDown x := by
  unfold shiftDown
  rw [Finsupp.prod]
  apply Finset.prod_pos
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  apply pow_pos
  split_ifs with h2
  · exact Nat.zero_lt_one
  · exact (prevP_prime hpr (by have := hpr.two_le; omega)).pos

private lemma f_one : f 1 = 1 := by
  simp [f, shiftDown_one]

private lemma f_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hcop : Nat.Coprime x y) :
    f (x * y) = f x * f y := by
  unfold f
  rw [Nat.totient_mul hcop, shiftDown_mul hx hy hcop]
  ring

private lemma f_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    f (p ^ e) = (p - 1) * p ^ (e - 1) * (if p = 2 then 1 else prevP p) ^ e := by
  unfold f
  rw [Nat.totient_prime_pow hp he, shiftDown_prime_pow hp]
  ring

private lemma f_pos {x : ℕ} (hx : 0 < x) : 0 < f x :=
  Nat.mul_pos (Nat.totient_pos.mpr hx) (shiftDown_pos (by omega))

private lemma v2_shiftDown {x : ℕ} (hx : x ≠ 0) :
    (shiftDown x).factorization 2 = x.factorization 3 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : x = 1
    · subst h1; simp [shiftDown_one]
    · set p := x.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      set e := x.factorization p
      have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hx).mp (Nat.minFac_dvd x)
      set y := x / p ^ e
      have hmul : x = p ^ e * y := (Nat.mul_div_cancel' (Nat.ordProj_dvd x p)).symm
      have hy0 : y ≠ 0 := by intro hy; rw [hy, mul_zero] at hmul; exact hx hmul
      have hcop : Nat.Coprime (p ^ e) y := by
        refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun hpy => ?_)
        have hpe1 : p ^ (e + 1) ∣ x := by rw [hmul, pow_succ]; exact Nat.mul_dvd_mul_left _ hpy
        have := (hp.pow_dvd_iff_le_factorization hx).mp hpe1
        omega
      have hylt : y < x := by
        have hpe1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hypos : 0 < y := Nat.pos_of_ne_zero hy0
        nlinarith
      rw [hmul, shiftDown_mul (pow_ne_zero e hp.ne_zero) hy0 hcop,
        Nat.factorization_mul (shiftDown_pos (pow_ne_zero e hp.ne_zero)).ne'
          (shiftDown_pos hy0).ne', Finsupp.add_apply,
        Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hy0, Finsupp.add_apply,
        ih y hylt hy0, shiftDown_prime_pow hp]
      congr 1
      by_cases hp2 : p = 2
      · rw [hp2]; simp [(by decide : Nat.Prime 2).factorization_pow]
      · by_cases hp3 : p = 3
        · rw [hp3]
          simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, prevP_3,
            (by decide : Nat.Prime 2).factorization_pow,
            (by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same]
        · have hp5 : 5 ≤ p := by
            have := hp.two_le
            have h4 : p ≠ 4 := fun h => by rw [h] at hp; norm_num at hp
            omega
          simp only [hp2, ite_false]
          have hodd : Odd (prevP p) := prevP_odd hp hp5
          have hnd2 : ¬ (2 ∣ (prevP p) ^ e) := by
            intro h2d
            have h2p : 2 ∣ prevP p := (by decide : Nat.Prime 2).dvd_of_dvd_pow h2d
            obtain ⟨k, hk⟩ := hodd
            omega
          have hv2_0 : ((prevP p) ^ e).factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hnd2
          have hv3_0 : (p ^ e).factorization 3 = 0 := by
            rw [hp.factorization_pow, Finsupp.single_eq_of_ne (by omega)]
          rw [hv2_0, hv3_0]

private lemma v2_f {x : ℕ} (hx : 0 < x) :
    (f x).factorization 2 = x.totient.factorization 2 + x.factorization 3 := by
  unfold f
  rw [Nat.factorization_mul (Nat.totient_pos.mpr hx).ne' (shiftDown_pos (by omega)).ne',
    Finsupp.add_apply, v2_shiftDown (by omega)]

private lemma v2_f_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y) :
    (f (x * y)).factorization 2 = (f x).factorization 2 + (f y).factorization 2 := by
  rw [f_mul hx.ne' hy.ne' hcop, Nat.factorization_mul (f_pos hx).ne' (f_pos hy).ne',
    Finsupp.add_apply]

private lemma shiftDown_le_self {x : ℕ} (hx : 0 < x) : shiftDown x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : x = 1
    · subst h1; simp [shiftDown_one]
    · set p := x.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      set e := x.factorization p
      have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization (by omega)).mp (Nat.minFac_dvd x)
      set y := x / p ^ e
      have hmul : x = p ^ e * y := (Nat.mul_div_cancel' (Nat.ordProj_dvd x p)).symm
      have hy0 : 0 < y := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
      have hcop : Nat.Coprime (p ^ e) y := by
        refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun hpy => ?_)
        have hpe1 : p ^ (e + 1) ∣ x := by rw [hmul, pow_succ]; exact Nat.mul_dvd_mul_left _ hpy
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      have hylt : y < x := by
        have hpe1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      rw [hmul, shiftDown_mul (pow_ne_zero e hp.ne_zero) hy0.ne' hcop, shiftDown_prime_pow hp]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ e) (ih y hylt hy0)
      split_ifs with hp2
      · omega
      · exact le_of_lt (prevP_lt hp (by have := hp.two_le; omega))

private lemma f_upper_even {x : ℕ} (hx : 0 < x) (heven : 2 ∣ x) :
    2 ^ (x.factorization 2 + 1) * f x ≤ x * x := by
  set a := x.factorization 2
  have ha : 1 ≤ a := ((by decide : Nat.Prime 2).dvd_iff_one_le_factorization (by omega)).mp heven
  set k := x / 2 ^ a
  have hmul : x = 2 ^ a * k := (Nat.mul_div_cancel' (Nat.ordProj_dvd x 2)).symm
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
  have hcop : Nat.Coprime (2 ^ a) k := by
    refine Nat.Coprime.pow_left a ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h2k => ?_)
    have h2a1 : 2 ^ (a + 1) ∣ x := by rw [hmul, pow_succ]; exact Nat.mul_dvd_mul_left _ h2k
    have := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mp h2a1
    omega
  have hsd : shiftDown x ≤ k := by
    rw [hmul, shiftDown_mul (pow_ne_zero a (by decide)) hk0.ne' hcop,
      shiftDown_prime_pow (by decide : Nat.Prime 2)]
    simp only [ite_true, one_pow, one_mul]
    exact shiftDown_le_self hk0
  have hphi : x.totient ≤ 2 ^ (a - 1) * k := by
    rw [hmul, Nat.totient_mul hcop, Nat.totient_prime_pow (by decide : Nat.Prime 2) ha]
    simp only [show 2 - 1 = 1 by decide, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.totient_le k)
  have h2a : 2 ^ (a + 1) * 2 ^ (a - 1) = 2 ^ a * 2 ^ a := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc 2 ^ (a + 1) * f x
      = 2 ^ (a + 1) * (x.totient * shiftDown x) := rfl
    _ ≤ 2 ^ (a + 1) * (2 ^ (a - 1) * k * k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hphi hsd)
    _ = (2 ^ (a + 1) * 2 ^ (a - 1)) * (k * k) := by ring
    _ = (2 ^ a * 2 ^ a) * (k * k) := by rw [h2a]
    _ = (2 ^ a * k) * (2 ^ a * k) := by ring
    _ = x * x := by rw [← hmul]

private lemma f_upper_even_3 {x : ℕ} (hx : 0 < x) (heven : 2 ∣ x) :
    2 ^ (x.factorization 2 + 1) * (if x.factorization 3 = 0 then 1 else 3 ^ (x.factorization 3 + 1)) * f x ≤
    (if x.factorization 3 = 0 then 1 else 2 ^ (x.factorization 3 + 1)) * (x * x) := by
  by_cases hb0 : x.factorization 3 = 0
  · simp only [hb0, ite_true, mul_one, one_mul]
    exact f_upper_even hx heven
  · simp only [hb0, ite_false]
    set a := x.factorization 2
    set b := x.factorization 3
    have ha : 1 ≤ a := ((by decide : Nat.Prime 2).dvd_iff_one_le_factorization (by omega)).mp heven
    have hb : 1 ≤ b := by omega
    have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
      Nat.Coprime.pow a b (by decide)
    have hd23 : 2 ^ a * 3 ^ b ∣ x :=
      hcop23.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd x 2) (Nat.ordProj_dvd x 3)
    set k := x / (2 ^ a * 3 ^ b)
    have hmul : x = 2 ^ a * 3 ^ b * k := (Nat.mul_div_cancel' hd23).symm
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
    have hcop2k : Nat.Coprime (2 ^ a) k := by
      refine Nat.Coprime.pow_left a ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h2k => ?_)
      have h2a1 : 2 ^ (a + 1) ∣ x := by
        rw [hmul, pow_succ]
        obtain ⟨c, hc⟩ := h2k
        exact ⟨3 ^ b * c, by rw [hc]; ring⟩
      have := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mp h2a1
      omega
    have hcop3k : Nat.Coprime (3 ^ b) k := by
      refine Nat.Coprime.pow_left b ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun h3k => ?_)
      have h3b1 : 3 ^ (b + 1) ∣ x := by
        rw [hmul, pow_succ]
        obtain ⟨c, hc⟩ := h3k
        exact ⟨2 ^ a * c, by rw [hc]; ring⟩
      have := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega)).mp h3b1
      omega
    have hcop23k : Nat.Coprime (2 ^ a * 3 ^ b) k := hcop2k.mul_left hcop3k
    have hfx : f x = f (2 ^ a) * f (3 ^ b) * f k := by
      rw [hmul, f_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))) hk0.ne' hcop23k,
        f_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)) hcop23]
    have hf2 : f (2 ^ a) = 2 ^ (a - 1) := by
      rw [f_prime_pow (by decide : Nat.Prime 2) ha]; simp
    have hf3 : f (3 ^ b) = 2 ^ (b + 1) * 3 ^ (b - 1) := by
      rw [f_prime_pow (by decide : Nat.Prime 3) hb]
      simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, prevP_3, show 3 - 1 = 2 by decide]
      rw [pow_succ]; ring
    have hfk : f k ≤ k * k := Nat.mul_le_mul (Nat.totient_le k) (shiftDown_le_self hk0)
    have h2a : 2 ^ (a + 1) * 2 ^ (a - 1) = 2 ^ a * 2 ^ a := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3b : 3 ^ (b + 1) * 3 ^ (b - 1) = 3 ^ b * 3 ^ b := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc 2 ^ (a + 1) * 3 ^ (b + 1) * f x
        = 2 ^ (a + 1) * 3 ^ (b + 1) * (2 ^ (a - 1) * (2 ^ (b + 1) * 3 ^ (b - 1)) * f k) := by
          rw [hfx, hf2, hf3]
      _ ≤ 2 ^ (a + 1) * 3 ^ (b + 1) * (2 ^ (a - 1) * (2 ^ (b + 1) * 3 ^ (b - 1)) * (k * k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfk)
      _ = 2 ^ (b + 1) * ((2 ^ (a + 1) * 2 ^ (a - 1)) * (3 ^ (b + 1) * 3 ^ (b - 1)) * (k * k)) := by ring
      _ = 2 ^ (b + 1) * ((2 ^ a * 2 ^ a) * (3 ^ b * 3 ^ b) * (k * k)) := by rw [h2a, h3b]
      _ = 2 ^ (b + 1) * ((2 ^ a * 3 ^ b * k) * (2 ^ a * 3 ^ b * k)) := by ring
      _ = 2 ^ (b + 1) * (x * x) := by rw [← hmul]

private def primes313 : List ℕ :=
[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313
]

private def primes635 : List ℕ :=
[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631
]

private def isPrimeAux (q : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    if p * p > q then true
    else if q % p == 0 then false
    else isPrimeAux q ps

private def isPrimeB (q : ℕ) : Bool :=
  decide (2 ≤ q) && isPrimeAux q primes635

private lemma primes635_sorted : primes635.Pairwise (· < ·) := by decide +kernel
private lemma primes313_sorted : primes313.Pairwise (· < ·) := by decide +kernel
private lemma primes635_prime : ∀ p ∈ primes635, p.Prime := by
  have h : primes635.all (fun p => decide p.Prime) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.mp h p hp
  exact of_decide_eq_true this

private lemma primes313_prime : ∀ p ∈ primes313, p.Prime := by
  have h : primes313.all (fun p => decide p.Prime) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.mp h p hp
  exact of_decide_eq_true this

private lemma primes635_complete : ∀ p, p.Prime → p ≤ 635 → p ∈ primes635 := by
  have h : (List.range 636).all (fun p => !decide p.Prime || decide (p ∈ primes635)) = true := by
    decide +kernel
  intro p hp hle
  have := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  simp [hp] at this
  exact this

private lemma primes313_complete : ∀ p, p.Prime → p ≤ 313 → p ∈ primes313 := by
  have h : (List.range 314).all (fun p => !decide p.Prime || decide (p ∈ primes313)) = true := by
    decide +kernel
  intro p hp hle
  have := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  simp [hp] at this
  exact this

private lemma isPrimeAux_iff (q : ℕ) (hq2 : 2 ≤ q) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime) →
      (isPrimeAux q ps = true ↔ ∀ p ∈ ps, p * p ≤ q → ¬ p ∣ q)
  | [], _, _ => by simp [isPrimeAux]
  | p :: ps, hsort, hpr => by
    rw [List.pairwise_cons] at hsort
    have ih := isPrimeAux_iff q hq2 ps hsort.2 (fun r hr => hpr r (List.mem_cons_of_mem _ hr))
    unfold isPrimeAux
    split
    · rename_i hgt
      simp only [true_iff]
      intro r hr hr2
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · omega
      · have hlt := hsort.1 r hr
        have : p * p < r * r := by nlinarith
        omega
    · split
      · rename_i hle hmod
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨p, List.mem_cons_self, by omega, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)⟩
      · rename_i hle hmod
        rw [ih]
        constructor
        · intro hall r hr hr2
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · intro hdvd
            exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
          · exact hall r hr hr2
        · intro hall r hr hr2
          exact hall r (List.mem_cons_of_mem _ hr) hr2

private lemma isPrimeB_iff {q : ℕ} (hq : q ≤ 403225) : isPrimeB q = true ↔ q.Prime := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hq2, haux⟩
    have hnd := (isPrimeAux_iff q hq2 primes635 primes635_sorted primes635_prime).mp haux
    rw [Nat.prime_def_lt']
    refine ⟨hq2, fun d hd1 hdlt hdvd => ?_⟩
    set r := d.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ d := Nat.minFac_dvd d
    have hrq : r ∣ q := dvd_trans hrd hdvd
    by_cases hr2 : r * r ≤ q
    · have hr635 : r ≤ 635 := by nlinarith
      exact hnd r (primes635_complete r hr hr635) hr2 hrq
    · set s := q / r
      have hmul : q = r * s := (Nat.mul_div_cancel' hrq).symm
      have hs2 : 2 ≤ s := by
        have hs0 : s ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
        have hs1 : s ≠ 1 := fun h => by
          rw [h, mul_one] at hmul
          have := Nat.le_of_dvd (by omega) hrd
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        rcases Nat.eq_zero_or_pos s with h0 | hpos
        · exact (hs0 h0).elim
        · rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
          · exact (hs1 h1.symm).elim
          · exact hgt
      have hs_lt : s < r := by nlinarith
      set t := s.minFac
      have ht : t.Prime := Nat.minFac_prime (by omega)
      have hts : t ∣ s := Nat.minFac_dvd s
      have htq : t ∣ q := dvd_trans hts ⟨r, by rw [hmul, mul_comm]⟩
      have ht_le : t ≤ s := Nat.le_of_dvd (by omega) hts
      have ht2 : t * t ≤ q := by nlinarith
      have ht635 : t ≤ 635 := by nlinarith
      exact hnd t (primes635_complete t ht ht635) ht2 htq
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rw [isPrimeAux_iff q hp.two_le primes635 primes635_sorted primes635_prime]
    intro p hp_mem hp2 hdvd
    have hpp := primes635_prime p hp_mem
    rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | h2
    · exact hpp.ne_one h1
    · have := hpp.two_le; nlinarith

private def prevPrimeFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, q => if isPrimeB q then q else prevPrimeFuel fuel (q - 1)

private def prevPrimeB (p : ℕ) : ℕ :=
  prevPrimeFuel 120 (p - 1)

private lemma prevPrimeFuel_spec :
    ∀ fuel q, q ≤ 403225 → prevPrimeFuel fuel q ≠ 0 →
      (prevPrimeFuel fuel q).Prime ∧ prevPrimeFuel fuel q ≤ q ∧
      ∀ m, prevPrimeFuel fuel q < m → m ≤ q → ¬ m.Prime
  | 0, _, _, hne => by simp [prevPrimeFuel] at hne
  | fuel + 1, q, hle, hne => by
    unfold prevPrimeFuel at hne ⊢
    by_cases hpr : isPrimeB q = true
    · rw [if_pos hpr] at hne ⊢
      have h1 : q.Prime := (isPrimeB_iff hle).mp hpr
      exact ⟨h1, le_refl _, fun m hm1 hm2 => by omega⟩
    · rw [if_neg hpr] at hne ⊢
      have hq_np : ¬ q.Prime := fun hp => hpr ((isPrimeB_iff hle).mpr hp)
      obtain ⟨h1, h2, h3⟩ := prevPrimeFuel_spec fuel (q - 1) (by omega) hne
      refine ⟨h1, by omega, fun m hm1 hm2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hm2 with rfl | hlt
      · exact hq_np
      · exact h3 m hm1 (by omega)

private lemma prevPrimeB_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hle : p ≤ 403225)
    (hne : prevPrimeB p ≠ 0) :
    prevPrimeB p = prevP p := by
  unfold prevPrimeB at hne ⊢
  obtain ⟨hpr, hle1, hno⟩ := prevPrimeFuel_spec 120 (p - 1) (by omega) hne
  exact le_antisymm
    (le_prevP_of_prime_lt hp hpr (by omega))
    (prevP_le_of_no_prime hp hp3 (fun m hm1 hm2 => hno m hm1 (by omega)))

private def v3Nat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % 3 == 0 then 1 + v3Nat fuel (x / 3) else 0

private lemma v3Nat_eq :
    ∀ fuel x, 0 < x → x.factorization 3 ≤ fuel → v3Nat fuel x = x.factorization 3
  | 0, x, _, hf => by unfold v3Nat; omega
  | fuel + 1, x, hx, hf => by
    unfold v3Nat
    by_cases h3 : 3 ∣ x
    · have hmod : (x % 3 == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h3)
      rw [if_pos hmod]
      have hmul : x = 3 * (x / 3) := (Nat.mul_div_cancel' h3).symm
      have hx3 : 0 < x / 3 := by omega
      have hfac : x.factorization 3 = 1 + (x / 3).factorization 3 := by
        conv_lhs => rw [hmul]
        rw [Nat.factorization_mul (by decide) hx3.ne', Finsupp.add_apply,
          (by decide : Nat.Prime 3).factorization_self]
      rw [hfac, v3Nat_eq fuel (x / 3) hx3 (by omega)]
    · have hmod : ¬ (x % 3 == 0) = true := by
        simp only [beq_iff_eq]; intro h; exact h3 (Nat.dvd_of_mod_eq_zero h)
      rw [if_neg hmod, Nat.factorization_eq_zero_of_not_dvd h3]

private def v2Nat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % 2 == 0 then 1 + v2Nat fuel (x / 2) else 0

private lemma v2Nat_eq :
    ∀ fuel x, 0 < x → x.factorization 2 ≤ fuel → v2Nat fuel x = x.factorization 2
  | 0, x, _, hf => by unfold v2Nat; omega
  | fuel + 1, x, hx, hf => by
    unfold v2Nat
    by_cases h2 : 2 ∣ x
    · have hmod : (x % 2 == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h2)
      rw [if_pos hmod]
      have hmul : x = 2 * (x / 2) := (Nat.mul_div_cancel' h2).symm
      have hx2 : 0 < x / 2 := by omega
      have hfac : x.factorization 2 = 1 + (x / 2).factorization 2 := by
        conv_lhs => rw [hmul]
        rw [Nat.factorization_mul (by decide) hx2.ne', Finsupp.add_apply,
          (by decide : Nat.Prime 2).factorization_self]
      rw [hfac, v2Nat_eq fuel (x / 2) hx2 (by omega)]
    · have hmod : ¬ (x % 2 == 0) = true := by
        simp only [beq_iff_eq]; intro h; exact h2 (Nat.dvd_of_mod_eq_zero h)
      rw [if_neg hmod, Nat.factorization_eq_zero_of_not_dvd h2]

private def v2Pow (p e : ℕ) : ℕ :=
  if e == 0 then 0
  else if p == 2 then e - 1
  else if p == 3 then 1 + e
  else v2Nat 20 (p - 1)

private lemma v2Pow_eq {p e : ℕ} (hp : p.Prime) (hp_le : p ≤ 403225) :
    v2Pow p e = (f (p ^ e)).factorization 2 := by
  by_cases he : e = 0
  · subst he; simp [v2Pow, f_one]
  · have he1 : 1 ≤ e := by omega
    rw [v2_f (pow_pos hp.pos e), Nat.totient_prime_pow hp he1]
    unfold v2Pow
    rw [if_neg (by simp [he])]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [beq_self_eq_true, ite_true, show 2 - 1 = 1 by decide, mul_one,
        (by decide : Nat.Prime 2).factorization_pow, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), add_zero]
    · rw [if_neg (by simp [hp2])]
      have hodd_p : ¬ (2 ∣ p) := by
        intro h2p
        rcases hp.eq_one_or_self_of_dvd 2 h2p with h1 | h2
        · omega
        · exact hp2 h2.symm
      have hnd2_pow : ¬ (2 ∣ p ^ (e - 1)) := fun h => hodd_p ((by decide : Nat.Prime 2).dvd_of_dvd_pow h)
      have hphi_v2 : (p ^ (e - 1) * (p - 1)).factorization 2 = (p - 1).factorization 2 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by have := hp.two_le; omega),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd2_pow, zero_add]
      rw [hphi_v2]
      by_cases hp3 : p = 3
      · subst hp3
        simp only [beq_self_eq_true, ite_true,
          (by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
          show 3 - 1 = 2 by decide, (by decide : Nat.Prime 2).factorization_self]
      · rw [if_neg (by simp [hp3])]
        have hv3 : (p ^ e).factorization 3 = 0 := by
          rw [hp.factorization_pow, Finsupp.single_eq_of_ne (by omega)]
        rw [hv3, add_zero]
        have hv2_le : (p - 1).factorization 2 ≤ 20 := by
          have hd : 2 ^ ((p - 1).factorization 2) ≤ p - 1 :=
            Nat.le_of_dvd (by have := hp.two_le; omega) (Nat.ordProj_dvd (p - 1) 2)
          by_contra hgt
          have : 2 ^ 20 ≤ 2 ^ ((p - 1).factorization 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact v2Nat_eq 20 (p - 1) (by have := hp.two_le; omega) hv2_le

private def stripP (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, e => (x, e)
  | fuel + 1, x, e =>
    if x % p == 0 then stripP p fuel (x / p) (e + 1) else (x, e)

private lemma stripP_spec {p : ℕ} (hp : p.Prime) :
    ∀ fuel x e, 0 < x → x.factorization p ≤ fuel →
      let res := stripP p fuel x e
      res.1 * p ^ (res.2 - e) = x ∧ res.2 = e + x.factorization p ∧ ¬ p ∣ res.1
  | 0, x, e, hx, hf => by
    unfold stripP
    have hf0 : x.factorization p = 0 := by omega
    have hnd : ¬ p ∣ x := by
      intro hd
      have := (hp.dvd_iff_one_le_factorization hx.ne').mp hd
      omega
    simp [hf0, hnd]
  | fuel + 1, x, e, hx, hf => by
    unfold stripP
    by_cases hd : p ∣ x
    · have hmod : (x % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      rw [if_pos hmod]
      have hmul : x = p * (x / p) := (Nat.mul_div_cancel' hd).symm
      have hx' : 0 < x / p := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hfac : x.factorization p = 1 + (x / p).factorization p := by
        conv_lhs => rw [hmul]
        rw [Nat.factorization_mul hp.ne_zero hx'.ne', Finsupp.add_apply, hp.factorization_self]
      have ih := stripP_spec hp fuel (x / p) (e + 1) hx' (by omega)
      dsimp only at ih ⊢
      refine ⟨?_, by omega, ih.2.2⟩
      have hsub : (stripP p fuel (x / p) (e + 1)).2 - e =
          ((stripP p fuel (x / p) (e + 1)).2 - (e + 1)) + 1 := by omega
      rw [hsub, pow_succ, ← mul_assoc, ih.1, mul_comm, ← hmul]
    · have hmod : ¬ (x % p == 0) = true := by
        simp only [beq_iff_eq]; intro h; exact hd (Nat.dvd_of_mod_eq_zero h)
      rw [if_neg hmod]
      have hf0 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
      simp [hf0, hd]

private def v2fAux : List ℕ → ℕ → ℕ → ℕ
  | [], x, acc => if x ≤ 1 then acc else acc + v2Pow x 1
  | p :: ps, x, acc =>
    if p * p > x then
      if x ≤ 1 then acc else acc + v2Pow x 1
    else if x % p == 0 then
      let res := stripP p 20 x 0
      v2fAux ps res.1 (acc + v2Pow p res.2)
    else
      v2fAux ps x acc

private def v2fOf (x : ℕ) : ℕ := v2fAux primes635 x 0

private lemma prime_of_no_small_div {x : ℕ} (hx2 : 2 ≤ x) (hxle : x ≤ 403225)
    (hnd : ∀ p, p.Prime → p * p ≤ x → ¬ p ∣ x) : x.Prime := by
  have haux : isPrimeAux x primes635 = true := by
    rw [isPrimeAux_iff x hx2 primes635 primes635_sorted primes635_prime]
    intro p hp hp2
    exact hnd p (primes635_prime p hp) hp2
  exact (isPrimeB_iff hxle).mp (by unfold isPrimeB; simp [hx2, haux])

private lemma v2fAux_eq :
    ∀ (ps : List ℕ) (x acc : ℕ),
      0 < x → x ≤ 403225 →
      ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime) →
      (∀ q, q.Prime → q * q ≤ x → q ∣ x → q ∈ ps) →
      v2fAux ps x acc = acc + (f x).factorization 2
  | [], x, acc, hx, hxle, _, _, hcov => by
    unfold v2fAux
    by_cases hx1 : x ≤ 1
    · have : x = 1 := by omega
      subst this; simp [f_one]
    · rw [if_neg hx1]
      have hxpr : x.Prime := prime_of_no_small_div (by omega) hxle (fun q hq hq2 hqd => by
        exact absurd (hcov q hq hq2 hqd) (by simp))
      rw [v2Pow_eq hxpr hxle, pow_one]
  | p :: ps, x, acc, hx, hxle, hsort, hpr, hcov => by
    rw [List.pairwise_cons] at hsort
    have hp : p.Prime := hpr p List.mem_cons_self
    unfold v2fAux
    split
    · rename_i hgt
      by_cases hx1 : x ≤ 1
      · have : x = 1 := by omega
        subst this; simp [f_one]
      · rw [if_neg hx1]
        have hxpr : x.Prime := prime_of_no_small_div (by omega) hxle (fun q hq hq2 hqd => by
          have hmem := hcov q hq hq2 hqd
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · omega
          · have := hsort.1 q hmem; nlinarith)
        rw [v2Pow_eq hxpr hxle, pow_one]
    · rename_i hle
      by_cases hd : p ∣ x
      · have hmod : (x % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        rw [if_pos hmod]
        have hfp : x.factorization p ≤ 20 := by
          have h1 : 2 ^ (x.factorization p) ≤ p ^ (x.factorization p) :=
            Nat.pow_le_pow_left hp.two_le _
          have h2 : p ^ (x.factorization p) ≤ x := Nat.le_of_dvd hx (Nat.ordProj_dvd x p)
          by_contra hgt; have : 2 ^ 20 ≤ 2 ^ (x.factorization p) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hst := stripP_spec hp 20 x 0 hx hfp
        dsimp only at hst
        set res := stripP p 20 x 0
        have hx_eq : x = res.1 * p ^ res.2 := by simpa using hst.1.symm
        have hrpos : 0 < res.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hx_eq; omega
        have hrle : res.1 ≤ x := by
          have : 1 ≤ p ^ res.2 := Nat.one_le_pow _ _ hp.pos
          nlinarith [hx_eq]
        have hcop : Nat.Coprime res.1 (p ^ res.2) :=
          Nat.Coprime.pow_right res.2 ((hp.coprime_iff_not_dvd.mpr hst.2.2).symm)
        have hcov' : ∀ q, q.Prime → q * q ≤ res.1 → q ∣ res.1 → q ∈ ps := by
          intro q hq hq2 hqd
          have hqx : q ∣ x := dvd_trans hqd ⟨p ^ res.2, hx_eq⟩
          have hmem := hcov q hq (by omega) hqx
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact (hst.2.2 hqd).elim
          · exact hmem
        rw [v2fAux_eq ps res.1 (acc + v2Pow p res.2) hrpos (by omega) hsort.2
          (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) hcov']
        have hp_le_x : p ≤ x := Nat.le_of_dvd hx hd
        rw [hx_eq, v2_f_mul hrpos (pow_pos hp.pos _) hcop, ← v2Pow_eq hp (by omega)]
        omega
      · have hmod : ¬ (x % p == 0) = true := by
          simp only [beq_iff_eq]; intro h; exact hd (Nat.dvd_of_mod_eq_zero h)
        rw [if_neg hmod]
        have hcov' : ∀ q, q.Prime → q * q ≤ x → q ∣ x → q ∈ ps := by
          intro q hq hq2 hqd
          have hmem := hcov q hq hq2 hqd
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact (hd hqd).elim
          · exact hmem
        exact v2fAux_eq ps x acc hx hxle hsort.2
          (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) hcov'

private lemma v2fOf_eq {x : ℕ} (hx : 0 < x) (hxle : x ≤ 403225) :
    v2fOf x = (f x).factorization 2 := by
  unfold v2fOf
  rw [v2fAux_eq primes635 x 0 hx hxle primes635_sorted primes635_prime, zero_add]
  intro q hq hq2 _
  exact primes635_complete q hq (by nlinarith)

private def fPowB (p e : ℕ) : ℕ :=
  if e == 0 then 1
  else (p - 1) * p ^ (e - 1) * (if p == 2 then 1 else prevPrimeB p) ^ e

private lemma fPowB_eq {p e : ℕ} (hp : p.Prime) (hle : p ≤ 403225) (hne : fPowB p e ≠ 0) :
    fPowB p e = f (p ^ e) := by
  by_cases he : e = 0
  · subst he
    rw [fPowB, if_pos (by decide), pow_zero, f_one]
  · have hbe : ¬ ((e == 0) = true) := by simp [he]
    rw [fPowB, if_neg hbe] at hne ⊢
    rw [f_prime_pow hp (Nat.pos_of_ne_zero he)]
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos (by decide), if_pos rfl]
    · have hbp : ¬ ((p == 2) = true) := by simp [hp2]
      rw [if_neg hbp] at hne ⊢
      rw [if_neg hp2]
      have hpp_ne : prevPrimeB p ≠ 0 := by
        intro h0; rw [h0, zero_pow he, mul_zero] at hne; exact hne rfl
      rw [prevPrimeB_eq hp (by have := hp.two_le; omega) hle hpp_ne]

private def fAux : List ℕ → ℕ → ℕ → ℕ
  | [], x, acc => if x ≤ 1 then acc else acc * fPowB x 1
  | p :: ps, x, acc =>
    if p * p > x then
      if x ≤ 1 then acc else acc * fPowB x 1
    else if x % p == 0 then
      let res := stripP p 20 x 0
      fAux ps res.1 (acc * fPowB p res.2)
    else
      fAux ps x acc

private def fOf (x : ℕ) : ℕ := fAux primes635 x 1

private lemma fAux_zero : ∀ (ps : List ℕ) (x : ℕ), fAux ps x 0 = 0
  | [], x => by unfold fAux; split <;> simp
  | p :: ps, x => by
    unfold fAux
    split
    · split <;> simp
    · split
      · simp only [zero_mul]; exact fAux_zero ps _
      · exact fAux_zero ps x

private lemma fAux_eq :
    ∀ (ps : List ℕ) (x acc : ℕ),
      0 < x → x ≤ 403225 →
      ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime) →
      (∀ q, q.Prime → q * q ≤ x → q ∣ x → q ∈ ps) →
      fAux ps x acc ≠ 0 →
      fAux ps x acc = acc * f x
  | [], x, acc, hx, hxle, _, _, hcov, hne => by
    unfold fAux at hne ⊢
    by_cases hx1 : x ≤ 1
    · have : x = 1 := by omega
      subst this; simp [f_one]
    · rw [if_neg hx1] at hne ⊢
      have hxpr : x.Prime := prime_of_no_small_div (by omega) hxle (fun q hq hq2 hqd =>
        absurd (hcov q hq hq2 hqd) (by simp))
      rw [fPowB_eq hxpr hxle (right_ne_zero_of_mul hne), pow_one]
  | p :: ps, x, acc, hx, hxle, hsort, hpr, hcov, hne => by
    rw [List.pairwise_cons] at hsort
    have hp : p.Prime := hpr p List.mem_cons_self
    unfold fAux at hne ⊢
    by_cases hgt : p * p > x
    · rw [if_pos hgt] at hne ⊢
      by_cases hx1 : x ≤ 1
      · have : x = 1 := by omega
        subst this; simp [f_one]
      · rw [if_neg hx1] at hne ⊢
        have hxpr : x.Prime := prime_of_no_small_div (by omega) hxle (fun q hq hq2 hqd => by
          have hmem := hcov q hq hq2 hqd
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · omega
          · have := hsort.1 q hmem; nlinarith)
        rw [fPowB_eq hxpr hxle (right_ne_zero_of_mul hne), pow_one]
    · rw [if_neg hgt] at hne ⊢
      by_cases hd : p ∣ x
      · have hmod : (x % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        rw [if_pos hmod] at hne ⊢
        have hfp : x.factorization p ≤ 20 := by
          have h1 : 2 ^ (x.factorization p) ≤ p ^ (x.factorization p) := Nat.pow_le_pow_left hp.two_le _
          have h2 : p ^ (x.factorization p) ≤ x := Nat.le_of_dvd hx (Nat.ordProj_dvd x p)
          by_contra hgt; have : 2 ^ 20 ≤ 2 ^ (x.factorization p) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hst := stripP_spec hp 20 x 0 hx hfp
        dsimp only at hst
        set res := stripP p 20 x 0
        have hx_eq : x = res.1 * p ^ res.2 := by simpa using hst.1.symm
        have hrpos : 0 < res.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hx_eq; omega
        have hrle : res.1 ≤ x := by
          have : 1 ≤ p ^ res.2 := Nat.one_le_pow _ _ hp.pos
          nlinarith [hx_eq]
        have hcop : Nat.Coprime res.1 (p ^ res.2) :=
          Nat.Coprime.pow_right res.2 ((hp.coprime_iff_not_dvd.mpr hst.2.2).symm)
        have hcov' : ∀ q, q.Prime → q * q ≤ res.1 → q ∣ res.1 → q ∈ ps := by
          intro q hq hq2 hqd
          have hqx : q ∣ x := dvd_trans hqd ⟨p ^ res.2, hx_eq⟩
          have hmem := hcov q hq (by omega) hqx
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact (hst.2.2 hqd).elim
          · exact hmem
        have hfp_ne : fPowB p res.2 ≠ 0 := by
          intro h0
          have : acc * fPowB p res.2 = 0 := by rw [h0, mul_zero]
          dsimp only at hne
          rw [this, fAux_zero] at hne
          exact hne rfl
        rw [fAux_eq ps res.1 (acc * fPowB p res.2) hrpos (by omega) hsort.2
          (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) hcov' hne]
        have hp_le_x : p ≤ x := Nat.le_of_dvd hx hd
        rw [hx_eq, f_mul hrpos.ne' (pow_ne_zero _ hp.ne_zero) hcop, fPowB_eq hp (by omega) hfp_ne]
        ring
      · have hmod : ¬ (x % p == 0) = true := by
          simp only [beq_iff_eq]; intro h; exact hd (Nat.dvd_of_mod_eq_zero h)
        rw [if_neg hmod] at hne ⊢
        have hcov' : ∀ q, q.Prime → q * q ≤ x → q ∣ x → q ∈ ps := by
          intro q hq hq2 hqd
          have hmem := hcov q hq hq2 hqd
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact (hd hqd).elim
          · exact hmem
        exact fAux_eq ps x acc hx hxle hsort.2
          (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) hcov' hne

private lemma fOf_eq {x : ℕ} (hx : 0 < x) (hxle : x ≤ 403225) (hne : fOf x ≠ 0) : fOf x = f x := by
  unfold fOf at hne ⊢
  rw [fAux_eq primes635 x 1 hx hxle primes635_sorted primes635_prime _ hne, one_mul]
  intro q hq hq2 _
  exact primes635_complete q hq (by nlinarith)

private def fUpper3Ok (sig fn : ℕ) : Bool :=
  if sig % 2 == 0 then
    let a := v2Nat 20 sig
    let b := v3Nat 13 sig
    if b == 0 then
      decide (sig * sig < 2 ^ (a + 1) * fn)
    else
      decide (2 ^ (b + 1) * (sig * sig) < 2 ^ (a + 1) * 3 ^ (b + 1) * fn)
  else false

private lemma fUpper3Ok_sound {sig fn : ℕ} (hsig_pos : 0 < sig) (hsig_le : sig ≤ 403225)
    (hok : fUpper3Ok sig fn = true) : f sig < fn := by
  unfold fUpper3Ok at hok
  split at hok
  · rename_i hmod
    have heven : 2 ∣ sig := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
    have ha_le : sig.factorization 2 ≤ 20 := by
      have : 2 ^ (sig.factorization 2) ≤ sig := Nat.le_of_dvd hsig_pos (Nat.ordProj_dvd sig 2)
      by_contra hgt
      have : 2 ^ 20 ≤ 2 ^ (sig.factorization 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hb_le : sig.factorization 3 ≤ 13 := by
      have : 3 ^ (sig.factorization 3) ≤ sig := Nat.le_of_dvd hsig_pos (Nat.ordProj_dvd sig 3)
      by_contra hgt
      have : 3 ^ 13 ≤ 3 ^ (sig.factorization 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha_eq : v2Nat 20 sig = sig.factorization 2 := v2Nat_eq 20 sig hsig_pos ha_le
    have hb_eq : v3Nat 13 sig = sig.factorization 3 := v3Nat_eq 13 sig hsig_pos hb_le
    have hup := f_upper_even_3 hsig_pos heven
    dsimp only at hok
    rw [ha_eq, hb_eq] at hok
    by_cases hb0 : sig.factorization 3 = 0
    · simp only [hb0, beq_self_eq_true, ite_true, decide_eq_true_eq] at hok
      simp only [hb0, ite_true, mul_one, one_mul] at hup
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hup hok)
    · simp only [show (sig.factorization 3 == 0) = false by simp [hb0], Bool.false_eq_true,
        ite_false, decide_eq_true_eq] at hok
      simp only [hb0, ite_false] at hup
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hup hok)
  · simp at hok

private def checkOne (sig v2f fn : ℕ) : Bool :=
  decide (sig ≤ 403225) &&
  (fUpper3Ok sig fn || (v2fOf sig != v2f) || (let fs := fOf sig; fs != 0 && fs != fn))

private lemma checkOne_sound {n sig v2f fn : ℕ} (hn2 : 2 ≤ n)
    (hsig : sig = sigma 1 n) (hv2f : v2f = (f n).factorization 2) (hfn : fn = f n)
    (h : checkOne sig v2f fn = true) : a n ≠ 0 := by
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at h
  have hsig_pos : 0 < sig := by
    rw [hsig]
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hle : 1 ≤ sigma 1 n := by
      simpa [sigma_apply] using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1
    omega
  unfold a
  intro ha0
  have hfeq : f (sigma 1 n) = f n := by omega
  rw [← hsig] at hfeq
  rcases h.2 with (hup | hv) | ⟨hfs_ne0, hfs_ne⟩
  · have hlt := fUpper3Ok_sound hsig_pos h.1 hup
    omega
  · rw [v2fOf_eq hsig_pos h.1, hv2f, hfeq] at hv
    exact hv rfl
  · rw [fOf_eq hsig_pos h.1 hfs_ne0, hfn, hfeq] at hfs_ne
    exact hfs_ne rfl

private lemma sigma_prime_pow_eq {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

private def dfsPow (go : ℕ → ℕ → ℕ → ℕ → Bool) (p pp n sig v2f fn : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, e, pe, ssum, fp =>
    if n * pe > 100000 then true
    else
      go (n * pe) (sig * ssum) (v2f + v2Pow p e) (fn * fp) &&
      dfsPow go p pp n sig v2f fn fuel (e + 1) (pe * p) (ssum + pe * p)
        (if e == 0 then (p - 1) * pp else fp * p * pp)

private def dfsSmooth : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], n, sig, v2f, fn => if n < 2 then true else checkOne sig v2f fn
  | (p, pp) :: rest, n, sig, v2f, fn =>
    if n * p > 100000 then (if n < 2 then true else checkOne sig v2f fn)
    else dfsPow (dfsSmooth rest) p pp n sig v2f fn 18 0 1 1 1

private lemma dfsPow_sound (go : ℕ → ℕ → ℕ → ℕ → Bool) (p pp n sig v2f fn : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpp : pp = prevP p) :
    ∀ fuel e,
      dfsPow go p pp n sig v2f fn fuel e (p ^ e) (∑ i ∈ Finset.range (e + 1), p ^ i) (f (p ^ e)) = true →
      ∀ j, e ≤ j → j < e + fuel → n * p ^ j ≤ 100000 →
        go (n * p ^ j) (sig * ∑ i ∈ Finset.range (j + 1), p ^ i)
          (v2f + v2Pow p j) (fn * f (p ^ j)) = true
  | 0, _, _, _, hj1, hj2, _ => by omega
  | fuel + 1, e, h, j, hj1, hj2, hle => by
    unfold dfsPow at h
    have hle_e : n * p ^ e ≤ 100000 := by
      have : p ^ e ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      nlinarith
    rw [if_neg (by omega), Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
    · exact h.1
    · have h1 : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
      have h2 : (∑ i ∈ Finset.range (e + 1), p ^ i) + p ^ e * p =
          ∑ i ∈ Finset.range (e + 1 + 1), p ^ i := by
        rw [h1, ← Finset.sum_range_succ]
      have h3 : (if e == 0 then (p - 1) * pp else f (p ^ e) * p * pp) = f (p ^ (e + 1)) := by
        rw [f_prime_pow hp (Nat.succ_pos e)]
        simp only [show p ≠ 2 by omega, ite_false]
        by_cases he0 : e = 0
        · subst he0; simp [hpp]
        · simp only [show (e == 0) = false by simp [he0], Bool.false_eq_true, ite_false]
          rw [f_prime_pow hp (Nat.pos_of_ne_zero he0)]
          simp only [show p ≠ 2 by omega, ite_false, hpp]
          have hpe : p ^ (e - 1) * p = p ^ e := by
            rw [← pow_succ]; congr 1; omega
          rw [pow_succ (prevP p) e]
          calc (p - 1) * p ^ (e - 1) * prevP p ^ e * p * prevP p
              = (p - 1) * (p ^ (e - 1) * p) * (prevP p ^ e * prevP p) := by ring
            _ = (p - 1) * p ^ e * (prevP p ^ e * prevP p) := by rw [hpe]
      have hrec := h.2
      rw [h2, h1, h3] at hrec
      exact dfsPow_sound go p pp n sig v2f fn hp hp3 hpp fuel (e + 1) hrec j (by omega) (by omega) hle

private lemma dfsSmooth_sound :
    ∀ (ps : List (ℕ × ℕ)) (n sig v2f fn : ℕ),
      dfsSmooth ps n sig v2f fn = true →
      0 < n → sig = sigma 1 n → v2f = (f n).factorization 2 → fn = f n →
      (ps.map (·.1)).Pairwise (· < ·) →
      (∀ t ∈ ps, t.1.Prime ∧ 3 ≤ t.1 ∧ t.1 ≤ 313 ∧ t.2 = prevP t.1) →
      (∀ t ∈ ps, ¬ t.1 ∣ n) →
      ∀ k, 0 < k → (∀ q ∈ k.primeFactors, q ∈ ps.map (·.1)) →
        2 ≤ n * k → n * k ≤ 100000 → a (n * k) ≠ 0
  | [], n, sig, v2f, fn, h, _, hsig, hv2f, hfn, _, _, _, k, hk, hkpf, h2, h100 => by
    have hk1 : k = 1 := by
      by_contra hne
      have hmp := Nat.minFac_prime hne
      have hmem : k.minFac ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmp, Nat.minFac_dvd k, hk.ne'⟩
      exact absurd (hkpf _ hmem) (by simp)
    subst hk1
    simp only [mul_one] at h2 h100 ⊢
    unfold dfsSmooth at h
    rw [if_neg (by omega)] at h
    exact checkOne_sound h2 hsig hv2f hfn h
  | (p, pp) :: rest, n, sig, v2f, fn, h, hn, hsig, hv2f, hfn, hsort, hpr, hnd, k, hk, hkpf, h2, h100 => by
    simp only [List.map_cons, List.pairwise_cons] at hsort
    have ⟨hp, hp3, hple, hpp⟩ := hpr (p, pp) List.mem_cons_self
    dsimp only at hp hp3 hple hpp
    unfold dfsSmooth at h
    by_cases hgt : n * p > 100000
    · rw [if_pos hgt] at h
      have hk1 : k = 1 := by
        by_contra hne
        have hmp := Nat.minFac_prime hne
        have hmd := Nat.minFac_dvd k
        have hmem : k.minFac ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hmp, hmd, hk.ne'⟩
        have hin := hkpf _ hmem
        simp only [List.map_cons, List.mem_cons] at hin
        have hgep : p ≤ k.minFac := by
          rcases hin with heq | hrest
          · omega
          · exact le_of_lt (hsort.1 _ hrest)
        have hle_k : k.minFac ≤ k := Nat.le_of_dvd hk hmd
        nlinarith
      subst hk1
      simp only [mul_one] at h2 h100 ⊢
      rw [if_neg (by omega)] at h
      exact checkOne_sound h2 hsig hv2f hfn h
    · rw [if_neg hgt] at h
      set e := k.factorization p
      set k' := k / p ^ e
      have hkmul : k = p ^ e * k' := (Nat.mul_div_cancel' (Nat.ordProj_dvd k p)).symm
      have hk'pos : 0 < k' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hkmul; omega
      have hpk' : ¬ p ∣ k' := by
        intro hd
        have hpe1 : p ^ (e + 1) ∣ k := by rw [hkmul, pow_succ]; exact Nat.mul_dvd_mul_left _ hd
        have := (hp.pow_dvd_iff_le_factorization hk.ne').mp hpe1
        omega
      have he18 : e < 18 := by
        have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h2' : p ^ e ≤ k := Nat.le_of_dvd hk (Nat.ordProj_dvd k p)
        have h3' : k ≤ 100000 := by nlinarith
        by_contra hge
        have : 2 ^ 18 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hnpe_le : n * p ^ e ≤ 100000 := by
        have : n * p ^ e ≤ n * (p ^ e * k') := Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right _ hk'pos)
        rw [← hkmul] at this; omega
      have hstep := dfsPow_sound (dfsSmooth rest) p pp n sig v2f fn hp hp3 hpp 18 0
        (by simpa [f_one] using h) e (Nat.zero_le e) (by omega) hnpe_le
      have hcop_np : Nat.Coprime n (p ^ e) :=
        Nat.Coprime.pow_right e ((hp.coprime_iff_not_dvd.mpr (hnd (p, pp) List.mem_cons_self)).symm)
      have hsig' : sig * (∑ i ∈ Finset.range (e + 1), p ^ i) = sigma 1 (n * p ^ e) := by
        rw [hsig, ← sigma_prime_pow_eq hp, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_np]
      have hv2f' : v2f + v2Pow p e = (f (n * p ^ e)).factorization 2 := by
        rw [hv2f, v2Pow_eq hp (by omega), v2_f_mul hn (pow_pos hp.pos e) hcop_np]
      have hfn' : fn * f (p ^ e) = f (n * p ^ e) := by
        rw [hfn, f_mul hn.ne' (pow_ne_zero _ hp.ne_zero) hcop_np]
      have hnd' : ∀ t ∈ rest, ¬ t.1 ∣ n * p ^ e := by
        intro t ht hqd
        have hqp := (hpr t (List.mem_cons_of_mem _ ht)).1
        rcases hqp.dvd_mul.mp hqd with hqn | hqp'
        · exact hnd t (List.mem_cons_of_mem _ ht) hqn
        · have hqp'' : t.1 ∣ p := hqp.dvd_of_dvd_pow hqp'
          rcases hp.eq_one_or_self_of_dvd t.1 hqp'' with h1 | h2'
          · exact hqp.ne_one h1
          · have := hsort.1 t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩); omega
      have hk'pf : ∀ q ∈ k'.primeFactors, q ∈ rest.map (·.1) := by
        intro q hq
        have hqm := Nat.mem_primeFactors.mp hq
        have hqk : q ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqm.1, dvd_trans hqm.2.1 ⟨p ^ e, by rw [hkmul, mul_comm]⟩, hk.ne'⟩
        have hmem := hkpf q hqk
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact (hpk' hqm.2.1).elim
        · exact hmem
      have hassoc : n * k = (n * p ^ e) * k' := by rw [hkmul, mul_assoc]
      rw [hassoc] at h2 h100 ⊢
      exact dfsSmooth_sound rest (n * p ^ e) _ _ _ hstep (Nat.mul_pos hn (pow_pos hp.pos e))
        hsig' hv2f' hfn' hsort.2 (fun t ht => hpr t (List.mem_cons_of_mem _ ht)) hnd'
        k' hk'pos hk'pf h2 h100

private def oddPrimes313 : List (ℕ × ℕ) :=
  primes313.tail.zip primes313

private lemma oddPrimes313_map : oddPrimes313.map (·.1) = primes313.tail := by decide +kernel

private lemma oddPrimes313_valid :
    oddPrimes313.all (fun t => decide (3 ≤ t.1 ∧ t.1 ≤ 313 ∧ t.2 = prevPrimeB t.1 ∧ t.2 ≠ 0)) = true := by
  decide +kernel

private lemma oddPrimes313_pr :
    ∀ t ∈ oddPrimes313, t.1.Prime ∧ 3 ≤ t.1 ∧ t.1 ≤ 313 ∧ t.2 = prevP t.1 := by
  intro t ht
  have hv := of_decide_eq_true (List.all_eq_true.mp oddPrimes313_valid t ht)
  have hmem : t.1 ∈ primes313.tail := by
    rw [← oddPrimes313_map]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
  have hpr : t.1.Prime := primes313_prime t.1 (List.mem_of_mem_tail hmem)
  have hpp : t.2 = prevP t.1 := by
    rw [hv.2.2.1]
    exact prevPrimeB_eq hpr hv.1 (by omega) (by rw [← hv.2.2.1]; exact hv.2.2.2)
  exact ⟨hpr, hv.1, hv.2.1, hpp⟩

set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_0 : dfsSmooth oddPrimes313.tail 1 1 0 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_1 : dfsSmooth oddPrimes313.tail 3 4 2 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_2 : dfsSmooth oddPrimes313.tail 9 13 3 24 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_3 : dfsSmooth oddPrimes313.tail 27 40 4 144 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_4 : dfsSmooth oddPrimes313.tail 81 121 5 864 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_5 : dfsSmooth oddPrimes313.tail 243 364 6 5184 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_6 : dfsSmooth oddPrimes313.tail 729 1093 7 31104 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_7 : dfsSmooth oddPrimes313.tail 2187 3280 8 186624 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_8 : dfsSmooth oddPrimes313.tail 6561 9841 9 1119744 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_9 : dfsSmooth oddPrimes313.tail 19683 29524 10 6718464 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_0_e3_10 : dfsSmooth oddPrimes313.tail 59049 88573 11 40310784 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_1 : dfsSmooth oddPrimes313 2 3 0 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_2 : dfsSmooth oddPrimes313 4 7 1 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_3 : dfsSmooth oddPrimes313 8 15 2 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_4 : dfsSmooth oddPrimes313 16 31 3 8 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_5 : dfsSmooth oddPrimes313 32 63 4 16 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_6 : dfsSmooth oddPrimes313 64 127 5 32 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_7 : dfsSmooth oddPrimes313 128 255 6 64 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_8 : dfsSmooth oddPrimes313 256 511 7 128 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_9 : dfsSmooth oddPrimes313 512 1023 8 256 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_10 : dfsSmooth oddPrimes313 1024 2047 9 512 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_11 : dfsSmooth oddPrimes313 2048 4095 10 1024 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_12 : dfsSmooth oddPrimes313 4096 8191 11 2048 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_13 : dfsSmooth oddPrimes313 8192 16383 12 4096 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_14 : dfsSmooth oddPrimes313 16384 32767 13 8192 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_15 : dfsSmooth oddPrimes313 32768 65535 14 16384 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma smooth_e2_16 : dfsSmooth oddPrimes313 65536 131071 15 32768 = true := by decide +kernel

private lemma smooth_all {n : ℕ} (hn2 : 2 ≤ n) (hn100 : n ≤ 100000)
    (hsm : ∀ q ∈ n.primeFactors, q ≤ 313) : a n ≠ 0 := by
  set e := n.factorization 2
  set k := n / 2 ^ e
  have hmul : n = 2 ^ e * k := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
  have h2k : ¬ 2 ∣ k := by
    intro hd
    have h2e1 : 2 ^ (e + 1) ∣ n := by rw [hmul, pow_succ]; exact Nat.mul_dvd_mul_left _ hd
    have := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mp h2e1
    omega
  have he16 : e ≤ 16 := by
    have : 2 ^ e ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)
    by_contra hgt
    have : 2 ^ 17 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hkpf : ∀ q ∈ k.primeFactors, q ∈ oddPrimes313.map (·.1) := by
    rw [oddPrimes313_map]
    intro q hq
    have hqm := Nat.mem_primeFactors.mp hq
    have hqn : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqm.1, dvd_trans hqm.2.1 ⟨2 ^ e, by rw [hmul, mul_comm]⟩, by omega⟩
    have hmem := primes313_complete q hqm.1 (hsm q hqn)
    have hne2 : q ≠ 2 := fun h => h2k (h ▸ hqm.2.1)
    have hhead : primes313 = 2 :: primes313.tail := rfl
    rw [hhead, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact (hne2 rfl).elim
    · exact hmem
  have htail_sort : (oddPrimes313.map (·.1)).Pairwise (· < ·) := by
    rw [oddPrimes313_map]
    have h := primes313_sorted
    have hhead : primes313 = 2 :: primes313.tail := rfl
    rw [hhead, List.pairwise_cons] at h
    exact h.2
  by_cases he0 : e = 0
  · rw [he0, pow_zero, one_mul] at hmul
    rw [hmul] at hn2 hn100 ⊢
    set b := k.factorization 3
    set m := k / 3 ^ b
    have hkmul : k = 3 ^ b * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd k 3)).symm
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hkmul; omega
    have h3m : ¬ 3 ∣ m := by
      intro hd
      have h3b1 : 3 ^ (b + 1) ∣ k := by rw [hkmul, pow_succ]; exact Nat.mul_dvd_mul_left _ hd
      have := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega)).mp h3b1
      omega
    have hb10 : b ≤ 10 := by
      have : 3 ^ b ≤ k := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k 3)
      by_contra hgt
      have : 3 ^ 11 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hhead3 : oddPrimes313 = (3, 2) :: oddPrimes313.tail := rfl
    have hsort5 : (oddPrimes313.tail.map (·.1)).Pairwise (· < ·) := by
      have h := htail_sort
      rw [hhead3, List.map_cons, List.pairwise_cons] at h
      exact h.2
    have hpr5 : ∀ t ∈ oddPrimes313.tail, t.1.Prime ∧ 3 ≤ t.1 ∧ t.1 ≤ 313 ∧ t.2 = prevP t.1 :=
      fun t ht => oddPrimes313_pr t (List.mem_of_mem_tail ht)
    have hnd3 : ∀ t ∈ oddPrimes313.tail, ¬ t.1 ∣ 3 ^ b := by
      intro t ht hqd
      have hqp := (hpr5 t ht).1
      have hq3 := hqp.dvd_of_dvd_pow hqd
      have hq_gt : 3 < t.1 := by
        have h := htail_sort
        rw [hhead3, List.map_cons, List.pairwise_cons] at h
        exact h.1 t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
      have := Nat.le_of_dvd (by decide) hq3
      omega
    have hmpf : ∀ q ∈ m.primeFactors, q ∈ oddPrimes313.tail.map (·.1) := by
      intro q hq
      have hqm := Nat.mem_primeFactors.mp hq
      have hqk : q ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqm.1, dvd_trans hqm.2.1 ⟨3 ^ b, by rw [hkmul, mul_comm]⟩, by omega⟩
      have hmem := hkpf q hqk
      rw [hhead3, List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact (h3m hqm.2.1).elim
      · exact hmem
    have hsig3 : (3 ^ (b + 1) - 1) / 2 = sigma 1 (3 ^ b) := by
      rw [sigma_prime_pow_eq (by decide : Nat.Prime 3)]
      clear * -
      induction b with
      | zero => decide
      | succ b ih =>
        rw [Finset.sum_range_succ, ← ih]
        have h1 : 1 ≤ 3 ^ (b + 1) := Nat.one_le_pow _ _ (by decide)
        have h2 : 2 ∣ 3 ^ (b + 1) - 1 := by
          have : 3 ^ (b + 1) % 2 = 1 := by
            induction (b + 1) with
            | zero => decide
            | succ n ihn => rw [pow_succ]; omega
          omega
        rw [pow_succ (3 : ℕ) (b + 1)]
        omega
    have hv2_3 : (if b = 0 then 0 else 1 + b) = (f (3 ^ b)).factorization 2 := by
      rw [← v2Pow_eq (by decide : Nat.Prime 3) (by decide)]
      unfold v2Pow
      by_cases hb0 : b = 0 <;> simp [hb0]
    have hf_3 : (if b = 0 then 1 else 2 ^ (b + 1) * 3 ^ (b - 1)) = f (3 ^ b) := by
      by_cases hb0 : b = 0
      · rw [hb0]; simp [f_one]
      · simp only [hb0, ite_false]
        rw [f_prime_pow (by decide : Nat.Prime 3) (by omega)]
        simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, prevP_3, show 3 - 1 = 2 by decide]
        rw [pow_succ]; ring
    rw [hkmul] at hn2 hn100 ⊢
    have hdfs : dfsSmooth oddPrimes313.tail (3 ^ b) ((3 ^ (b + 1) - 1) / 2)
        (if b = 0 then 0 else 1 + b) (if b = 0 then 1 else 2 ^ (b + 1) * 3 ^ (b - 1)) = true := by
      interval_cases b
      · exact smooth_e2_0_e3_0
      · exact smooth_e2_0_e3_1
      · exact smooth_e2_0_e3_2
      · exact smooth_e2_0_e3_3
      · exact smooth_e2_0_e3_4
      · exact smooth_e2_0_e3_5
      · exact smooth_e2_0_e3_6
      · exact smooth_e2_0_e3_7
      · exact smooth_e2_0_e3_8
      · exact smooth_e2_0_e3_9
      · exact smooth_e2_0_e3_10
    exact dfsSmooth_sound oddPrimes313.tail (3 ^ b) _ _ _
      hdfs (pow_pos (by decide) b) hsig3 hv2_3 hf_3 hsort5 hpr5 hnd3 m hmpos hmpf hn2 hn100
  · have hnd2 : ∀ t ∈ oddPrimes313, ¬ t.1 ∣ 2 ^ e := by
      intro t ht hqd
      have ⟨hqp, ht3, _, _⟩ := oddPrimes313_pr t ht
      have hq2 := hqp.dvd_of_dvd_pow hqd
      have := Nat.le_of_dvd (by decide) hq2
      omega
    have hsig2 : 2 ^ (e + 1) - 1 = sigma 1 (2 ^ e) := by
      rw [sigma_prime_pow_eq (by decide : Nat.Prime 2)]
      clear * -
      induction e with
      | zero => decide
      | succ e ih =>
        rw [Finset.sum_range_succ, ← ih]
        have : 1 ≤ 2 ^ (e + 1) := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ (2 : ℕ) (e + 1)]
        omega
    have hv2_2 : (e - 1) = (f (2 ^ e)).factorization 2 := by
      rw [← v2Pow_eq (by decide : Nat.Prime 2) (by decide)]
      unfold v2Pow
      simp [he0]
    have hf_2 : 2 ^ (e - 1) = f (2 ^ e) := by
      rw [f_prime_pow (by decide : Nat.Prime 2) (by omega)]
      simp
    rw [hmul] at hn2 hn100 ⊢
    have hdfs : dfsSmooth oddPrimes313 (2 ^ e) (2 ^ (e + 1) - 1) (e - 1) (2 ^ (e - 1)) = true := by
      interval_cases e
      · exact absurd rfl he0
      · exact smooth_e2_1
      · exact smooth_e2_2
      · exact smooth_e2_3
      · exact smooth_e2_4
      · exact smooth_e2_5
      · exact smooth_e2_6
      · exact smooth_e2_7
      · exact smooth_e2_8
      · exact smooth_e2_9
      · exact smooth_e2_10
      · exact smooth_e2_11
      · exact smooth_e2_12
      · exact smooth_e2_13
      · exact smooth_e2_14
      · exact smooth_e2_15
      · exact smooth_e2_16
    exact dfsSmooth_sound oddPrimes313 (2 ^ e) _ _ _
      hdfs (pow_pos (by decide) e) hsig2 hv2_2 hf_2 htail_sort oddPrimes313_pr hnd2 k hkpos hkpf hn2 hn100

-- Part B1: Prime ladder proves 9 * p <= 10 * prevP p for all primes p in [317, 100000]
private def ladder : List ℕ :=
[
  307, 337, 373, 409, 449, 491, 541, 601, 661, 733, 811, 887,
  983, 1091, 1201, 1327, 1471, 1627, 1801, 1999, 2221, 2467, 2741, 3041,
  3373, 3739, 4153, 4603, 5113, 5669, 6287, 6983, 7757, 8609, 9551, 10607,
  11783, 13063, 14503, 16111, 17891, 19867, 22073, 24517, 27241, 30259, 33619, 37339,
  41479, 46073, 51169, 56843, 63149, 70163, 77951, 86599, 96221, 100193
]

private def checkLadder : List ℕ → Bool
  | [] => true
  | [q] => isPrimeB q && decide (100000 ≤ q)
  | q1 :: q2 :: rest =>
    isPrimeB q1 && decide (q1 < q2 ∧ 9 * q2 ≤ 10 * q1 ∧ q1 ≤ 403225) && checkLadder (q2 :: rest)

private lemma ladder_ok : checkLadder ladder = true := by decide +kernel

private lemma checkLadder_sound :
    ∀ L, checkLadder L = true →
      ∀ q0, L.head? = some q0 →
      ∀ p, p.Prime → q0 < p → p ≤ 100000 → 9 * p ≤ 10 * prevP p
  | [], _, _, h0, _, _, _, _ => by cases h0
  | [q], h, q0, h0, p, _, hgt, hle => by
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  | q1 :: q2 :: rest, h, q0, h0, p, hp, hgt, hle => by
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hp2 : p ≤ q2
    · have hq1_pr : q1.Prime := (isPrimeB_iff h.1.2.2.2).mp h.1.1
      have hq1_le : q1 ≤ prevP p := le_prevP_of_prime_lt hp hq1_pr hgt
      nlinarith [h.1.2.2.1]
    · exact checkLadder_sound (q2 :: rest) h.2 q2 rfl p hp (by omega) hle

private lemma prevP_ge_nine_tenths {p : ℕ} (hp : p.Prime) (hlo : 317 ≤ p) (hhi : p ≤ 100000) :
    9 * p ≤ 10 * prevP p :=
  checkLadder_sound ladder ladder_ok 307 rfl p hp (by omega) hhi

private def badMList : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (2, 3, 0, 1),
  (4, 7, 1, 2),
  (6, 12, 2, 4),
  (8, 15, 2, 4),
  (9, 13, 3, 24),
  (10, 18, 2, 12),
  (12, 28, 3, 8),
  (16, 31, 3, 8),
  (18, 39, 3, 24),
  (20, 42, 3, 24),
  (22, 36, 1, 70),
  (24, 60, 4, 16),
  (25, 31, 2, 180),
  (26, 42, 2, 132),
  (28, 56, 2, 60),
  (30, 72, 4, 48),
  (32, 63, 4, 16),
  (34, 54, 4, 208),
  (36, 91, 4, 48),
  (40, 90, 4, 48),
  (44, 84, 2, 140),
  (45, 78, 5, 288),
  (48, 124, 5, 32),
  (50, 93, 2, 180),
  (52, 98, 3, 264),
  (54, 120, 4, 144),
  (56, 120, 3, 120),
  (58, 90, 2, 644),
  (60, 168, 5, 96),
  (64, 127, 5, 32),
  (66, 144, 3, 280),
  (68, 126, 5, 416),
  (70, 144, 3, 360),
  (72, 195, 5, 96),
  (74, 114, 2, 1116),
  (75, 124, 4, 720),
  (76, 140, 2, 612),
  (78, 168, 4, 528),
  (80, 186, 5, 96),
  (81, 121, 5, 864),
  (82, 126, 3, 1480),
  (84, 224, 4, 240),
  (88, 180, 3, 280),
  (90, 234, 5, 288),
  (92, 168, 2, 836),
  (96, 252, 6, 64),
  (98, 171, 1, 1050),
  (99, 156, 4, 1680),
  (100, 217, 3, 360),
  (102, 216, 6, 832),
  (104, 210, 4, 528),
  (106, 162, 2, 2444),
  (108, 280, 5, 288),
  (110, 216, 3, 840),
  (112, 248, 4, 240),
  (116, 210, 3, 1288),
  (117, 182, 5, 3168),
  (120, 360, 6, 192),
  (122, 186, 2, 3540),
  (126, 312, 4, 720),
  (128, 255, 6, 64),
  (130, 252, 4, 1584),
  (132, 336, 4, 560),
  (136, 270, 6, 832),
  (140, 336, 4, 720),
  (144, 403, 6, 192),
  (146, 222, 3, 5112),
  (148, 266, 3, 2232),
  (150, 372, 4, 720),
  (152, 300, 3, 1224),
  (153, 234, 7, 4992),
  (156, 392, 5, 1056),
  (160, 378, 6, 192),
  (162, 363, 5, 864),
  (164, 294, 4, 2960),
  (168, 480, 5, 480),
  (170, 324, 6, 2496),
  (172, 308, 2, 3444),
  (174, 360, 4, 2576),
  (176, 372, 4, 560),
  (178, 270, 3, 7304),
  (180, 546, 6, 576),
  (184, 360, 3, 1672),
  (190, 360, 3, 3672),
  (192, 508, 7, 128),
  (194, 294, 5, 8544),
  (196, 399, 2, 2100),
  (198, 468, 4, 1680),
  (200, 465, 4, 720),
  (202, 306, 2, 9700),
  (204, 504, 7, 1664),
  (208, 434, 5, 1056),
  (210, 576, 5, 1440),
  (212, 378, 3, 4888),
  (216, 600, 6, 576),
  (218, 330, 2, 11556),
  (220, 504, 4, 1680),
  (222, 456, 4, 4464),
  (224, 504, 5, 480),
  (225, 403, 5, 4320),
  (226, 342, 4, 12208),
  (228, 560, 4, 2448),
  (232, 450, 4, 2576),
  (234, 546, 5, 3168),
  (236, 420, 2, 6148),
  (240, 744, 7, 384),
  (242, 399, 1, 5390),
  (243, 364, 6, 5184),
  (244, 434, 3, 7080),
  (245, 342, 3, 12600),
  (246, 504, 5, 5920),
  (250, 468, 2, 2700),
  (252, 728, 5, 1440),
  (256, 511, 7, 128),
  (260, 588, 5, 3168),
  (261, 390, 5, 15456),
  (264, 720, 5, 1120),
  (268, 476, 2, 8052),
  (270, 720, 6, 1728),
  (272, 558, 7, 1664),
  (274, 414, 3, 17816),
  (276, 672, 4, 3344),
  (280, 720, 5, 1440),
  (288, 819, 7, 384),
  (290, 540, 4, 7728),
  (292, 518, 4, 10224),
  (294, 684, 3, 4200),
  (296, 570, 4, 4464),
  (298, 450, 2, 20572),
  (300, 868, 5, 1440),
  (304, 620, 4, 2448),
  (306, 702, 7, 4992),
  (312, 840, 6, 2112),
  (314, 474, 2, 23556)
]

private def sigmaSmall (m : ℕ) : ℕ :=
  ((List.range (m + 1)).filter (fun d => d > 0 && m % d == 0)).sum

private lemma sigmaSmall_eq (m : ℕ) (hm : 0 < m) : sigmaSmall m = sigma 1 m := by
  unfold sigmaSmall
  rw [sigma_apply]
  simp only [pow_one]
  have hnd : ((List.range (m + 1)).filter (fun d => d > 0 && m % d == 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hsum : ((List.range (m + 1)).filter (fun d => d > 0 && m % d == 0)).sum =
      ∑ x ∈ ((List.range (m + 1)).filter (fun d => d > 0 && m % d == 0)).toFinset, x := by
    simpa using (List.sum_toFinset id hnd).symm
  rw [hsum]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨hd_lt, hd_pos, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  · rintro ⟨hdvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
    have hd_le : d ≤ m := Nat.le_of_dvd hm hdvd
    exact ⟨by omega, hd_pos, Nat.mod_eq_zero_of_dvd hdvd⟩

private def isGoodM (m : ℕ) : Bool :=
  let sm := sigmaSmall m
  let fm := fOf m
  let b := v2Nat 20 sm
  decide (sm * sm * 318 * 318 * 10 < 2 ^ (b + 2) * fm * 316 * 317 * 9)

private lemma m_good_or_bad :
    (List.range 317).all (fun m =>
      if m == 0 then true
      else isGoodM m || badMList.any (fun t => t.1 == m)) = true := by
  decide +kernel

private lemma badMList_valid :
    badMList.all (fun t =>
      decide (2 ≤ t.1 ∧ t.1 ≤ 316 ∧ t.2.1 = sigmaSmall t.1 ∧
        t.2.2.1 = v2fOf t.1 ∧ t.2.2.2 = fOf t.1 ∧ t.2.2.2 ≠ 0)) = true := by
  decide +kernel

private lemma good_m_ok {m p : ℕ} (hm1 : 1 ≤ m) (hm316 : m ≤ 316) (hgood : isGoodM m = true)
    (hp : p.Prime) (hplo : 317 ≤ p) (hmp : m * p ≤ 100000) : a (m * p) ≠ 0 := by
  have hp100 : p ≤ 100000 := by nlinarith
  have hcop : Nat.Coprime m p :=
    (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hsm_eq : sigmaSmall m = sigma 1 m := sigmaSmall_eq m (by omega)
  have hfm_ne0 : fOf m ≠ 0 := by
    unfold isGoodM at hgood
    dsimp only at hgood
    simp only [decide_eq_true_eq] at hgood
    intro h0
    rw [h0, mul_zero, zero_mul, zero_mul, zero_mul] at hgood
    omega
  have hfm_eq : fOf m = f m := fOf_eq (by omega) (by omega) hfm_ne0
  have hsm_pos : 0 < sigma 1 m := by
    have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hle : 1 ≤ sigma 1 m := by
      simpa [sigma_apply] using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1
    omega
  have hsm_le : sigma 1 m ≤ 100000 := by
    have h1 : sigma 1 m ≤ m * m := by
      rw [sigma_apply]
      calc ∑ d ∈ m.divisors, d ^ 1 ≤ ∑ _d ∈ m.divisors, m := by
            apply Finset.sum_le_sum; intro d hd
            simpa using Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
        _ = m.divisors.card * m := by simp
        _ ≤ m * m := Nat.mul_le_mul_right m (by
            have : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
              Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega),
                Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
            simpa using Finset.card_le_card this)
    nlinarith
  have hb_eq : v2Nat 20 (sigma 1 m) = (sigma 1 m).factorization 2 := by
    apply v2Nat_eq 20 (sigma 1 m) hsm_pos
    have : 2 ^ ((sigma 1 m).factorization 2) ≤ sigma 1 m :=
      Nat.le_of_dvd hsm_pos (Nat.ordProj_dvd _ 2)
    by_contra hgt
    have : 2 ^ 20 ≤ 2 ^ ((sigma 1 m).factorization 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  unfold isGoodM at hgood
  dsimp only at hgood
  rw [hsm_eq, hfm_eq, hb_eq] at hgood
  simp only [decide_eq_true_eq] at hgood
  -- Compute sigma(m * p) = sigma(m) * (p + 1)
  have hsig_mp : sigma 1 (m * p) = sigma 1 m * (p + 1) := by
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
      show sigma 1 p = p + 1 by simpa [pow_one] using sigma_prime_pow_eq (e := 1) hp]
  have hp_even : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hsig_even : 2 ∣ sigma 1 (m * p) := by
    rw [hsig_mp]; exact dvd_mul_of_dvd_right hp_even _
  have hv2_ge : (sigma 1 m).factorization 2 + 1 ≤ (sigma 1 (m * p)).factorization 2 := by
    rw [hsig_mp, Nat.factorization_mul hsm_pos.ne' (by omega), Finsupp.add_apply]
    have h1 : 1 ≤ (p + 1).factorization 2 :=
      ((by decide : Nat.Prime 2).dvd_iff_one_le_factorization (by omega)).mp hp_even
    omega
  have hup := f_upper_even (by rw [hsig_mp]; positivity) hsig_even
  have hup2 : 2 ^ ((sigma 1 m).factorization 2 + 2) * f (sigma 1 (m * p)) ≤
      (sigma 1 m * (p + 1)) * (sigma 1 m * (p + 1)) := by
    have hpow : 2 ^ ((sigma 1 m).factorization 2 + 2) ≤ 2 ^ ((sigma 1 (m * p)).factorization 2 + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_right _ hpow).trans (by simpa [hsig_mp] using hup)
  -- Lower bound on f(m * p) = f(m) * (p - 1) * prevP p
  have hf_mp : f (m * p) = f m * ((p - 1) * prevP p) := by
    rw [f_mul (by omega) hp.ne_zero hcop]
    have hfp : f p = (p - 1) * prevP p := by
      have := f_prime_pow (e := 1) hp (le_refl 1)
      simp only [pow_one, Nat.sub_self, pow_zero, mul_one, show p ≠ 2 by omega, ite_false] at this
      exact this
    rw [hfp]
  have h910 := prevP_ge_nine_tenths hp hplo hp100
  -- Show f (sigma 1 (m * p)) < f (m * p)
  have hlt : f (sigma 1 (m * p)) < f (m * p) := by
    set B := 2 ^ ((sigma 1 m).factorization 2 + 2)
    set S := sigma 1 m
    have h1 : (p + 1) * 316 ≤ 318 * (p - 1) := by clear * - hplo; omega
    have h2 : (p + 1) * 317 ≤ 318 * p := by clear * - hplo; omega
    have h3 : (p + 1) * (p + 1) * (316 * 317) ≤ 318 * 318 * ((p - 1) * p) := by
      calc (p + 1) * (p + 1) * (316 * 317)
          = ((p + 1) * 316) * ((p + 1) * 317) := by ring
        _ ≤ (318 * (p - 1)) * (318 * p) := Nat.mul_le_mul h1 h2
        _ = 318 * 318 * ((p - 1) * p) := by ring
    have h4 : B * (316 * 317 * 10) * f (sigma 1 (m * p)) ≤
        S * S * ((p + 1) * (p + 1) * (316 * 317)) * 10 := by
      calc B * (316 * 317 * 10) * f (sigma 1 (m * p))
          = (B * f (sigma 1 (m * p))) * (316 * 317 * 10) := by ring
        _ ≤ (S * (p + 1) * (S * (p + 1))) * (316 * 317 * 10) := Nat.mul_le_mul_right _ hup2
        _ = S * S * ((p + 1) * (p + 1) * (316 * 317)) * 10 := by ring
    have h5 : S * S * ((p + 1) * (p + 1) * (316 * 317)) * 10 ≤
        (S * S * 318 * 318 * 10) * ((p - 1) * p) := by
      calc S * S * ((p + 1) * (p + 1) * (316 * 317)) * 10
          ≤ S * S * (318 * 318 * ((p - 1) * p)) * 10 :=
            Nat.mul_le_mul_right 10 (Nat.mul_le_mul_left (S * S) h3)
        _ = (S * S * 318 * 318 * 10) * ((p - 1) * p) := by ring
    have h6 : (S * S * 318 * 318 * 10) * ((p - 1) * p) <
        (B * f m * 316 * 317 * 9) * ((p - 1) * p) :=
      Nat.mul_lt_mul_of_pos_right hgood (Nat.mul_pos (by omega) (by omega))
    have h7 : (B * f m * 316 * 317 * 9) * ((p - 1) * p) ≤
        B * (316 * 317 * 10) * f (m * p) := by
      rw [hf_mp]
      calc (B * f m * 316 * 317 * 9) * ((p - 1) * p)
          = (B * f m * (316 * 317) * (p - 1)) * (9 * p) := by ring
        _ ≤ (B * f m * (316 * 317) * (p - 1)) * (10 * prevP p) :=
            Nat.mul_le_mul_left _ h910
        _ = B * (316 * 317 * 10) * (f m * ((p - 1) * prevP p)) := by ring
    have h8 : B * (316 * 317 * 10) * f (sigma 1 (m * p)) <
        B * (316 * 317 * 10) * f (m * p) :=
      lt_of_le_of_lt (le_trans h4 h5) (lt_of_lt_of_le h6 h7)
    exact Nat.lt_of_mul_lt_mul_left h8
  unfold a
  omega

-- Part B2: Sweep odd p in [317, 49999] for badMList
private def fUpper3BadOk (sig fm p : ℕ) : Bool :=
  let a := v2Nat 20 sig
  let b := v3Nat 13 sig
  if b == 0 then
    decide (10 * (sig * sig) < 2 ^ (a + 1) * (9 * fm * (p - 1) * p))
  else
    decide (10 * 2 ^ (b + 1) * (sig * sig) < 2 ^ (a + 1) * 3 ^ (b + 1) * (9 * fm * (p - 1) * p))

private lemma fUpper3BadOk_sound {sig fm p : ℕ} (hsig_pos : 0 < sig) (hsig_le : sig ≤ 403225)
    (heven : 2 ∣ sig) (hp : p.Prime) (hplo : 317 ≤ p) (hphi : p ≤ 100000)
    (hok : fUpper3BadOk sig fm p = true) : f sig < fm * ((p - 1) * prevP p) := by
  have ha_le : sig.factorization 2 ≤ 20 := by
    have : 2 ^ (sig.factorization 2) ≤ sig := Nat.le_of_dvd hsig_pos (Nat.ordProj_dvd sig 2)
    by_contra hgt
    have : 2 ^ 20 ≤ 2 ^ (sig.factorization 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb_le : sig.factorization 3 ≤ 13 := by
    have : 3 ^ (sig.factorization 3) ≤ sig := Nat.le_of_dvd hsig_pos (Nat.ordProj_dvd sig 3)
    by_contra hgt
    have : 3 ^ 13 ≤ 3 ^ (sig.factorization 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ha_eq : v2Nat 20 sig = sig.factorization 2 := v2Nat_eq 20 sig hsig_pos ha_le
  have hb_eq : v3Nat 13 sig = sig.factorization 3 := v3Nat_eq 13 sig hsig_pos hb_le
  have hup := f_upper_even_3 hsig_pos heven
  have h910 := prevP_ge_nine_tenths hp hplo hphi
  unfold fUpper3BadOk at hok
  dsimp only at hok
  rw [ha_eq, hb_eq] at hok
  set a := sig.factorization 2
  set b := sig.factorization 3
  by_cases hb0 : b = 0
  · simp only [hb0, beq_self_eq_true, ite_true, decide_eq_true_eq] at hok
    simp only [hb0, ite_true, mul_one, one_mul] at hup
    have h1 : (2 ^ (a + 1) * 10) * f sig < (2 ^ (a + 1) * 10) * (fm * ((p - 1) * prevP p)) := by
      calc (2 ^ (a + 1) * 10) * f sig
          = 10 * (2 ^ (a + 1) * f sig) := by ring
        _ ≤ 10 * (sig * sig) := Nat.mul_le_mul_left 10 hup
        _ < 2 ^ (a + 1) * (9 * fm * (p - 1) * p) := hok
        _ = 2 ^ (a + 1) * fm * (p - 1) * (9 * p) := by ring
        _ ≤ 2 ^ (a + 1) * fm * (p - 1) * (10 * prevP p) := Nat.mul_le_mul_left _ h910
        _ = (2 ^ (a + 1) * 10) * (fm * ((p - 1) * prevP p)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  · simp only [show (b == 0) = false by simp [hb0], Bool.false_eq_true, ite_false,
      decide_eq_true_eq] at hok
    simp only [hb0, ite_false] at hup
    have h1 : (2 ^ (a + 1) * 3 ^ (b + 1) * 10) * f sig <
        (2 ^ (a + 1) * 3 ^ (b + 1) * 10) * (fm * ((p - 1) * prevP p)) := by
      calc (2 ^ (a + 1) * 3 ^ (b + 1) * 10) * f sig
          = 10 * (2 ^ (a + 1) * 3 ^ (b + 1) * f sig) := by ring
        _ ≤ 10 * (2 ^ (b + 1) * (sig * sig)) := Nat.mul_le_mul_left 10 hup
        _ = 10 * 2 ^ (b + 1) * (sig * sig) := by ring
        _ < 2 ^ (a + 1) * 3 ^ (b + 1) * (9 * fm * (p - 1) * p) := hok
        _ = 2 ^ (a + 1) * 3 ^ (b + 1) * fm * (p - 1) * (9 * p) := by ring
        _ ≤ 2 ^ (a + 1) * 3 ^ (b + 1) * fm * (p - 1) * (10 * prevP p) := Nat.mul_le_mul_left _ h910
        _ = (2 ^ (a + 1) * 3 ^ (b + 1) * 10) * (fm * ((p - 1) * prevP p)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1

private def checkBadForP (p : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (m, sm, vm, fm) :: rest =>
    if m * p > 100000 then true
    else
      let sig_mp := sm * (p + 1)
      let ok := decide (sig_mp ≤ 403225) &&
        (fUpper3BadOk sig_mp fm p ||
         (v2fOf sig_mp != vm + v2Pow p 1) ||
         (let pp := prevPrimeB p; let fs := fOf sig_mp;
          pp != 0 && fs != 0 && fs != fm * ((p - 1) * pp)))
      ok && checkBadForP p rest

private lemma badMList_sorted : (badMList.map (·.1)).Pairwise (· < ·) := by decide +kernel

private lemma checkBadForP_sound (p : ℕ) (hp : p.Prime) (hplo : 317 ≤ p) (hphi : p ≤ 100000) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ),
      (L.map (·.1)).Pairwise (· < ·) →
      (∀ t ∈ L, 2 ≤ t.1 ∧ t.1 ≤ 316 ∧ t.2.1 = sigmaSmall t.1 ∧
        t.2.2.1 = v2fOf t.1 ∧ t.2.2.2 = fOf t.1 ∧ t.2.2.2 ≠ 0) →
      checkBadForP p L = true →
      ∀ t ∈ L, t.1 * p ≤ 100000 → a (t.1 * p) ≠ 0
  | [], _, _, _, _, ht, _ => by cases ht
  | (m, sm, vm, fm) :: rest, hsort, hval, h, t, ht, hle => by
    simp only [List.map_cons, List.pairwise_cons] at hsort
    unfold checkBadForP at h
    split at h
    · rename_i hgt
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · dsimp only at hle; omega
      · have hlt : m < t.1 := hsort.1 t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
        nlinarith
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at h
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · have hv := hval (m, sm, vm, fm) List.mem_cons_self
        dsimp only at hv
        have hcop : Nat.Coprime m p :=
          (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by omega) hd; omega).symm
        have hsm : sm = sigma 1 m := hv.2.2.1.trans (sigmaSmall_eq m (by omega))
        have hsig_mp : sm * (p + 1) = sigma 1 (m * p) := by
          rw [hsm, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
            show sigma 1 p = p + 1 by simpa [pow_one] using sigma_prime_pow_eq (e := 1) hp]
        have hvm : vm = (f m).factorization 2 := hv.2.2.2.1.trans (v2fOf_eq (by omega) (by omega))
        have hv2_mp : vm + v2Pow p 1 = (f (m * p)).factorization 2 := by
          rw [hvm, v2Pow_eq hp (by omega), pow_one, v2_f_mul (by omega) hp.pos hcop]
        have hfm : fm = f m := hv.2.2.2.2.1.trans (fOf_eq (by omega) (by omega) (by rw [← hv.2.2.2.2.1]; exact hv.2.2.2.2.2))
        have hf_mp_exact : fm * ((p - 1) * prevP p) = f (m * p) := by
          rw [hfm, f_mul (by omega) hp.ne_zero hcop]
          have hfp := f_prime_pow (e := 1) hp (le_refl 1)
          simp only [pow_one, Nat.sub_self, pow_zero, mul_one, show p ≠ 2 by omega, ite_false] at hfp
          rw [hfp]
        have hsig_pos : 0 < sm * (p + 1) := by
          rw [hsig_mp]
          have h1 : 1 ∈ (m * p).divisors := Nat.one_mem_divisors.mpr (by nlinarith)
          have hle1 : 1 ≤ sigma 1 (m * p) := by
            simpa [sigma_apply] using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1
          omega
        have hsig_even : 2 ∣ sm * (p + 1) := by
          obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
          exact dvd_mul_of_dvd_right ⟨k + 1, by omega⟩ sm
        unfold a
        intro ha0
        dsimp only at ha0
        have hfeq : f (sigma 1 (m * p)) = f (m * p) := by omega
        rw [← hsig_mp] at hfeq
        rcases h.1.2 with (hup | hvne) | ⟨⟨hpp_ne, hfs_ne0⟩, hfne⟩
        · have hlt := fUpper3BadOk_sound hsig_pos h.1.1 hsig_even hp hplo hphi hup
          rw [hf_mp_exact] at hlt
          omega
        · rw [v2fOf_eq hsig_pos h.1.1, hv2_mp, hfeq] at hvne
          exact hvne rfl
        · rw [fOf_eq hsig_pos h.1.1 hfs_ne0, prevPrimeB_eq hp (by omega) (by omega) hpp_ne,
            hf_mp_exact, hfeq] at hfne
          exact hfne rfl
      · exact checkBadForP_sound p hp hplo hphi rest hsort.2
          (fun s hs => hval s (List.mem_cons_of_mem _ hs)) h.2 t ht hle

private def checkBadRange : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 =>
    (if isPrimeB p then checkBadForP p badMList else true) &&
    checkBadRange (p + 2) k

private lemma checkBadRange_sound :
    ∀ cnt start, 1 ≤ cnt → start % 2 = 1 → checkBadRange start cnt = true →
      ∀ p, p.Prime → p % 2 = 1 → start ≤ p → p ≤ start + 2 * (cnt - 1) →
        317 ≤ start → start + 2 * (cnt - 1) ≤ 100000 →
        ∀ t ∈ badMList, t.1 * p ≤ 100000 → a (t.1 * p) ≠ 0
  | 0, _, hcnt, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, start, _, _, h, p, hp, _, hlo, hhi, h317, h100, t, ht, hmp => by
    have hpeq : p = start := by omega
    subst hpeq
    unfold checkBadRange at h
    simp only [Bool.and_eq_true] at h
    have hprB : isPrimeB p = true := (isPrimeB_iff (by omega)).mpr hp
    rw [if_pos hprB] at h
    have hval : ∀ s ∈ badMList, 2 ≤ s.1 ∧ s.1 ≤ 316 ∧ s.2.1 = sigmaSmall s.1 ∧
        s.2.2.1 = v2fOf s.1 ∧ s.2.2.2 = fOf s.1 ∧ s.2.2.2 ≠ 0 := fun s hs =>
      of_decide_eq_true (List.all_eq_true.mp badMList_valid s hs)
    exact checkBadForP_sound p hp h317 (by omega) badMList badMList_sorted hval h.1 t ht hmp
  | cnt + 2, start, _, hso, h, p, hp, hodd, hlo, hhi, h317, h100, t, ht, hmp => by
    unfold checkBadRange at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · have hprB : isPrimeB start = true := (isPrimeB_iff (by omega)).mpr hp
      rw [if_pos hprB] at h
      have hval : ∀ s ∈ badMList, 2 ≤ s.1 ∧ s.1 ≤ 316 ∧ s.2.1 = sigmaSmall s.1 ∧
          s.2.2.1 = v2fOf s.1 ∧ s.2.2.2 = fOf s.1 ∧ s.2.2.2 ≠ 0 := fun s hs =>
        of_decide_eq_true (List.all_eq_true.mp badMList_valid s hs)
      exact checkBadForP_sound start hp h317 (by omega) badMList badMList_sorted hval h.1 t ht hmp
    · have hlo' : start + 2 ≤ p := by omega
      exact checkBadRange_sound (cnt + 1) (start + 2) (by omega) (by omega) h.2 p hp hodd hlo' (by omega) (by omega) (by omega) t ht hmp

set_option maxRecDepth 20000 in
private lemma bad_chunk_0a : checkBadRange 317 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_0b : checkBadRange 1317 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_0c : checkBadRange 2317 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_0d : checkBadRange 3317 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_0e : checkBadRange 4317 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_1 : checkBadRange 5317 2500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_2 : checkBadRange 10317 2500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_3 : checkBadRange 15317 2500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_4 : checkBadRange 20317 2500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_5 : checkBadRange 25317 2500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_6 : checkBadRange 30317 2500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_7 : checkBadRange 35317 2500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_8 : checkBadRange 40317 2500 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma bad_chunk_9 : checkBadRange 45317 2342 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a353757_R1.H1 := by
  intro n hn2 hn100
  by_cases hsm : ∀ q ∈ n.primeFactors, q ≤ 313
  · exact smooth_all hn2 hn100 hsm
  · push Not at hsm
    obtain ⟨p, hp_mem, hp_gt⟩ := hsm
    have hpm := Nat.mem_primeFactors.mp hp_mem
    have hp : p.Prime := hpm.1
    have hplo : 317 ≤ p := by
      have h314 : p ≠ 314 := fun h => by subst h; norm_num at hp
      have h315 : p ≠ 315 := fun h => by subst h; norm_num at hp
      have h316 : p ≠ 316 := fun h => by subst h; norm_num at hp
      omega
    set m := n / p
    have hmul : n = m * p := by rw [Nat.div_mul_cancel hpm.2.1]
    have hm1 : 1 ≤ m := by
      have hm0 : m ≠ 0 := fun h => by rw [h, zero_mul] at hmul; omega
      exact Nat.pos_of_ne_zero hm0
    have hm316 : m ≤ 316 := by nlinarith
    have hgb := List.all_eq_true.mp m_good_or_bad m (List.mem_range.mpr (by omega))
    simp only [show (m == 0) = false by simp; omega, Bool.false_eq_true, ite_false,
      Bool.or_eq_true] at hgb
    rw [hmul] at hn100 ⊢
    rcases hgb with hgood | hbad
    · exact good_m_ok hm1 hm316 hgood hp hplo hn100
    · rw [List.any_eq_true] at hbad
      obtain ⟨t, ht_mem, ht_eq⟩ := hbad
      have htm : t.1 = m := beq_iff_eq.mp ht_eq
      have ht_val : 2 ≤ t.1 ∧ t.1 ≤ 316 := by
        have hv := of_decide_eq_true (List.all_eq_true.mp badMList_valid t ht_mem)
        exact ⟨hv.1, hv.2.1⟩
      have hm2 : 2 ≤ m := htm ▸ ht_val.1
      have hp_le : p ≤ 49999 := by
        have hp_le50 : p ≤ 50000 := by nlinarith
        have hne50 : p ≠ 50000 := fun h => by subst h; norm_num at hp
        omega
      have hp_odd : p % 2 = 1 := by
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
        omega
      rw [← htm] at hn100 ⊢
      have hbad_all : ∀ q, q.Prime → q % 2 = 1 → 317 ≤ q → q ≤ 49999 →
          ∀ s ∈ badMList, s.1 * q ≤ 100000 → a (s.1 * q) ≠ 0 := by
        intro q hq hq_odd hq317 hq49 s hs hsq
        if hq_0a : q ≤ 1315 then
          exact checkBadRange_sound 500 317 (by decide) (by decide) bad_chunk_0a q hq hq_odd (by omega) hq_0a (by decide) (by decide) s hs hsq
        else
        if hq_0b : q ≤ 2315 then
          exact checkBadRange_sound 500 1317 (by decide) (by decide) bad_chunk_0b q hq hq_odd (by omega) hq_0b (by decide) (by decide) s hs hsq
        else
        if hq_0c : q ≤ 3315 then
          exact checkBadRange_sound 500 2317 (by decide) (by decide) bad_chunk_0c q hq hq_odd (by omega) hq_0c (by decide) (by decide) s hs hsq
        else
        if hq_0d : q ≤ 4315 then
          exact checkBadRange_sound 500 3317 (by decide) (by decide) bad_chunk_0d q hq hq_odd (by omega) hq_0d (by decide) (by decide) s hs hsq
        else
        if hq_0e : q ≤ 5315 then
          exact checkBadRange_sound 500 4317 (by decide) (by decide) bad_chunk_0e q hq hq_odd (by omega) hq_0e (by decide) (by decide) s hs hsq
        else
        if hq_1 : q ≤ 10315 then
          exact checkBadRange_sound 2500 5317 (by decide) (by decide) bad_chunk_1 q hq hq_odd (by omega) hq_1 (by decide) (by decide) s hs hsq
        else
        if hq_2 : q ≤ 15315 then
          exact checkBadRange_sound 2500 10317 (by decide) (by decide) bad_chunk_2 q hq hq_odd (by omega) hq_2 (by decide) (by decide) s hs hsq
        else
        if hq_3 : q ≤ 20315 then
          exact checkBadRange_sound 2500 15317 (by decide) (by decide) bad_chunk_3 q hq hq_odd (by omega) hq_3 (by decide) (by decide) s hs hsq
        else
        if hq_4 : q ≤ 25315 then
          exact checkBadRange_sound 2500 20317 (by decide) (by decide) bad_chunk_4 q hq hq_odd (by omega) hq_4 (by decide) (by decide) s hs hsq
        else
        if hq_5 : q ≤ 30315 then
          exact checkBadRange_sound 2500 25317 (by decide) (by decide) bad_chunk_5 q hq hq_odd (by omega) hq_5 (by decide) (by decide) s hs hsq
        else
        if hq_6 : q ≤ 35315 then
          exact checkBadRange_sound 2500 30317 (by decide) (by decide) bad_chunk_6 q hq hq_odd (by omega) hq_6 (by decide) (by decide) s hs hsq
        else
        if hq_7 : q ≤ 40315 then
          exact checkBadRange_sound 2500 35317 (by decide) (by decide) bad_chunk_7 q hq hq_odd (by omega) hq_7 (by decide) (by decide) s hs hsq
        else
        if hq_8 : q ≤ 45315 then
          exact checkBadRange_sound 2500 40317 (by decide) (by decide) bad_chunk_8 q hq hq_odd (by omega) hq_8 (by decide) (by decide) s hs hsq
        else
        if hq_9 : q ≤ 49999 then
          exact checkBadRange_sound 2342 45317 (by decide) (by decide) bad_chunk_9 q hq hq_odd (by omega) hq_9 (by decide) (by decide) s hs hsq
        else
          omega
      exact hbad_all p hp hp_odd hplo hp_le t ht_mem hn100
