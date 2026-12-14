import OMAReductions.R_mse_5008052_R1

-- Step mse-5008052.R1.H1: hypothesis H1 of reduction mse-5008052.R1
-- Credit: @shanyao114

namespace MSE5008052H1

def P17 : ℕ := 510510

def P283 : ℕ :=
  6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839451970

def primes283 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283]

def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match Nat.add 1 n with
  | 0 => f 0
  | k + 1 => f k

lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  unfold forceNat
  have h : Nat.add 1 n = n + 1 := Nat.add_comm 1 n
  rw [h]

def isPrimeB (x : ℕ) : Bool :=
  match Nat.ble x 17 with
  | true =>
    Nat.beq x 2 || Nat.beq x 3 || Nat.beq x 5 || Nat.beq x 7 ||
    Nat.beq x 11 || Nat.beq x 13 || Nat.beq x 17
  | false =>
    !Nat.beq (Nat.mod x 2) 0 && !Nat.beq (Nat.mod x 3) 0 &&
    !Nat.beq (Nat.mod x 5) 0 && !Nat.beq (Nat.mod x 7) 0 &&
    match Nat.ble x 288 with
    | true => Nat.beq (Nat.gcd x P17) 1
    | false => Nat.ble x 85848 && Nat.beq (Nat.gcd x P283) 1

def findN (p n0 : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    forceNat (Nat.add n0 (Nat.mul 2 (Nat.sub 89 k))) (fun n =>
      forceNat (Nat.sub (Nat.mul n n) p) isPrimeB) ||
    findN p n0 k

def checkP (p n0 : ℕ) : Bool :=
  !isPrimeB p || findN p n0 90

def checkInterval (p0 n0 : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    forceNat (Nat.add p0 (Nat.mul 2 i)) (fun p => checkP p n0) &&
    checkInterval p0 n0 i

def checkS (s : ℕ) : Bool :=
  forceNat (Nat.add (Nat.add (Nat.mul s s) 1) (Nat.mod s 2)) (fun p0 =>
    forceNat (Nat.add (Nat.add s 1) (Nat.mod (Nat.add s 1) 2)) (fun n0 =>
      checkInterval p0 n0 s))

def checkRanges : ℕ → Bool
  | 0 => true
  | s + 1 => forceNat (Nat.add s 1) checkS && checkRanges s

theorem checkRanges_true : checkRanges 173 = true := by
  decide +kernel

theorem P17_eq_prod : P17 = [2, 3, 5, 7, 11, 13, 17].prod := by decide
theorem P283_eq_prod : P283 = primes283.prod := by decide +kernel
theorem primes283_bounds : ∀ x ∈ primes283, 0 < x ∧ x ≤ 283 := by decide
theorem P17_dvd_P283 : P283 % P17 = 0 := by decide +kernel
theorem small_prime_dvd_P17 : ∀ m : Fin 18, m.1.Prime → P17 % m.1 = 0 := by decide +kernel
theorem small_prime_isPrimeB : ∀ m : Fin 18, m.1.Prime → isPrimeB m.1 = true := by decide +kernel
theorem mid_dvd_P283 : ∀ m : Fin 293, 18 ≤ m.1 → Nat.gcd m.1 P17 = 1 → P283 % m.1 = 0 := by
  decide +kernel

lemma not_dvd_prod_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ L : List ℕ, (∀ x ∈ L, 0 < x ∧ x < p) → ¬ (p ∣ L.prod)
  | [], _ => fun h => by
    simp only [List.prod_nil] at h
    have h1 := Nat.le_of_dvd (by omega) h
    have h2 := hp.two_le
    omega
  | a :: t, h => fun hdvd => by
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have ha := h a (List.mem_cons_self)
      have := Nat.le_of_dvd ha.1 h1
      omega
    · exact not_dvd_prod_of_lt hp t (fun x hx => h x (List.mem_cons_of_mem a hx)) h2

lemma gcd_P17_of_prime {p : ℕ} (hp : p.Prime) (hp18 : 18 ≤ p) : Nat.gcd p P17 = 1 := by
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd p P17) (Nat.gcd_dvd_left p P17) with h | h
  · exact h
  · exfalso
    have hdvd : p ∣ P17 := h ▸ Nat.gcd_dvd_right p P17
    rw [P17_eq_prod] at hdvd
    exact not_dvd_prod_of_lt hp [2, 3, 5, 7, 11, 13, 17] (by intro x hx; simp at hx; omega) hdvd

lemma gcd_P283_of_prime {p : ℕ} (hp : p.Prime) (hp284 : 284 ≤ p) : Nat.gcd p P283 = 1 := by
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd p P283) (Nat.gcd_dvd_left p P283) with h | h
  · exact h
  · exfalso
    have hdvd : p ∣ P283 := h ▸ Nat.gcd_dvd_right p P283
    rw [P283_eq_prod] at hdvd
    exact not_dvd_prod_of_lt hp primes283 (fun x hx => by
      have hb := primes283_bounds x hx; omega) hdvd

lemma beq_mod_false_of_prime {p d : ℕ} (hp : p.Prime) (hd1 : 1 < d) (hdp : d < p) :
    Nat.beq (Nat.mod p d) 0 = false := by
  by_contra h
  have h0 : p % d = 0 := by change Nat.mod p d = 0; simpa using h
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega

lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) (hple : p ≤ 85848) : isPrimeB p = true := by
  by_cases h17 : p ≤ 17
  · exact small_prime_isPrimeB ⟨p, by omega⟩ hp
  · unfold isPrimeB
    have hble17 : Nat.ble p 17 = false := by
      cases hb : Nat.ble p 17
      · rfl
      · exfalso; exact h17 (by simpa using hb)
    rw [hble17]
    have h2 := beq_mod_false_of_prime hp (by omega) (by omega : 2 < p)
    have h3 := beq_mod_false_of_prime hp (by omega) (by omega : 3 < p)
    have h5 := beq_mod_false_of_prime hp (by omega) (by omega : 5 < p)
    have h7 := beq_mod_false_of_prime hp (by omega) (by omega : 7 < p)
    simp only [h2, h3, h5, h7, Bool.not_false, Bool.true_and]
    by_cases h288 : p ≤ 288
    · have hble288 : Nat.ble p 288 = true := by simpa using h288
      rw [hble288]
      simpa using gcd_P17_of_prime hp (by omega)
    · have hble288 : Nat.ble p 288 = false := by
        cases hb : Nat.ble p 288
        · rfl
        · exfalso; exact h288 (by simpa using hb)
      rw [hble288]
      have hble85 : Nat.ble p 85848 = true := by simpa using hple
      have hgcd : Nat.beq (Nat.gcd p P283) 1 = true := by
        simpa using gcd_P283_of_prime hp (by omega)
      simp [hble85, hgcd]

lemma prime_of_isPrimeB {q : ℕ} (h : isPrimeB q = true) : q.Prime := by
  unfold isPrimeB at h
  cases hle17 : Nat.ble q 17
  · rw [hle17] at h
    have hq18 : 18 ≤ q := by
      by_contra hlt
      have : Nat.ble q 17 = true := by simpa using (show q ≤ 17 by omega)
      rw [this] at hle17
      exact Bool.noConfusion hle17
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have htail := h.2
    cases hle288 : Nat.ble q 288
    · rw [hle288] at htail
      simp only [Bool.and_eq_true] at htail
      have hqle : q ≤ 85848 := by simpa using htail.1
      have hgcd : Nat.gcd q P283 = 1 := by simpa using htail.2
      by_contra hnp
      set m := q.minFac
      have hm_prime : m.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : m ∣ q := Nat.minFac_dvd q
      have hm_sq : m * m ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hm_lt : m < 293 := by
        by_contra hge
        have : 293 * 293 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hm_dvd_P : m ∣ P283 := by
        by_cases hm18 : m < 18
        · exact dvd_trans (Nat.dvd_of_mod_eq_zero (small_prime_dvd_P17 ⟨m, hm18⟩ hm_prime))
            (Nat.dvd_of_mod_eq_zero P17_dvd_P283)
        · have hm18' : 18 ≤ m := by omega
          exact Nat.dvd_of_mod_eq_zero
            (mid_dvd_P283 ⟨m, hm_lt⟩ hm18' (gcd_P17_of_prime hm_prime hm18'))
      have hm1 : m ∣ 1 := hgcd ▸ Nat.dvd_gcd hm_dvd hm_dvd_P
      have := Nat.le_of_dvd (by omega) hm1
      have := hm_prime.two_le
      omega
    · rw [hle288] at htail
      have hq288 : q ≤ 288 := by simpa using hle288
      have hgcd : Nat.gcd q P17 = 1 := by simpa using htail
      by_contra hnp
      set m := q.minFac
      have hm_prime : m.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : m ∣ q := Nat.minFac_dvd q
      have hm_sq : m * m ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hm_lt : m < 18 := by
        by_contra hge
        have : 18 * 18 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hm_dvd_P : m ∣ P17 := Nat.dvd_of_mod_eq_zero (small_prime_dvd_P17 ⟨m, hm_lt⟩ hm_prime)
      have hm1 : m ∣ 1 := hgcd ▸ Nat.dvd_gcd hm_dvd hm_dvd_P
      have := Nat.le_of_dvd (by omega) hm1
      have := hm_prime.two_le
      omega
  · rw [hle17] at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) <;>
      · rw [Nat.eq_of_beq_eq_true h]
        decide

lemma exists_of_findN {p n0 k : ℕ} (hgt : p < n0 * n0) (h : findN p n0 k = true) :
    ∃ m : ℕ, p < m * m ∧ isPrimeB (m * m - p) = true := by
  induction k with
  | zero => simp [findN] at h
  | succ k ih =>
    simp only [findN, Bool.or_eq_true, forceNat_eq] at h
    rcases h with h1 | h2
    · refine ⟨Nat.add n0 (Nat.mul 2 (Nat.sub 89 k)), ?_, h1⟩
      have hle : n0 ≤ Nat.add n0 (Nat.mul 2 (Nat.sub 89 k)) := by
        change n0 ≤ n0 + 2 * (89 - k); omega
      exact lt_of_lt_of_le hgt (Nat.mul_le_mul hle hle)
    · exact ih h2

lemma checkP_of_checkInterval {p0 n0 cnt i : ℕ} (hi : i < cnt)
    (h : checkInterval p0 n0 cnt = true) :
    checkP (p0 + 2 * i) n0 = true := by
  induction cnt with
  | zero => omega
  | succ cnt ih =>
    simp only [checkInterval, Bool.and_eq_true, forceNat_eq] at h
    by_cases heq : i = cnt
    · subst heq; exact h.1
    · exact ih (by omega) h.2

lemma checkS_of_checkRanges {cnt s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ cnt)
    (h : checkRanges cnt = true) : checkS s = true := by
  induction cnt with
  | zero => omega
  | succ cnt ih =>
    simp only [checkRanges, Bool.and_eq_true, forceNat_eq] at h
    by_cases heq : s = cnt + 1
    · subst heq; exact h.1
    · exact ih (by omega) h.2

end MSE5008052H1

theorem OMA.solution : OMA.R_mse_5008052_R1.H1 := by
  intro p hp hple
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨2, 2, Nat.prime_two, by norm_num⟩
  · have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · exact hodd
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    set s := Nat.sqrt p
    have hs_le : s * s ≤ p := Nat.sqrt_le p
    have hs_lt : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
    have hs_ne : p ≠ s * s := by
      intro heq
      have hdvd : s ∣ p := ⟨s, heq⟩
      rcases hp.eq_one_or_self_of_dvd s hdvd with hs1 | hsp
      · rw [hs1] at heq; omega
      · rw [hsp] at heq
        have : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
        omega
    have hs_ge1 : 1 ≤ s := by
      by_contra h0
      have : s = 0 := by omega
      rw [this] at hs_lt; omega
    have hs_le173 : s ≤ 173 := by
      by_contra hgt
      have : 174 * 174 ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hcs := MSE5008052H1.checkS_of_checkRanges hs_ge1 hs_le173 MSE5008052H1.checkRanges_true
    simp only [MSE5008052H1.checkS, MSE5008052H1.forceNat_eq] at hcs
    have hss_mod : (s * s) % 2 = s % 2 := by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
    have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    set p0 := Nat.add (Nat.add (Nat.mul s s) 1) (Nat.mod s 2)
    set n0 := Nat.add (Nat.add s 1) (Nat.mod (Nat.add s 1) 2)
    have hp0_eq : p0 = s * s + 1 + s % 2 := rfl
    have hn0_eq : n0 = s + 1 + (s + 1) % 2 := rfl
    set i := (p - p0) / 2
    have hi_lt : i < s := by omega
    have hp_eq : p0 + 2 * i = p := by omega
    have hcp := MSE5008052H1.checkP_of_checkInterval hi_lt hcs
    rw [hp_eq] at hcp
    have hp_bool : MSE5008052H1.isPrimeB p = true :=
      MSE5008052H1.isPrimeB_of_prime hp (by omega)
    have hfind : MSE5008052H1.findN p n0 90 = true := by
      simpa [MSE5008052H1.checkP, hp_bool] using hcp
    have hn0_sq : p < n0 * n0 := by
      have : (s + 1) * (s + 1) ≤ n0 * n0 := Nat.mul_le_mul (by omega) (by omega)
      omega
    rcases MSE5008052H1.exists_of_findN hn0_sq hfind with ⟨m, hm_gt, hq_bool⟩
    refine ⟨(m : ℤ), m * m - p, MSE5008052H1.prime_of_isPrimeB hq_bool, ?_⟩
    have hnat : (p : ℤ) + ((m * m - p : ℕ) : ℤ) = (m : ℤ) * (m : ℤ) := by
      exact_mod_cast Nat.add_sub_of_le (le_of_lt hm_gt)
    linarith [sq (m : ℤ)]
