import OMAStatements.S_oeis_a243903
import Mathlib
open Finset Nat Real

/-
OEIS A243903: the numbers n with at least as many primes as semiprimes up to n are exactly
1..25 and 29..33.

Proof.
* n at most 10000: one pass of a fuel-driven trial-division loop that keeps the running counts
  of primes and semiprimes, proved correct against primeCounting and the statement's
  semiprimeCount, and evaluated by the kernel.
* n at least 10000: the semiprimes p * q with p in {2, 3, 5, ..., 43} and q prime, p at most q,
  are pairwise different (the smaller factor is the least prime factor), so
  S(n) + 91 is at least the sum of pi(n / p) over these p.  The primes in (k, 2k] divide the
  central binomial coefficient, which is at most 4 ^ k, so their number c satisfies
  c * log (n / 2) at most (n + 1) * log 2 (k = (n + 1) / 2), and pi(n) is at most
  pi(n / 2) + 1 + c.  Mathlib's Chebyshev bound pi(m) * log m at least m * log 2 - log (m + 1)
  for the thirteen odd p then gives, if S(n) were at most pi(n),
  log 2 * ((n + 1) * (sigma - 1) - 13) at most 105 * log (n / 2) with sigma = 1.1403...,
  which is false from n = 9203 on (tangent bound for log at 4096).
-/

namespace A243903


open Finset

/-- trial division: smallest divisor at least `d` of `n` (with fuel), or `n` -/
def mfAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f + 1, d => if n < d * d then n else if n % d = 0 then d else mfAux n f (d + 1)

def mf (n : ℕ) : ℕ := mfAux n n 2

def isP (n : ℕ) : Bool := decide (2 ≤ n) && decide (mf n = n)

def isSP (n : ℕ) : Bool := decide (2 ≤ n) && isP (n / mf n)

def good (n : ℕ) : Bool := decide (n ≤ 25) || (decide (29 ≤ n) && decide (n ≤ 33))

def loop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, n, a, b =>
    let a' := if isP n then a + 1 else a
    let b' := if isSP n then b + 1 else b
    (decide (b' ≤ a') == good n) && loop f (n + 1) a' b'

lemma mfAux_eq (n : ℕ) (hn : 2 ≤ n) : ∀ f d, 2 ≤ d → n < d + f →
    (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) → mfAux n f d = n.minFac := by
  have hmf2 : 2 ≤ n.minFac := (minFac_prime (by omega)).two_le
  have hmfd : n.minFac ∣ n := minFac_dvd n
  intro f
  induction f with
  | zero =>
    intro d hd hlt h
    exact absurd (dvd_refl n) (h n hn (by omega))
  | succ f ih =>
    intro d hd hlt h
    have hge : d ≤ n.minFac := by
      by_contra hc
      exact h _ hmf2 (by omega) hmfd
    unfold mfAux
    split_ifs with h1 h2
    · by_contra hne
      have hnp : ¬ n.Prime := fun hp => hne (hp.minFac_eq).symm
      have := minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith
    · have hdvd : d ∣ n := dvd_of_mod_eq_zero h2
      exact le_antisymm hge (minFac_le_of_dvd hd hdvd) |>.symm ▸ rfl
    · apply ih (d + 1) (by omega) (by omega)
      intro e he2 hed hdv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hed with hlt' | rfl
      · exact h e he2 hlt' hdv
      · exact h2 (mod_eq_zero_of_dvd hdv)

lemma mf_eq (n : ℕ) (hn : 2 ≤ n) : mf n = n.minFac :=
  mfAux_eq n hn n 2 le_rfl (by omega) (fun e he hlt => by omega)

lemma isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  unfold isP
  rw [prime_def_minFac]
  by_cases hn : 2 ≤ n
  · simp [hn, mf_eq n hn]
  · simp [hn]

lemma isSP_iff (n : ℕ) : isSP n = true ↔ n.primeFactorsList.length = 2 := by
  unfold isSP
  by_cases hn : 2 ≤ n
  · have hp : n.minFac.Prime := minFac_prime (by omega)
    have hd : n.minFac ∣ n := minFac_dvd n
    have hq0 : n / n.minFac ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hd
      rw [h0] at this
      omega
    have hmul : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hd).symm
    have hΩ : ArithmeticFunction.cardFactors n
        = 1 + ArithmeticFunction.cardFactors (n / n.minFac) := by
      conv_lhs => rw [hmul]
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq0,
        ArithmeticFunction.cardFactors_apply_prime hp]
    rw [← ArithmeticFunction.cardFactors_apply, hΩ]
    simp only [hn, decide_true, Bool.true_and, mf_eq n hn, isP_iff]
    rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]
    omega
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp

abbrev S := OMA.S_oeis_a243903.semiprimeCount

lemma S_succ (n : ℕ) :
    S (n + 1) = S n + if (n + 1).primeFactorsList.length = 2 then 1 else 0 := by
  unfold S OMA.S_oeis_a243903.semiprimeCount
  rw [range_add_one (n := n + 1), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma pi_succ (n : ℕ) :
    primeCounting (n + 1) = primeCounting n + if (n + 1).Prime then 1 else 0 := by
  unfold primeCounting primeCounting'
  rw [count_succ]

lemma loop_spec : ∀ f n a b, loop f (n + 1) a b = true → a = primeCounting n → b = S n →
    ∀ m, n < m → m ≤ n + f → (S m ≤ primeCounting m ↔ good m = true) := by
  intro f
  induction f with
  | zero => intro n a b _ _ _ m h1 h2; omega
  | succ f ih =>
    intro n a b h ha hb m h1 h2
    unfold loop at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hc, hl⟩ := h
    have ha' : (if isP (n + 1) = true then a + 1 else a) = primeCounting (n + 1) := by
      rw [pi_succ, ha]
      by_cases hp : (n + 1).Prime
      · simp [hp, (isP_iff (n + 1)).mpr hp]
      · have : ¬ isP (n + 1) = true := fun hh => hp ((isP_iff _).mp hh)
        simp [hp, this]
    have hb' : (if isSP (n + 1) = true then b + 1 else b) = S (n + 1) := by
      rw [S_succ, hb]
      by_cases hp : (n + 1).primeFactorsList.length = 2
      · simp [hp, (isSP_iff (n + 1)).mpr hp]
      · have : ¬ isSP (n + 1) = true := fun hh => hp ((isSP_iff _).mp hh)
        simp [hp, this]
    rcases lt_or_ge (n + 1) m with hlt | hge
    · exact ih (n + 1) _ _ hl ha' hb' m hlt (by omega)
    · have hm : m = n + 1 := by omega
      subst hm
      rw [ha', hb'] at hc
      rw [← hc]
      simp

set_option maxRecDepth 100000 in
theorem loop_ok : loop 10000 1 0 0 = true := by decide +kernel

theorem finite_part (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 10000) :
    (S m ≤ primeCounting m ↔ good m = true) := by
  have h0 : (0 : ℕ) = primeCounting 0 := by simp
  have hS0 : (0 : ℕ) = S 0 := by
    unfold S OMA.S_oeis_a243903.semiprimeCount
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm
    have : m = 0 := by simpa using hm
    subst this
    simp
  exact loop_spec 10000 0 0 0 loop_ok h0 hS0 m (by omega) (by omega)




lemma minFac_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  have h1 : (p * q).minFac ≤ p := minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hne : p * q ≠ 1 := by
    have := hp.two_le
    have := hq.two_le
    nlinarith
  have hm : (p * q).minFac.Prime := minFac_prime hne
  have hd : (p * q).minFac ∣ p * q := minFac_dvd _
  rcases (Nat.Prime.dvd_mul hm).mp hd with h | h
  · exact (prime_dvd_prime_iff_eq hm hp).mp h
  · have := (prime_dvd_prime_iff_eq hm hq).mp h
    omega

lemma pi_eq_card (m : ℕ) :
    primeCounting m = ((range (m + 1)).filter Nat.Prime).card := by
  rw [primeCounting, primeCounting', count_eq_card_filter_range]

lemma primes_Icc_card (p m : ℕ) (hp : 1 ≤ p) :
    primeCounting m - primeCounting (p - 1) ≤ ((Finset.Icc p m).filter Nat.Prime).card := by
  have h2 : primeCounting (p - 1) = ((range p).filter Nat.Prime).card := by
    have he : p - 1 + 1 = p := by omega
    rw [pi_eq_card, he]
  have hsub : (range (m + 1)).filter Nat.Prime ⊆
      (range p).filter Nat.Prime ∪ (Finset.Icc p m).filter Nat.Prime := by
    intro x hx
    simp only [mem_filter, mem_range, mem_union, mem_Icc] at hx ⊢
    by_cases h : x < p
    · left; exact ⟨h, hx.2⟩
    · right; exact ⟨⟨by omega, by omega⟩, hx.2⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  rw [pi_eq_card m, h2]
  omega

lemma semiprime_lower (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, (primeCounting (n / p) - primeCounting (p - 1)) ≤ S n := by
  classical
  let A : ℕ → Finset ℕ :=
    fun p => ((Finset.Icc p (n / p)).filter Nat.Prime).image (fun q => p * q)
  have hcard : ∀ p ∈ P,
      primeCounting (n / p) - primeCounting (p - 1) ≤ (A p).card := by
    intro p hp
    have hpp := hP p hp
    have hinj : Function.Injective (fun q => p * q) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hpp.pos h
    simp only [A]
    rw [card_image_of_injective _ hinj]
    exact primes_Icc_card p (n / p) hpp.one_le
  have hdisj : (P : Set ℕ).PairwiseDisjoint A := by
    intro p hp p' hp' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [A, mem_image, mem_filter, mem_Icc] at hx hx'
    obtain ⟨q, ⟨⟨hq1, hq2⟩, hqp⟩, rfl⟩ := hx
    obtain ⟨q', ⟨⟨hq1', hq2'⟩, hqp'⟩, heq⟩ := hx'
    have e1 := minFac_mul_primes (hP p hp) hqp hq1
    have e2 := minFac_mul_primes (hP p' hp') hqp' hq1'
    rw [heq] at e2
    exact hne (e1.symm.trans e2)
  have hsub : P.biUnion A ⊆
      (range (n + 1)).filter (fun m => m.primeFactorsList.length = 2) := by
    intro x hx
    simp only [mem_biUnion, A, mem_image, mem_filter, mem_Icc] at hx
    obtain ⟨p, hp, q, ⟨⟨hq1, hq2⟩, hqp⟩, rfl⟩ := hx
    have hpp := hP p hp
    simp only [mem_filter, mem_range]
    constructor
    · have h1 : p * q ≤ p * (n / p) := mul_le_mul_left p hq2
      have h2 := mul_div_le n p
      omega
    · rw [← ArithmeticFunction.cardFactors_apply,
        ArithmeticFunction.cardFactors_mul hpp.ne_zero hqp.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hpp,
        ArithmeticFunction.cardFactors_apply_prime hqp]
  calc ∑ p ∈ P, (primeCounting (n / p) - primeCounting (p - 1))
      ≤ ∑ p ∈ P, (A p).card := sum_le_sum hcard
    _ = (P.biUnion A).card := (card_biUnion hdisj).symm
    _ ≤ S n := card_le_card hsub

lemma primes_Ioc_bound (k : ℕ) : ∃ c : ℕ,
    primeCounting (2 * k) ≤ primeCounting k + c ∧ (k + 1) ^ c ≤ 4 ^ k := by
  refine ⟨((Finset.Ioc k (2 * k)).filter Nat.Prime).card, ?_, ?_⟩
  · rw [pi_eq_card, pi_eq_card]
    have hsub : (range (2 * k + 1)).filter Nat.Prime ⊆
        (range (k + 1)).filter Nat.Prime ∪ (Finset.Ioc k (2 * k)).filter Nat.Prime := by
      intro x hx
      simp only [mem_filter, mem_range, mem_union, mem_Ioc] at hx ⊢
      by_cases h : x < k + 1
      · left; exact ⟨h, hx.2⟩
      · right; exact ⟨⟨by omega, by omega⟩, hx.2⟩
    exact (card_le_card hsub).trans (card_union_le _ _)
  · have hdvd : ∏ p ∈ (Finset.Ioc k (2 * k)).filter Nat.Prime, p ∣ centralBinom k := by
      apply prod_primes_dvd
      · intro a ha
        exact (mem_filter.mp ha).2.prime
      · intro a ha
        simp only [mem_filter, mem_Ioc] at ha
        rw [centralBinom_eq_two_mul_choose]
        exact Nat.Prime.dvd_choose ha.2 ha.1.1 (by omega) ha.1.2
    have hle : ∏ p ∈ (Finset.Ioc k (2 * k)).filter Nat.Prime, p ≤ centralBinom k :=
      le_of_dvd (centralBinom_pos k) hdvd
    have hpow : (k + 1) ^ ((Finset.Ioc k (2 * k)).filter Nat.Prime).card ≤
        ∏ p ∈ (Finset.Ioc k (2 * k)).filter Nat.Prime, p := by
      apply pow_card_le_prod
      intro x hx
      simp only [mem_filter, mem_Ioc] at hx
      omega
    exact hpow.trans (hle.trans (centralBinom_le_four_pow k))





lemma semiprime_lower' (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, primeCounting (n / p) ≤ S n + ∑ p ∈ P, primeCounting (p - 1) := by
  have h := semiprime_lower n P hP
  have h2 : ∑ p ∈ P, primeCounting (n / p) ≤
      ∑ p ∈ P, ((primeCounting (n / p) - primeCounting (p - 1))
        + primeCounting (p - 1)) :=
    sum_le_sum (fun p _ => le_tsub_add)
  rw [sum_add_distrib] at h2
  omega

lemma key_term (n p : ℕ) (hp : 3 ≤ p) (hn : 2 * p ≤ n) :
    (((n : ℝ) + 1) / p - 1) * Real.log 2 - Real.log ((n : ℝ) / 2)
      ≤ (primeCounting (n / p) : ℝ) * log ((n : ℝ) / 2) := by
  have hp0 : 0 < p := by omega
  have hm2 : 2 ≤ n / p := (le_div_iff_mul_le hp0).mpr hn
  have hmle : n / p * p ≤ n := div_mul_le_self n p
  have hmlt : n + 1 ≤ n / p * p + p := by
    have h1 := div_add_mod n p
    have h2 := mod_lt n hp0
    have h3 : p * (n / p) = n / p * p := mul_comm _ _
    omega
  have hpi := Chebyshev.pi_ge (n / p)
  generalize n / p = m at hm2 hmle hmlt hpi ⊢
  have hlogm : 0 < log (m : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [div_le_iff₀ hlogm] at hpi
  have hmr : (m : ℝ) * p ≤ n := by exact_mod_cast hmle
  have hmr2 : (n : ℝ) + 1 ≤ m * p + p := by exact_mod_cast hmlt
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmpos : (0 : ℝ) < m := by linarith
  have h1 : (m : ℝ) + 1 ≤ n / 2 := by
    have h3 : (m : ℝ) * 3 ≤ n := by nlinarith
    linarith
  have hl1 : log (m : ℝ) ≤ log ((n : ℝ) / 2) :=
    log_le_log hmpos (by linarith)
  have hl2 : log ((m : ℝ) + 1) ≤ log ((n : ℝ) / 2) :=
    log_le_log (by linarith) h1
  have hpi0 : (0 : ℝ) ≤ (primeCounting m : ℝ) := cast_nonneg _
  have hmge : ((n : ℝ) + 1) / p - 1 ≤ m := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (((n : ℝ) + 1) / p - 1) * Real.log 2 - Real.log ((n : ℝ) / 2)
      ≤ (m : ℝ) * Real.log 2 - Real.log ((m : ℝ) + 1) := by nlinarith
    _ ≤ (primeCounting m : ℝ) * log (m : ℝ) := hpi
    _ ≤ (primeCounting m : ℝ) * log ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hl1 hpi0

lemma upper_half (n : ℕ) (hn : 4 ≤ n) : ∃ c : ℕ,
    primeCounting n ≤ primeCounting (n / 2) + 1 + c ∧
    (c : ℝ) * Real.log ((n : ℝ) / 2) ≤ ((n : ℝ) + 1) * Real.log 2 := by
  obtain ⟨c, hc1, hc2⟩ := primes_Ioc_bound ((n + 1) / 2)
  have hmono : primeCounting n ≤ primeCounting (2 * ((n + 1) / 2)) :=
    monotone_primeCounting (by omega)
  have hhalf : primeCounting ((n + 1) / 2) ≤ primeCounting (n / 2) + 1 := by
    have h1 : primeCounting ((n + 1) / 2) ≤ primeCounting (n / 2 + 1) :=
      monotone_primeCounting (by omega)
    have h2 := pi_succ (n / 2)
    have h3 : (if (n / 2 + 1).Prime then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  refine ⟨c, by omega, ?_⟩
  have hk1' : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
  have hk2' : n ≤ 2 * ((n + 1) / 2 + 1) := by omega
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  generalize (n + 1) / 2 = k at hc2 hk1' hk2'
  have hk1 : (2 : ℝ) * (k : ℝ) ≤ n + 1 := by exact_mod_cast hk1'
  have hk2 : (n : ℝ) / 2 ≤ (k : ℝ) + 1 := by
    have h' : (n : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hk2'
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hclog : (c : ℝ) * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) * (2 * Real.log 2) := by
    have h1 : ((k : ℝ) + 1) ^ c ≤ (4 : ℝ) ^ k := by exact_mod_cast hc2
    have h2 := log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h4] at h2
    exact h2
  have h1 : log ((n : ℝ) / 2) ≤ log ((k : ℝ) + 1) :=
    log_le_log (by linarith) hk2
  have h2 : (c : ℝ) * log ((n : ℝ) / 2) ≤ (c : ℝ) * log ((k : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left h1 (cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right hk1 hlog2.le
  linarith

lemma odd_sum (n : ℕ) :
    primeCounting (n / 2) + primeCounting (n / 3) + primeCounting (n / 5)
      + primeCounting (n / 7)
      + primeCounting (n / 11) + primeCounting (n / 13) + primeCounting (n / 17)
      + primeCounting (n / 19) + primeCounting (n / 23) + primeCounting (n / 29)
      + primeCounting (n / 31) + primeCounting (n / 37) + primeCounting (n / 41)
      + primeCounting (n / 43) ≤ S n + 91 := by
  have hP : ∀ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43} : Finset ℕ),
      p.Prime := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hsum := semiprime_lower' n _ hP
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
    reduceEqDiff, or_self, not_false_eq_true, reduceSub] at hsum
  have v1 : primeCounting 1 = 0 := by decide
  have v2 : primeCounting 2 = 1 := by decide
  have v4 : primeCounting 4 = 2 := by decide
  have v6 : primeCounting 6 = 3 := by decide
  have v10 : primeCounting 10 = 4 := by decide
  have v12 : primeCounting 12 = 5 := by decide
  have v16 : primeCounting 16 = 6 := by decide
  have v18 : primeCounting 18 = 7 := by decide
  have v22 : primeCounting 22 = 8 := by decide
  have v28 : primeCounting 28 = 9 := by decide
  have v30 : primeCounting 30 = 10 := by decide
  have v36 : primeCounting 36 = 11 := by decide
  have v40 : primeCounting 40 = 12 := by decide
  have v42 : primeCounting 42 = 13 := by decide
  rw [v1, v2, v4, v6, v10, v12, v16, v18, v22, v28, v30, v36, v40, v42] at hsum
  clear hP v1 v2 v4 v6 v10 v12 v16 v18 v22 v28 v30 v36 v40 v42
  omega

theorem large_part (n : ℕ) (hn : 10000 ≤ n) : primeCounting n < S n := by
  by_contra hcon
  have hcon' : S n ≤ primeCounting n := not_lt.mp hcon
  have hsum := odd_sum n
  obtain ⟨c, hc1, hcl⟩ := upper_half n (by omega)
  have hnat : primeCounting (n / 3) + primeCounting (n / 5) + primeCounting (n / 7)
      + primeCounting (n / 11) + primeCounting (n / 13) + primeCounting (n / 17)
      + primeCounting (n / 19) + primeCounting (n / 23) + primeCounting (n / 29)
      + primeCounting (n / 31) + primeCounting (n / 37) + primeCounting (n / 41)
      + primeCounting (n / 43) ≤ 92 + c := by
    omega
  have hreal : (primeCounting (n / 3) : ℝ) + primeCounting (n / 5)
      + primeCounting (n / 7)
      + primeCounting (n / 11) + primeCounting (n / 13) + primeCounting (n / 17)
      + primeCounting (n / 19) + primeCounting (n / 23) + primeCounting (n / 29)
      + primeCounting (n / 31) + primeCounting (n / 37) + primeCounting (n / 41)
      + primeCounting (n / 43) ≤ 92 + c := by
    exact_mod_cast hnat
  have hnr : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < log ((n : ℝ) / 2) := log_pos (by linarith)
  have hL2lo : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL2hi : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  -- the tangent bound for the logarithm
  have hlog : Real.log ((n : ℝ) / 2) ≤ 12 * Real.log 2 + (n : ℝ) / 8192 - 1 := by
    have h1 : (n : ℝ) / 2 = 2 ^ 12 * ((n : ℝ) / 8192) := by ring
    have h2 : log ((n : ℝ) / 8192) ≤ (n : ℝ) / 8192 - 1 :=
      log_le_sub_one_of_pos (by linarith)
    rw [h1, Real.log_mul (by norm_num) (by linarith), Real.log_pow]
    push_cast
    linarith
  have k3 := key_term n 3 (by norm_num) (by omega)
  have k5 := key_term n 5 (by norm_num) (by omega)
  have k7 := key_term n 7 (by norm_num) (by omega)
  have k11 := key_term n 11 (by norm_num) (by omega)
  have k13 := key_term n 13 (by norm_num) (by omega)
  have k17 := key_term n 17 (by norm_num) (by omega)
  have k19 := key_term n 19 (by norm_num) (by omega)
  have k23 := key_term n 23 (by norm_num) (by omega)
  have k29 := key_term n 29 (by norm_num) (by omega)
  have k31 := key_term n 31 (by norm_num) (by omega)
  have k37 := key_term n 37 (by norm_num) (by omega)
  have k41 := key_term n 41 (by norm_num) (by omega)
  have k43 := key_term n 43 (by norm_num) (by omega)
  have hmul := mul_le_mul_of_nonneg_right hreal hl0.le
  have hx : (n : ℝ) * (0.6931 : ℝ) ≤ (n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hL2lo.le (by linarith)
  push_cast at k3 k5 k7 k11 k13 k17 k19 k23 k29 k31 k37 k41 k43
  linarith

end A243903

theorem OMA.solution : type_of% @OMA.S_oeis_a243903.main := by
  ext n
  simp only [Set.mem_ofPred_eq, coe_union, coe_Icc, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge n 10000 with hlt | hge
    · have h3 := (A243903.finite_part n h1 hlt.le).mp h2
      simp only [A243903.good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      omega
    · exact absurd h2 (not_le.mpr (A243903.large_part n hge))
  · intro h
    have h1 : 1 ≤ n := by omega
    refine ⟨h1, (A243903.finite_part n h1 (by omega)).mpr ?_⟩
    simp only [A243903.good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
