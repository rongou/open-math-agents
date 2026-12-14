import OMAReductions.R_oeis_a219842_R1_H4_R1_H1_R1

-- Proof of oeis-a219842.R1.H4.R1.H1.R1.H1
-- Credit: @mattdax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a219842.R1.H4.R1.lean
-- Earlier simultaneous-sieve lemmas by the same author are specialized below.

/-!
# The starting estimate for the A219842 signed divisor reduction

At cutoff z the interval has many survivors. At log threshold 2 log z,
only empty sets and singletons of logarithms can contribute. We bound the
resulting loss with a weighted sieve. The prime divisors in the multiset
are counted with their multiplicities, including possible multiple roots.
-/

/-!
# An elementary weighted prime sum bound for the simultaneous sieve

We compare the partial sums of Λ(d)/d to log x by counting multiples.
Summation by parts then bounds the cost of sieving at medium primes.
-/
namespace A219842.Mertens
open Finset
open scoped ArithmeticFunction
open Real (log)
noncomputable def mass (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d

theorem count_log (n : ℕ) :
    ∑ a ∈ Ioc 0 n, log a =
      ∑ d ∈ Ioc 0 n, ↑(n/d) * ArithmeticFunction.vonMangoldt d := by
  have h (a : ℕ) (ha : a ∈ Ioc 0 n) : log a =
      ∑ d ∈ Ioc 0 n, if d ∣ a then ArithmeticFunction.vonMangoldt d else 0 := by
    rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    obtain ⟨ha,han⟩ := mem_Ioc.mp ha
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd ha,(Nat.le_of_dvd ha hd).trans han⟩,hd⟩
    · rintro ⟨_,hd⟩; exact ⟨hd,ha.ne'⟩
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl (fun d _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have he : (Ioc 0 n).filter (d ∣ ·) = (range n.succ).filter fun k => k ≠ 0 ∧ d ∣ k := by
    ext k; simp only [mem_filter, mem_Ioc, mem_range]; omega
  rw [he, Nat.card_multiples']

theorem sum_log_bounds (n : ℕ) (hn : 1 ≤ n) :
    n*log n - n + 1 ≤ ∑ a ∈ Ioc 0 n, log a ∧
    ∑ a ∈ Ioc 0 n, log a ≤ n*log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hq : (0:ℝ) < (n+1)/(n:ℝ) := by positivity
    have h₁ := Real.log_le_sub_one_of_pos hq
    have h₂ := Real.one_sub_inv_le_log_of_pos hq
    rw [Real.log_div (by positivity) hn'.ne'] at h₁ h₂
    rw [inv_div] at h₂
    have hu : (n:ℝ)*(log (n+1) - log n) ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left h₁ hn'.le).trans; field_simp; linarith
    have hl : 1 ≤ ((n:ℝ)+1)*(log (n+1) - log n) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity)); field_simp; linarith
    rw [show Ioc 0 (n+1)=insert (n+1) (Ioc 0 n) by ext; simp; omega,
      sum_insert (by simp)]
    push_cast
    constructor <;> linarith

theorem mass_compare (n : ℕ) :
    (∑ a ∈ Ioc 0 n, log a) ≤ n * mass n ∧
    n * mass n ≤ (∑ a ∈ Ioc 0 n, log a) + Chebyshev.psi n := by
  rw [count_log, mass, mul_sum, Chebyshev.psi, Nat.floor_natCast, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun d hd => ?_
    have hpos : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have h : (↑(n/d) : ℝ) ≤ (n:ℝ)/d := by
      rw [le_div_iff₀ hpos]; exact_mod_cast Nat.div_mul_le_self _ _
    rw [← mul_div_assoc, mul_comm (n:ℝ),mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left h ArithmeticFunction.vonMangoldt_nonneg
  · refine sum_le_sum fun d hd => ?_
    have hpos : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have h : (n:ℝ)/d ≤ ↑(n/d)+1 := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ n (mem_Ioc.mp hd).1).le :
        n ≤ (n/d+1)*d)
    rw [← add_one_mul, ← mul_div_assoc, mul_comm (n:ℝ), mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right h ArithmeticFunction.vonMangoldt_nonneg

theorem log_upper (x : ℝ) (hx : 256 ≤ x) :
    log x ≤ 3/8 * Real.sqrt x := by
  have hs : 16 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hx0 : 0 < Real.sqrt x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0:ℝ)<16))
  have hl : log 16 ≤ 14/5 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  rw [Real.log_div hx0.ne' (by norm_num), Real.log_sqrt (by linarith)] at h
  linarith

/-- In the prime-power correction to θ, only primes at most √n contribute.
Each contributes no more than log n. -/
theorem psi_sharp (n : ℕ) (hn : 256 ≤ n) :
    Chebyshev.psi n ≤ 161/100 * n := by
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_upper (n:ℝ) hn'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs : (16:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by linarith)
  have h4 : log 4 ≤ 139/100 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  let P := Nat.primesLE n
  let R := P.filter fun p => p^2 ≤ n
  have hcard : R.card ≤ Nat.sqrt n / 2 + 1 := by
    rw [←card_range (Nat.sqrt n / 2 + 1)]
    apply card_le_card_of_injOn (fun p : ℕ => (p-1)/2)
    · intro p h
      have hle : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [pow_two] using (mem_filter.mp h).2)
      change (p-1)/2 ∈ range (Nat.sqrt n / 2 + 1)
      rw [mem_range]; omega
    · intro p hp q hq he
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have hq' := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
      change (p-1)/2=(q-1)/2 at he
      have hp2 := hp'.two_le
      have hq2 := hq'.two_le
      have hop := hp'.eq_two_or_odd
      have hoq := hq'.eq_two_or_odd
      omega
  have hcard' : (R.card:ℝ) ≤ 9/16 * Real.sqrt n := by
    have hle : (Nat.sqrt n:ℝ) ≤ Real.sqrt n := by
      apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
      exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
    have hbound : 2*(R.card:ℝ) ≤ (Nat.sqrt n:ℝ)+2 :=
      by exact_mod_cast (show 2*R.card ≤ Nat.sqrt n + 2 by omega)
    linarith
  have hstep : Chebyshev.psi n ≤ Chebyshev.theta n + R.card*log n := by
    rw [Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log]
    have hr : (R.card:ℝ)*log n = ∑ p ∈ P, if p^2 ≤ n then log n else 0 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
    rw [hr,←sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hpr := Nat.prime_of_mem_primesLE hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hlogp := Real.log_natCast_nonneg p
    split
    · have h := Real.log_le_log (pow_pos hp0 (Nat.log p n))
        (show (p:ℝ)^(Nat.log p n) ≤ (n:ℝ) by exact_mod_cast (Nat.pow_log_le_self p (by omega : n ≠ 0)))
      rw [Real.log_pow] at h
      linarith
    · next h =>
      have hsmall : Nat.log p n ≤ 1 := by
        by_contra! h'
        exact h ((Nat.pow_le_pow_right hpr.pos h').trans (Nat.pow_log_le_self p (by omega)))
      have hcast : (Nat.log p n:ℝ) ≤ 1 := by exact_mod_cast hsmall
      linarith [mul_le_mul_of_nonneg_right hcast hlogp]
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) n)
  have hm := mul_le_mul hcard' hlog (Real.log_natCast_nonneg n) (by positivity)
  linarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n)]

theorem mass_bounds (n : ℕ) (hn : 256 ≤ n) :
    log n - 1 ≤ mass n ∧ mass n ≤ log n + 2/3 := by
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  obtain ⟨hl,hu⟩ := mass_compare n
  obtain ⟨hl',hu'⟩ := sum_log_bounds n (by omega)
  constructor
  · apply le_of_mul_le_mul_left _ hpos; linarith
  · have hpsi := psi_sharp n hn
    have hlog := log_upper (n:ℝ) hn'
    have hsq := Real.sq_sqrt hpos.le
    have hs : (16:ℝ) ≤ Real.sqrt n :=
      (Real.le_sqrt (by norm_num) hpos.le).mpr (by linarith)
    have hbound : log n + 1 ≤ 3/100*(n:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg n)]
    apply le_of_mul_le_mul_left _ hpos
    linarith

/-- The negative correction compensates for the rounding in the Chebyshev sum. -/
noncomputable def potential (n : ℕ) : ℝ :=
  log (log n) + (mass n - log n - 2/3)/log n

theorem potential_step (n : ℕ) (hn : 256 ≤ n) :
    (ArithmeticFunction.vonMangoldt (n+1) / ((n:ℝ)+1)) / log ((n:ℝ)+1)
      ≤ potential (n+1) - potential n := by
  have hlog : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hle : log n ≤ log ((n:ℝ)+1) := Real.log_le_log (by positivity) (by linarith)
  have hlog' := hlog.trans_le hle
  have hstep := Real.one_sub_inv_le_log_of_pos (div_pos hlog' hlog)
  rw [inv_div, Real.log_div hlog'.ne' hlog.ne'] at hstep
  have hcor : (mass n - log n - 2/3)/log n ≤ (mass n - log n - 2/3)/log ((n:ℝ)+1) :=
    (div_le_div_iff₀ hlog hlog').mpr (mul_le_mul_of_nonpos_left hle (by linarith [(mass_bounds n hn).2]))
  have he : mass (n+1) = mass n + ArithmeticFunction.vonMangoldt (n+1)/((n:ℝ)+1) := by
    unfold mass
    rw [show Ioc 0 (n+1)=insert (n+1) (Ioc 0 n) by ext; simp; omega, sum_insert (by simp)]
    push_cast
    ring
  unfold potential
  rw [he]
  push_cast
  apply le_trans _ (show _ ≤ log (log ((n:ℝ)+1)) +
      (mass n + ArithmeticFunction.vonMangoldt (n+1)/((n:ℝ)+1) - log ((n:ℝ)+1) - 2/3) / log ((n:ℝ)+1)
      - (log (log n) + (mass n - log n - 2/3) / log n) from
    sub_le_sub_left (add_le_add_right hcor _) _)
  field_simp at hstep ⊢
  linarith only [mul_le_mul_of_nonneg_left hstep (show (0:ℝ) ≤ n+1 by positivity)]

theorem sum_potential (s t : ℕ) (hs : 256 ≤ s) (ht : s ≤ t) (c : ℝ) :
    (∑ m ∈ Ioc s t, (ArithmeticFunction.vonMangoldt m / m) * (1 / log m - c))
      ≤ (potential t - c*mass t) - (potential s - c*mass s) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ioc_succ_top ht]
    have hp := potential_step t (hs.trans ht)
    have he : mass (t+1) = mass t + ArithmeticFunction.vonMangoldt (t+1)/((t:ℝ)+1) := by
      unfold mass; rw [sum_Ioc_succ_top (Nat.zero_le _)]; push_cast; ring
    rw [he]
    push_cast
    simp only [div_eq_mul_inv] at hp ih ⊢
    linarith

/-- A weighted version of the reciprocal-prime estimate for a whole interval. -/
theorem prime_cost (s t : ℕ) (hs : 256 ≤ s) (ht : s ≤ t) (c : ℝ) (hc : c ≤ 1/log t) :
    (∑ p ∈ (Ioc s t).filter Nat.Prime, (1-c*log p)/p)
      ≤ log (log t/log s) - c*(log t-log s) + 5/3 * (1/log s - c) := by
  have hpos (x : ℕ) (hx : s ≤ x) : 0 < log x :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hp := hpos s le_rfl
  have hp' := hpos t ht
  have hmono (x : ℕ) (hl : s ≤ x) (hu : x ≤ t) : c ≤ 1/log x :=
    hc.trans (one_div_le_one_div_of_le (hpos x hl) (Real.log_le_log
      (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hu)))
  apply le_trans _ (le_trans (sum_potential s t hs ht c) _)
  · rw [sum_filter]
    apply sum_le_sum
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    split_ifs with hx'
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hx']
      have hlog := hpos x hl.le
      have hx0 : (0:ℝ) < x := by exact_mod_cast hx'.pos
      apply le_of_eq
      field_simp
    · exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (sub_nonneg.mpr (hmono x hl.le hu))
  · have hhi := mul_nonpos_of_nonpos_of_nonneg
      (show mass t - log t - 2/3 ≤ 0 by linarith [(mass_bounds t (hs.trans ht)).2])
      (sub_nonneg.mpr hc)
    have hlo := mul_nonneg (show 0 ≤ mass s - log s + 1 by linarith [(mass_bounds s hs).1])
        (sub_nonneg.mpr (hmono s le_rfl ht))
    rw [Real.log_div hp'.ne' hp.ne']
    unfold potential
    simp only [div_eq_mul_inv] at hhi hlo ⊢
    linarith

end A219842.Mertens

namespace A219842.PowerSieve
open Finset

/-- Numbers remaining after the tests at the primes in P. -/
def sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
  A.filter fun x => ∀ p ∈ P, x % p ∉ B p

noncomputable def rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)

noncomputable def density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - rate B p)

/-- The discrepancy of every choice of one residue at each prime is at most
one. The real number Y is the length before rounding. -/
def Uniform (A P : Finset ℕ) (Y : ℝ) : Prop :=
  ∀ T ⊆ P, ∀ r : ℕ → ℕ, (∀ p ∈ T, r p < p) →
    |((A.filter fun x => ∀ p ∈ T, x % p = r p).card : ℝ) -
      Y / (∏ p ∈ T, (p : ℝ))| ≤ 1

theorem uniform_empty {A P : Finset ℕ} {Y : ℝ} (h : Uniform A P Y) :
    |(A.card : ℝ) - Y| ≤ 1 := by
  simpa using h ∅ (empty_subset _) (fun _ => 0) (by simp)

theorem uniform_mono {A P Q : Finset ℕ} {Y : ℝ}
    (h : Uniform A P Y) (hs : Q ⊆ P) : Uniform A Q Y :=
  fun T hT => h T (hT.trans hs)

theorem uniform_restrict {A P : Finset ℕ} {Y : ℝ} {p b : ℕ}
    (h : Uniform A (insert p P) Y) (hn : p ∉ P) (hb : b < p) :
    Uniform (A.filter (fun x => x % p = b)) P (Y/p) := by
  intro T hT r hr
  have hpt : p ∉ T := fun hp => hn (hT hp)
  let f (q : ℕ) := if q = p then b else r q
  have hs : ∀ q ∈ T, f q = r q := fun q hq => if_neg (by rintro rfl; exact hpt hq)
  have hvalid : ∀ q ∈ insert p T, f q < q := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · simpa [f] using hb
    · rw [hs q hq]; exact hr q hq
  have eq : (A.filter fun x => x % p = b).filter (fun x => ∀ q ∈ T, x % q = r q) =
      A.filter (fun x => ∀ q ∈ insert p T, x % q = f q) := by
    ext x
    simp only [mem_filter, forall_mem_insert, and_assoc]
    rw [show f p=b by simp [f]]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun q =>
      forall_congr' fun hq => by rw [hs q hq]
  rw [eq]
  have H := h (insert p T) (insert_subset_insert p hT) f hvalid
  rw [prod_insert hpt] at H
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using H

/-- Splitting off a prime counts the previously surviving elements in its
forbidden fibers exactly, with no assumption of independence. -/
theorem split_count (B : ℕ → Finset ℕ) (A P : Finset ℕ) (p : ℕ) :
    ((sift B A (insert p P)).card : ℝ) = (sift B A P).card -
      ∑ b ∈ B p, ((sift B (A.filter (fun x => x%p=b)) P).card : ℝ) := by
  classical
  let W := sift B A P
  have he (b : ℕ) : sift B (A.filter (fun x => x%p=b)) P = W.filter (fun x => x%p=b) := by
    ext x
    simp [sift,W,and_assoc,and_comm]
  have hc : sift B A (insert p P) = W.filter (fun x => x%p ∉ B p) := by
    ext x
    simp [sift,W,and_left_comm,and_comm]
  have hcount := sum_card_fiberwise_eq_card_filter W (B p) (fun x => x%p)
  have htotal := card_filter_add_card_filter_not (s := W) (fun x => x%p ∈ B p)
  rw [hc, eq_sub_iff_add_eq]
  simp_rw [he]
  rw [← Nat.cast_sum, hcount, ← Nat.cast_add, add_comm, htotal]

/-- Chinese remainder counts also apply when one modulus is a prime power. -/
theorem same_coprime {x y : ℕ} (T : Finset ℕ)
    (hcop : Set.Pairwise (↑T : Set ℕ) Nat.Coprime)
    (h : ∀ p ∈ T, x%p=y%p) : x % (∏ p ∈ T, p) = y % (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | @insert p T hp ih =>
    have hc : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact hcop (mem_insert_self _ _) (mem_insert_of_mem hq) (by rintro rfl; exact hp hq)
    rw [prod_insert hp]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    exact ⟨h p (mem_insert_self ..),ih
      (fun _ hx _ hy => hcop (mem_insert_of_mem hx) (mem_insert_of_mem hy))
      (fun q hq => h q (mem_insert_of_mem hq))⟩

theorem uniform_coprime (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
    (hcP : Set.Pairwise (↑P : Set ℕ) Nat.Coprime) :
    Uniform (range X) P X := by
  intro T hT r hr
  have hposT (p : ℕ) (hq : p ∈ T) := hp p (hT hq)
  let M := ∏ p ∈ T, p
  have hM : 0 < M := Finset.prod_pos fun p hq => hposT p hq
  have hn (p : ℕ) (hq : p ∈ T) : id p ≠ 0 := (hposT p hq).ne'
  have hcop : Set.Pairwise (↑T : Set ℕ) Nat.Coprime := by
    intro p hp q hq hne; exact hcP (hT hp) (hT hq) hne
  let c := Nat.chineseRemainderOfFinset r id T hn hcop
  have hc : c.val < M := Nat.chineseRemainderOfFinset_lt_prod r id hn hcop
  let S := (range X).filter fun x => ∀ p ∈ T, x%p=r p
  have lower : X/M ≤ S.card := by
    rw [← card_range (X/M)]
    apply card_le_card_of_injOn (fun t => M*t + c.val)
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      have hle := Nat.mul_le_mul_left M (show t+1 ≤ X/M by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      have hd := Nat.mul_div_le X M
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
      intro p hq
      have he : c.val % p = r p := Nat.mod_eq_of_modEq (c.property p hq) (hr p hq)
      have hpM : p ∣ M := Finset.dvd_prod_of_mem (fun p : ℕ => p) hq
      have hzero := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpM t)
      rw [Nat.add_mod,hzero,zero_add,Nat.mod_mod,he]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel h)
  have upper : S.card ≤ X/M + 1 := by
    rw [← card_range (X/M + 1)]
    apply card_le_card_of_injOn (fun x => x/M)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hx).1).le))
    · intro x hx y hy h
      have he : x%M = y%M := same_coprime T hcop fun p hq =>
        ((mem_filter.mp hx).2 p hq).trans ((mem_filter.mp hy).2 p hq).symm
      change x/M=y/M at h
      have eq := Nat.mod_add_div x M
      rw [he, h, Nat.mod_add_div] at eq
      exact eq.symm
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hu : (X:ℝ)/M ≤ ↑(X/M)+1 := by
    apply (div_le_iff₀ hM').mpr
    exact_mod_cast (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ X hM).le :
      X ≤ (X/M+1)*M)
  have hl : ((X/M:ℕ):ℝ) ≤ (X:ℝ)/M := by
    apply (le_div_iff₀ hM').mpr
    exact_mod_cast Nat.div_mul_le_self X M
  have hl' : ((X/M:ℕ):ℝ) ≤ S.card := by exact_mod_cast lower
  have hu' : (S.card:ℝ) ≤ ((X/M:ℕ):ℝ)+1 := by exact_mod_cast upper
  rw [← Nat.cast_prod]
  change |(S.card:ℝ)-(X:ℝ)/M| ≤ 1
  rw [abs_le]
  constructor <;> linarith

/-- Rounding a residue condition in an interval gives an error of at most one. -/
theorem uniform_range (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Uniform (range X) P X := by
  exact uniform_coprime X P (fun p h => (hp p h).pos) (fun _ ha _ hb hne =>
    (Nat.coprime_primes (hp _ ha) (hp _ hb)).mpr hne)

def band (j : ℕ) : Finset ℕ := (Ioc (2^j) (2*2^j)).filter Nat.Prime
def primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime

open Real (log exp)
open A219842.Mertens

/-- The residual allowance in the prime product estimate can be spent
gradually. The slope of this correction is between −1/10 and zero. -/
noncomputable def guardLog (t : ℝ) : ℝ :=
  max (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10))

theorem guard_step {t u : ℝ} (h : t ≤ u) :
    guardLog t - guardLog u ≤ (u-t)/10 := by
  unfold guardLog
  rcases le_total (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10)) with h₁|h₁
  · rw [max_eq_right h₁]
    have h₂ := le_max_right (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-u)/10))
    apply le_trans (sub_le_sub_left h₂ _)
    rcases le_total (log (3/2)) (log (3/2)+(log (16*log 2)-u)/10) with hu|hu
    · rw [min_eq_left hu]
      linarith [min_le_left (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10)]
    · rw [min_eq_right hu]
      linarith [min_le_right (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10)]
  · rw [max_eq_left h₁]
    linarith [le_max_left (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-u)/10))]

theorem guard_bounds (t : ℝ) : 26/25 ≤ exp (guardLog t) ∧ exp (guardLog t) ≤ 3/2 := by
  constructor
  · rw [←Real.log_le_iff_le_exp (by norm_num)]
    exact le_max_left _ _
  · rw [←Real.le_log_iff_exp_le (by norm_num)]
    exact max_le (Real.log_le_log (by norm_num) (by norm_num)) (min_le_left _ _)

theorem guard_early {t : ℝ} (h : t ≤ log (16*log 2)) : 3/2 ≤ exp (guardLog t) := by
  rw [←Real.log_le_iff_le_exp (by norm_num)]
  exact le_max_of_le_right (le_min le_rfl (by linarith))

theorem guard_mid {t : ℝ} (h : t ≤ log (96*log 2)) : 5/4 ≤ exp (guardLog t) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [←Real.log_le_iff_le_exp (by norm_num)]
  apply le_max_of_le_right
  refine le_min (Real.log_le_log (by norm_num) (by norm_num)) ?_
  have ht := Real.log_le_log (by norm_num : (0:ℝ)<6)
    (by norm_num : (6:ℝ) ≤ ((3/2)/(5/4))^10)
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at ht
  push_cast at ht
  rw [show (96:ℝ)*log 2 = 6*(16*log 2) by ring,Real.log_mul (by norm_num) (by positivity)] at h
  linarith

theorem guard_late {t : ℝ} (h : log (640*log 2) ≤ t) : exp (guardLog t) ≤ 26/25 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [←Real.le_log_iff_exp_le (by norm_num)]
  refine max_le le_rfl (min_le_of_right_le ?_)
  have ht := Real.log_le_log (by norm_num : (0:ℝ)<((3/2)/(26/25))^10)
    (by norm_num : ((3/2)/(26/25):ℝ)^10 ≤ 40)
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at ht
  push_cast at ht
  rw [show (640:ℝ)*log 2 = 40*(16*log 2) by ring,Real.log_mul (by norm_num) (by positivity)] at h
  linarith

/-- Track the cumulative prime sum, reserving the extra allowance
only until the relative error in the elementary mass bound is small. -/
noncomputable def scale (j : ℕ) : ℝ :=
  if j ≤ 8 then j+1 else exp (guardLog (potential (2^j))) * (exp (potential (2^j))/log 2)

theorem scale_eq {j : ℕ} (hj : 9 ≤ j) :
    scale j = exp (guardLog (potential (2^j))) * (exp (potential (2^j))/log 2) := by
  rw [scale,if_neg (by omega)]

theorem pot_bounds {j : ℕ} (hj : 9 ≤ j) :
    ((j:ℝ)-5/2) ≤ exp (potential (2^j))/log 2 ∧
    exp (potential (2^j))/log 2 ≤ (j:ℝ) ∧
    (20/27)*(j:ℝ) ≤ exp (potential (2^j))/log 2 := by
  have hr : (9:ℝ) ≤ j := by exact_mod_cast hj
  have hln : 0 < log 2 := Real.log_pos (by norm_num)
  have hle : 256 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ j by omega)
  have he : log ((2^j:ℕ):ℝ) = (j:ℝ)*log 2 := by push_cast; rw [Real.log_pow]
  have hp : 6 ≤ log ((2^j:ℕ):ℝ) := by rw [he]; nlinarith [Real.log_two_gt_d9]
  have hpos : 0 < log ((2^j:ℕ):ℝ) := by linarith
  have hconst : 5/18 ≤ log (27/20) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ (27/20)^7)
    rw [Real.log_pow,Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  obtain ⟨hl,hu⟩ := mass_bounds _ hle
  have h₁ : log ((20/27)*log ((2^j:ℕ):ℝ)) ≤ potential (2^j) := by
    rw [show (20:ℝ)/27 = (27/20)⁻¹ by norm_num,Real.log_mul (by positivity) hpos.ne',
      Real.log_inv,potential]
    have hh : -(5/18) ≤ (mass (2^j) - log ((2^j:ℕ):ℝ) - 2/3)/log ((2^j:ℕ):ℝ) := by
      rw [le_div_iff₀ hpos]; linarith
    linarith
  have h₂ : potential (2^j) ≤ log (log ((2^j:ℕ):ℝ)) := by
    rw [potential]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
  have hlo := Real.exp_le_exp.mpr h₁
  have hhi := Real.exp_le_exp.mpr h₂
  rw [Real.exp_log (by positivity)] at hlo
  rw [Real.exp_log hpos] at hhi
  rw [he] at hlo hhi
  refine ⟨?_,(div_le_iff₀ hln).mpr hhi,(le_div_iff₀ hln).mpr (by linarith)⟩
  rw [le_div_iff₀ hln,potential,Real.exp_add,Real.exp_log hpos]
  have hv := Real.add_one_le_exp ((mass (2^j) - log ((2^j:ℕ):ℝ) - 2/3)/log ((2^j:ℕ):ℝ))
  have hv' := mul_le_mul_of_nonneg_left hv hpos.le
  rw [mul_add,mul_div_cancel₀ _ hpos.ne'] at hv'
  linarith [Real.log_two_gt_d9]

theorem scale_tail {j : ℕ} (hj : 9 ≤ j) : scale j ≤ 3/2*(j:ℝ) := by
  have hln := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [scale_eq hj]
  exact mul_le_mul (guard_bounds _).2 (pot_bounds hj).2.1 (by positivity) (by norm_num)

theorem scale_bounds (j : ℕ) : (j:ℝ)+1 ≤ scale j ∧ scale j ≤ 3/2*((j:ℝ)+1) := by
  by_cases hsmall : j ≤ 8
  · rw [scale,if_pos hsmall]; constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) j)]
  have hj : 9 ≤ j := by omega
  have hr : (9:ℝ) ≤ j := by exact_mod_cast hj
  have hln := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨?_,by linarith [scale_tail hj]⟩
  rw [scale_eq hj]
  obtain ⟨ha,hb,hc⟩ := pot_bounds hj
  have hp := (div_le_iff₀ hln).mp hb
  by_cases h16 : j ≤ 16
  · have h16' : (j:ℝ) ≤ 16 := by exact_mod_cast h16
    have he := guard_early ((Real.le_log_iff_exp_le (by positivity)).mpr
      (hp.trans (mul_le_mul_of_nonneg_right h16' hln.le)))
    apply le_trans _ (mul_le_mul he hc (by positivity) (by positivity))
    linarith
  by_cases h96 : j ≤ 96
  · have h96' : (j:ℝ) ≤ 96 := by exact_mod_cast h96
    have ht : (17:ℝ) ≤ j := by exact_mod_cast (show 17 ≤ j by omega)
    have he := guard_mid ((Real.le_log_iff_exp_le (by positivity)).mpr
      (hp.trans (mul_le_mul_of_nonneg_right h96' hln.le)))
    apply le_trans _ (mul_le_mul he ha (by linarith) (by positivity))
    linarith
  have ht : (97:ℝ) ≤ j := by exact_mod_cast (show 97 ≤ j by omega)
  apply le_trans _ (mul_le_mul (guard_bounds _).1 ha (by linarith) (by positivity))
  linarith

theorem scale_late {j : ℕ} (hj : 650 ≤ j) : scale j ≤ 26/25*(j:ℝ) := by
  have hln := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht : (650:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨ha,hb,_⟩ := pot_bounds (show 9 ≤ j by omega)
  have hh : log (640*log 2) ≤ potential (2^j) := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith : 640 ≤ (j:ℝ)-5/2) hln.le).trans
      ((le_div_iff₀ hln).mp ha)
  rw [scale_eq (by omega)]
  exact mul_le_mul (guard_late hh) hb (by positivity) (by norm_num)

theorem scale_pos (j : ℕ) : 0 < scale j := lt_of_lt_of_le (by positivity) (scale_bounds j).1

/-- Discrepancy relative to the product of local densities. -/
noncomputable def budget (j N : ℕ) : ℝ := (17*scale j/((N:ℝ)+1))^18

theorem budget_pos (j N : ℕ) : 0 < budget j N := by
  have h := scale_pos j
  unfold budget
  positivity

theorem budget_large {j N : ℕ} (h : N+1 ≤ 17*(j+1)) : 1 ≤ budget j N := by
  apply one_le_pow₀
  rw [one_le_div (by positivity)]
  have hr : (N:ℝ)+1 ≤ 17*(j+1) := by exact_mod_cast h
  linarith [(scale_bounds j).1]

theorem budget_restrict {j N : ℕ} (h : 17*(j+1) ≤ N+1) :
    budget j (N-(j+1)) ≤ 3*budget j N := by
  have hle : j+1 ≤ N := by omega
  have hN : ((N:ℝ)+1) ≤ (17/16:ℝ)*((N-(j+1):ℕ)+1 : ℝ) := by
    have h' : (17:ℝ)*(j+1) ≤ (N:ℝ)+1 := by exact_mod_cast h
    rw [Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]; linarith
  have hs : (17/16:ℝ)^18 ≤ 3 := by norm_num
  have hp := scale_pos j
  unfold budget
  calc
    _ ≤ ((17/16:ℝ)*(17*scale j/(N+1)))^18 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left hN (by positivity : (0:ℝ) ≤ 17*scale j)]
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem budget_base (N : ℕ) : 1 ≤ budget 2 N * 2^N := by
  induction N with
  | zero => norm_num [budget,scale]
  | succ N ih =>
    by_cases h : N+1+1 ≤ 17*(2+1)
    · exact one_le_mul_of_one_le_of_one_le (budget_large h) (one_le_pow₀ (by norm_num))
    have hratio : ((N:ℝ)+2) ≤ (32/31:ℝ)*((N:ℝ)+1) := by
      have hn : (50:ℝ) ≤ N := by exact_mod_cast (show 50 ≤ N by omega)
      linarith
    have hs : (32/31:ℝ)^18 ≤ 2 := by norm_num
    have hstep : budget 2 N ≤ 2*budget 2 (N+1) := by
      unfold budget
      rw [show scale 2=3 by norm_num [scale]]
      push_cast
      calc
        _ ≤ ((32/31:ℝ)*(17*3/((N:ℝ)+1+1)))^18 := by
          apply pow_le_pow_left₀ (by positivity)
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          linarith
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (by positivity)
    rw [pow_succ]
    exact ih.trans (by nlinarith only [mul_le_mul_of_nonneg_right hstep (by positivity : (0:ℝ) ≤ 2^N)])
theorem mul_rate_budget {v x e r : ℝ} (hV : 0 ≤ v) (hx : 0 ≤ x)
    (he : 1 ≤ e) (hr : 0 ≤ r) :
    (1+e)*v*x ≤ ((1-r)+e*(1+3*r))*v*x := by
  have hh := mul_nonneg (sub_nonneg.mpr he) hr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hV) hx

/-- The relative-error inflation from adjoining a prime whose forbidden
proportion is u. It permits three times the previous error in the restricted problem. -/
noncomputable def factor (B : ℕ → Finset ℕ) (p : ℕ) : ℝ :=
  (1+3*rate B p)/(1-rate B p)

theorem rate_nonneg (B : ℕ → Finset ℕ) (p : ℕ) : 0 ≤ rate B p := by
  unfold rate; positivity

theorem rate_lt_one {B : ℕ → Finset ℕ} {p : ℕ} (hp : 5 ≤ p) (hc : (B p).card ≤ 4) :
    rate B p < 1 := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [rate, div_lt_one hpos]
  exact_mod_cast (show (B p).card < p by omega)

theorem factor_ge_one {B : ℕ → Finset ℕ} {p : ℕ} (hp : 5 ≤ p) (hc : (B p).card ≤ 4) :
    1 ≤ factor B p := by
  rw [factor,one_le_div (sub_pos.mpr (rate_lt_one hp hc))]
  linarith [rate_nonneg B p]

theorem band_lower {j p : ℕ} (hj : 2 ≤ j) (hp : p ∈ band j) : 5 ≤ p := by
  have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have ht : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  omega

theorem factor_bound {B : ℕ → Finset ℕ} {p : ℕ} (hp : 5 ≤ p)
    (hc : (B p).card ≤ 4) : factor B p ≤ ((p:ℝ)+12)/(p-4) := by
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ)-4 := by linarith
  have hrate : rate B p * p ≤ 4 := by
    rw [rate,div_mul_cancel₀ _ (by linarith : (p:ℝ) ≠ 0)]
    exact_mod_cast hc
  rw [factor,div_le_div_iff₀ (sub_pos.mpr (rate_lt_one hp hc)) hpos]
  linarith

set_option maxRecDepth 4000 in
theorem initial_product {j : ℕ} (hj : 2 ≤ j) (hu : j ≤ 8) :
    (∏ p ∈ band j, (p+12)) * (j+1)^18 ≤ (j+2)^18 * (∏ p ∈ band j, (p-4)) := by
  interval_cases j <;> decide +kernel

theorem initial_weight (B : ℕ → Finset ℕ) {j : ℕ} (hj : 2 ≤ j) (hu : j ≤ 8)
    (hc : ∀ p ∈ band j, (B p).card ≤ 4) :
    (∏ p ∈ band j, factor B p) ≤ (scale (j+1)/scale j)^18 := by
  have hpos : 0 < ∏ p ∈ band j, ((p:ℝ)-4) := by
    refine prod_pos fun p hp => sub_pos.mpr ?_
    exact_mod_cast (band_lower hj hp)
  have hbound : (∏ p ∈ band j, ((p:ℝ)+12)) * ((j:ℝ)+1)^18 ≤
      ((j:ℝ)+2)^18 * (∏ p ∈ band j, ((p:ℝ)-4)) := by
    have he : (∏ p ∈ band j, ((p:ℝ)-4)) = ∏ p ∈ band j, ((p-4:ℕ):ℝ) := by
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub ((by decide : 4 ≤ 5).trans (band_lower hj hp)),Nat.cast_ofNat]
    rw [he]
    exact_mod_cast initial_product hj hu
  rw [show scale j=(j:ℝ)+1 by rw [scale,if_pos hu]]
  have hlo : (j:ℝ)+2 ≤ scale (j+1) := by
    have h := (scale_bounds (j+1)).1; push_cast at h; linarith
  have hprod := prod_le_prod (s:=band j) (f:=factor B)
    (fun p hp => zero_le_one.trans (factor_ge_one (band_lower hj hp) (hc p hp)))
    (fun p hp => factor_bound (band_lower hj hp) (hc p hp))
  rw [prod_div_distrib] at hprod
  apply hprod.trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlo
    (by positivity : (0:ℝ) ≤ j+1)) 18)
  rw [div_pow,div_le_div_iff₀ hpos (by positivity)]
  exact hbound

theorem band_reciprocal {j : ℕ} (hj : 9 ≤ j) :
    (∑ p ∈ band j, (1:ℝ)/p) ≤ potential (2^(j+1))-potential (2^j) := by
  have hs : 256 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ j by omega)
  have ht : (2:ℕ)^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h := sum_potential _ _ hs ht 0
  simp only [zero_mul,sub_zero] at h
  apply le_trans _ h
  unfold band
  rw [pow_succ' (2:ℕ) j, sum_filter]
  refine sum_le_sum fun p hp => ?_
  split_ifs with hpr
  · have hpos : 0 < log p := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hpos' : (0:ℝ) < p := by exact_mod_cast hpr.pos
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    apply le_of_eq
    field_simp
  · have hl : 1 < p := by have h := (mem_Ioc.mp hp).1; omega
    exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (one_div_pos.mpr (Real.log_pos (by exact_mod_cast hl))).le

theorem band_weight (B : ℕ → Finset ℕ) (j : ℕ) (hj : 2 ≤ j)
    (hc : ∀ p ∈ band j, (B p).card ≤ 4) :
    (∏ p ∈ band j, factor B p) ≤ (scale (j+1)/scale j)^18 := by
  by_cases hu : j ≤ 8
  · exact initial_weight B hj hu hc
  have h9 : 9 ≤ j := by omega
  have hpos (p : ℕ) (hp : p ∈ band j) : 0 < factor B p :=
    zero_lt_one.trans_le (factor_ge_one (band_lower hj hp) (hc p hp))
  have hlogp (p : ℕ) (hp : p ∈ band j) : log (factor B p) ≤ (81/5)*((1:ℝ)/p) := by
    have h512 : 512 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h9
    have hl : (512:ℝ) ≤ p := by exact_mod_cast (h512.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
    apply (Real.log_le_sub_one_of_pos (hpos p hp)).trans
    apply (sub_le_sub (factor_bound (band_lower hj hp) (hc p hp)) (le_refl (1:ℝ))).trans
    have h0 : (0:ℝ) < p := by linarith
    have h4 : (0:ℝ) < (p:ℝ)-4 := by linarith
    field_simp
    linarith
  have hp := scale_pos j
  have hp' := scale_pos (j+1)
  have hpos' := band_reciprocal h9
  have hmono : potential (2^j) ≤ potential (2^(j+1)) :=
    sub_nonneg.mp ((sum_nonneg (fun _ _ => by positivity)).trans hpos')
  have hratio : 9/10*(potential (2^(j+1))-potential (2^j)) ≤ log (scale (j+1)/scale j) := by
    rw [Real.log_div hp'.ne' hp.ne',scale_eq (by omega : 9 ≤ j+1),scale_eq h9]
    have hln := Real.log_pos (by norm_num : (1:ℝ)<2)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) hln.ne',Real.log_div (by positivity) hln.ne',
      Real.log_exp,Real.log_exp,Real.log_exp,Real.log_exp]
    linarith [guard_step hmono]
  apply (Real.log_le_log_iff (prod_pos hpos) (by positivity)).mp
  rw [Real.log_prod (fun p hp => (hpos p hp).ne'),Real.log_pow,Nat.cast_ofNat]
  apply (sum_le_sum hlogp).trans
  rw [←mul_sum]
  linarith

/-- Quantitative error recurrence when deleting one more set of residues.
For a very short interval, nonnegativity and the preceding upper bound suffice. -/
theorem error_step {u v y e old new deleted : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) (hv : 0 ≤ v) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hold : |old - y*v| ≤ e*y*v) (hsplit : new = old - deleted)
    (hnew : 0 ≤ new) (hdel : 0 ≤ deleted)
    (hrec : 1 ≤ e ∨ |deleted - u*y*v| ≤ 3*e*u*y*v) :
    |new - y*((1-u)*v)| ≤ e*((1+3*u)/(1-u))*y*((1-u)*v) := by
  rw [show e*((1+3*u)/(1-u))*y*((1-u)*v) = e*(1+3*u)*y*v by
    have hne : 1-u ≠ 0 := by linarith
    field_simp]
  rcases hrec with h|h
  · have hm := mul_rate_budget hv hy h hu
    have hlow := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hy) hv
    have hterm := mul_nonneg (mul_nonneg (mul_nonneg he hu) hy) hv
    have hterm' := mul_nonneg (mul_nonneg hu hy) hv
    rw [abs_le] at hold ⊢
    constructor <;> linarith
  · rw [abs_le] at hold h ⊢
    constructor <;> linarith

/-- If every forbidden class has discrepancy bounded by 3e on restriction,
the union has the corresponding error multiplied by its local proportion. -/
theorem fibers_error {s : Finset ℕ} (f : ℕ → ℝ) (p : ℕ) (v e y : ℝ)
    (h : ∀ b ∈ s, |f b - (y/p)*v| ≤ 3*e*(y/p)*v) :
    |(∑ b ∈ s, f b) - (s.card/(p:ℝ))*y*v| ≤ 3*e*(s.card/(p:ℝ))*y*v := by
  have hsum := (Finset.abs_sum_le_sum_abs (fun b => f b - (y/p)*v) s).trans (Finset.sum_le_sum h)
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  rw [show (s.card/(p:ℝ))*y*v=(s.card:ℝ)*(y/p*v) by ring,
    show 3*e*(s.card/(p:ℝ))*y*v=(s.card:ℝ)*(3*e*(y/p)*v) by ring]
  exact hsum

theorem density_pos {B : ℕ → Finset ℕ} {P : Finset ℕ}
    (h : ∀ p ∈ P, 5 ≤ p ∧ (B p).card ≤ 4) : 0 < density B P :=
  Finset.prod_pos fun p hp => sub_pos.mpr (rate_lt_one (h p hp).1 (h p hp).2)

theorem prefix_ok {j p : ℕ} (hp : p ∈ primesTo j) : p.Prime ∧ 5 ≤ p := by
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  exact ⟨hp,(mem_Ioc.mp h).1⟩

theorem by_band (B : ℕ → Finset ℕ)
    (hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
    (j : ℕ) (hj : 2 ≤ j)
    (hprev : ∀ (A : Finset ℕ) (Y : ℝ) (N : ℕ), 2^N ≤ Y → Uniform A (primesTo j) Y →
      |((sift B A (primesTo j)).card : ℝ) - Y * density B (primesTo j)| ≤
        budget j N * Y * density B (primesTo j))
    (T : Finset ℕ) (hT : T ⊆ band j) (A : Finset ℕ) (Y : ℝ) (N : ℕ)
    (hN : 2^N ≤ Y) (hd : Uniform A (primesTo j ∪ T) Y) :
    |((sift B A (primesTo j ∪ T)).card : ℝ) - Y * density B (primesTo j ∪ T)| ≤
      (budget j N * ∏ p ∈ T, factor B p) * Y * density B (primesTo j ∪ T) := by
  induction T using Finset.induction_on generalizing A Y N with
  | empty => simpa using hprev A Y N hN (by simpa using hd)
  | @insert p T hp ih =>
    obtain ⟨hpb,hT'⟩ := insert_subset_iff.mp hT
    have h5 := band_lower hj hpb
    obtain ⟨hrange,hprime⟩ := mem_filter.mp hpb
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hrange
    obtain ⟨hcard,hres⟩ := hgood p hprime h5
    let P := primesTo j ∪ T
    have hnot : p ∉ P := by
      intro hmem
      obtain h|h := mem_union.mp hmem
      · exact (Nat.not_le_of_gt hlo) (mem_Ioc.mp (mem_filter.mp h).1).2
      · exact hp h
    have hP (q : ℕ) (hq : q ∈ P) : 5 ≤ q ∧ (B q).card ≤ 4 := by
      obtain h|h := mem_union.mp hq
      · obtain ⟨hpr,h5q⟩ := prefix_ok h
        exact ⟨h5q,(hgood q hpr h5q).1⟩
      · have hq' := hT' h
        exact ⟨band_lower hj hq',(hgood q (mem_filter.mp hq').2 (band_lower hj hq')).1⟩
    let W := ∏ q ∈ T, factor B q
    have hw : 1 ≤ W := Finset.one_le_prod fun q hq =>
      factor_ge_one (band_lower hj (hT' hq)) (hgood q (mem_filter.mp (hT' hq)).2
        (band_lower hj (hT' hq))).1
    have hy : 0 < Y := lt_of_lt_of_le (by positivity) hN
    have hv := density_pos hP
    have hbudget := budget_pos j N
    have hem : 0 ≤ budget j N * W := mul_nonneg hbudget.le (by linarith)
    rw [union_insert] at hd ⊢
    have hprev' := ih hT' A Y N hN (uniform_mono hd (subset_insert p P))
    have hden : density B (insert p P) = (1-rate B p)*density B P := prod_insert hnot
    rw [prod_insert hp, mul_comm (factor B p), ← mul_assoc (budget j N), hden]
    let F (b : ℕ) : ℝ := (sift B (A.filter (fun x => x%p=b)) P).card
    apply error_step (rate_nonneg B p) (rate_lt_one h5 hcard) hv.le hy.le hem hprev'
      (split_count B A P p) (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    rcases le_total (N+1) (17*(j+1)) with hshort|hlong
    · exact Or.inl (one_le_mul_of_one_le_of_one_le (budget_large hshort) hw)
    right
    apply fibers_error F p (density B P) (budget j N*W) Y
    intro b hb
    have hrs := uniform_restrict hd hnot (hres b hb)
    have hshift : (2:ℝ)^(N-(j+1)) ≤ Y/p := by
      apply (le_div_iff₀ (by exact_mod_cast hprime.pos : (0:ℝ) < p)).mpr
      have hp' : (p:ℝ) ≤ 2^(j+1) := by exact_mod_cast (by rw [pow_succ']; exact hhi : p ≤ 2^(j+1))
      calc
        _ ≤ (2:ℝ)^(N-(j+1)) * 2^(j+1) := by gcongr
        _ = 2^N := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ _ := hN
    have hc := ih hT' _ _ _ hshift hrs
    apply hc.trans
    have hw' : 0 ≤ W := by linarith
    have he := mul_le_mul_of_nonneg_right (budget_restrict hlong) hw'
    rw [mul_assoc] at he
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hv.le


theorem next_primes (j : ℕ) (hj : 2 ≤ j) :
    primesTo (j+1) = primesTo j ∪ band j := by
  have hD : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  unfold primesTo band
  rw [pow_succ', ← filter_union, Ioc_union_Ioc_eq_Ioc hD (by omega)]

theorem band_cost (B : ℕ → Finset ℕ) (j N : ℕ) (hj : 2 ≤ j)
    (hc : ∀ p ∈ band j, (B p).card ≤ 4) :
    budget j N * (∏ p ∈ band j, factor B p) ≤ budget (j+1) N := by
  apply (mul_le_mul_of_nonneg_left (band_weight B j hj hc) (budget_pos j N).le).trans
  unfold budget
  rw [← mul_pow]
  have hj0 := scale_pos j
  exact le_of_eq (by congr 1; field_simp)

/-- A lower and upper sieve for any choice of up to four forbidden residues
at every prime from 5 through 2^j, uniformly over their positions. -/
theorem discrepancy (B : ℕ → Finset ℕ)
    (hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
    (j : ℕ) (hj : 2 ≤ j) (A : Finset ℕ) (Y : ℝ) (N : ℕ) (hN : 2^N ≤ Y)
    (hd : Uniform A (primesTo j) Y) :
    |((sift B A (primesTo j)).card : ℝ) - Y * density B (primesTo j)| ≤
      budget j N * Y * density B (primesTo j) := by
  induction j, hj using Nat.le_induction generalizing A Y N with
  | base =>
    have h := uniform_empty hd
    have hb := (budget_base N).trans (mul_le_mul_of_nonneg_left hN (budget_pos 2 N).le)
    rw [show primesTo 2=∅ by decide]
    simpa [sift,density] using (h.trans hb)
  | succ j hj ih =>
    have hc (p : ℕ) (hp : p ∈ band j) := (hgood p (mem_filter.mp hp).2 (band_lower hj hp)).1
    have hy : 0 < Y := lt_of_lt_of_le (by positivity) hN
    have hv : 0 < density B (primesTo (j+1)) := density_pos (fun p hp =>
      ⟨(prefix_ok hp).2,(hgood p (prefix_ok hp).1 (prefix_ok hp).2).1⟩)
    rw [next_primes j hj] at hd hv ⊢
    exact (by_band B hgood j hj ih (band j) (Subset.refl _) A Y N hN hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (band_cost B j N hj hc) hy.le) hv.le)

/-- A lower bound on the surviving proportion. This deliberately uses the
same weights as the error estimate, so no prime number theorem is required. -/
theorem density_lower (B : ℕ → Finset ℕ)
    (hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) (j : ℕ) (hj : 2 ≤ j) :
    1 ≤ (scale j)^18 * density B (primesTo j) := by
  induction j, hj using Nat.le_induction with
  | base => rw [show primesTo 2 = ∅ by decide]; norm_num [density,scale]
  | succ j hj ih =>
    have hcard (p : ℕ) (hp : p ∈ band j) := hc p (mem_filter.mp hp).2 (band_lower hj hp)
    have hpos := density_pos (B := B) (P := primesTo j) (fun p hp =>
      ⟨(prefix_ok hp).2,hc p (prefix_ok hp).1 (prefix_ok hp).2⟩)
    have hpos' := density_pos (B := B) (P := band j) fun p hp => ⟨band_lower hj hp,hcard p hp⟩
    have hdis : Disjoint (primesTo j) (band j) := by
      apply disjoint_filter_filter
      exact Ioc_disjoint_Ioc_of_le le_rfl
    have hstep : 1 ≤ ((scale (j+1)/scale j)^18) * density B (band j) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (band_weight B j hj hcard) hpos'.le)
      unfold density
      rw [← prod_mul_distrib]
      apply Finset.one_le_prod
      intro p hp
      rw [factor, div_mul_cancel₀ _ (sub_pos.mpr (rate_lt_one (band_lower hj hp) (hcard p hp))).ne']
      linarith [rate_nonneg B p]
    have h := one_le_mul_of_one_le_of_one_le ih hstep
    rw [next_primes j hj, show density B (primesTo j ∪ band j) =
      density B (primesTo j) * density B (band j) from prod_union hdis]
    apply h.trans
    have hj0 := scale_pos j
    apply le_of_eq
    rw [div_pow]
    field_simp

/-- At a sieving prime p ≥ 5, the exact number of excluded split residues is
the sum of the numbers of square roots of n²−2 and n²+2 in the residue field. -/
theorem excluded_residues {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ZMod p) :
    ({a : ZMod p | 6*a*(n-3*a)=1 ∨ 6*a*(n-3*a) = -1}.toFinset.card : ℤ) =
      2 + quadraticChar (ZMod p) (n^2-2) + quadraticChar (ZMod p) (n^2+2) := by
  classical
  let f (a : ZMod p) := 6*a-n
  let S (c : ZMod p) := {x : ZMod p | x^2=c}.toFinset
  let A := {a : ZMod p | 6*a*(n-3*a)=1 ∨ 6*a*(n-3*a) = -1}.toFinset
  have hcast {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 :=
    fun hz => (Nat.not_dvd_of_pos_of_lt hk hkp) ((ZMod.natCast_eq_zero_iff k p).mp hz)
  have h2 : (2 : ZMod p) ≠ 0 := hcast (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := hcast (k := 3) (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := hcast (k := 4) (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; norm_num
  have hf : Function.Injective f := fun a b h => mul_left_cancel₀ h6 (sub_left_inj.mp h)
  have identity (a : ZMod p) : (f a)^2 = n^2-2*(6*a*(n-3*a)) := by dsimp [f]; ring
  have eqv (a : ZMod p) : a ∈ A ↔ f a ∈ S (n^2-2) ∪ S (n^2+2) := by
    simp only [A,S,Set.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_union,identity]
    constructor
    · rintro (h|h)
      · left; rw [h]; ring
      · right; rw [h]; ring
    · rintro (h|h)
      · left; apply mul_left_cancel₀ h2; linear_combination -h
      · right; apply mul_left_cancel₀ h2; linear_combination -h
  have hs : A.image f = S (n^2-2) ∪ S (n^2+2) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (eqv a).mp ha
    · intro hx
      have he : f ((x+n)/6) = x := by dsimp [f]; field_simp; ring
      exact Finset.mem_image.mpr ⟨_,(eqv _).mpr (by rw [he]; exact hx), he⟩
  have hdis : Disjoint (S (n^2-2)) (S (n^2+2)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [S,Set.mem_toFinset,Set.mem_ofPred_eq] at ha hb
    apply h4
    linear_combination ha - hb
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have cnt (c : ZMod p) : ((S c).card : ℤ)=quadraticChar (ZMod p) c + 1 :=
    quadraticChar_card_sqrts hchar c
  change (A.card : ℤ) = _
  rw [← Finset.card_image_of_injective A hf, hs, Finset.card_union_of_disjoint hdis, Nat.cast_add, cnt, cnt]
  ring



/-- At most four residue classes of the split variable can be forbidden at a prime. -/
theorem bad_card {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset.card ≤ 4 := by
  have hc := excluded_residues hp (n : ZMod p)
  have bound (x : ZMod p) : quadraticChar (ZMod p) x ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) x with h|h|h <;> omega
  have h₁ := bound ((n : ZMod p)^2-2)
  have h₂ := bound ((n : ZMod p)^2+2)
  omega



/-- A forbidden split modulo p makes one of the two neighbors zero modulo p. -/
def forbidden (n p : ℕ) : Finset ℕ :=
  (range p).filter fun a =>
    let x : ZMod p := a
    6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1

theorem forbidden_ok (n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p := by
  let inst : Fact p.Prime := ⟨hp⟩
  let S := {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset
  have hlt (b : ℕ) (hb : b ∈ forbidden n p) := mem_range.mp (mem_filter.mp hb).1
  refine ⟨le_trans (b := S.card) ?_ (bad_card h5 n),hlt⟩
  apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
  · intro b hb
    change (b : ZMod p) ∈ S
    simpa only [S,Set.mem_toFinset,Set.mem_ofPred_eq] using (mem_filter.mp hb).2
  · intro a ha b hb h
    exact ((ZMod.natCast_eq_natCast_iff a b p).mp h).eq_of_lt_of_lt (hlt a ha) (hlt b hb)

theorem safe_split {n a j : ℕ} (ha : 0 < a) (hlt : 3*a < n)
    (hs : ∀ p ∈ primesTo j, a%p ∉ forbidden n p) :
    ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  intro p hp hpz
  let inst : Fact p.Prime := ⟨hp⟩
  let v := 6*a*(n-3*a)
  have hv : 0 < v := Nat.mul_pos (by omega) (by omega)
  have safe : (v : ZMod p) ≠ 1 ∧ (v : ZMod p) ≠ -1 := by
    by_cases h5 : 5 ≤ p
    · have hmem : p ∈ primesTo j := mem_filter.mpr ⟨mem_Ioc.mpr ⟨h5,hpz⟩,hp⟩
      apply not_or.mp
      intro h
      apply hs p hmem
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt a hp.pos),?_⟩
      have hc : ((a%p : ℕ) : ZMod p) = (a : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod _ _)
      have he : (v : ZMod p) = 6*(a : ZMod p)*((n : ZMod p)-3*a) := by
        dsimp [v]; push_cast [Nat.cast_sub hlt.le]; rfl
      rw [he] at h
      simpa only [hc] using h
    · have hd : p ∣ 6 := by
        have hl := hp.two_le
        have hu : p ≤ 4 := by omega
        have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
        rcases show p = 2 ∨ p = 3 by omega with rfl|rfl <;> decide
      have hdiv : p ∣ v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
      rw [(ZMod.natCast_eq_zero_iff ..).mpr hdiv]; simp
  change ¬ p ∣ v-1 ∧ ¬ p ∣ v+1
  constructor
  · intro h
    have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at he
    exact safe.1 he
  · intro h
    have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
    rw [Nat.cast_add, Nat.cast_one] at he
    exact safe.2 (eq_neg_of_add_eq_zero_left he)

/-- A rough integer too small to accommodate K+1 large factors has at most
K prime factors, counted with their multiplicities. -/
theorem rough_almost {z v K : ℕ} (hz : 0 < z) (hv : v ≠ 0)
    (hu : v < z^(K+1)) (hs : ∀ p, p.Prime → p ≤ z → ¬ p ∣ v) :
    Nat.IsAtMostAlmostPrime K v := by
  have pow_prod (l : List ℕ) (hl : ∀ p ∈ l, z ≤ p) : z^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl p List.mem_cons_self) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have hfact := pow_prod v.primeFactorsList (fun p hp => le_of_not_gt fun h =>
    hs p (Nat.prime_of_mem_primeFactorsList hp) h.le (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hv] at hfact
  rw [Nat.IsAtMostAlmostPrime, ArithmeticFunction.cardFactors_apply]
  refine ⟨hv,?_⟩
  by_contra! h
  exact (Nat.not_le_of_gt hu) ((Nat.pow_le_pow_right hz h).trans hfact)

end A219842.PowerSieve

namespace A219842.Weighted
open Finset A219842.PowerSieve
open Real (log)

def medium (j k : ℕ) : Finset ℕ := (Ioc (2^j) (2^k)).filter Nat.Prime

noncomputable def cost (U p : ℕ) : ℝ := 1 - (1 / log U) * log p

def center (n a : ℕ) := 6*a*(n-3*a)

def pairValue (n a : ℕ) := (center n a)^2 - 1

def survivors (n j N : ℕ) : Finset ℕ :=
  sift (forbidden n) (range (2^N)) (primesTo j)

noncomputable def expected (n j N : ℕ) : ℝ := 2^N * density (forbidden n) (primesTo j)

theorem medium_mem {j k p : ℕ} (h : p ∈ medium j k) :
    p.Prime ∧ 2^j < p ∧ p ≤ 2^k := ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩

theorem cost_nonneg {U p : ℕ} (hp : p.Prime) (hu : p ≤ U) : 0 ≤ cost U p := by
  have hpos : 0 < log U :=
    Real.log_pos (by exact_mod_cast (hp.one_lt.trans_le hu))
  have hle : log p ≤ log U := Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hu)
  rw [cost, one_div, inv_mul_eq_div, sub_nonneg, div_le_one hpos]
  exact hle

theorem budget_small {j N : ℕ} (hj : 9 ≤ j) (hn : 33*j ≤ N+1 ∨ (650 ≤ j ∧ 23*j ≤ N+1)) :
    budget j N ≤ 1/100 := by
  have hs := scale_pos j
  have hr : 17*scale j/((N:ℝ)+1) ≤ 17/22 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rcases hn with h|⟨hj',h⟩
    · have h' : (33:ℝ)*j ≤ (N:ℝ)+1 := by exact_mod_cast h
      linarith [scale_tail hj]
    · have h' : (23:ℝ)*j ≤ (N:ℝ)+1 := by exact_mod_cast h
      linarith [scale_late hj',Nat.cast_nonneg (α:=ℝ) j]
  exact (pow_le_pow_left₀ (by positivity) hr 18).trans (by norm_num)

theorem expected_pos (n j N : ℕ) : 0 < expected n j N :=
  mul_pos (by positivity) (density_pos fun p hp =>
    ⟨(prefix_ok hp).2,(forbidden_ok n p (prefix_ok hp).1 (prefix_ok hp).2).1⟩)

theorem many_survivors (n j N : ℕ) (hj : 9 ≤ j) (hn : 33*j ≤ N+1 ∨ (650 ≤ j ∧ 23*j ≤ N+1)) :
    99/100 * expected n j N ≤ (survivors n j N).card := by
  have hlen : (2:ℝ)^N ≤ ((2^N:ℕ):ℝ) := by simp
  have hd := discrepancy (forbidden n) (forbidden_ok n) j (by omega) _ _ N hlen
    (uniform_range _ _ fun p hp => (prefix_ok hp).1)
  push_cast at hd
  change |((survivors n j N).card:ℝ)-expected n j N| ≤ _ at hd
  rw [mul_assoc] at hd
  change _ ≤ budget j N * expected n j N at hd
  have he := mul_le_mul_of_nonneg_right (budget_small hj hn) (expected_pos n j N).le
  linarith [(abs_le.mp hd).1]

theorem center_bounds {n a : ℕ} (ha : 0 < a) (hb : 3*a < n) :
    2 ≤ center n a ∧ center n a + 1 < n^2 := by
  let b := n-3*a
  have hpos : 0 < b := by dsimp [b]; omega
  have he : n = 3*a+b := by dsimp [b]; omega
  change 2 ≤ 6*a*b ∧ 6*a*b+1 < n^2
  refine ⟨le_trans (show 2 ≤ 6*a by omega) (Nat.le_mul_of_pos_right _ hpos),?_⟩
  rw [he]; nlinarith

theorem pair_eq {n a : ℕ} (ha : 0 < a) (hb : 3*a < n) :
    pairValue n a = (center n a-1)*(center n a+1) := by
  have h := (center_bounds ha hb).1
  unfold pairValue
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,pow_two]; omega

theorem root_mod {n a p : ℕ} (ha : 0 < a) (hb : 3*a < n)
    (hd : p ∣ pairValue n a) : (center n a : ZMod p)^2 = 1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hc := (center_bounds ha hb).1
  rw [pairValue,Nat.cast_sub (by nlinarith),Nat.cast_pow,Nat.cast_one, sub_eq_zero] at h
  exact h

theorem center_mod {n a : ℕ} (hb : 3*a < n) (p : ℕ) :
    (center n a : ZMod p) = 6*a*((n:ZMod p)-3*a) := by
  unfold center
  push_cast [Nat.cast_sub hb.le]
  rfl

theorem bad_residue {n a p : ℕ} (ha : 0 < a) (hb : 3*a < n)
    (hp : p.Prime) (hd : p ∣ pairValue n a) : a%p ∈ forbidden n p := by
  let inst : Fact p.Prime := ⟨hp⟩
  have h := root_mod ha hb hd
  rw [center_mod hb p,sq_eq_one_iff] at h
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hp.pos),?_⟩
  have hr : ((a%p : ℕ) : ZMod p) = a :=
    (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod _ _)
  simpa only [hr] using h

theorem center_int {n a : ℕ} (hb : 3*a < n) :
    (center n a : ℤ) = 6*a*((n:ℤ)-3*a) := by
  unfold center
  push_cast [Nat.cast_sub hb.le]
  rfl

def positiveSieve (n j N : ℕ) := (survivors n j N).erase 0

theorem member_bounds {n j N a : ℕ} (hn : 4*2^N ≤ n)
    (ha : a ∈ positiveSieve n j N) : 0 < a ∧ 3*a < n ∧ a < 2^N := by
  obtain ⟨h0,h⟩ := mem_erase.mp ha
  have hlt := mem_range.mp (mem_filter.mp h).1
  omega

theorem residue_count {n j k N p b : ℕ} (hj : 9 ≤ j)
    (hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (hp : p ∈ medium j k) (hb : b < p) :
    (((survivors n j N).filter (fun x => x%p=b)).card : ℝ) ≤
      101/100 * expected n j N / p := by
  obtain ⟨hpr,hl,hu⟩ := medium_mem hp
  have hm : p ∉ primesTo j := fun h => (Nat.not_le_of_gt hl) (mem_Ioc.mp (mem_filter.mp h).1).2
  have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
  have hun := uniform_range (2^N) (insert p (primesTo j)) (by
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact hpr
    · exact (prefix_ok h).1)
  have hd := uniform_restrict hun hm hb
  push_cast at hd
  have hlen : (2:ℝ)^(N-k) ≤ 2^N / (p:ℝ) := by
    rw [le_div_iff₀ hpos]
    have hle : (p:ℝ) ≤ 2^k := by exact_mod_cast hu
    exact (mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 2^(N-k))).trans
      (by rw [←pow_add,Nat.sub_add_cancel (by omega)])
  have heq : (survivors n j N).filter (fun x => x%p=b) =
      sift (forbidden n) ((range (2^N)).filter fun x => x%p=b) (primesTo j) := by
    ext; simp [survivors,sift,and_assoc,and_comm]
  rw [heq]
  have h := (abs_le.mp (discrepancy (forbidden n) (forbidden_ok n) j (by omega) _ _ _ hlen hd)).2
  have hc := budget_small hj (show 33*j ≤ N-k+1 ∨ (650 ≤ j ∧ 23*j ≤ N-k+1) by omega)
  have hc' := mul_le_mul_of_nonneg_right hc (div_pos (expected_pos n j N) hpos).le
  unfold expected at hc' ⊢
  simp only [div_eq_mul_inv] at h hc' ⊢
  linarith

theorem sum_sq_inv (s t : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) :
    (∑ p ∈ Ioc s t, (1:ℝ)/(p:ℝ)^2) ≤ 1/(s:ℝ)-1/t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ioc_succ_top ht]
    push_cast
    have hpos : (0:ℝ) < t := by exact_mod_cast hs.trans ht
    have h : (1:ℝ)/((t:ℝ)+1)^2 ≤ 1/t-1/((t:ℝ)+1) := by
      field_simp; linarith
    linarith

theorem rough_pair {n a N j : ℕ} (hspace : 4*2^N ≤ n) (ha : a ∈ positiveSieve n j N) :
    ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ pairValue n a := by
  obtain ⟨h0,hlt,_⟩ := member_bounds hspace ha
  have hs := safe_split h0 hlt (mem_filter.mp (mem_erase.mp ha).2).2
  intro p hp hpz
  rw [pair_eq h0 hlt,hp.dvd_mul]
  exact not_or.mpr (hs p hp hpz)

/-!
# Medium primes with possible double roots

When n²−2 or n²+2 is zero modulo p, a root can occur twice. Charge
that residue twice, while keeping the total charge at most four per prime.
Only nonsingular square divisors and cube divisors must be discarded.
-/

def critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n

instance criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
  inferInstanceAs (Decidable ((6:ZMod p)*a = n))

def highPower (n p a : ℕ) : Prop := p^2 ∣ pairValue n a ∧ (critical n p a → p^3 ∣ pairValue n a)

instance highPowerDecidable (n p a : ℕ) : Decidable (highPower n p a) := by
  unfold highPower; infer_instance

def heavy (n p : ℕ) := (forbidden n p).filter (critical n p)

theorem split_dvd_square {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (h2 : (p:ℤ)^2 ∣ u*v)
    (h3 : (p:ℤ) ∣ u → (p:ℤ) ∣ v → (p:ℤ)^3 ∣ u*v) :
    (p:ℤ)^2 ∣ u ∨ (p:ℤ)^2 ∣ v := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  by_cases hu : (p:ℤ) ∣ u
  · by_cases hv : (p:ℤ) ∣ v
    · have h := h3 hu hv
      obtain ⟨i,rfl⟩ := hu
      obtain ⟨k,rfl⟩ := hv
      rw [show (p:ℤ)*i*(p*k) = (p:ℤ)^2*(i*k) by ring,pow_succ] at h
      have hpk := (mul_dvd_mul_iff_left (pow_ne_zero 2 hpr.ne_zero)).mp h
      rcases hpr.dvd_or_dvd hpk with hi|hk
      · exact Or.inl (by rw [pow_two]; exact mul_dvd_mul_left _ hi)
      · exact Or.inr (by rw [pow_two]; exact mul_dvd_mul_left _ hk)
    · exact Or.inl ((hpr.coprime_iff_not_dvd.mpr hv).pow_left.dvd_of_dvd_mul_right h2)
  · exact Or.inr ((hpr.coprime_iff_not_dvd.mpr hu).pow_left.dvd_of_dvd_mul_left h2)

theorem quotient_mod {n a b p : ℕ} (ha : 0 < a) (han : 3*a < n)
    (hb : 0 < b) (hbn : 3*b < n) (hp : p.Prime) (h7 : 7 ≤ p)
    (hda : highPower n p a) (hdb : highPower n p b)
    (he : (center n a : ZMod p) = center n b) :
    a%(p^2) = b%(p^2) ∨ (p:ℤ)^2 ∣ (n:ℤ)-3*(a+b) := by
  let inst : Fact p.Prime := ⟨hp⟩
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hr := root_mod ha han ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hda.1)
  have hzero : (center n a : ZMod p) ≠ 0 := by
    intro h; rw [h,zero_pow (by decide : 2 ≠ 0)] at hr; exact zero_ne_one hr
  have hcast (i : ℕ) (hi : 0 < i) (hi' : i < p) : (i:ZMod p) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt hi hi') ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h2 : (2:ZMod p) ≠ 0 := hcast 2 (by decide) (by omega)
  have h6 : (6:ZMod p) ≠ 0 := hcast 6 (by decide) (by omega)
  let D : ℤ := 6*((center n a:ℤ)+center n b)
  have hcop : IsCoprime (p:ℤ) D := by
    apply hpr.coprime_iff_not_dvd.mpr
    intro hd
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
    unfold D at h
    push_cast at h
    rw [←he,←two_mul] at h
    exact (mul_ne_zero h6 (mul_ne_zero h2 hzero)) h
  have hdiff (k : ℕ) (h₁ : p^k ∣ pairValue n a) (h₂ : p^k ∣ pairValue n b) :
      (p:ℤ)^k ∣ (b-(a:ℤ))*((n:ℤ)-3*(a+b)) := by
    have hdiv := dvd_sub (Int.natCast_dvd_natCast.mpr h₂) (Int.natCast_dvd_natCast.mpr h₁)
    have hca := (center_bounds ha han).1
    have hcb := (center_bounds hb hbn).1
    rw [Nat.cast_pow,pairValue,pairValue,Nat.cast_sub (by nlinarith),
      Nat.cast_sub (by nlinarith),Nat.cast_pow,Nat.cast_pow] at hdiv
    apply hcop.pow_left.dvd_of_dvd_mul_right
    have heq : (b-(a:ℤ))*((n:ℤ)-3*(a+b))*D =
        ((center n b:ℤ)^2-↑(1:ℕ))-((center n a:ℤ)^2-↑(1:ℕ)) := by
      unfold D; rw [center_int hbn, center_int han]; ring
    rw [heq]; exact hdiv
  have hh := split_dvd_square hp (hdiff 2 hda.1 hdb.1) (by
    intro h₁ h₂
    have hr₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h₁
    have hr₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h₂
    push_cast at hr₁ hr₂
    exact hdiff 3 (hda.2 (by unfold critical; linear_combination -hr₂ - 3*hr₁))
      (hdb.2 (by unfold critical; linear_combination -hr₂ + 3*hr₁)))
  rcases hh with h|h
  · left; apply Nat.modEq_iff_dvd.mpr; rwa [Nat.cast_pow]
  · exact Or.inr h

theorem two_residues {n p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ highPower n p a)
    (hs : ∀ a ∈ A, ∀ b ∈ A, (center n a : ZMod p) = center n b) :
    (A.image fun a => a%(p^2)).card ≤ 2 := by
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp
  let R := A.image fun a => a%(p^2)
  let r := a%(p^2)
  have hdis (b : ℕ) (hb : b ∈ A) (hr : b%(p^2) ≠ r) : (p:ℤ)^2 ∣ (n:ℤ)-3*(a+b) := by
    obtain ⟨h0,hl,hd⟩ := hA a ha
    obtain ⟨hb0,hbl,hbd⟩ := hA b hb
    exact (quotient_mod h0 hl hb0 hbl hp h7 hd hbd (hs a ha b hb)).resolve_left
      (Ne.symm hr)
  have hu : (R.erase r).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    obtain ⟨hy',hy⟩ := mem_erase.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    have h := dvd_sub (hdis b hb hx') (hdis c hc hy')
    rw [show ((n:ℤ)-3*(a+b))-(n-3*(a+c))=3*(c-(b:ℤ)) by ring] at h
    have h3 : ¬ (p:ℤ) ∣ 3 := by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < (3:ℕ)) (by omega : 3 < p)
    apply Nat.modEq_iff_dvd.mpr
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h3).pow_left.dvd_of_dvd_mul_left h
  have hr : r ∈ R := mem_image_of_mem _ ha
  rw [card_erase_of_mem hr] at hu
  change R.card ≤ 2
  omega

/-- At most four residues modulo p² can cause either a nonsingular double
factor or a triple factor. This includes the primes dividing n⁴−4. -/
theorem high_residues {n p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ highPower n p a) :
    (A.image fun a => a%(p^2)).card ≤ 4 := by
  let inst : Fact p.Prime := ⟨hp⟩
  let T (r : ZMod p) := A.filter fun a => (center n a : ZMod p) = r
  have bound (r : ZMod p) : ((T r).image fun a => a%(p^2)).card ≤ 2 :=
    two_residues hp h7 _ (fun a ha => hA a (mem_filter.mp ha).1)
      (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hsplit : A = T 1 ∪ T (-1) := by
    ext a
    simp only [T,mem_union,mem_filter]
    constructor
    · intro ha
      obtain ⟨h0,hlt,hd⟩ := hA a ha
      have hr := root_mod h0 hlt ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd.1)
      rcases sq_eq_one_iff.mp hr with h|h
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨ha,h⟩
    · tauto
  rw [hsplit,image_union]
  exact le_trans (card_union_le _ _) (Nat.add_le_add (bound _) (bound _))

/-- A double root can be charged twice without exceeding the four local
conditions. In that case one of the two discriminants vanishes. -/
theorem root_multiplicity_bound (n p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (forbidden n p).card + (heavy n p).card ≤ 4 := by
  let inst : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ p := by omega
  obtain ⟨hcard,hb⟩ := forbidden_ok n p hp h5
  have h6 : (6:ZMod p) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) (by omega : 6 < p))
      ((ZMod.natCast_eq_zero_iff 6 p).mp h)
  have hsingle : (heavy n p).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b h
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    obtain ⟨hb',h₂⟩ := mem_filter.mp h
    unfold critical at h₁ h₂
    have he : (a:ZMod p) = b := mul_left_cancel₀ h6 (h₁.trans h₂.symm)
    exact ((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt (hb a ha) (hb b hb')
  rcases (heavy n p).eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,card_empty,Nat.add_zero]; exact hcard
  obtain ⟨ha,hcrit⟩ := mem_filter.mp ha
  unfold critical at hcrit
  have he : 6*(a:ZMod p)*((n:ZMod p)-3*a)=1 ∨ 6*(a:ZMod p)*((n:ZMod p)-3*a)= -1 :=
    (mem_filter.mp ha).2
  have hdis : (n:ZMod p)^2-2 = 0 ∨ (n:ZMod p)^2+2 = 0 := by
    have hid : (n:ZMod p)^2 = 2*(6*(a:ZMod p)*(n-3*a)) := by rw [←hcrit]; ring
    rcases he with h|h
    · left; rw [hid,h]; ring
    · right; rw [hid,h]; ring
  let S := {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset
  have hs : (forbidden n p).card ≤ S.card := by
    apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
    · intro b hb'
      change (b : ZMod p) ∈ S
      simpa only [S,Set.mem_toFinset,Set.mem_ofPred_eq] using (mem_filter.mp hb').2
    · intro x hx y hy h
      exact ((ZMod.natCast_eq_natCast_iff x y p).mp h).eq_of_lt_of_lt (hb x hx) (hb y hy)
  have hx : (S.card:ℤ) = 2 + quadraticChar (ZMod p) ((n:ZMod p)^2-2) +
      quadraticChar (ZMod p) ((n:ZMod p)^2+2) := excluded_residues h5 (n:ZMod p)
  have hbound (x : ZMod p) : quadraticChar (ZMod p) x ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) x with h|h|h <;> omega
  have h₁ := hbound ((n : ZMod p)^2-2)
  have h₂ := hbound ((n : ZMod p)^2+2)
  rcases hdis with hd|hd <;> rw [hd] at hx <;> simp only [quadraticChar_zero] at hx <;> omega

noncomputable def visits (n p a : ℕ) : ℝ :=
  (if a%p ∈ forbidden n p then 1 else 0) + (if a%p ∈ heavy n p then 1 else 0)

noncomputable def weight (n z U a : ℕ) : ℝ :=
  ∑ p ∈ (Ioc z U).filter Nat.Prime, visits n p a * cost U p

def exceptional (n z U : ℕ) (A : Finset ℕ) :=
  ((Ioc z U).filter Nat.Prime).biUnion (fun p => A.filter (highPower n p))

theorem visits_nonneg (n p a : ℕ) : 0 ≤ visits n p a := by
  unfold visits; split_ifs <;> norm_num

theorem weight_nonneg (n z U a : ℕ) : 0 ≤ weight n z U a := by
  apply sum_nonneg
  intro p hp
  exact mul_nonneg (visits_nonneg _ _ _) (cost_nonneg (mem_filter.mp hp).2
    (mem_Ioc.mp (mem_filter.mp hp).1).2)

theorem visits_cover {n p a : ℕ} (ha : 0 < a) (hb : 3*a < n)
    (hp : p.Prime) (hd : p ∣ pairValue n a) (hf : ¬ highPower n p a) :
    ((pairValue n a).factorization p:ℝ) ≤ visits n p a := by
  have hbad := bad_residue ha hb hp hd
  have hc := (center_bounds ha hb).1
  have hne : pairValue n a ≠ 0 := (Nat.sub_pos_of_lt (by nlinarith : 1 < (center n a)^2)).ne'
  have hpow (k : ℕ) := hp.pow_dvd_iff_le_factorization (k := k) hne
  unfold visits
  rw [if_pos hbad]
  by_cases hcrit : critical n p a
  · have hx : critical n p (a%p) := by
      unfold critical at *
      rwa [(ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod a p)]
    rw [if_pos (show a%p ∈ heavy n p from mem_filter.mpr ⟨hbad,hx⟩)]
    have h : (pairValue n a).factorization p ≤ 2 := by
      by_contra! h
      exact hf ⟨(hpow 2).mpr (by omega),fun _ => (hpow 3).mpr h⟩
    exact_mod_cast h
  · have h : (pairValue n a).factorization p ≤ 1 := by
      by_contra! h
      exact hf ⟨(hpow 2).mpr h,fun hc' => (hcrit hc').elim⟩
    exact le_trans (by exact_mod_cast h : ((pairValue n a).factorization p:ℝ) ≤ 1)
      (le_add_of_nonneg_right (by split <;> norm_num))

theorem class_count (A R : Finset ℕ) (d : ℕ) (C : ℝ)
    (hR : ∀ b ∈ R, b < d)
    (hC : ∀ b, b < d → ((A.filter fun x => x%d=b).card:ℝ) ≤ C) :
    ((A.filter fun x => x%d ∈ R).card:ℝ) ≤ R.card * C := by
  rw [← sum_card_fiberwise_eq_card_filter A R (fun a => a%d),Nat.cast_sum]
  apply le_trans (sum_le_sum fun b hb => hC b (hR b hb))
  rw [sum_const,nsmul_eq_mul]

theorem sum_visits {n p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (A : Finset ℕ) (C : ℝ) (h0 : 0 ≤ C)
    (hC : ∀ b, b < p → ((A.filter fun x => x%p=b).card:ℝ) ≤ C) :
    ∑ a ∈ A, visits n p a ≤ 4*C := by
  unfold visits
  rw [sum_add_distrib,sum_boole,sum_boole]
  have hR := (forbidden_ok n p hp (by omega)).2
  apply le_trans (add_le_add (class_count A _ _ _ hR hC)
    (class_count A (heavy n p) _ _ (fun b h => hR b (mem_filter.mp h).1) hC))
  rw [←add_mul,←Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast root_multiplicity_bound n p hp h7) h0

theorem sum_cost_estimate {n z U : ℕ} (hz : 6 ≤ z)
    (A : Finset ℕ) {Y δ C : ℝ} (hy : 0 ≤ Y) (hd : 0 ≤ δ)
    (hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p →
      ((A.filter fun x => x%p=b).card:ℝ) ≤ Y/p+δ)
    (hwt : (∑ p ∈ (Ioc z U).filter Nat.Prime, cost U p / p) ≤ C) :
    ∑ a ∈ A, weight n z U a ≤ 4*(Y*C+δ*U) := by
  let P := (Ioc z U).filter Nat.Prime
  have hcard : (P.card:ℝ) ≤ U := by
    have h := card_le_card (show P ⊆ Ioc 0 U from
      fun p hp => mem_Ioc.mpr ⟨(mem_filter.mp hp).2.pos,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    exact_mod_cast h
  unfold weight
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, 4*(Y*(cost U p / p) + δ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hpr⟩ := mem_filter.mp hp
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hl
      have hnonneg := cost_nonneg hpr hhi
      have hle : cost U p ≤ 1 := by
        have hu : 0 < log U := Real.log_pos (by exact_mod_cast (hpr.one_lt.trans_le hhi))
        exact sub_le_self _ (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
      rw [←sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right
        (sum_visits hpr (by omega) A _ (by positivity) (hC p hp)) hnonneg)
      simp only [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_left hle hd]
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      change (∑ p ∈ P, cost U p / p) ≤ C at hwt
      linarith [mul_le_mul_of_nonneg_left hwt hy,mul_le_mul_of_nonneg_left hcard hd]

theorem exception_count {n z U : ℕ} (hz : 6 ≤ z) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ 3*a < n)
    (F : ℕ → ℝ) (h0 : ∀ p ∈ (Ioc z U).filter Nat.Prime, 0 ≤ F p)
    (hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p^2 →
      ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p) :
    ((exceptional n z U A).card:ℝ) ≤ 4 * ∑ p ∈ (Ioc z U).filter Nat.Prime, F p := by
  apply (Nat.cast_le.mpr (card_biUnion_le (s := (Ioc z U).filter Nat.Prime)
    (t := fun p => A.filter (highPower n p)))).trans
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hpr⟩ := mem_filter.mp hp
  have h7 := hz.trans_lt (mem_Ioc.mp hl).1
  let B := A.filter (highPower n p)
  let R := B.image fun a => a%(p^2)
  have hr : R.card ≤ 4 := high_residues hpr h7 B (by
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact ⟨(hA a ha).1,(hA a ha).2,h⟩)
  have hsub : B ⊆ A.filter fun x => x%(p^2) ∈ R := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,mem_image_of_mem _ hx⟩
  have hR (b : ℕ) (hb : b ∈ R) : b < p^2 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact Nat.mod_lt _ (pow_pos hpr.pos 2)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((class_count A R _ _ hR (hC p hp)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (h0 p hp)))

/-- The bounded ranges only need a progression in the split variable. -/
def progression (M X : ℕ) := (Icc 1 X).image fun x => M*x

theorem prog_card {M : ℕ} (hm : 0 < M) (X : ℕ) : (progression M X).card = X := by
  unfold progression
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h),Nat.card_Icc]
  omega

theorem prog_mod {M d : ℕ} (hm : 0 < M) (hd : 0 < d) (hc : d.Coprime M)
    (X r : ℕ) :
    (((progression M X).filter fun a => a%d=r).card:ℝ) ≤ (X:ℝ)/d+1 := by
  have hb : ((progression M X).filter fun a => a%d=r).card ≤ X/d+1 := by
    rw [←card_range (X/d+1)]
    apply card_le_card_of_injOn (fun a : ℕ => a/M/d)
    · intro a ha
      obtain ⟨ha,_⟩ := mem_filter.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      change M*x/M/d ∈ range (X/d+1)
      rw [mem_range,Nat.mul_div_cancel_left _ hm]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hx).2)
    · intro a ha b hb he
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp hb
      have hr : x%d=y%d := Nat.ModEq.cancel_left_of_coprime hc (ha'.trans hb'.symm)
      change M*x/M/d=M*y/M/d at he
      rw [Nat.mul_div_cancel_left _ hm,Nat.mul_div_cancel_left _ hm] at he
      have h := Nat.mod_add_div x d
      rw [hr,he,Nat.mod_add_div] at h
      rw [h]
  have hdiv : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/d := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)]
    exact_mod_cast Nat.div_mul_le_self X d
  exact (Nat.cast_le.mpr hb).trans (by push_cast; linarith)

theorem large_square_residue {n j N p b : ℕ} (hp : p.Prime) :
    (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
      2^N / (p:ℝ)^2+1 := by
  have hsub : (positiveSieve n j N).filter (fun x => x%(p^2)=b) ⊆
      (progression 1 (2^N)).filter (fun x => x%(p^2)=b) := by
    intro x hx
    obtain ⟨ha,hb'⟩ := mem_filter.mp hx
    obtain ⟨h0,hs'⟩ := mem_erase.mp ha
    have hl := mem_range.mp (mem_filter.mp hs').1
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_Icc.mpr ⟨by omega,hl.le⟩,one_mul _⟩,hb'⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  simpa using prog_mod (by decide : 0 < (1:ℕ)) (pow_pos hp.pos 2) (by simp) (2^N) b

end A219842.Weighted

namespace A219842.Weighted
open Finset PowerSieve
open Real (log)

set_option maxRecDepth 4000 in
private theorem initial_density (B : ℕ → Finset ℕ)
    (hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) :
    1 ≤ 512 * density B (primesTo 8) := by
  have hbase : (∏ p ∈ primesTo 8, p) ≤ 512 * (∏ p ∈ primesTo 8, (p-4)) := by decide +kernel
  have hpos : 0 < ∏ p ∈ primesTo 8, (p:ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (prefix_ok hp).1.pos
  have hl : ∏ p ∈ primesTo 8, ((p-4:ℕ):ℝ) ≤
      density B (primesTo 8) * ∏ p ∈ primesTo 8, (p:ℝ) := by
    unfold density
    rw [← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
    obtain ⟨hpr,h5⟩ := prefix_ok hp
    have h4 : 4 ≤ p := by omega
    have hcard : ((B p).card:ℝ) ≤ 4 := by exact_mod_cast hc p hpr h5
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    rw [rate,Nat.cast_sub h4,sub_mul,div_mul_cancel₀ _ hp0]
    push_cast; linarith
  have hb : (∏ p ∈ primesTo 8, (p:ℝ)) ≤ 512 * ∏ p ∈ primesTo 8, ((p-4:ℕ):ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hbase
    rw [Nat.cast_prod,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_prod] at h
    exact h
  apply le_of_mul_le_mul_right _ hpos
  linarith

private theorem log_density_term (u p : ℝ) (hp : 256 ≤ p) (hu : u*p ≤ 4) :
    -(4*(1/p)+20*(1/p^2)) ≤ log (1-u) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < 1-u := by nlinarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos h1)
  field_simp
  nlinarith only [hu,hp, mul_le_mul_of_nonneg_right hu hp0.le,
    mul_le_mul_of_nonneg_left (show u*p ≤ 4 by assumption) (by positivity : 0 ≤ p+4),
    mul_nonneg (sub_nonneg.mpr (show (20:ℝ) ≤ p by linarith)) (sub_nonneg.mpr hu)]

set_option maxRecDepth 4000 in
/-- A lower bound with the fourth power of the logarithm, independently
of the positions and multiplicities of the local roots. -/
theorem density_fourth (B : ℕ → Finset ℕ)
    (hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) {j : ℕ} (hj : 8 ≤ j) :
    1 ≤ (j:ℝ)^4 * density B (primesTo j) := by
  let P := medium 8 j
  have hle : (2:ℕ)^8 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
  have hset : primesTo j = primesTo 8 ∪ P := by
    unfold primesTo P medium
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by decide) hle]
  have hd : Disjoint (primesTo 8) P := by
    apply disjoint_filter_filter
    exact Ioc_disjoint_Ioc_of_le le_rfl
  have hV : 0 < density B P := density_pos (by
    intro p hp
    obtain ⟨hpr,hl,_⟩ := medium_mem hp
    have h5 : 5 ≤ p := by omega
    exact ⟨h5,hc p hpr h5⟩)
  have hpos (p : ℕ) (hp : p ∈ P) : 0 < 1-rate B p := by
    obtain ⟨hpr,hl,_⟩ := medium_mem hp
    rw [rate,sub_pos,div_lt_one (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
    have h := hc p hpr (by omega)
    exact_mod_cast (show (B p).card < p by omega)
  have hlog : -(4*(∑ p ∈ P, (1:ℝ)/p)+20*(∑ p ∈ P, (1:ℝ)/p^2)) ≤
      log (density B P) := by
    unfold density
    rw [Real.log_prod (fun p hp => (hpos p hp).ne'),mul_sum,mul_sum,←sum_add_distrib,←sum_neg_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpr,hl,_⟩ := medium_mem hp
    apply log_density_term
    · exact_mod_cast hl.le
    · rw [rate,div_mul_cancel₀ _ (by exact_mod_cast hpr.ne_zero : (p:ℝ) ≠ 0)]
      exact_mod_cast hc p hpr (by omega)
  have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0:ℝ) < j := by linarith
  have h₂ : (∑ p ∈ P, (1:ℝ)/p^2) ≤ 1/256 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => div_nonneg (by norm_num) (sq_nonneg _)))
    have h := sum_sq_inv (2^8) (2^j) (by decide) hle
    exact (h.trans (sub_le_self _ (by positivity))).trans (by norm_num)
  have h₁ : (∑ p ∈ P, (1:ℝ)/p) ≤ log j - 3*log 2 + 31/100 := by
    have h := Mertens.prime_cost (2^8) (2^j) (by decide) hle 0 (by
      have hpos : 0 < log ((2^j:ℕ):ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < (2:ℕ)^j by omega))
      exact (one_div_pos.mpr hpos).le)
    have ha : log ((2^8:ℕ):ℝ) = 8*log 2 := by rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_ofNat]
    have hb : log ((2^j:ℕ):ℝ) = j*log 2 := by push_cast; rw [Real.log_pow]
    have hln := Real.log_two_gt_d9
    have heq : log ((j:ℝ)*log 2/(8*log 2)) = log j - 3*log 2 := by
      rw [mul_div_mul_right _ _ (by linarith : log 2 ≠ 0), Real.log_div hj0.ne' (by norm_num)]
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    rw [ha,hb,heq] at h
    simp only [zero_mul,sub_zero] at h
    have hsmall : 5/3*(1/(8*log 2)) ≤ 31/100 := by
      have h2 : 0 < log 2 := by linarith
      field_simp; linarith
    exact h.trans (by linarith)
  have hx : (512:ℝ) ≤ j^4 * density B P := by
    apply (Real.log_le_log_iff (by norm_num) (by positivity)).mp
    rw [Real.log_mul (by positivity) hV.ne',show (512:ℝ)=2^9 by norm_num,Real.log_pow,Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have hstart := initial_density B hc
  have hstartpos : 0 ≤ density B (primesTo 8) := by linarith
  rw [hset,show density B (primesTo 8 ∪ P) = density B (primesTo 8) * density B P from prod_union hd]
  linarith [mul_le_mul_of_nonneg_right hx hstartpos]

end A219842.Weighted

namespace A219842.QuadraticSieve
open Finset PowerSieve Weighted
open Real (log exp)
theorem reserve {j : ℕ} (hj : 650 ≤ j) : 10000*(j:ℝ)^8 ≤ exp (log ((2^j:ℕ):ℝ)/5) := by
  have hp : (10000*j^8)^5 ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide +kernel
    | succ i hi ih =>
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (650:ℕ)^40)
      calc
        _ = 10000^5*(650*(i+1))^40 := by rw [mul_pow]; ring
        _ ≤ 10000^5*(651*i)^40 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 651^40*(10000*i^8)^5 := by rw [mul_pow]; ring
        _ ≤ (650^40*2)*2^i := Nat.mul_le_mul (by decide) ih
        _ = _ := by rw [pow_succ (2:ℕ) i]; ring
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [←Real.exp_nat_mul,Nat.cast_ofNat,show 5*(log ((2^j:ℕ):ℝ)/5) = log ((2^j:ℕ):ℝ) by ring,
    Real.exp_log (by positivity)]
  exact_mod_cast hp

end A219842.QuadraticSieve

namespace A219842.Weighted
open Finset A219842.PowerSieve
open Real (log)

theorem upper_square_sum {M : Finset ℕ} {i k : ℕ} (hl : i ≤ k)
    (hM : M ⊆ Ioc (2^i) (2^k)) :
    (∑ p ∈ M, (1:ℝ)/p^2) ≤ 1/2^i := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg hM (fun _ _ _ => by positivity))
  have h := sum_sq_inv (2^i) (2^k) (one_le_pow₀ (by decide))
    (Nat.pow_le_pow_right (by decide) hl)
  push_cast at h
  exact h.trans (sub_le_self _ (by positivity))

theorem low_repeats {n j t N : ℕ} (hj : 650 ≤ j) (ht : t = N-j) (hN : 10*j ≤ N)
    (hspace : 4*2^N ≤ n) :
    ((exceptional n (2^j) (2^t) (positiveSieve n j N)).card : ℝ) ≤ 8*2^t := by
  let A := positiveSieve n j N
  let P := medium j t
  let F (p : ℕ) := (2:ℝ)^N/(p:ℝ)^2+1
  have hz : 6 ≤ (2:ℕ)^j :=
    (by decide : 6 ≤ 2^9).trans (Nat.pow_le_pow_right (by decide) (by omega : 9 ≤ j))
  have hA (a : ℕ) (h : a ∈ A) : 0 < a ∧ 3*a < n :=
    ⟨(member_bounds hspace h).1,(member_bounds hspace h).2.1⟩
  have hF (p : ℕ) (_ : p ∈ P) : 0 ≤ F p := by unfold F; positivity
  have hC (p : ℕ) (hp : p ∈ P) (b : ℕ) (_ : b < p^2) :
      ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p :=
    large_square_residue (medium_mem hp).1
  apply (exception_count hz A hA F hF hC).trans
  have hcard : (P.card:ℝ) ≤ 2^t := by
    have h := card_le_card (show P ⊆ Ioc 0 (2^t) from fun p hp =>
      mem_Ioc.mpr ⟨(medium_mem hp).1.pos,(medium_mem hp).2.2⟩)
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    exact_mod_cast h
  have hh : (∑ p ∈ P, (2:ℝ)^N/(p:ℝ)^2) ≤ 2^t := by
    have hbase : (∑ p ∈ P, (1:ℝ)/p^2) ≤ 1/2^j :=
      upper_square_sum (show j ≤ t by omega) (show P ⊆ Ioc _ _ from filter_subset _ _)
    rw [show (∑ p ∈ P, (2:ℝ)^N/(p:ℝ)^2) =
        (2:ℝ)^N * ∑ p ∈ P, (1:ℝ)/p^2 by simp only [mul_sum,←mul_div_assoc,mul_one]]
    apply (mul_le_mul_of_nonneg_left hbase (by positivity : (0:ℝ) ≤ 2^N)).trans
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),←pow_add,show t+j=N by omega]
  change 4*(∑ p ∈ P, F p) ≤ 8*2^t
  unfold F
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith


theorem flex_density {n j t N : ℕ} (hj : 650 ≤ j) (ht : t = N-j) (hN : 10*j ≤ N) :
    (3000000:ℝ)*2^t ≤ expected n j N := by
  have h₁ := density_fourth (forbidden n) (fun p hp h5 => (forbidden_ok n p hp h5).1)
    (by omega : 8 ≤ j)
  have h₂ : 3000000*(j:ℝ)^4 ≤ 2^j := by
    have hl : 0 < log ((2^j:ℕ):ℝ) := Real.log_pos
      (by exact_mod_cast one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : j ≠ 0))
    have hle := Real.exp_le_exp.mpr (show log ((2^j:ℕ):ℝ)/5 ≤ log ((2^j:ℕ):ℝ) by linarith)
    rw [Real.exp_log (by positivity)] at hle
    have h₃ := (QuadraticSieve.reserve hj).trans hle
    push_cast at h₃
    have h₄ : (300:ℝ) ≤ j^4 := by exact_mod_cast (show 300 ≤ j^4 from
      le_trans (show 300 ≤ j by omega) (Nat.le_self_pow (by decide) j))
    rw [show (j:ℝ)^8 = ((j:ℝ)^4)^2 by ring] at h₃
    nlinarith
  have hp : (0:ℝ)<j := by exact_mod_cast (show 0 < j by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (j:ℝ)^4 by positivity)
  have hh : 2^N ≤ (j:ℝ)^4 * expected n j N := by
    unfold expected; linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 2^N)]
  apply le_trans _ hh
  rw [show (j:ℝ)^4*(3000000*2^t)=3000000*(j:ℝ)^4*2^t by ring]
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ 2^t)).trans_eq
    (by rw [←pow_add,show j+t=N by omega])

end A219842.Weighted

namespace A219842.Signed
open Multiset
noncomputable section

/-- Alternating second moment of truncated subset sums. A submultiset
has as many occurrences as there are choices of its positions. -/
def bend (X : Multiset ℝ) (t : ℝ) : ℝ :=
  (X.powerset.map (fun S => (-1:ℝ)^S.card * max (t-S.sum) 0 ^ 2)).sum

def balance (X : Multiset ℝ) (t : ℝ) : ℝ :=
  bend X t + (-1:ℝ)^X.card * bend X (X.sum-t)

theorem bend_zero (t : ℝ) : bend 0 t = max t 0 ^ 2 := by
  simp [bend]

theorem bend_cons (a : ℝ) (X : Multiset ℝ) (t : ℝ) :
    bend (a ::ₘ X) t = bend X t - bend X (t-a) := by
  unfold bend
  rw [powerset_cons,map_add,sum_add,map_map,sub_eq_add_neg]
  congr 1
  rw [←Multiset.sum_map_neg]
  congr 1
  apply map_congr rfl
  intro S _
  simp only [Function.comp_apply,card_cons,sum_cons,pow_succ]
  rw [←sub_sub]
  ring

theorem balance_zero (t : ℝ) : balance 0 t = t^2 := by
  simp only [balance,bend_zero,card_zero,pow_zero,sum_zero,zero_sub,one_mul]
  rcases le_total t 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring

theorem balance_cons (a : ℝ) (X : Multiset ℝ) (t : ℝ) :
    balance (a ::ₘ X) t = balance X t - balance X (t-a) := by
  unfold balance
  rw [sum_cons,card_cons,pow_succ,bend_cons,bend_cons,
    show a+X.sum-t-a = X.sum-t by ring, show a+X.sum-t=X.sum-(t-a) by ring]
  ring

theorem balance_two (a b t : ℝ) :
    balance (a ::ₘ b ::ₘ 0) t = 2*a*b := by
  simp only [balance_cons,balance_zero]
  ring

theorem balance_vanish {X : Multiset ℝ} (h : 3 ≤ X.card) (t : ℝ) :
    balance X t = 0 := by
  induction X using Multiset.induction_on generalizing t with
  | empty => simp at h
  | @cons a X ih =>
    rw [card_cons] at h
    rw [balance_cons]
    by_cases hp : 3 ≤ X.card
    · rw [ih hp,ih hp,sub_zero]
    obtain ⟨b,c,rfl⟩ := Multiset.card_eq_two.mp (show X.card = 2 by omega)
    change balance (b ::ₘ c ::ₘ 0) t - balance (b ::ₘ c ::ₘ 0) (t-a) = 0
    rw [balance_two,balance_two,sub_self]

theorem bend_left {X : Multiset ℝ} (h : ∀ x ∈ X, 0 ≤ x) {t : ℝ} (ht : t ≤ 0) :
    bend X t = 0 := by
  induction X using Multiset.induction_on generalizing t with
  | empty => simp [bend_zero,max_eq_right ht]
  | @cons a X ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [bend_cons,ih h.2 ht,ih h.2 (by linarith [h.1]),sub_zero]

theorem bend_start {X : Multiset ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ x ∈ X, t ≤ x) :
    bend X t = t^2 := by
  induction X using Multiset.induction_on with
  | empty => rw [bend_zero,max_eq_left ht]
  | @cons a X ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [bend_cons,ih h.2,bend_left (X:=X) (fun x hx => ht.trans (h.2 x hx))
      (sub_nonpos.mpr h.1),sub_zero]
end
end A219842.Signed

namespace A219842.Signed
open Multiset
open ArithmeticFunction (cardFactors liouville)
open Real (log)
noncomputable section

def logs (m : ℕ) : Multiset ℝ :=
  (m.primeFactorsList : Multiset ℕ).map fun p : ℕ => log p

theorem logs_card (m : ℕ) : (logs m).card = cardFactors m := by
  simp [logs,ArithmeticFunction.cardFactors_apply]

end
end A219842.Signed

namespace A219842.Signed
open Multiset
open Real (log)
noncomputable section

theorem second_band {X : Multiset ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ x ∈ X, t ≤ x) :
    bend X (2*t) = 4*t^2 - (X.map (fun x => max (2*t-x) 0 ^ 2)).sum := by
  induction X using Multiset.induction_on with
  | empty =>
    rw [bend_zero,max_eq_left (by linarith)]
    simp
    ring
  | @cons a X ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [map_cons,sum_cons,bend_cons,ih h.2]
    rcases le_total 0 (2*t-a) with h'|h'
    · rw [bend_start h' (fun x hx => le_trans (by linarith [h.1] : 2*t-a ≤ t) (h.2 x hx)),
        max_eq_left h']
      ring
    · rw [bend_left (fun x hx => ht.trans (h.2 x hx)) h',max_eq_right h']
      ring

theorem log_floor {m z : ℕ} (hz : 0 < z)
    (h : ∀ p, p.Prime → p ≤ z → ¬p ∣ m) :
    ∀ x ∈ logs m, log z ≤ x := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
  have h' : p ∈ m.primeFactorsList := Multiset.mem_coe.mp hp
  have hzp : z < p := lt_of_not_ge (fun he => h p (Nat.prime_of_mem_primeFactorsList h') he
    (Nat.dvd_of_mem_primeFactorsList h'))
  exact Real.log_le_log (by positivity) (by exact_mod_cast hzp.le)

theorem log_cost (m : ℕ) (f : ℝ → ℝ) :
    ((logs m).map f).sum = ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*f (log p) := by
  unfold logs
  rw [map_map,Finset.sum_multiset_map_count]
  simp only [Multiset.coe_count,Nat.primeFactorsList_count_eq,
    nsmul_eq_mul,Function.comp_apply]
  rfl

theorem short_exact {m z : ℕ} (hz : 0 < z)
    (h : ∀ p, p.Prime → p ≤ z → ¬p ∣ m) :
    bend (logs m) (2*log z) = 4*(log z)^2 -
      ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*max (2*log z-log p) 0 ^ 2 := by
  rw [second_band (Real.log_natCast_nonneg _) (log_floor hz h),log_cost]

theorem short_coarse {m z : ℕ} (hz : 0 < z)
    (h : ∀ p, p.Prime → p ≤ z → ¬p ∣ m) :
    (4-((logs m).card:ℝ)) * (log z)^2 ≤ bend (logs m) (2*log z) := by
  have h0 := Real.log_natCast_nonneg z
  have hl := log_floor hz h
  rw [second_band h0 hl]
  suffices ∀ X : Multiset ℝ, (∀ x ∈ X, log z ≤ x) →
      (X.map fun x => max (2*log z-x) 0 ^ 2).sum ≤ X.card*(log z)^2 by
    linarith [this _ hl]
  intro X hx
  induction X using Multiset.induction_on with
  | empty => simp
  | @cons a X ih =>
    rw [Multiset.forall_mem_cons] at hx
    rw [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one]
    have h1 : max (2*log z-a) 0 ≤ log z := max_le (by linarith [hx.1]) h0
    have hsq := pow_le_pow_left₀ (le_max_right _ _) h1 2
    linarith [ih hx.2]

end
end A219842.Signed

namespace A219842.Signed
open Finset PowerSieve Weighted
open Real (log)

theorem charge_log {z p : ℕ} (hz : 1 < z) (hl : z < p) (hu : p ≤ z^2) :
    max (2*log z-log p) 0 ^ 2 ≤ 2*(log z)^2 * cost (z^2) p := by
  have h0 : 0 < log z := Real.log_pos (by exact_mod_cast hz)
  have h₁ : log z ≤ log p := Real.log_le_log (by positivity) (by exact_mod_cast hl.le)
  have h₂ : log p ≤ log ((z^2:ℕ):ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hu)
  unfold cost
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at *
  rw [max_eq_left (by linarith)]
  have he : 2*(log z)^2 * (1-1/(2*log z)*log p) = log z*(2*log z-log p) := by
    field_simp
  rw [he,pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem charge_small {n a z : ℕ} (ha : 0 < a) (hb : 3*a < n) (hz : 1 < z)
    (hr : ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
    (hf : ∀ p ∈ (Ioc z (z^2)).filter Nat.Prime, ¬ highPower n p a) :
    (4-2*weight n z (z^2) a)*(log z)^2 ≤ bend (logs (pairValue n a)) (2*log z) := by
  let m := pairValue n a
  let P := (Ioc z (z^2)).filter Nat.Prime
  let T := P.filter fun p => p ∣ m
  have hmin := (center_bounds ha hb).1
  have hm : m ≠ 0 := (Nat.sub_pos_of_lt (by nlinarith : 1 < (center n a)^2)).ne'
  have hT : T ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact (mem_filter.mp hp).2.mem_primeFactors hd hm
  rw [short_exact (by omega) hr]
  suffices (∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*max (2*log z-log p) 0 ^ 2) ≤
      2*(log z)^2 * weight n z (z^2) a by
    unfold m at this
    linarith
  rw [←sum_sdiff hT]
  apply add_le_of_nonpos_of_le
  · refine sum_nonpos fun p hp => ?_
    obtain ⟨hp,hnt⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hgt : z < p := lt_of_not_ge fun hc => hr p hpr hc hd
    have hbig : z^2 < p := lt_of_not_ge fun he =>
      hnt (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt,he⟩,hpr⟩,hd⟩)
    have he : log ((z^2:ℕ):ℝ) ≤ log p :=
      Real.log_le_log (by positivity) (by exact_mod_cast hbig.le)
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
    rw [max_eq_right (by linarith)]
    simp
  · unfold weight
    rw [mul_sum]
    apply le_trans (b := ∑ p ∈ T, 2*(log z)^2 * (visits n p a * cost (z^2) p))
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      obtain ⟨hr,hpr⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
      rw [mul_left_comm (2*(log z)^2)]
      exact mul_le_mul (visits_cover ha hb hpr hd (hf p hp)) (charge_log hz hl hu)
        (sq_nonneg _) (visits_nonneg _ _ _)
    · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      obtain ⟨hr,hpr⟩ := mem_filter.mp hp
      exact mul_nonneg (by positivity) (mul_nonneg (visits_nonneg _ _ _)
        (cost_nonneg hpr (mem_Ioc.mp hr).2))

end A219842.Signed

namespace A219842.Signed
open Finset PowerSieve Weighted
open Real (log)

theorem second_cost {j : ℕ} (hj : 650 ≤ j) :
    (∑ p ∈ medium j (2*j), cost (2^(2*j)) p / p) ≤ 49/250 := by
  have hs : 256 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ j by omega)
  have ht : (2:ℕ)^j ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  apply (Mertens.prime_cost _ _ hs ht _ le_rfl).trans
  have hl : 450 ≤ log ((2^j:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    have hj' : (650:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [Real.log_two_gt_d9]
  have he : log ((2^(2*j):ℕ):ℝ) = 2 * log ((2^j:ℕ):ℝ) := by
    rw [Nat.mul_comm 2 j,pow_mul,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  rw [he]
  generalize log ((2^j:ℕ):ℝ) = a at *
  have ha : 0 < a := by linarith
  have hd : 2*a / a = 2 := mul_div_cancel_right₀ _ ha.ne'
  have heq : 1/(2*a)*(2*a-a) = 1/2 := by field_simp; ring
  rw [hd,heq]
  have hu : 1/a ≤ 1/450 := one_div_le_one_div_of_le (by norm_num) hl
  have he' : 1/(2*a) = 1/2*(1/a) := by ring
  linarith [Real.log_two_lt_d9]

theorem second_average {n j N : ℕ} (hj : 650 ≤ j) (hN : 25*j ≤ N+1) :
    (∑ a ∈ positiveSieve n j N, weight n (2^j) ((2^j)^2) a) ≤
      4/5 * expected n j N := by
  rw [←pow_mul,Nat.mul_comm j 2]
  have hz : 6 ≤ (2:ℕ)^j :=
    (by decide : 6 ≤ 2^9).trans (Nat.pow_le_pow_right (by decide) (by omega : 9 ≤ j))
  have hpos := expected_pos n j N
  apply (sum_cost_estimate (n:=n) hz _ (Y:=101/100*expected n j N) (δ:=0)
    (by positivity) le_rfl _ (second_cost hj)).trans
  · linarith
  · intro p hp b hb
    rw [add_zero]
    have hs : ((positiveSieve n j N).filter fun x => x%p=b) ⊆
        ((survivors n j N).filter fun x => x%p=b) := filter_subset_filter _ (erase_subset _ _)
    exact (Nat.cast_le.mpr (card_le_card hs)).trans
      (residue_count (by omega) (Or.inr ⟨hj,by omega⟩) hp hb)
end A219842.Signed

namespace A219842.Signed
open Finset PowerSieve Weighted
open Real (log)

theorem size_limit {n j N a : ℕ} (hl : Nat.log 2 n + 1 ≤ 27*j)
    (hs : 4*2^N ≤ n) (ha : a ∈ positiveSieve n j N) :
    (logs (pairValue n a)).card ≤ 108 := by
  obtain ⟨h0,hlt,_⟩ := member_bounds hs ha
  obtain ⟨hmin,hmax⟩ := center_bounds h0 hlt
  have hne : pairValue n a ≠ 0 := (Nat.sub_pos_of_lt (by nlinarith : 1 < (center n a)^2)).ne'
  have hu : pairValue n a < (2^j)^(108+1) := by
    have h₀ := Nat.pow_lt_pow_left (show center n a < n^2 by omega) (by decide : 2 ≠ 0)
    have h₁ := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by decide : 4 ≠ 0)
    unfold pairValue
    rw [←pow_mul] at h₀ h₁ ⊢
    exact ((Nat.sub_le _ _).trans_lt (h₀.trans h₁)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [logs_card]
  exact (rough_almost (by positivity) hne hu (rough_pair hs ha)).2

theorem low_charge {n j N a : ℕ} (hj : 650 ≤ j) (hN : 25*j ≤ N+1)
    (hl : Nat.log 2 n + 1 ≤ 27*j) (hs : 4*2^N ≤ n) (ha : a ∈ positiveSieve n j N) :
    let z : ℕ := 2^j
    let E := exceptional n z (2^(N-j)) (positiveSieve n j N)
    (4-2*weight n z (z^2) a-(if a ∈ E then 108 else 0))*(log z)^2 ≤
      bend (logs (pairValue n a)) (2*log z) := by
  intro z E
  have hr := rough_pair hs ha
  have hz : 1 < z := one_lt_pow₀ (by decide) (by omega : j ≠ 0)
  by_cases he : a ∈ E
  · rw [if_pos he]
    have hc : ((logs (pairValue n a)).card:ℝ) ≤ 108 := by exact_mod_cast size_limit hl hs ha
    apply le_trans _ (short_coarse (by positivity) hr)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [weight_nonneg n z (z^2) a]
  rw [if_neg he,sub_zero]
  obtain ⟨h0,hlt,_⟩ := member_bounds hs ha
  refine charge_small h0 hlt hz hr (fun p hp hp' => he ?_)
  obtain ⟨h,ppr⟩ := mem_filter.mp hp
  obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp h
  have hi : z^2 ≤ (2:ℕ)^(N-j) := by
    unfold z
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp₁,hp₂.trans hi⟩,ppr⟩,
    mem_filter.mpr ⟨ha,hp'⟩⟩

theorem short_cost {n j N : ℕ} (hj : 650 ≤ j) (hN : 25*j ≤ N+1)
    (hs : 4*2^N ≤ n) :
    let z : ℕ := 2^j
    let A := positiveSieve n j N
    let E := exceptional n z (2^(N-j)) A
    98/100*expected n j N ≤ (A.card:ℝ) ∧
    2*(∑ a ∈ A, weight n z (z^2) a) + 108*(E.card:ℝ) ≤ 5/3*(A.card:ℝ) := by
  intro z A E
  have hc := many_survivors n j N (by omega) (Or.inr ⟨hj,by omega⟩)
  have h₁ : ((survivors n j N).card:ℝ) ≤ A.card+1 := by
    have hi : (survivors n j N).card ≤ A.card+1 := by
      unfold A positiveSieve
      by_cases h : 0 ∈ survivors n j N
      · exact (card_erase_add_one h).symm.le
      · rw [erase_eq_of_notMem h]; omega
    exact_mod_cast hi
  have h₂ : (E.card:ℝ) ≤ 8*2^(N-j) := low_repeats hj rfl (by omega) hs
  have h₃ : (3000000:ℝ)*2^(N-j) ≤ expected n j N := flex_density hj rfl (by omega)
  have h₄ : (1:ℝ) ≤ 2^(N-j) := one_le_pow₀ (by norm_num)
  have ham : 98/100*expected n j N ≤ (A.card:ℝ) := by linarith
  refine ⟨ham,?_⟩
  have h₅ := second_average (n:=n) hj hN
  change (∑ a ∈ A, weight n z (z^2) a) ≤ 4/5*expected n j N at h₅
  linarith

end A219842.Signed

namespace A219842.Signed
open Finset PowerSieve Weighted
open Real (log)

theorem short_large {n j N : ℕ} (hj : 650 ≤ j) (hN : 25*j ≤ N+1)
    (hl : Nat.log 2 n + 1 ≤ 27*j) (hs : 4*2^N ≤ n) :
    let z : ℕ := 2^j
    let A := positiveSieve n j N
    98/100*expected n j N ≤ (A.card:ℝ) ∧
    7/3*(A.card:ℝ)*(log z)^2 ≤ ∑ a ∈ A, bend (logs (pairValue n a)) (2*log z) := by
  intro z A
  let E := exceptional n z (2^(N-j)) A
  obtain ⟨hc,ht⟩ := short_cost hj hN hs
  refine ⟨hc,?_⟩
  apply le_trans _ (sum_le_sum (s:=A) (fun a ha => low_charge hj hN hl hs ha))
  change _ ≤ ∑ a ∈ A, (4-2*weight n z (z^2) a-(if a ∈ E then 108 else 0))*(log z)^2
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_filter,sum_const,
    nsmul_eq_mul]
  have hf : ((A.filter (fun a => a ∈ E)).card:ℝ) ≤ E.card := by
    exact_mod_cast card_le_card (show (A.filter (fun a => a ∈ E)) ⊆ E from
      fun _ ha => (mem_filter.mp ha).2)
  change 2*(∑ a ∈ A, weight n z (z^2) a) + 108*(E.card:ℝ) ≤ 5/3*(A.card:ℝ) at ht
  linarith

theorem bare {j N n : ℕ} (hj : j ≤ 2) :
    positiveSieve n j N = (range (2^N)).erase 0 := by
  have hp : primesTo j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    have h' : (2:ℕ)^j ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
    omega
  simp [positiveSieve,survivors,sift,hp]

theorem short_initial {n N : ℕ} (hs : 4*2^N ≤ n) :
    let A := positiveSieve n 1 N
    A.card+1 = 2^N ∧
    4*(A.card:ℝ)*(log (2:ℝ))^2 ≤ ∑ a ∈ A, bend (logs (pairValue n a)) (2*log (2:ℝ)) := by
  intro A
  constructor
  · have hA : A = (range (2^N)).erase 0 := bare (by decide)
    rw [hA,card_erase_add_one (mem_range.mpr (by positivity)),card_range]
  · apply le_trans _ (sum_le_sum (s:=A)
      (f:=fun _ => 4*(log (2:ℝ))^2) (g:=fun a => bend (logs (pairValue n a)) (2*log (2:ℝ))) ?_)
    · rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)
    intro a ha
    have ha' : a ∈ positiveSieve n 2 N := by
      rw [bare (by decide)]
      simpa [A,bare (show 1 ≤ 2 by decide)] using ha
    have he := bend_start (Real.log_natCast_nonneg _) (log_floor (by positivity) (rough_pair hs ha'))
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
    rw [he]
    exact le_of_eq (by ring)
end A219842.Signed

namespace A219842.Signed
open Finset PowerSieve Weighted
open Real (log)

def scaleIndex (n : ℕ) := if 16900 ≤ Nat.log 2 n then Nat.log 2 n / 26 else 1
def block (n : ℕ) := Nat.log 2 n - 3

/-- The smaller summand is 3a in the interval 1 ≤ a < 2^(⌊log₂ n⌋−3). -/
def field (n : ℕ) := (Ico 1 (2^block n)).filter fun a =>
  2^scaleIndex n < (pairValue n a).minFac

theorem room {n : ℕ} (hn : 100000000 < n) :
    23 ≤ block n ∧ 8*2^block n ≤ n ∧ n < 16*2^block n := by
  have hl : 26 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    ((by decide : 2^26 ≤ 100000000).trans hn.le)
  have he : block n+3=Nat.log 2 n := by unfold block; omega
  have h₁ := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [←he,add_comm,pow_add] at h₁
  rw [←he,Nat.succ_eq_add_one,show block n+3+1=4+block n by omega,pow_add] at h₂
  exact ⟨by omega,h₁,h₂⟩

theorem product_bounds {n a : ℕ} (ha : 0 < a) (hb : 3*a < n) :
    6 ≤ center n a ∧ 1 < pairValue n a := by
  have hc : 6 ≤ center n a := le_trans (by omega : 6 ≤ 6*a)
    (Nat.le_mul_of_pos_right (6*a) (show 0 < n-3*a by omega))
  refine ⟨hc,?_⟩
  unfold pairValue
  have := Nat.pow_le_pow_left hc 2
  omega

theorem admissible {n a : ℕ} (ha : 0 < a) (hb : 3*a < n) (p : ℕ)
    (hp : p.Prime) (hr : a%p ∈ forbidden n p) : p ∣ pairValue n a := by
  let inst : Fact p.Prime := ⟨hp⟩
  have hC := (product_bounds ha hb).1
  have hcast : ((a%p : ℕ) : ZMod p) = a :=
    (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod _ _)
  have h : (center n a : ZMod p)^2 = 1 := by
    rw [sq_eq_one_iff,center_mod hb]
    simpa only [hcast] using (mem_filter.mp hr).2
  rw [←ZMod.natCast_eq_zero_iff,pairValue,Nat.cast_sub (by nlinarith),Nat.cast_pow,
    Nat.cast_one,sub_eq_zero]
  exact h

theorem field_eq {n : ℕ} (hn : 100000000 < n) :
    field n = positiveSieve n (scaleIndex n) (block n) := by
  have hs := (room hn).2.1
  ext a
  constructor
  · intro ha
    obtain ⟨h,hmin⟩ := mem_filter.mp ha
    obtain ⟨h0,hu⟩ := mem_Ico.mp h
    have hb : 3*a < n := by omega
    refine mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_range.mpr hu,?_⟩⟩
    intro p hp hr
    have hpr := (mem_filter.mp hp).2
    have hhi := (mem_Ioc.mp (mem_filter.mp hp).1).2
    exact (not_le_of_gt hmin) ((Nat.minFac_le_of_dvd hpr.two_le
      (admissible h0 hb p hpr hr)).trans hhi)
  · intro ha
    have hs' : 4*2^block n ≤ n := by omega
    obtain ⟨h0,hlt,hu⟩ := member_bounds hs' ha
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨h0,hu⟩,?_⟩
    exact lt_of_not_ge fun he => rough_pair hs' ha _
      (Nat.minFac_prime (product_bounds h0 hlt).2.ne') he (Nat.minFac_dvd _)

end A219842.Signed

namespace A219842.Signed
open Finset PowerSieve Weighted
open Real (log)
noncomputable section

def start (n : ℕ) := log ((2 ^ scaleIndex n : ℕ) : ℝ)
def credit (n : ℕ) : ℝ := if 16900 ≤ Nat.log 2 n then 7/3 else 4

theorem start_pos (n : ℕ) : 0 < start n := by
  have hj : scaleIndex n ≠ 0 := by unfold scaleIndex; split <;> omega
  exact Real.log_pos (by exact_mod_cast one_lt_pow₀ (by decide : 1 < (2:ℕ)) hj)

/-- Absolute population estimate and the first nontrivial lower bound on the
alternating sum. The second estimate includes divisors as large as z². -/
theorem early (n : ℕ) (hn : 100000000 < n) :
    n < 17*(field n).card*(scaleIndex n)^4 ∧
    credit n*((field n).card:ℝ)*(start n)^2 ≤
      ∑ a ∈ field n, bend (logs (pairValue n a)) (2*start n) := by
  obtain ⟨hB,hs,hu⟩ := room hn
  have h₀ : 4*2^block n ≤ n := by omega
  rw [field_eq hn]
  by_cases h : 16900 ≤ Nat.log 2 n
  · let j := scaleIndex n
    have hj : 650 ≤ j := by unfold j scaleIndex; rw [if_pos h]; omega
    have hN : 25*j ≤ block n+1 := by unfold j scaleIndex block; rw [if_pos h]; omega
    have hl : Nat.log 2 n + 1 ≤ 27*j := by unfold j scaleIndex; rw [if_pos h]; omega
    obtain ⟨hc,hm⟩ := short_large hj hN hl h₀
    refine ⟨?_,?_⟩
    · let A := positiveSieve n j (block n)
      have hq : (2:ℝ)^block n ≤ expected n j (block n)*(j:ℝ)^4 := by
        have hv := density_fourth (forbidden n) (fun p hp h5 => (forbidden_ok n p hp h5).1)
          (show 8 ≤ j by omega)
        unfold expected
        linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)^block n)]
      have hc' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (j:ℝ)^4)
      have hm' : (16:ℝ)*2^block n ≤ 17*A.card*(j:ℝ)^4 := by
        change 98/100*expected n j (block n)*(j:ℝ)^4 ≤ A.card*(j:ℝ)^4 at hc'
        linarith only [hc',hq,show 0 ≤ (2:ℝ)^block n by positivity]
      exact hu.trans_le (by exact_mod_cast hm')
    · unfold credit
      rw [if_pos h]
      exact hm
  · have hj : scaleIndex n = 1 := if_neg h
    obtain ⟨hc,hm⟩ := short_initial h₀
    rw [hj]
    constructor
    · have hL : 32 ≤ (2:ℕ)^block n :=
        Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ block n by omega)
      rw [one_pow,mul_one]
      omega
    · unfold credit start
      rw [if_neg h,hj,pow_one,Nat.cast_ofNat]
      exact hm

end
end A219842.Signed

theorem OMA.solution : OMA.R_oeis_a219842_R1_H4_R1_H1_R1.H1 :=
  A219842.Signed.early
