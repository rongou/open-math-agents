import OMAReductions.R_OeisA210186_conjecture_2_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Large prime divisors of intervals of consecutive primes

Credit: @Ethant35. The interval factorization follows note 1617613 by @magnusbjorklof.
-/

namespace OMA.R_OeisA210186_conjecture_2_R1_H2_R1

open Finset Real

/-
Write C for the primes between n²/4 and n². For q in C a sum with indices i,j
vanishes modulo q precisely when the intervening product of consecutive primes
is minus one. A gap d rules out at most d-1 primes per interval. This proves
a cubic-logarithmic bound for the whole problem and removes the short gaps at
the desired quadratic scale, at a cost of at most one sixteenth of C.

For the remaining intervals the first question bounds the total number of
prime divisors in C, with a prime counted once for each interval it divides.
The second asks how many primes divide at least two such factors. This saves
one count per repeated prime. The resulting lower bound on good primes is
1 - 1/16 - 11/10 + 1/6 = 1/240 of C.
-/

/-- Upper bound on the sum of the numbers of distinct prime factors in the window
over the long intervals. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
    let h := Nat.sqrt (C.card / (8*n))
    let D := (Icc 1 n ×ˢ Icc 1 n).filter (fun ij => ij.1 + h < ij.2)
    let F := fun ij : ℕ × ℕ => 1 + ∏ k ∈ Ico ij.1 ij.2, Nat.nth Nat.Prime k
    10 * (∑ ij ∈ D, (C.filter fun q => q ∣ F ij).card) ≤ 11 * C.card

/-- At least one sixth of the candidate primes divide the factors of two
different long intervals. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
    let h := Nat.sqrt (C.card / (8*n))
    let D := (Icc 1 n ×ˢ Icc 1 n).filter (fun ij => ij.1 + h < ij.2)
    let F := fun ij : ℕ × ℕ => 1 + ∏ k ∈ Ico ij.1 ij.2, Nat.nth Nat.Prime k
    C.card ≤ 6 * (C.filter fun q => 2 ≤ (D.filter fun ij => q ∣ F ij).card).card

section

private lemma small_log {x : ℝ} (hx : 3000 ≤ x) : log x ≤ x / 256 := by
  have h := log_le_sub_one_of_pos (x := x / 2^11) (by linarith)
  rw [log_div (by linarith) (by norm_num), log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

/-- All of the first n primes are strictly below the lower endpoint. -/
private lemma nth_small {n : ℕ} (hn : 3000 < n) (i : ℕ) (hi : i < n) :
    Nat.nth Nat.Prime i < n^2 / 4 := by
  have hn' : 3000 ≤ (n : ℝ) := by exact_mod_cast hn.le
  let x := (n : ℝ)^2 / 8
  have hx : 1 < x := by unfold x; nlinarith
  have hℓ := small_log hn'
  have hl : log (x+2) ≤ (n : ℝ)/128 := by
    calc
      log (x+2) ≤ log ((n : ℝ)^2) := log_le_log (by linarith) (by unfold x; nlinarith)
      _ ≤ _ := by rw [log_pow]; norm_num; linarith
  have hl' : log x ≤ (n : ℝ)/128 :=
    (log_le_log (by linarith) (show x ≤ x+2 by linarith)).trans hl
  have count : (n : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    apply le_trans _ (Chebyshev.pi_ge' hx)
    rw [le_div_iff₀ (log_pos hx)]
    have hlow : (x-1) * (1/2) ≤ (x-1) * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by linarith)
    have hup := mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg n)
    unfold x at *
    nlinarith
  have hcount : n ≤ Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast count
  have hprime : Nat.nth Nat.Prime i < ⌊x⌋₊ + 1 :=
    Nat.nth_lt_of_lt_count (hi.trans_le hcount)
  have hfloor : 8 * ⌊x⌋₊ ≤ n^2 := by
    have he : 8 * (⌊x⌋₊ : ℝ) ≤ (n : ℝ)^2 := by
      have h := Nat.floor_le (show 0 ≤ x by linarith)
      unfold x at h
      linarith
    exact_mod_cast he
  have : 3000^2 ≤ n^2 := Nat.pow_le_pow_left hn.le 2
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a151819.R1.H2.R2.H2.lean#L372-L391 (via LTS Wiki)
-- Adapted to two arbitrary endpoints.
private lemma theta_window {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a ≤
      ((Nat.primesLE b \ Nat.primesLE a).card : ℝ) * log b := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hab,hp.2⟩
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  calc
    _ ≤ ∑ _p ∈ Nat.primesLE b \ Nat.primesLE a, log b := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpb,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      exact log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpb)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- A quantitative supply of candidates in the window (n²/4, n²]. -/
lemma window_size {n : ℕ} (hn : 3000 < n) :
    (n : ℝ)^2 ≤ 8 * ((Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)).card : ℝ) * log n := by
  have hn' : 3000 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hlog := small_log hn'
  have high := Chebyshev.theta_ge (n^2)
  have low := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (n^2/4))
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  rw [h4] at low
  have hu : 4 * ((↑(n^2/4 : ℕ)) : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast Nat.mul_div_le (n^2) 4
  have hsum := theta_window (a := n^2/4) (b := n^2) (by omega)
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n), log_pow] at high
  rw [Nat.cast_pow,log_pow] at hsum
  have hl : log ((n : ℝ)^2 + 1) ≤ 3 * log n := by
    have he : log ((n : ℝ)^2 + 1) ≤ log ((n : ℝ)^3) :=
      log_le_log (by positivity) (by
        have hx : 0 ≤ (n : ℝ) - 2 := by linarith
        nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hx])
    rw [log_pow] at he
    norm_num at he
    exact he
  have hp : (0.69 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hq : log 2 ≤ (0.70 : ℝ) := by linarith [log_two_lt_d9]
  norm_num at high hsum
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (n^2/4)),
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

private lemma candidate {n q : ℕ} (hn : 3000 < n)
    (hq : q ∈ Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)) :
    q.Prime ∧ n^2/4 < q ∧ q < n^2 := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
  obtain ⟨h, hp⟩ := Nat.mem_primesLE.mp h1
  refine ⟨hp,lt_of_not_ge (fun he => h2 (Nat.mem_primesLE.mpr ⟨he,hp⟩)),h.lt_of_ne ?_⟩
  rintro rfl
  rw [sq] at hp
  exact Nat.not_prime_mul (by omega) (by omega) hp

/-- On this prime window, the initial primorial cancels. -/
private lemma cancel_initial {n q i j : ℕ} (hn : 3000 < n)
    (hp : q.Prime) (hl : n^2/4 < q)
    (hij : i < j) (hj : j ≤ n) :
    q ∣ Nat.kthPrimorial i + Nat.kthPrimorial j ↔
      q ∣ 1 + ∏ k ∈ Ico i j, Nat.nth Nat.Prime k := by
  have no : ¬q ∣ Nat.kthPrimorial i := by
    intro h
    obtain ⟨k,hk,hd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (Nat.nth Nat.Prime)).mp h
    have hle := Nat.le_of_dvd (Nat.prime_nth_prime k).pos hd
    have hlt := nth_small hn k ((mem_range.mp hk).trans_le (hij.le.trans hj))
    omega
  have he : Nat.kthPrimorial i + Nat.kthPrimorial j =
      Nat.kthPrimorial i * (1 + ∏ k ∈ Ico i j, Nat.nth Nat.Prime k) := by
    rw [mul_add, mul_one]
    exact congrArg (Nat.kthPrimorial i + ·) (prod_range_mul_prod_Ico (Nat.nth Nat.Prime) hij.le).symm
  rw [he,hp.dvd_mul,or_iff_right no]

private lemma interval_iff {n q i j : ℕ} (hn : 3000 < n)
    (hq : q ∈ Nat.primesLE (n^2) \ Nat.primesLE (n^2/4))
    (hij : i < j) (hj : j ≤ n) :
    q ∣ Nat.kthPrimorial i + Nat.kthPrimorial j ↔
      q ∣ 1 + ∏ k ∈ Ico i j, Nat.nth Nat.Prime k :=
  cancel_initial hn (candidate hn hq).1 (candidate hn hq).2.1 hij hj

private lemma factor_small {n i j : ℕ} (hn : 3000 < n) (hij : i < j) (hj : j ≤ n) :
    1 + (∏ k ∈ Ico i j, Nat.nth Nat.Prime k) ≤ (n^2/4)^(j-i) := by
  let L := n^2/4
  have hlt : (∏ k ∈ Ico i j, Nat.nth Nat.Prime k) < ∏ _k ∈ Ico i j, L := by
    apply prod_lt_prod_of_nonempty
    · exact fun k _ => (Nat.prime_nth_prime k).pos
    · exact fun k hk => nth_small hn k ((mem_Ico.mp hk).2.trans_le hj)
    · exact ⟨i,mem_Ico.mpr ⟨le_rfl,hij⟩⟩
  rw [prod_const,Nat.card_Ico] at hlt
  rw [add_comm]
  exact hlt

/-- For each gap d, an interval product plus one has at most d-1 distinct
prime divisors from the window. The strict loss of one is useful for short gaps. -/
lemma interval_prime_count {n i j : ℕ} (hn : 3000 < n) (hij : i < j) (hj : j ≤ n) :
    ((Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)).filter
      (fun q => q ∣ 1 + ∏ k ∈ Ico i j, Nat.nth Nat.Prime k)).card < j-i := by
  let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
  let z := 1 + ∏ k ∈ Ico i j, Nat.nth Nat.Prime k
  let F := C.filter fun q => q ∣ z
  let L := n^2/4
  have hsmall : z ≤ L^(j-i) := factor_small hn hij hj
  have hsub : F ⊆ z.primeFactors := by
    intro q hq
    obtain ⟨h,hz⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(candidate hn h).1,hz,by unfold z; omega⟩
  have hdvd : (∏ q ∈ F, q) ∣ z :=
    (prod_dvd_prod_of_subset F z.primeFactors (fun q => q) hsub).trans (Nat.prod_primeFactors_dvd z)
  have hlarge : (L+1)^F.card ≤ z := by
    calc
      _ = ∏ _q ∈ F, (L+1) := (prod_const _).symm
      _ ≤ ∏ q ∈ F, q := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        exact fun q hq => (candidate hn (mem_filter.mp hq).1).2.1
      _ ≤ z := Nat.le_of_dvd (by unfold z; omega) hdvd
  by_contra! h
  have hh : j-i ≤ F.card := h
  have hlt := Nat.pow_lt_pow_left (Nat.lt_succ_self L) (show j-i ≠ 0 by omega)
  exact hlt.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos L) hh).trans (hlarge.trans hsmall))

lemma window_many {n : ℕ} (hn : 3000 < n) :
    32*n ≤ (Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)).card := by
  have hs := window_size hn
  have hl := small_log (x := n) (by exact_mod_cast hn.le)
  suffices 32*(n : ℝ) ≤ ((Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)).card : ℝ) by
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
  have he := mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) (Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)).card)
  nlinarith

/-- A single exceptional set covers every gap at most h, simultaneously.
This bound does not assume either long-interval estimate. -/
lemma short_exceptions {t n : ℕ} (ht : 3000 < t) (hnt : n ≤ t) (h : ℕ) :
    let C := Nat.primesLE (t^2) \ Nat.primesLE (t^2/4)
    ∃ E : Finset ℕ, E.card ≤ ∑ r ∈ range h, (n-r) * r ∧
      ∀ q ∈ C, q ∉ E → ∀ i j, i < j → j ≤ n → j ≤ i + h →
        ¬q ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
  intro C
  let B := fun r i : ℕ => C.filter (fun q =>
    i + (r+1) ≤ n ∧ q ∣ 1 + ∏ k ∈ Ico i (i + (r+1)), Nat.nth Nat.Prime k)
  have hb (r i : ℕ) : (B r i).card ≤ r := by
    by_cases hh : i + (r+1) ≤ n
    · have hbound := interval_prime_count (i := i) ht (by omega) (hh.trans hnt)
      simp only [B,hh,true_and,C]
      omega
    · simp [B,hh]
  let U := fun r => (range (n-r)).biUnion (B r)
  have hu (r : ℕ) : (U r).card ≤ (n-r) * r := by
    calc
      _ ≤ ∑ i ∈ range (n-r), (B r i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (n-r), r := sum_le_sum (fun i _ => hb r i)
      _ = _ := by simp
  refine ⟨(range h).biUnion U,?_,?_⟩
  · exact card_biUnion_le.trans (sum_le_sum (fun r _ => hu r))
  · intro q hq he i j hij hj hgap hd
    apply he
    refine mem_biUnion.mpr ⟨j-i-1,mem_range.mpr (by omega),?_⟩
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    apply mem_filter.mpr
    refine ⟨hq,?_⟩
    rw [show i+(j-i-1+1) = j by omega]
    exact ⟨hj,(interval_iff ht hq hij (hj.trans hnt)).mp hd⟩

lemma short_density {n : ℕ} (hn : 3000 < n) :
    let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
    let h := Nat.sqrt (C.card / (8*n))
    2 ≤ h ∧ ∃ E : Finset ℕ, 16 * E.card ≤ C.card ∧
      ∀ q ∈ C, q ∉ E → ∀ i j, i < j → j ≤ n → j ≤ i+h →
        ¬q ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
  intro C h
  have hc : 32*n ≤ C.card := window_many hn
  have hge : 2 ≤ h := Nat.le_sqrt.mpr
    ((Nat.le_div_iff_mul_le (show 0 < 8*n by omega)).mpr (by omega))
  obtain ⟨E,hbound,hgood⟩ := short_exceptions hn (le_refl n) h
  have hE : 2 * E.card ≤ n * h * (h-1) := by
    calc
      _ ≤ 2 * ∑ r ∈ range h, (n-r) * r := Nat.mul_le_mul_left _ hbound
      _ ≤ 2 * ∑ r ∈ range h, n * r :=
        Nat.mul_le_mul_left _ (sum_le_sum (fun r _ => Nat.mul_le_mul_right r (Nat.sub_le n r)))
      _ = n * h * (h-1) := by
        rw [← mul_sum, mul_left_comm, mul_comm 2, sum_range_id_mul_two, mul_assoc]
  refine ⟨hge,E,?_,hgood⟩
  have he : 8*n*(h*h) ≤ C.card :=
    (Nat.mul_le_mul_left _ (Nat.sqrt_le _)).trans (Nat.mul_div_le _ _)
  have hle := hE.trans (Nat.mul_le_mul_left (n*h) (Nat.sub_le h 1))
  nlinarith

private lemma all_gaps (n : ℕ) :
    6 * (∑ r ∈ range n, (n-r)*r) + n = n^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (∑ r ∈ range (n+1), (n+1-r)*r) =
        (∑ r ∈ range n, (n-r)*r) + (∑ r ∈ range n, r) + n := by
      rw [sum_range_succ, ← sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro r hr
        have := mem_range.mp hr
        rw [show n+1-r = n-r+1 by omega,add_mul,one_mul]
      · simp
    rw [hs]
    have hi := sum_range_id_mul_two n
    have he : n * (n-1) + n = n*n := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one]; ring
    nlinarith

private lemma theta_large {x : ℝ} (hx : 9000000 ≤ x) :
    0.675 * x ≤ Chebyshev.theta x := by
  have hx0 : 0 < x := by linarith
  have hs : 3000 ≤ √x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsq := Real.sq_sqrt hx0.le
  have hlog : log x ≤ √x / 128 := by
    have h := small_log hs
    have he := log_pow (√x) 2
    rw [hsq] at he
    norm_num at he
    linarith
  have hlog' : log (x+2) ≤ 2 * log x := by
    have h := log_le_log (show 0 < x+2 by linarith) (show x+2 ≤ x^2 by nlinarith)
    rw [log_pow] at h
    norm_num at h
    exact h
  have h2 := mul_le_mul_of_nonneg_left (show 0.693 ≤ log 2 by linarith [log_two_gt_d9])
    (show 0 ≤ x-1 by linarith)
  have hh := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
  nlinarith [Chebyshev.theta_ge' (show 1 ≤ x by linarith)]

/-- The product of all interval factors, with no loss from counting each
initial primorial repeatedly. -/
private lemma all_factors (n : ℕ) (hn : 3000 < n) :
    ∃ z : ℕ, 0 < z ∧ 3 * log z ≤ (n : ℝ)^3 * log n ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
        (1 + ∏ k ∈ Ico i j, Nat.nth Nat.Prime k) ∣ z := by
  let F := fun r i : ℕ => if r = 0 then 1 else
    1 + ∏ k ∈ Ico (i+1) (i+1+r), Nat.nth Nat.Prime k
  let z := ∏ r ∈ range n, ∏ i ∈ range (n-r), F r i
  have hpos : 0 < z := by
    refine prod_pos fun r _ => prod_pos fun i _ => ?_
    unfold F
    split <;> omega
  refine ⟨z,hpos,?_,?_⟩
  · have hb : z ≤ (n^2)^(∑ r ∈ range n, (n-r)*r) := by
      calc
        z ≤ ∏ r ∈ range n, ∏ _i ∈ range (n-r), (n^2)^r := by
          apply prod_le_prod (fun _ _ => Nat.zero_le _)
          intro r hr
          apply prod_le_prod (fun _ _ => Nat.zero_le _)
          intro i hi
          have := mem_range.mp hi
          unfold F
          split
          · subst r; simp
          · have he := factor_small (i := i+1) (j := i+1+r) hn (by omega) (by omega)
            rw [show i+1+r-(i+1) = r by omega] at he
            exact he.trans (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by
          rw [← prod_pow_eq_pow_sum]
          apply prod_congr rfl
          intro r _
          rw [prod_const,card_range,← pow_mul,mul_comm r]
    have hle := log_le_log (by exact_mod_cast hpos : (0:ℝ) < z)
      (show (z:ℝ) ≤ ((n : ℝ)^2)^(∑ r ∈ range n, (n-r)*r) by exact_mod_cast hb)
    rw [log_pow, log_pow] at hle
    have hid : 6 * ((∑ r ∈ range n, (n-r)*r : ℕ) : ℝ) + n = (n:ℝ)^3 := by
      exact_mod_cast all_gaps n
    have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    norm_num only [Nat.cast_ofNat] at hle
    nlinarith [congrArg (· * log n) hid, mul_nonneg (Nat.cast_nonneg n) hlog]
  · intro i j hi hij hj
    have hd : j-i ∈ range n := mem_range.mpr (by omega)
    have hidx : i-1 ∈ range (n-(j-i)) := mem_range.mpr (by omega)
    have he : F (j-i) (i-1) ∣ z :=
      (dvd_prod_of_mem (F (j-i)) hidx).trans
        (dvd_prod_of_mem (fun r => ∏ k ∈ range (n-r), F r k) hd)
    simpa only [F,if_neg (show j-i ≠ 0 by omega),Nat.sub_add_cancel hi,
      Nat.add_sub_of_le hij.le] using he

/-- Without any statistical assumption, there is a prime witness below
one half of n³ log n. Only the desired quadratic scale needs the two estimates. -/
theorem cubic_log_witness (n : ℕ) (hn : 3000 < n) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) < (n : ℝ)^3 * log n / 2 ∧
      ∀ i j, 1 ≤ i → i < j → j ≤ n → ¬q ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
  have hn' : (3000 : ℝ) ≤ n := by exact_mod_cast hn.le
  have hl : (1:ℝ)/2 < log n := by
    have h := log_le_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ n by linarith)
    linarith [log_two_gt_d9]
  let x := (n:ℝ)^3 * log n / 2 - 1
  let a := n^2 / 4
  have ha : 4 * (a : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.mul_div_le (n^2) 4
  have hbig : 1500 * (n:ℝ)^2 ≤ (n:ℝ)^3 * log n := by
    have h1 := mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))
    have h2 := mul_le_mul_of_nonneg_left hl.le (show (0:ℝ) ≤ (n:ℝ)^3 by positivity)
    nlinarith
  have hx : 9000000 ≤ x := by unfold x; nlinarith
  have hax : a ≤ ⌊x⌋₊ := Nat.le_floor (by unfold x; nlinarith)
  obtain ⟨z,hz,hle,hfactor⟩ := all_factors n hn
  let C := Nat.primesLE ⌊x⌋₊ \ Nat.primesLE a
  have hpr {q} (hq : q ∈ C) : q.Prime ∧ a < q ∧ (q:ℝ) ≤ x := by
    obtain ⟨hu,hno⟩ := mem_sdiff.mp hq
    obtain ⟨hq',hp⟩ := Nat.mem_primesLE.mp hu
    exact ⟨hp,lt_of_not_ge (fun h => hno (Nat.mem_primesLE.mpr ⟨h,hp⟩)),
      (show (q:ℝ) ≤ (⌊x⌋₊:ℝ) by exact_mod_cast hq').trans (Nat.floor_le (by linarith))⟩
  have hmiss : ¬C ⊆ z.primeFactors := by
    intro hsub
    have hd : (∏ q ∈ C, q) ∣ z :=
      (prod_dvd_prod_of_subset C z.primeFactors (fun q => q) hsub).trans
        (Nat.prod_primeFactors_dvd z)
    have hpd : 0 < ∏ q ∈ C, q := prod_pos fun q hq => (hpr hq).1.pos
    have hdiff : Chebyshev.theta x - Chebyshev.theta a ≤ log z := by
      have hs : Nat.primesLE a ⊆ Nat.primesLE ⌊x⌋₊ := by
        intro p hp
        rw [Nat.mem_primesLE] at hp ⊢
        exact ⟨hp.1.trans hax,hp.2⟩
      rw [Chebyshev.theta_eq_theta_coe_floor x,Chebyshev.theta_eq_sum_primesLE_log,
        Chebyshev.theta_eq_sum_primesLE_log,← sum_sdiff hs,add_sub_cancel_right]
      have hh := log_le_log (by exact_mod_cast hpd : (0:ℝ) < ((∏ q ∈ C, q : ℕ) : ℝ))
        (show ((∏ q ∈ C, q : ℕ) : ℝ) ≤ z by exact_mod_cast Nat.le_of_dvd hz hd)
      rw [Nat.cast_prod,log_prod (fun q hq => by exact_mod_cast (hpr hq).1.ne_zero)] at hh
      exact hh
    have hlower := theta_large hx
    have hupper := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) a)
    have h4 : log 4 ≤ (1.4:ℝ) := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      norm_num
      linarith [log_two_lt_d9]
    have hb := hupper.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg a))
    unfold x at *
    nlinarith
  obtain ⟨q,hq,hno⟩ := not_subset.mp hmiss
  obtain ⟨hp,hq',hqx⟩ := hpr hq
  refine ⟨q,hp,by unfold x at hqx; linarith,?_⟩
  intro i j hi hij hj hd
  exact hno (Nat.mem_primeFactors.mpr ⟨hp,
    ((cancel_initial hn hp hq' hij hj).mp hd).trans (hfactor i j hi hij hj),hz.ne'⟩)

/-- An unconditional estimate, independent of the long-interval questions. -/
theorem cubic_log_bound (n : ℕ) (hn : 3000 < n) :
    (OeisA210186.a n : ℝ) < (n : ℝ)^3 * log n / 2 := by
  obtain ⟨q,hq,hu,havoid⟩ := cubic_log_witness n hn
  have hle : OeisA210186.a n ≤ q :=
    Nat.sInf_le ⟨hq.one_lt, havoid⟩
  exact lt_of_le_of_lt (by exact_mod_cast hle) hu

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L66-L72 (via LTS Wiki)
theorem sum_card_filter_swap {E C : Type*}
    (S : Finset E) (T : Finset C) (P : E → C → Prop)
    [∀ e c, Decidable (P e c)] :
    (∑ e ∈ S, (T.filter (P e)).card) =
      ∑ c ∈ T, (S.filter (fun e => P e c)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Subtract at least one excess incidence from each repeated prime. -/
private lemma count_long (C : Finset ℕ) (D : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℕ)
    (h₁ : 10 * (∑ ij ∈ D, (C.filter fun q => q ∣ F ij).card) ≤ 11 * C.card)
    (h₂ : C.card ≤ 6 * (C.filter fun q => 2 ≤ (D.filter fun ij => q ∣ F ij).card).card) :
    15 * (C.filter fun q => 1 ≤ (D.filter fun ij => q ∣ F ij).card).card ≤
      14 * C.card := by
  let cnt := fun q => (D.filter fun ij => q ∣ F ij).card
  have he : (∑ ij ∈ D, (C.filter fun q => q ∣ F ij).card) = ∑ q ∈ C, cnt q :=
    sum_card_filter_swap D C (fun ij q => q ∣ F ij)
  have hle : (C.filter fun q => 1 ≤ cnt q).card +
      (C.filter fun q => 2 ≤ cnt q).card ≤ ∑ q ∈ C, cnt q := by
    rw [card_filter,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro q _
    split_ifs <;> omega
  rw [he] at h₁
  change C.card ≤ 6 * (C.filter fun q => 2 ≤ cnt q).card at h₂
  change 15 * (C.filter fun q => 1 ≤ cnt q).card ≤ 14 * C.card
  omega

/-- A positive proportion of the prime window remains after both sieves. -/
theorem quadratic_supply (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 3000 < n) :
    let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
    ∃ G : Finset ℕ, C.card ≤ 240 * G.card ∧ G ⊆ C ∧
      ∀ q ∈ G, ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
        ¬q ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
  intro C
  let h := Nat.sqrt (C.card / (8*n))
  let D := (Icc 1 n ×ˢ Icc 1 n).filter (fun ij => ij.1 + h < ij.2)
  let F := fun ij : ℕ × ℕ => 1 + ∏ k ∈ Ico ij.1 ij.2, Nat.nth Nat.Prime k
  let B := C.filter (fun q => 1 ≤ (D.filter fun ij => q ∣ F ij).card)
  have hb : 15 * B.card ≤ 14 * C.card := count_long C D F (h₁ n hn) (h₂ n hn)
  obtain ⟨_,E,he,he'⟩ := short_density hn
  change 16 * E.card ≤ C.card at he
  refine ⟨C \ (B ∪ E),?_,sdiff_subset,?_⟩
  · have hu := card_union_le B E
    have hl := le_card_sdiff (s := B ∪ E) (t := C)
    omega
  · intro q hq i j hi hij hj hd
    obtain ⟨hq',hno⟩ := mem_sdiff.mp hq
    by_cases gap : j ≤ i+h
    · exact he' q hq' (fun hh => hno (mem_union_right _ hh)) i j hij hj gap hd
    · apply hno
      apply mem_union_left
      apply mem_filter.mpr
      refine ⟨hq',card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨?_,?_⟩⟩⟩
      · exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_Icc.mpr ⟨hi,hij.le.trans hj⟩,mem_Icc.mpr ⟨hi.trans hij.le,hj⟩⟩,lt_of_not_ge gap⟩
      · exact (interval_iff hn hq' hij hj).mp hd

end

theorem main : H1 → H2 → OMA.R_OeisA210186_conjecture_2_R1.H2 := by
  intro h₁ h₂ n hn
  obtain ⟨G,hg,hsub,hgood⟩ := quadratic_supply h₁ h₂ n hn
  have hc := window_many hn
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨hp,_,hlt⟩ := candidate hn (hsub hq)
  have hle : OeisA210186.a n ≤ q := Nat.sInf_le ⟨hp.one_lt,hgood q hq⟩
  exact hle.trans_lt hlt

end OMA.R_OeisA210186_conjecture_2_R1_H2_R1
