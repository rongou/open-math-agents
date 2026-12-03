import OMAReductions.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R1
import Mathlib

/-!
Croot's unit fraction extraction theorem for regular denominators.
After pruning, short intervals that meet almost all denominators have a
common multiple. The resulting bound on the noncentral Fourier terms
gives a subset with reciprocal sum one.
-/

open Filter Finset Real
open scoped Classical Topology

namespace RegularUnitFractions

/- Parts of the prime reciprocal estimates, pruning, divisor counts and
Fourier argument are adapted from the repository proof of Erdős 298 and
its Erdős 299 sources. The latter develop parts of the unit fraction
formalization by Bhavik Mehta and Thomas Bloom, under Apache-2.0. -/

section
open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring


end OMALib.Mertens
end

section
open Filter Finset Real Asymptotics
open scoped Topology BigOperators
open OMALib.Mertens
namespace Mass377
noncomputable abbrev S (x : ℝ) := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p
lemma Cpos : 0 ≤ mertens1Const := by
  exact (abs_nonneg _).trans (abs_sum_log_div_sub_log_le_nat 2)
lemma Gdiff (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    |mertensG n - mertensG m| ≤ (mertens1Const+1)*(1/log m-1/log n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc |mertensG (n+1)-mertensG m| =
        |(mertensG (n+1)-mertensG n)+(mertensG n-mertensG m)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (mertensG_step n (hm.trans hn)) ih
      _ = _ := by ring
lemma logTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma natMertens : ∃ b : ℝ, Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, (1:ℝ)/p) -
    log (log n)) atTop (𝓝 b) := by
  have hC : CauchySeq mertensG := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (mertens1Const+1)/log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop logTop
    obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 2).and (hlim.eventually_lt_const hε)).exists
    refine ⟨m,fun n hn => ?_⟩
    rw [Real.dist_eq]
    apply (Gdiff m n hm hn).trans_lt
    have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hp : 0≤(mertens1Const+1)*(1/log n) := mul_nonneg (by linarith [Cpos]) (by positivity [log_pos hn'])
    rw [mul_sub,←div_eq_mul_one_div]
    linarith
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hC
  let R (n : ℕ) := ((∑ p ∈ Nat.primesLE n, log p / p)-log n)/log n
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n : ℕ => mertens1Const/log n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop logTop)
    filter_upwards [logTop.eventually_gt_atTop 0] with n hn
    dsimp only [R]
    rw [Real.norm_eq_abs, abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat n) hn.le
  refine ⟨b,?_⟩
  simpa [R,mertensG] using hb.add hR
lemma realMertens : ∃ b : ℝ, Tendsto (fun x : ℝ => S x-log (log x)) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := natMertens
  have he := (isEquivalent_nat_floor (R:=ℝ)).log tendsto_id
  have hz := tendsto_log_atTop.eventually_ne_atTop 0
  have ht := ((isEquivalent_iff_tendsto_one hz).1 he).log (by norm_num)
  have hfloor : Tendsto (fun x : ℝ => log (⌊x⌋₊:ℝ)) atTop atTop := logTop.comp tendsto_nat_floor_atTop
  have hdiff : Tendsto (fun x : ℝ => log (log (⌊x⌋₊:ℝ)) - log (log x)) atTop (𝓝 0) := by
    rw [Real.log_one] at ht
    apply ht.congr'
    filter_upwards [hz,hfloor.eventually_ne_atTop 0] with x hx hf
    exact log_div hf hx
  refine ⟨b,?_⟩
  have h := (hb.comp tendsto_nat_floor_atTop).add hdiff
  simpa [S,Function.comp_def,sub_add_sub_cancel] using h
end Mass377
end

section
open Filter Finset Real
open scoped Classical Topology
namespace Prune299
noncomputable abbrev mass (A : Finset ℕ) := ∑ n ∈ A, (1:ℝ)/n
def rel (q n : ℕ) : Prop := q ∣ n ∧ Nat.Coprime q (n/q)
noncomputable def part (A : Finset ℕ) (q : ℕ) := A.filter (rel q)
noncomputable def active (P A : Finset ℕ) := P.filter fun q => (part A q).Nonempty
def stable (P A : Finset ℕ) (e : ℝ) : Prop :=
  ∀ q ∈ active P A, e/(q:ℝ) ≤ mass (part A q)
lemma mass_nn (A : Finset ℕ) : 0 ≤ mass A := sum_nonneg fun n _ => by positivity
lemma mass_mono {A B : Finset ℕ} (h : A⊆B) : mass A ≤ mass B :=
  sum_le_sum_of_subset_of_nonneg h (fun n _ _ => by positivity)
lemma part_mono {A B : Finset ℕ} (h : A⊆B) (q : ℕ) : part A q ⊆ part B q :=
  filter_subset_filter _ h
lemma active_mono (P : Finset ℕ) {A B : Finset ℕ} (h : A⊆B) : active P A ⊆ active P B := by
  intro q hq
  obtain ⟨hp,hn⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hp,hn.mono (part_mono h q)⟩
lemma cleanup (P A : Finset ℕ) (e : ℝ) (he : 0≤e) :
    ∃ B⊆A, stable P B e ∧ mass A-e*mass P ≤ mass B := by
  classical
  let score (S : Finset ℕ) := mass S - e*mass (active P S)
  obtain ⟨B,hB,hmax⟩ := exists_max_image A.powerset score ⟨A,mem_powerset.mpr (Subset.refl A)⟩
  have sub := mem_powerset.mp hB
  have best := hmax A (mem_powerset.mpr (Subset.refl A))
  have lower : mass A-e*mass P ≤ mass B := by
    dsimp [score] at best
    have hP := mass_mono (filter_subset (fun q => (part A q).Nonempty) P)
    change mass (active P A) ≤ mass P at hP
    linarith only [best,mul_le_mul_of_nonneg_left hP he,mul_nonneg he (mass_nn (active P B))]
  refine ⟨B,sub,?_,lower⟩
  intro q hq
  let C := B \ part B q
  have cb : C ⊆ B := sdiff_subset
  have eq := sum_sdiff (filter_subset (rel q) B) (f:=fun n : ℕ => (1:ℝ)/n)
  change mass C + mass (part B q) = mass B at eq
  have qC : q ∉ active P C := by
    intro h
    obtain ⟨n,hn⟩ := (mem_filter.mp h).2
    obtain ⟨hc,hr⟩ := mem_filter.mp hn
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hr⟩)
  have inc : insert q (active P C) ⊆ active P B := insert_subset hq (active_mono P cb)
  have cost := mass_mono inc
  rw [mass,sum_insert qC] at cost
  have bound := hmax C (mem_powerset.mpr (cb.trans sub))
  change mass C - e*mass (active P C) ≤ mass B-e*mass (active P B) at bound
  change 1/(q:ℝ)+mass (active P C) ≤ mass (active P B) at cost
  have hc := mul_le_mul_of_nonneg_left cost he
  rw [mul_add,mul_one_div] at hc
  linarith
lemma trim (P A : Finset ℕ) (e M t : ℝ) (he : 0≤e) (hM : 0<M)
    (hP : ∀ q ∈ P, 0<q ∧ (q:ℝ)≤e*M)
    (small : ∀ n ∈ A, M≤n) (heavy : 2*e*mass P < t)
    (start : t+e*mass P ≤ mass A) :
    ∃ B⊆A, stable P B e ∧ mass B<t ∧ t-1/M≤ mass B := by
  classical
  obtain ⟨S,sub,hgood,hm⟩ := cleanup P A e he
  have descend (V : Finset ℕ) (hV : V⊆A) (good : stable P V e) (hv : t-1/M≤ mass V) :
      ∃ B⊆V, stable P B e ∧ mass B<t ∧ t-1/M≤ mass B := by
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      by_cases done : mass V<t
      · exact ⟨V,Subset.rfl,good,done,hv⟩
      obtain ⟨W,hw,gw,mw⟩ := cleanup P V (2*e) (by positivity)
      have posW : 0 < mass W := by linarith
      obtain ⟨x,hx⟩ := nonempty_of_ne_empty (s:=W) (fun eq => by simp [eq,mass] at posW)
      have xv := hw hx
      let D := V.erase x
      have subD : D ⊆ V := erase_subset _ _
      have proper : D ⊂ V := erase_ssubset xv
      have xM := small x (hV xv)
      have xm : (1:ℝ)/x ≤ 1/M := one_div_le_one_div_of_le hM xM
      have mD := sum_erase_add V (fun n : ℕ => (1:ℝ)/n) xv
      change mass D + 1/(x:ℝ) = mass V at mD
      have next : stable P D e := by
        intro q hq
        have old := good q (active_mono P subD hq)
        have qp := (mem_filter.mp hq).1
        have eq : part D q = (part V q).erase x := by
          ext n
          simp [D,part,and_assoc,and_left_comm,and_comm]
        by_cases hr : rel q x
        · have wq : q ∈ active P W := mem_filter.mpr ⟨qp,⟨x,mem_filter.mpr ⟨hx,hr⟩⟩⟩
          have better := (gw q wq).trans (mass_mono (part_mono hw q))
          have delta := sum_erase_add (part V q) (fun n : ℕ => (1:ℝ)/n) (mem_filter.mpr ⟨xv,hr⟩)
          rw [←eq] at delta
          have qpos : (0:ℝ)<q := by exact_mod_cast (hP q qp).1
          have xcost : (1:ℝ)/x ≤ e/q := by
            apply (div_le_div_iff₀ (hM.trans_le xM) qpos).mpr
            simpa using ((hP q qp).2.trans (mul_le_mul_of_nonneg_left xM he))
          rw [mul_div_assoc] at better
          change mass (part D q) + 1/(x:ℝ) = mass (part V q) at delta
          linarith
        · have absent : x ∉ part V q := fun hn => hr (mem_filter.mp hn).2
          rw [eq,erase_eq_of_notMem absent]
          exact old
      obtain ⟨B,hB,gb,mb,mB⟩ := ih D proper (subD.trans hV) next (by linarith)
      exact ⟨B,hB.trans subD,gb,mb,mB⟩
  obtain ⟨B,hB,gb,mb,mB⟩ := descend S sub hgood (by linarith [one_div_pos.mpr hM])
  exact ⟨B,hB.trans sub,gb,mb,mB⟩
end Prune299
end

namespace Param299
noncomputable abbrev w (N : ℕ) := log (log N)
lemma wtop : Tendsto w atTop atTop := tendsto_log_atTop.comp Mass377.logTop
lemma geom (p : ℕ) (hp : 2≤p) (N : ℕ) :
    (∑ k ∈ range N, (1:ℝ)/(p:ℝ)^(k+1)) ≤ 2/(p:ℝ) := by
  have h : (∑ k ∈ range N, (1:ℝ)/(p:ℝ)^(k+1))+2/(p:ℝ)^(N+1) ≤ 2/(p:ℝ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hpos : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
      have htwo : (2:ℝ)≤p := by exact_mod_cast hp
      have hh : 2/(p:ℝ)^(n+1+1) ≤ 1/(p:ℝ)^(n+1) := by
        rw [pow_succ _ (n+1),div_mul_eq_div_div]
        apply (div_le_iff₀ hpos).mpr
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ ((∑ k ∈ range n, (1:ℝ)/(p:ℝ)^(k+1))+1/(p:ℝ)^(n+1))+1/(p:ℝ)^(n+1) := add_le_add le_rfl hh
           _ = (∑ k ∈ range n, (1:ℝ)/(p:ℝ)^(k+1))+2/(p:ℝ)^(n+1) := by ring
           _ ≤ _ := ih
  linarith [show 0≤2/(p:ℝ)^(N+1) by positivity]
end Param299

open Filter Real Finset
open scoped Classical Topology
namespace Rough299
noncomputable abbrev w (N:ℕ) := log (log (N:ℝ))
noncomputable abbrev X (N:ℕ) := exp (log N/(2*(w N)^2))
noncomputable abbrev G (N:ℕ) := (range N).filter fun q : ℕ => IsPrimePow q ∧ X N < q
noncomputable abbrev R (N:ℕ) := (range (N^2+1)).filter fun d => 0<d ∧
  ∀ p : ℕ, p∈d.primeFactors → X N < (p:ℝ)^d.factorization p ∧ p^d.factorization p < N
lemma nonsimple : ∃ C : ℝ, ∀ (N : ℕ) (Q : Finset ℕ),
    (∀ q ∈ Q, IsPrimePow q ∧ ¬q.Prime ∧ q≤N) → ∑ q∈Q,(1:ℝ)/q ≤ C := by
  let C := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  refine ⟨2*C,?_⟩
  intro N Q hQ
  let U := Nat.primesLE N ×ˢ range N
  let f (z : ℕ×ℕ) := z.1^(z.2+2)
  have sub : Q⊆U.image f := by
    intro q hq
    obtain ⟨pp,no,le⟩ := hQ q hq
    obtain ⟨p,lp,k,lk,pr,pk,e⟩ := (isPrimePow_nat_iff_bounded q).mp pp
    have g : k≠1 := by rintro rfl; simp_all
    exact mem_image.mpr ⟨(p,k-2),mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨lp.trans le,pr⟩,mem_range.mpr (by omega)⟩,
      by dsimp [f]; rwa [show k-2+2=k by omega]⟩
  calc _ ≤ ∑ q∈U.image f,(1:ℝ)/q := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
       _ ≤ ∑ z∈U,(1:ℝ)/(f z) := sum_image_le_of_nonneg (fun _ _ => by positivity)
       _ = ∑ p∈Nat.primesLE N, ∑ k∈ range N, (1:ℝ)/(p:ℝ)^(k+2) := by simp [U,f,sum_product]
       _ ≤ ∑ p∈Nat.primesLE N, 2*((p:ℝ)^2)⁻¹ := by
         apply sum_le_sum
         intro p hp
         have g := Param299.geom p (Nat.mem_primesLE.mp hp).2.two_le N
         have pp : (0:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
         simp_rw [show ∀ k : ℕ, (1:ℝ)/(p:ℝ)^(k+2)=(1/(p:ℝ)^(k+1))/p by intro k; rw [pow_succ,div_div]]
         rw [←sum_div]
         calc _ ≤ ((2:ℝ)/p)/p := div_le_div_of_nonneg_right g pp.le
              _ = _ := by ring
       _ ≤ _ := by
         rw [←mul_sum]
         exact mul_le_mul_of_nonneg_left ((Real.summable_nat_pow_inv.mpr (by norm_num : 1<2)).sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num)
lemma small_mass (c : ℝ) (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop, ∑ q∈G N,(1:ℝ)/q ≤ c*w N := by
  have wt : Tendsto w atTop atTop := Param299.wtop
  have xt : Tendsto X atTop atTop := by
    have ht := (tendsto_exp_div_pow_atTop 2).comp wt
    have h2 := ht.atTop_div_const (by norm_num : (0:ℝ)<2)
    apply tendsto_exp_atTop.comp
    apply h2.congr'
    filter_upwards [Mass377.logTop.eventually_gt_atTop 0] with N hN
    simp only [Function.comp_apply,w,exp_log hN,div_div]
    ring
  obtain ⟨b,hb⟩ := Mass377.realMertens
  obtain ⟨C,cc⟩ := nonsimple
  have little := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp wt).eventually_lt_const (show 0<c/4 by positivity)
  filter_upwards [(hb.comp xt).eventually_const_lt (show b-1<b by linarith),
    (hb.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_lt_const (show b<b+1 by linarith),
    little, wt.eventually_gt_atTop 2, wt.eventually_gt_atTop (2*(2+log 2+C)/c),
    Mass377.logTop.eventually_gt_atTop 0,eventually_ge_atTop 2] with N lower upper small hw huge nlog hn
  have wp : 0<w N := by linarith
  have xp : X N≤N := by
    apply (le_log_iff_exp_le (by positivity : (0:ℝ)<N)).mp
    exact div_le_self nlog.le (by nlinarith [sq_nonneg (w N-1)])
  have lt : log (log (X N)) = w N-log 2-2*log (w N) := by
    rw [X,log_exp,log_div nlog.ne' (by positivity),log_mul (by norm_num) (by positivity),log_pow]
    dsimp only [w]; ring
  let P := (G N).filter Nat.Prime
  let Q := G N \ P
  have sub : P ⊆ Nat.primesLE N \ Nat.primesLE ⌊X N⌋₊ := by
    intro q hq
    obtain ⟨qG,pr⟩ := mem_filter.mp hq
    obtain ⟨qr,_,gt⟩ := mem_filter.mp qG
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_range.mp qr).le,pr⟩,
      fun h => (not_le_of_gt gt) ((Nat.le_floor_iff (exp_pos _).le).mp (Nat.mem_primesLE.mp h).1)⟩
  have incl : Nat.primesLE ⌊X N⌋₊ ⊆ Nat.primesLE N := by
    intro p hp
    have le : ⌊X N⌋₊ ≤ N := Nat.floor_le_of_le (by exact_mod_cast xp)
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans le,(Nat.mem_primesLE.mp hp).2⟩
  have prim := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) sub (fun _ _ _ => by positivity)
  have sumP := sum_sdiff (f:=fun q : ℕ => (1:ℝ)/q) incl
  have sP : ∑ q∈P,(1:ℝ)/q ≤ Mass377.S N-Mass377.S (X N) := by
    simp only [Mass377.S,Nat.floor_natCast]
    linarith
  have ns := cc N Q (fun q hq => by
    obtain ⟨qG,no⟩ := mem_sdiff.mp hq
    obtain ⟨qr,pr,_⟩ := mem_filter.mp qG
    exact ⟨pr,fun p => no (mem_filter.mpr ⟨qG,p⟩),(mem_range.mp qr).le⟩)
  have tot := sum_sdiff (f:=fun q : ℕ => (1:ℝ)/q) (show P⊆G N from filter_subset _ _)
  change (∑ q∈Q, _)+(∑ q∈P, _) = _ at tot
  change b-1 < Mass377.S (X N)-log (log (X N)) at lower
  change Mass377.S N-w N<b+1 at upper
  change log (w N)/w N<c/4 at small
  rw [div_lt_iff₀ wp] at small
  rw [div_lt_iff₀ hc] at huge
  rw [lt] at lower
  linarith
end Rough299

namespace Rough299
open Finset Real
open scoped BigOperators
def factors (n : ℕ) := n.primeFactors.image (fun p => p ^ n.factorization p)
lemma distinct (n : ℕ) : Set.InjOn (fun p => p ^ n.factorization p) (↑n.primeFactors) := by
  intro p hp q hq he
  have h (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p^n.factorization p).primeFactors = {p} :=
    Nat.primeFactors_prime_pow (Finsupp.mem_support_iff.mp hp) (Nat.prime_of_mem_primeFactors hp)
  have eq := congrArg Nat.primeFactors he
  exact Finset.singleton_inj.mp ((h p hp).symm.trans (eq.trans (h q hq)))
lemma recover {n : ℕ} (hn : n ≠ 0) : ∏ q ∈ factors n, q = n := by
  rw [factors,prod_image (distinct n)]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm
lemma exponential_bound (N : ℕ) (u : ℝ) :
    (∑ n ∈ R N, exp (u*(n.primeFactors.card:ℝ))/n) ≤
      exp (exp u*∑ q ∈ G N,(1:ℝ)/q) := by
  let C := R N
  have hz : 0∉C := fun h => (mem_filter.mp h).2.1.false
  classical
  let w (q : ℕ) := exp u / (q : ℝ)
  have reconstruct (n : ℕ) (hn : n ∈ C) : ∏ q ∈ factors n, w q = exp (u*(n.primeFactors.card:ℝ)) / n := by
    have hne : n ≠ 0 := fun e => hz (e ▸ hn)
    have den : (∏ q ∈ factors n, (q : ℝ)) = n := by
      change (∏ x ∈ factors n, (Nat.castRingHom ℝ) x) = (Nat.castRingHom ℝ) n
      rw [← map_prod,recover hne]
    simp only [w,prod_div_distrib,prod_const,den]
    rw [factors,card_image_of_injOn (distinct n),← exp_nat_mul,mul_comm]
  have inject : Set.InjOn factors (↑C) := by
    intro n hn m hm heq
    have h := congrArg (fun s : Finset ℕ => ∏ q ∈ s, q) heq
    simpa only [recover (show n≠0 from fun e => hz (e ▸ hn)),recover (show m≠0 from fun e => hz (e ▸ hm))] using h
  have included : C.image factors ⊆ (G N).powerset := by
    intro s hs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    apply mem_powerset.mpr
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨ng,pos,rough⟩ := mem_filter.mp hn
    have pr := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_range.mpr (rough p hp).2,
      pr.isPrimePow.pow (Finsupp.mem_support_iff.mp hp),by exact_mod_cast (rough p hp).1⟩
  calc
    _ = ∑ s ∈ C.image factors, ∏ q ∈ s, w q := by
      rw [sum_image inject]
      exact sum_congr rfl (fun n hn => (reconstruct n hn).symm)
    _ ≤ ∑ s ∈ (G N).powerset, ∏ q ∈ s, w q :=
      sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => prod_nonneg fun _ _ => by dsimp [w]; positivity)
    _ = ∏ q ∈ G N, (1+w q) := (prod_one_add _).symm
    _ ≤ ∏ q ∈ G N, exp (w q) := prod_le_prod
      (fun q _ => by dsimp [w]; positivity) (fun q _ => by linarith [add_one_le_exp (w q)])
    _ = _ := by rw [← Real.exp_sum,Finset.mul_sum]; congr 1; apply sum_congr rfl; intro q hq; dsimp [w]; ring
end Rough299

open Real Filter Finset
open scoped Classical Topology
namespace Rough299
lemma budget : ∀ᶠ N : ℕ in atTop,
    ∑ d∈R N, (if (d.primeFactors.card:ℝ)≤w N/110 then (log N)^(-(1/99:ℝ))
      else 1+2*log N)/d < (log N)^(-(1/100:ℝ))/2 := by
  let δ : ℝ := 1/30000
  have dil : 0<δ/exp 330 := by dsimp [δ]; positivity
  filter_upwards [small_mass _ dil,Param299.wtop.eventually_gt_atTop 0,
    Mass377.logTop.eventually_gt_atTop 3,Param299.wtop.eventually_gt_atTop (20000*log 2)]
    with N small hw hb big
  let b := log (N:ℝ)
  let a := b^(-(1/99:ℝ))
  have bp : 0<b := by dsimp [b]; linarith
  have ap : 0<a := rpow_pos_of_pos bp _
  have form : a=exp (-(1/99:ℝ)*w N) := by rw [show a=b^(-(1/99:ℝ)) by rfl,rpow_def_of_pos bp]; congr 1; ring
  have est := exponential_bound N 330
  have em : exp 330*(∑ q∈G N,(1:ℝ)/q) ≤ δ*w N := by
    calc _ ≤ exp 330*((δ/exp 330)*w N) := mul_le_mul_of_nonneg_left small (exp_pos 330).le
         _ = _ := by field_simp
  have point (d : ℕ) : (if (d.primeFactors.card:ℝ)≤w N/110 then a else 1+2*b) ≤
      a*exp (330*(d.primeFactors.card:ℝ)) := by
    split_ifs with h
    · have one : 1 ≤ exp (330*(d.primeFactors.card:ℝ)) := one_le_exp (by positivity)
      simpa using mul_le_mul_of_nonneg_left one ap.le
    · have lt := lt_of_not_ge h
      rw [form,←exp_add]
      have high : 2*w N < -(1/99:ℝ)*w N+330*d.primeFactors.card := by linarith
      have eq : exp (2*w N)=b^2 := by rw [show 2*w N=w N*2 by ring,Real.exp_mul]; norm_cast; rw [exp_log bp]
      have ge : 1+2*b ≤ b^2 := by change 3<b at hb; nlinarith [sq_nonneg (b-3)]
      exact ge.trans (eq ▸ (exp_le_exp.mpr high.le))
  calc
    _ ≤ ∑ d∈R N, a*(exp (330*(d.primeFactors.card:ℝ))/d) := by
      apply sum_le_sum
      intro d hd
      simpa only [mul_div_assoc] using (div_le_div_of_nonneg_right (point d) (Nat.cast_nonneg d : (0:ℝ)≤d))
    _ ≤ a*exp (δ*w N) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (est.trans (exp_le_exp.mpr em)) ap.le
    _ < _ := by
      rw [form,←exp_add,lt_div_iff₀ (by norm_num : (0:ℝ)<2),
        show (2:ℝ)=exp (log 2) from (exp_log (by norm_num)).symm,←exp_add,rpow_def_of_pos bp,exp_lt_exp]
      change _ < w N * (-(1/100:ℝ))
      dsimp only [δ]
      linarith
end Rough299

namespace OMA.FactorMass
open Finset Real
open scoped BigOperators
def powers (C : Finset ℕ) := C.biUnion fun n =>
  n.divisors.filter fun q => IsPrimePow q ∧ Nat.Coprime q (n/q)
def factors (n : ℕ) := n.primeFactors.image (fun p => p ^ n.factorization p)
lemma distinct (n : ℕ) : Set.InjOn (fun p => p ^ n.factorization p) (↑n.primeFactors) := by
  intro p hp q hq he
  have h (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p^n.factorization p).primeFactors = {p} :=
    Nat.primeFactors_prime_pow (Finsupp.mem_support_iff.mp hp) (Nat.prime_of_mem_primeFactors hp)
  have eq := congrArg Nat.primeFactors he
  exact Finset.singleton_inj.mp ((h p hp).symm.trans (eq.trans (h q hq)))
lemma recover {n : ℕ} (hn : n ≠ 0) : ∏ q ∈ factors n, q = n := by
  rw [factors,prod_image (distinct n)]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm
lemma subset_powers {C : Finset ℕ} {n : ℕ} (hn : n ∈ C) (hz : n ≠ 0) :
    factors n ⊆ powers C := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  have prime := Nat.prime_of_mem_primeFactors hp
  exact mem_biUnion.mpr ⟨n,hn,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n p,hz⟩,
    prime.isPrimePow.pow (Finsupp.mem_support_iff.mp hp),(Nat.coprime_ordCompl prime hz).pow_left _⟩⟩
lemma exponential_bound (C : Finset ℕ) (hz : 0 ∉ C) :
    (∑ n ∈ C, exp (n.primeFactors.card : ℝ) / n) ≤
      exp (exp 1 * ∑ q ∈ powers C, (1:ℝ)/q) := by
  classical
  let w (q : ℕ) := exp 1 / (q : ℝ)
  have reconstruct (n : ℕ) (hn : n ∈ C) : ∏ q ∈ factors n, w q = exp (n.primeFactors.card : ℝ) / n := by
    have hne : n ≠ 0 := fun e => hz (e ▸ hn)
    have den : (∏ q ∈ factors n, (q : ℝ)) = n := by
      change (∏ x ∈ factors n, (Nat.castRingHom ℝ) x) = (Nat.castRingHom ℝ) n
      rw [← map_prod,recover hne]
    simp only [w,prod_div_distrib,prod_const,den]
    rw [factors,card_image_of_injOn (distinct n),← exp_nat_mul,mul_one]
  have inject : Set.InjOn factors (↑C) := by
    intro n hn m hm heq
    have h := congrArg (fun s : Finset ℕ => ∏ q ∈ s, q) heq
    simpa only [recover (show n≠0 from fun e => hz (e ▸ hn)),recover (show m≠0 from fun e => hz (e ▸ hm))] using h
  have included : C.image factors ⊆ (powers C).powerset := by
    intro s hs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (subset_powers hn (fun e => hz (e ▸ hn)))
  calc
    _ = ∑ s ∈ C.image factors, ∏ q ∈ s, w q := by
      rw [sum_image inject]
      exact sum_congr rfl (fun n hn => (reconstruct n hn).symm)
    _ ≤ ∑ s ∈ (powers C).powerset, ∏ q ∈ s, w q :=
      sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => prod_nonneg fun _ _ => by dsimp [w]; positivity)
    _ = ∏ q ∈ powers C, (1+w q) := (prod_one_add _).symm
    _ ≤ ∏ q ∈ powers C, exp (w q) := prod_le_prod
      (fun q _ => by dsimp [w]; positivity) (fun q _ => by linarith [add_one_le_exp (w q)])
    _ = _ := by rw [← Real.exp_sum,Finset.mul_sum]; congr 1; apply sum_congr rfl; intro q hq; dsimp [w]; ring
end OMA.FactorMass

namespace OMA.FactorMass
open Filter Finset Real

theorem density : ∀ᶠ N : ℕ in atTop, ∀ C : Finset ℕ,
    (log N)^(-(1/99:ℝ)) ≤ ∑ n ∈ C, (1:ℝ)/n →
    (∀ m ∈ C, (1-2/99:ℝ)*log (log N) ≤ m.primeFactors.card ∧
      (m.primeFactors.card:ℝ) ≤ 2*log (log N)) →
    (35/100:ℝ)*log (log N) ≤ ∑ q ∈ powers C, (1:ℝ)/q := by
  filter_upwards [eventually_ge_atTop 4] with N hN
  intro C hm hc
  let w := log (log N)
  have e := exp_one_lt_d9
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have logbig : 1 < log N := (lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
  have hw : 0 < w := log_pos logbig
  have hz : 0 ∉ C := by
    intro h
    have := (hc 0 h).1
    simp only [Nat.primeFactors_zero,card_empty,Nat.cast_zero] at this
    change (1-2/99:ℝ)*w ≤ 0 at this
    linarith
  have bound := exponential_bound C hz
  have mass : exp (-(1/99:ℝ)*w) ≤ ∑ n ∈ C, (1:ℝ)/n := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < log N)] at hm
    simpa only [w,mul_comm] using hm
  have lower : exp ((1-3/99:ℝ)*w) ≤ exp (exp 1 * ∑ q ∈ powers C, (1:ℝ)/q) := calc
    _ = exp ((1-2/99:ℝ)*w) * exp (-(1/99:ℝ)*w) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp ((1-2/99:ℝ)*w) * ∑ n ∈ C, (1:ℝ)/n := mul_le_mul_of_nonneg_left mass (exp_pos _).le
    _ ≤ ∑ n ∈ C, exp (n.primeFactors.card : ℝ)/n := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right (exp_le_exp.mpr (hc n hn).1) (by positivity)
    _ ≤ _ := bound
  have logbound := exp_le_exp.mp lower
  change 35/100*w ≤ _
  by_contra! bad
  have bad' := mul_lt_mul_of_pos_left bad (exp_pos 1)
  nlinarith only [bad', logbound, hw, mul_lt_mul_of_pos_right e hw]
end OMA.FactorMass

open Real Finset Filter
open scoped Classical Topology
namespace Wigert299
lemma divisor_bound : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ N^2 →
    (m.divisors.card:ℝ) ≤ exp ((9/5:ℝ)*log N/log (log N)) := by
  let B (N:ℕ) := log (N:ℝ)
  let W (N:ℕ) := log (B N)
  have bt : Tendsto B atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have l := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/10)).tendsto_div_nhds_zero.comp bt
  filter_upwards [l.eventually_lt_const (by norm_num : (0:ℝ)<1/10),
    bt.eventually_gt_atTop 10,(tendsto_log_atTop.comp bt).eventually_gt_atTop 1,
    eventually_gt_atTop 1] with N small hb hw hn
  intro m mp mN
  have bp : 0<B N := by linarith
  have wp : 0<W N := by exact hw.trans' zero_lt_one
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let Y := (B N)^(9/10:ℝ)
  let S := m.primeFactors.filter fun p : ℕ => (p:ℝ)≤Y
  let T := m.primeFactors \ S
  let k (p : ℕ) := m.factorization p
  let f (p : ℕ) := log ((k p:ℝ)+1)
  let g (p : ℕ) := (k p:ℝ)*log p
  have gsum : ∑ p∈m.primeFactors,g p ≤ 2*B N := by
    have cast : (m:ℝ)=∏ p∈m.primeFactors,(p:ℝ)^(k p) := by exact_mod_cast Nat.prod_primeFactors_pow_factorization mp.ne'
    have eq : log (m:ℝ)=∑ p∈m.primeFactors,g p := by
      conv_lhs => rw [cast]
      rw [log_prod (s:=m.primeFactors) (f:=fun p : ℕ => (p:ℝ)^(k p)) (fun p hp => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos : (0:ℝ)<p) _).ne')]
      simp only [g,log_pow]
    rw [←eq]
    have e := log_le_log (by exact_mod_cast mp : 0<(m:ℝ)) (by exact_mod_cast mN : (m:ℝ)≤(N:ℝ)^2)
    simpa [log_pow,B] using e
  have gn (p : ℕ) (hp : p∈m.primeFactors) : 0≤g p := mul_nonneg (Nat.cast_nonneg _) (log_nonneg
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  have l2 : 1/2≤log (2:ℝ) := by linarith [Real.log_two_gt_d9]
  have smallp (p : ℕ) (hp : p∈S) : f p≤2*W N := by
    have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have lp : log 2≤log (p:ℝ) := log_le_log (by norm_num) (by exact_mod_cast pr.two_le)
    have bound := (single_le_sum gn (mem_filter.mp hp).1).trans gsum
    have kk := mul_le_mul_of_nonneg_left (l2.trans lp) (Nat.cast_nonneg (k p) : (0:ℝ)≤k p)
    change (k p:ℝ)*log p≤2*B N at bound
    have pwr : (k p:ℝ)+1≤(B N)^2 := by nlinarith [sq_nonneg (B N-5)]
    have est := log_le_log (by positivity : 0<(k p:ℝ)+1) pwr
    simpa [f,log_pow,W] using est
  have largep (p : ℕ) (hp : p∈T) : f p*W N≤(4/5:ℝ)*g p := by
    obtain ⟨pm,ns⟩ := mem_sdiff.mp hp
    have yp : Y < (p:ℝ) := lt_of_not_ge (fun le => ns (mem_filter.mpr ⟨pm,le⟩))
    have lp := log_lt_log (rpow_pos_of_pos bp (9/10:ℝ)) yp
    rw [log_rpow bp] at lp
    change (9/10:ℝ)*W N < log p at lp
    have ke : k p+1≤2^k p := Nat.lt_two_pow_self
    have le := log_le_log (by positivity : 0<(k p:ℝ)+1) (by exact_mod_cast ke : (k p:ℝ)+1≤(2:ℝ)^k p)
    rw [log_pow] at le
    have l2' : log 2≤(7/10:ℝ) := by linarith [Real.log_two_lt_d9]
    have c := mul_le_mul_of_nonneg_left l2' (Nat.cast_nonneg (k p) : (0:ℝ)≤k p)
    have d := mul_le_mul_of_nonneg_left lp.le (Nat.cast_nonneg (k p) : (0:ℝ)≤k p)
    have e := mul_le_mul_of_nonneg_right (le.trans c) wp.le
    dsimp [f,g]
    nlinarith only [d,e,mul_nonneg (Nat.cast_nonneg (k p) : (0:ℝ)≤k p) wp.le]
  have sc : (S.card:ℝ) ≤ Y := by
    have sub : S⊆Icc 1 ⌊Y⌋₊ := by
      intro p hp
      obtain ⟨pm,le⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors pm).one_le,Nat.le_floor le⟩
    have e : S.card≤⌊Y⌋₊ := by simpa using card_le_card sub
    exact (show (S.card:ℝ)≤⌊Y⌋₊ by exact_mod_cast e).trans (Nat.floor_le (rpow_pos_of_pos bp _).le)
  have upperS : (∑ p∈S, f p)*W N ≤ (1/5:ℝ)*B N := by
    have h := sum_le_sum smallp
    simp only [sum_const,nsmul_eq_mul] at h
    have m := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right sc (by positivity))) wp.le
    change (log (B N))^(2:ℝ)/(B N)^(1/10:ℝ)<1/10 at small
    rw [rpow_two,div_lt_iff₀ (rpow_pos_of_pos bp _)] at small
    change W N^2<_ at small
    have rc := mul_lt_mul_of_pos_right small (rpow_pos_of_pos bp (9/10:ℝ))
    have eq : (B N)^(1/10:ℝ)*Y=B N := by rw [←rpow_add bp]; norm_num
    change W N^2*Y < 1/10*(B N)^(1/10:ℝ)*Y at rc
    rw [mul_assoc,eq] at rc
    nlinarith only [rc,m]
  have upperT : (∑ p∈T,f p)*W N≤(4/5:ℝ)*(2*B N) := by
    rw [sum_mul]
    apply (sum_le_sum largep).trans
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset : T⊆m.primeFactors) (fun p hp _ => gn p hp)).trans gsum
  have sp := sum_sdiff (f:=f) (show S⊆m.primeFactors from filter_subset _ _)
  change (∑ p∈T,f p)+(∑ p∈S,f p)=_ at sp
  have coeff : (∑ p∈m.primeFactors, f p) ≤ (9/5:ℝ)*B N/W N := by
    rw [le_div_iff₀ wp,←sp,add_mul]
    linarith
  have card : (m.divisors.card:ℝ)=∏ p∈m.primeFactors, ((k p:ℝ)+1) := by exact_mod_cast Nat.card_divisors mp.ne'
  have e : 0<(m.divisors.card:ℝ) := by rw [card]; positivity
  apply (log_le_iff_le_exp e).mp
  rw [card,log_prod (fun p _ => by positivity)]
  exact coeff
end Wigert299

open Filter Finset Real
open scoped Classical Topology
namespace TinyOverlap299
noncomputable abbrev mass (A : Finset ℕ) := ∑ n ∈ A, (1:ℝ)/n
lemma pp_bound (m : ℕ) (hm : 0 < m) (P : Finset ℕ) (hP : ∀ q ∈ P, IsPrimePow q ∧ q∣m) :
    mass P ≤ 2*mass m.primeFactors := by
  let U := m.primeFactors ×ˢ range m
  let f (p : ℕ×ℕ) := p.1^(p.2+1)
  have sub : P⊆U.image f := by
    intro q hq
    obtain ⟨pp,dvd⟩ := hP q hq
    obtain ⟨p,hp,k,hk,pr,hk0,eq⟩ := (isPrimePow_nat_iff_bounded q).mp pp
    have pd := (dvd_pow_self p hk0.ne').trans (eq ▸ dvd : p^k ∣ m)
    have le := Nat.le_of_dvd hm dvd
    cases k with
    | zero => omega
    | succ j => exact mem_image.mpr ⟨(p,j),mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pd,hm.ne'⟩,
                    mem_range.mpr (by omega)⟩,eq⟩
  calc _ ≤ ∑ q ∈ U.image f, (1:ℝ)/q := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
       _ ≤ ∑ a ∈ U, (1:ℝ)/(f a) := sum_image_le_of_nonneg (fun _ _ => by positivity)
       _ = ∑ p ∈ m.primeFactors, ∑ k ∈ range m, (1:ℝ)/(p:ℝ)^(k+1) := by simp [U,f,sum_product]
       _ ≤ ∑ p ∈ m.primeFactors, 2/(p:ℝ) := sum_le_sum fun p hp =>
          Param299.geom p (Nat.prime_of_mem_primeFactors hp).two_le m
       _ = _ := by simp only [mass,mul_sum]; congr 1; ext; ring
lemma card_le_log {s : ℕ} (hs : 0 < s) :
    (s.primeFactors.card : ℝ) ≤ log s / log 2 := by
  have h1 : 2 ^ s.primeFactors.card ≤ ∏ p ∈ s.primeFactors, p :=
    pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 := Nat.le_of_dvd hs (Nat.prod_primeFactors_dvd s)
  have h3 : ((2 : ℝ) ^ s.primeFactors.card) ≤ s := by exact_mod_cast h1.trans h2
  rw [le_div_iff₀ (log_pos one_lt_two)]
  have := log_le_log (by positivity) h3
  rwa [log_pow] at this
lemma overlap : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m≤N → ∀ P : Finset ℕ,
    (∀ q ∈ P, IsPrimePow q ∧ q∣m) → mass P < (1/500:ℝ)*Param299.w N := by
  obtain ⟨b,hb⟩ := Mass377.realMertens
  have hg := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Param299.wtop
  filter_upwards [(hb.comp Mass377.logTop).eventually_lt_const (show b<b+1 by linarith),
    hg.eventually_lt_const (by norm_num : (0:ℝ)<1/10000),
    Param299.wtop.eventually_gt_atTop (10000*(|b|+1+1/log 2)),
    Mass377.logTop.eventually_gt_atTop 1] with N hprime hratio hw hN
  intro m hm hmN P hP
  let X := log (N:ℝ)
  let Q := m.primeFactors.filter fun p : ℕ => (p:ℝ)≤X
  let R := m.primeFactors \ Q
  have xp : 0<X := by dsimp [X]; linarith
  have p2 : 0<log 2 := log_pos one_lt_two
  have wpos : 0<Param299.w N := by linarith [abs_nonneg b,one_div_pos.mpr p2]
  change Mass377.S X - log (Param299.w N) < b+1 at hprime
  simp only [Function.comp_apply,pow_one,one_mul,add_zero] at hratio
  have small := (div_lt_iff₀ wpos).mp hratio
  have sub : Q ⊆ Nat.primesLE ⌊X⌋₊ := by
    intro p hp
    obtain ⟨hp,le⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor le,Nat.prime_of_mem_primeFactors hp⟩
  have lo : mass Q ≤ Mass377.S X := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  have hi : mass R ≤ 1/log 2 := by
    have hh : mass R ≤ (R.card:ℝ)*(1/X) := by
      simpa [mass,nsmul_eq_mul] using sum_le_card_nsmul R (fun p : ℕ => (1:ℝ)/p) (1/X) (by
        intro p hp
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
        exact one_div_le_one_div_of_le xp (le_of_not_ge (fun le => h2 (mem_filter.mpr ⟨h1,le⟩))))
    have size : (R.card:ℝ)≤ m.primeFactors.card := by exact_mod_cast card_le_card (sdiff_subset : R⊆m.primeFactors)
    have logle : log (m:ℝ) ≤ X := log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmN)
    have cm := size.trans ((card_le_log hm).trans (div_le_div_of_nonneg_right logle p2.le))
    calc mass R ≤ (R.card:ℝ)*(1/X) := hh
         _ ≤ (X/log 2)*(1/X) := mul_le_mul_of_nonneg_right cm (by positivity)
         _ = _ := by field_simp
  have eq := sum_sdiff (filter_subset (fun p : ℕ => (p:ℝ)≤X) m.primeFactors) (f:=fun p : ℕ => (1:ℝ)/p)
  change mass R + mass Q = mass m.primeFactors at eq
  have pp := pp_bound m hm P hP
  linarith [le_abs_self b]
end TinyOverlap299

open Real Finset
open scoped Classical
namespace Trapped299
lemma product_dvd {n : ℕ} {x y : ℤ} (nz : 0<n)
    (split : ∀ p∈n.primeFactors, let q := p^n.factorization p
      (q:ℤ)∣x ∨ (q:ℤ)∣y) : (n:ℤ)∣x*y := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast,Int.natAbs_mul]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k pr pk
  by_cases zero : k=0
  · simp [zero]
  have pd := (dvd_pow_self p zero).trans pk
  have h := split p (Nat.mem_primeFactors.mpr ⟨pr,pd,nz.ne'⟩)
  have kf := (pr.pow_dvd_iff_le_factorization nz.ne').mp pk
  apply (pow_dvd_pow p kf).trans
  rcases h with hx|hy
  · exact dvd_mul_of_dvd_left (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hx) _
  · exact dvd_mul_of_dvd_right (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hy) _
lemma trapped (V : Finset ℕ) (J : Finset ℤ) {x y : ℤ} {N : ℕ} {C : ℝ} (cp : 0≤C)
    (width : ∀ h∈J,(x-h).natAbs≤N ∧ (y-h).natAbs≤N)
    (divs : ∀ m : ℕ, 0 < m → m≤N^2 → (m.divisors.card:ℝ)≤C)
    (membership : ∀ n∈V, (n:ℤ)∣x*y ∧ ¬(n:ℤ)∣x ∧ ¬(n:ℤ)∣y ∧ ∃ h∈J,(n:ℤ)∣h) :
    (V.card:ℝ)≤J.card*C := by
  let m (h : ℤ) := (x-h).natAbs*(y-h).natAbs
  have sub : V ⊆ J.biUnion (fun h => (m h).divisors) := by
    intro n hn
    obtain ⟨prod,xn,yn,h,hJ,hd⟩ := membership n hn
    have div : (n:ℤ) ∣ (x-h)*(y-h) := by
      rw [show (x-h)*(y-h)=x*y-h*(x+y-h) by ring]
      exact dvd_sub prod (hd.trans (dvd_mul_right _ _))
    have nz : m h≠0 := by
      apply Nat.mul_ne_zero
      · apply Int.natAbs_ne_zero.mpr
        exact sub_ne_zero.mpr (fun e => xn (e ▸ hd))
      · apply Int.natAbs_ne_zero.mpr
        exact sub_ne_zero.mpr (fun e => yn (e ▸ hd))
    exact mem_biUnion.mpr ⟨h,hJ,Nat.mem_divisors.mpr ⟨by simpa only [m,Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr div,nz⟩⟩
  have count := (card_le_card sub).trans card_biUnion_le
  calc _ ≤ ∑ h∈J, ((m h).divisors.card:ℝ) := by exact_mod_cast count
       _ ≤ ∑ _h∈J, C := by
         apply sum_le_sum
         intro h hJ
         by_cases z : m h=0
         · simpa [z] using cp
         exact divs _ (Nat.pos_of_ne_zero z) (by simpa [m,pow_two] using Nat.mul_le_mul (width h hJ).1 (width h hJ).2)
       _ = _ := by simp
end Trapped299


namespace Bloom298.Setup
noncomputable abbrev w (N : ℕ) := log (log N)
noncomputable abbrev mass (A : Finset ℕ) := ∑ n ∈ A, (1:ℝ)/n
abbrev powers := OMA.FactorMass.powers
noncomputable abbrev I (t K : ℝ) := Icc (⌈t-K/2⌉:ℤ) ⌊t+K/2⌋
def hits (J : Finset ℤ) (n : ℕ) := ∃ x∈J,(n:ℤ)∣x
noncomputable abbrev pix (Q : Finset ℕ) (x : ℤ) := Q.filter fun q : ℕ => (q:ℤ)∣x
lemma power_mem {A : Finset ℕ} {q : ℕ} (h : q ∈ powers A) :
    IsPrimePow q ∧ ∃ n ∈ A, n ≠ 0 ∧ q∣n ∧ Nat.Coprime q (n/q) := by
  obtain ⟨n,hn,hq⟩ := mem_biUnion.mp h
  obtain ⟨dv,pp,cp⟩ := mem_filter.mp hq
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp dv
  exact ⟨pp,n,hn,h0,hd,cp⟩
lemma distance (x y : ℤ) {t K : ℝ} (hx : x∈I t K) (hy : y∈I t K) : |(x:ℝ)-y|≤K := by
  have bounds (j : ℤ) (hj : j∈I t K) : t-K/2≤j ∧ (j:ℝ)≤t+K/2 :=
    ⟨Int.ceil_le.mp (mem_Icc.mp hj).1,Int.le_floor.mp (mem_Icc.mp hj).2⟩
  obtain ⟨xl,xu⟩ := bounds x hx
  obtain ⟨yl,yu⟩ := bounds y hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Bloom298.Setup

namespace FirstForce299
open Bloom298.Setup
lemma qmass : ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ q∈Q, IsPrimePow q ∧ q≤N) → mass Q≤501/500*w N := by
  obtain ⟨b,hb⟩ := Mass377.natMertens
  obtain ⟨C,hC⟩ := Rough299.nonsimple
  filter_upwards [hb.eventually_lt_const (show b<b+1 by linarith),Param299.wtop.eventually_gt_atTop (500*(b+1+C))] with N pr big
  intro Q qQ
  let P := Q.filter Nat.Prime
  have sub : P ⊆ Nat.primesLE N := fun q hq => Nat.mem_primesLE.mpr ⟨(qQ q (mem_filter.mp hq).1).2,(mem_filter.mp hq).2⟩
  have p := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) sub (fun _ _ _ => by positivity)
  have c := hC N (Q \ P) (fun q hq => ⟨(qQ q (mem_sdiff.mp hq).1).1,
    fun pp => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,pp⟩),(qQ q (mem_sdiff.mp hq).1).2⟩)
  have eq := sum_sdiff (f:=fun q : ℕ => (1:ℝ)/q) (show P⊆Q from filter_subset _ _)
  dsimp only [mass,w,Param299.w] at *
  linarith
lemma mono_mass {A B : Finset ℕ} (h : A⊆B) : mass A≤ mass B :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
lemma union_mass (A B : Finset ℕ) : mass (A∪B) ≤ mass A+mass B := by
  have e : mass (A∪B)+mass (A∩B)=mass A+mass B := sum_union_inter
  have pos : 0≤ mass (A∩B) := sum_nonneg (fun _ _ => by positivity)
  linarith
lemma biMass {α : Type*} (s : Finset α) (f : α→Finset ℕ) :
    mass (s.biUnion f) ≤ ∑ a∈s,mass (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert a s ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (union_mass _ _).trans (add_le_add_right ih _)
lemma pair_overlap : ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ), (∀ q∈Q, IsPrimePow q) →
    ∀ x y : ℤ, x≠y → |(x:ℝ)-y|≤N → mass (pix Q x ∩ pix Q y)<w N/500 := by
  filter_upwards [TinyOverlap299.overlap] with N ov
  intro Q qQ x y ne dist
  have nz : 0<(x-y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
  have le : (x-y).natAbs≤N := by exact_mod_cast (show ((x-y).natAbs:ℝ)≤N by simpa using dist)
  have e := ov (x-y).natAbs nz le (pix Q x∩pix Q y) (by
    intro q hq
    obtain ⟨a,b⟩ := mem_inter.mp hq
    have dvd := dvd_sub (mem_filter.mp a).2 (mem_filter.mp b).2
    exact ⟨qQ q (mem_filter.mp a).1,by simpa using (Int.natAbs_dvd_natAbs.mpr dvd)⟩)
  change mass _ < (1/500:ℝ)*w N at e
  linarith
lemma two_heavy {Q : Finset ℕ} {W : ℝ} {f : ℤ→Finset ℕ} (wp : 0<W)
    (J : Finset ℤ) (cap : mass Q≤501/500*W) (sub : ∀ z, f z⊆Q)
    (overlapBound : ∀ x∈J, ∀ y∈J, x≠y → mass (f x∩f y) < W/500)
    {x y : ℤ} (xJ : x∈J) (yJ : y∈J) (xy : x≠y)
    (xh : 35/100*W≤ mass (f x)) (yh : 35/100*W≤ mass (f y)) :
    mass (f x)≤2/3*W ∧ mass (f y)≤2/3*W ∧
      ∀ z∈J, 35/100*W≤ mass (f z) → z=x ∨ z=y := by
  have ux := mono_mass (union_subset (sub x) (sub y))
  have e : mass (f x∪f y)+mass (f x∩f y)=mass (f x)+mass (f y) := sum_union_inter
  have ov := overlapBound x xJ y yJ xy
  refine ⟨by linarith,by linarith,?_⟩
  intro z zJ zh
  by_contra! both
  have a := overlapBound z zJ x xJ both.1
  have b := overlapBound z zJ y yJ both.2
  have e2 : mass (f z ∪ (f x∪f y))+mass (f z ∩ (f x∪f y))=mass (f z)+mass (f x∪f y) := sum_union_inter
  have t := mono_mass (union_subset (sub z) (union_subset (sub x) (sub y)))
  rw [inter_union_distrib_left] at e2
  linarith [union_mass (f z∩f x) (f z∩f y)]
lemma card_interval {t K : ℝ} (hK : 1≤K) : ((I t K).card:ℝ)≤2*K := by
  have ne : ⌈t-K/2⌉ ≤ ⌊t+K/2⌋ := by
    apply Int.le_floor.mpr
    linarith [Int.ceil_lt_add_one (t-K/2)]
  rw [I,Int.card_Icc]
  have p : 0≤⌊t+K/2⌋+1-⌈t-K/2⌉ := by omega
  rw [←Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg p]
  push_cast
  linarith [Int.le_ceil (t-K/2),Int.floor_le (t+K/2)]
end FirstForce299

open Finset

namespace Croot

/-- The sum of reciprocals of a finite set of natural numbers, as a rational number. -/
def recipSum (S : Finset ℕ) : ℚ := ∑ n ∈ S, (1 : ℚ) / n

lemma recipSum_mono {S T : Finset ℕ} (h : S ⊆ T) : recipSum S ≤ recipSum T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

/-- `n` is `y`-prime-power-smooth: every prime power `p ^ v_p(n)` with `p ∣ n` is `≤ y`. -/
def PPSmooth (y n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ y

/-- A `y`-pp-smooth positive integer divides `lcm(1, …, y)`. -/
lemma PPSmooth.dvd_lcmUpto {y n : ℕ} (h : PPSmooth y n) (hn : n ≠ 0) :
    n ∣ Nat.lcmUpto y := by
  rw [← Nat.factorization_le_iff_dvd hn (Nat.lcmUpto_ne_zero y)]
  intro p
  by_cases hp : p ∈ n.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_lcmUpto y hpp]
    exact Nat.le_log_of_pow_le hpp.one_lt (h p hp)
  · have : n.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    simp [this]

end Croot
section
/-
# Finite Fourier analysis for subset sums of unit fractions

`eC t = exp (2 π i t)`.  For a finite set `Y` of positive integers dividing `P` and a rational
`x` with `x P ∈ ℤ`, summing `e(-h x) ∏_{m∈Y} (1 + e(h/m))` over any `P` consecutive integers `h`
counts (times `P`) the subsets `Z ⊆ Y` with `∑_{m∈Z} 1/m - x ∈ ℤ`.  We also record the
elementary estimates on the individual terms used in Croot's Proposition 2.
-/

namespace Croot

open Real Complex Finset

/-- `e(t) = exp(2 π i t)`. -/
noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/- ### Basic properties of `eC` -/

lemma eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_zero : eC 0 = 1 := by
  simp [eC]

lemma eC_eq_one_iff (t : ℝ) : eC t = 1 ↔ ∃ n : ℤ, t = n := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h3 : (t : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hn]
      ring
    exact_mod_cast h3
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

lemma eC_intCast (n : ℤ) : eC n = 1 := (eC_eq_one_iff _).2 ⟨n, rfl⟩

lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  have : (2 * (π : ℂ) * I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma eC_re (t : ℝ) : (eC t).re = Real.cos (2 * π * t) := by
  unfold eC
  have : (2 * (π : ℂ) * I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma eC_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eC (∑ i ∈ s, f i) = ∏ i ∈ s, eC (f i) := by
  unfold eC
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

lemma eC_nat_mul (n : ℕ) (t : ℝ) : eC (n * t) = eC t ^ n := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `1 + e(θ) = e(θ/2) · 2 cos(π θ)`. -/
lemma one_add_eC (θ : ℝ) :
    1 + eC θ = eC (θ / 2) * ((2 * Real.cos (π * θ) : ℝ) : ℂ) := by
  have h1 : ((2 * Real.cos (π * θ) : ℝ) : ℂ) =
      Complex.exp (((π * θ : ℝ) : ℂ) * I) + Complex.exp (-((π * θ : ℝ) : ℂ) * I) := by
    rw [← Complex.two_cos]
    push_cast
    rfl
  rw [h1, mul_add]
  unfold eC
  rw [← Complex.exp_add, ← Complex.exp_add]
  have e1 : 2 * (π : ℂ) * I * ((θ / 2 : ℝ) : ℂ) + ((π * θ : ℝ) : ℂ) * I = 2 * π * I * θ := by
    push_cast
    ring
  have e2 : 2 * (π : ℂ) * I * ((θ / 2 : ℝ) : ℂ) + -((π * θ : ℝ) : ℂ) * I = 0 := by
    push_cast
    ring
  rw [e1, e2, Complex.exp_zero, add_comm]

lemma norm_one_add_eC (θ : ℝ) : ‖1 + eC θ‖ = 2 * |Real.cos (π * θ)| := by
  rw [one_add_eC, norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_two]

lemma norm_one_add_eC_le_two (θ : ℝ) : ‖1 + eC θ‖ ≤ 2 := by
  calc ‖1 + eC θ‖ ≤ ‖(1 : ℂ)‖ + ‖eC θ‖ := norm_add_le _ _
    _ = 2 := by rw [norm_one, norm_eC]; norm_num

/-- `cos (π u) ≤ 1 - 4 u²` for `0 ≤ u ≤ 1/2`: Taylor bound for `u ≤ 3/10`, and
`cos (π u) = sin (π (1/2 - u)) ≤ π (1/2 - u)` for `u ≥ 3/10`. -/
lemma cos_pi_mul_le (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    Real.cos (π * u) ≤ 1 - 4 * u ^ 2 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  rcases le_or_gt u (3 / 10) with hu | hu
  · have hpu : 0 ≤ π * u := by positivity
    have hx : |π * u| ≤ 1 := by
      rw [abs_of_nonneg hpu]
      nlinarith
    have hb := Real.cos_bound hx
    rw [abs_of_nonneg hpu] at hb
    have hb' := (abs_le.mp hb).2
    have hp2 : 9.85 ≤ π ^ 2 := by nlinarith
    have hp2' : π ^ 2 ≤ 9.93 := by nlinarith
    have hu2 : u ^ 2 ≤ 9 / 100 := by nlinarith
    have hu2' : 0 ≤ u ^ 2 := by positivity
    have hq1 : (u ^ 2) ^ 2 ≤ 9 / 100 * u ^ 2 := by nlinarith
    have hq2 : (π ^ 2) ^ 2 ≤ 9.93 ^ 2 := by nlinarith
    have h4 : (π * u) ^ 4 ≤ 9.93 ^ 2 * (9 / 100 * u ^ 2) := by
      have : (π * u) ^ 4 = (π ^ 2) ^ 2 * (u ^ 2) ^ 2 := by ring
      rw [this]
      exact mul_le_mul hq2 hq1 (by positivity) (by positivity)
    have h5 : 9.85 * u ^ 2 ≤ (π * u) ^ 2 := by
      have : (π * u) ^ 2 = π ^ 2 * u ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hp2 hu2'
    nlinarith
  · have hc : Real.cos (π * u) = Real.sin (π / 2 - π * u) := (Real.sin_pi_div_two_sub _).symm
    rw [hc]
    have hs := Real.sin_le (by nlinarith : 0 ≤ π / 2 - π * u)
    have hm : 0 ≤ (1 / 2 - u) * (2 + 4 * u - π) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- If `θ` is at distance `≥ δ` from every integer, then `‖1 + e(θ)‖ ≤ 2 (1 - 4 δ²)`. -/
lemma norm_one_add_eC_le_of_far (θ δ : ℝ) (hδ : 0 ≤ δ) (hfar : ∀ j : ℤ, δ ≤ |θ - j|) :
    ‖1 + eC θ‖ ≤ 2 * (1 - 4 * δ ^ 2) := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, |θ - j| ≤ 1 / 2 := ⟨round θ, abs_sub_round θ⟩
  have hδd : δ ≤ |θ - j| := hfar j
  have heq : eC θ = eC (θ - j) := by
    conv_lhs => rw [show θ = (θ - j) + (j : ℝ) by ring]
    rw [eC_add, eC_intCast, mul_one]
  rw [heq, norm_one_add_eC]
  have hcos : |Real.cos (π * (θ - j))| = Real.cos (π * |θ - j|) := by
    rw [← Real.cos_abs (π * (θ - j)), abs_mul, abs_of_pos Real.pi_pos]
    apply abs_of_nonneg
    have hle : π * |θ - j| ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
    have hge : 0 ≤ π * |θ - j| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.pi_pos]
  rw [hcos]
  have hc := cos_pi_mul_le |θ - j| (abs_nonneg _) hj
  have hsq : δ * δ ≤ |θ - j| * |θ - j| := mul_le_mul hδd hδd hδ (abs_nonneg _)
  nlinarith

/- ### Integrality and the window sum -/

lemma recipSum_mul_natCast_int (Z : Finset ℕ) (P : ℕ) (hZ : ∀ m ∈ Z, m ∣ P) :
    ∃ z : ℤ, recipSum Z * P = z := by
  refine ⟨∑ m ∈ Z, ((P / m : ℕ) : ℤ), ?_⟩
  rw [recipSum, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Int.cast_natCast, Nat.cast_div_charZero (hZ m hm)]
  ring

open scoped Classical in
/-- A complete geometric sum over a window of `P` consecutive integers. -/
lemma sum_Ico_eC (r : ℝ) (P : ℕ) (hr : eC (P * r) = 1) (h₀ : ℤ) :
    ∑ h ∈ Finset.Ico h₀ (h₀ + P), eC ((h : ℝ) * r) =
      if ∃ k : ℤ, r = k then (P : ℂ) else 0 := by
  have hre : ∑ h ∈ Finset.Ico h₀ (h₀ + P), eC ((h : ℝ) * r) =
      ∑ k ∈ Finset.range P, eC ((h₀ : ℝ) * r) * eC r ^ k := by
    refine Finset.sum_nbij' (fun h => (h - h₀).toNat) (fun k => h₀ + k) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_Ico, Finset.mem_range] at hh ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      omega
    · intro h hh
      simp only [Finset.mem_Ico] at hh ⊢
      omega
    · intro k _
      omega
    · intro h hh
      simp only [Finset.mem_Ico] at hh
      rw [← eC_nat_mul, ← eC_add]
      congr 1
      have h1 : (((h - h₀).toNat : ℕ) : ℝ) = (h : ℝ) - h₀ := by
        have : (((h - h₀).toNat : ℕ) : ℤ) = h - h₀ := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [h1]
      ring
  rw [hre, ← Finset.mul_sum]
  split_ifs with hk
  · obtain ⟨k, rfl⟩ := hk
    have e1 : eC (k : ℝ) = 1 := eC_intCast k
    have e2 : eC ((h₀ : ℝ) * k) = 1 := by
      rw [show ((h₀ : ℝ) * k) = ((h₀ * k : ℤ) : ℝ) by push_cast; ring]
      exact eC_intCast _
    simp [e1, e2]
  · have hne : eC r ≠ 1 := fun h1 => hk ((eC_eq_one_iff r).1 h1)
    rw [geom_sum_eq hne, ← eC_nat_mul, hr]
    simp

-- `hP` is part of the fixed statement but not needed (for `P = 0` both sides vanish).
open scoped Classical in
/-- The counting identity, over any window of `P` consecutive integers. -/
theorem fourier_count (Y : Finset ℕ) (P : ℕ) (hP : 0 < P) (hY : ∀ m ∈ Y, 0 < m ∧ m ∣ P)
    (x : ℚ) (hx : ∃ z : ℤ, x * P = z) (h₀ : ℤ) :
    ∑ h ∈ Finset.Ico h₀ (h₀ + P), eC (-((h : ℝ) * (x : ℝ))) * ∏ m ∈ Y, (1 + eC ((h : ℝ) / m)) =
      (P : ℂ) * ((Y.powerset.filter (fun Z => ∃ k : ℤ, recipSum Z - x = k)).card : ℂ) := by
  -- expand the product over subsets and combine the exponentials
  have key : ∀ h : ℤ, eC (-((h : ℝ) * (x : ℝ))) * ∏ m ∈ Y, (1 + eC ((h : ℝ) / m)) =
      ∑ Z ∈ Y.powerset, eC ((h : ℝ) * ((recipSum Z - x : ℚ) : ℝ)) := by
    intro h
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← eC_sum, ← eC_add]
    congr 1
    simp only [recipSum, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_one_div]
    ring
  rw [Finset.sum_congr rfl fun h _ => key h, Finset.sum_comm, Finset.natCast_card_filter,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  -- for each subset `Z`, `(recipSum Z - x) * P` is an integer
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := recipSum_mul_natCast_int Z P
    (fun m hm => (hY m (Finset.mem_powerset.1 hZ hm)).2)
  have hq : (recipSum Z - x) * P = ((w - z : ℤ) : ℚ) := by
    rw [sub_mul, hw, hz, Int.cast_sub]
  have hr' : (P : ℝ) * ((recipSum Z - x : ℚ) : ℝ) = ((w - z : ℤ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    push_cast at this ⊢
    linarith
  have hr : eC ((P : ℝ) * ((recipSum Z - x : ℚ) : ℝ)) = 1 := by
    rw [hr']
    exact eC_intCast _
  rw [sum_Ico_eC _ P hr h₀]
  have hiff : (∃ k : ℤ, ((recipSum Z - x : ℚ) : ℝ) = k) ↔ (∃ k : ℤ, recipSum Z - x = k) := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by exact_mod_cast hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk]; push_cast; rfl⟩
  by_cases hc : ∃ k : ℤ, recipSum Z - x = k
  · rw [if_pos (hiff.2 hc), if_pos hc, mul_one]
  · rw [if_neg (fun h' => hc (hiff.1 h')), if_neg hc, mul_zero]

/-- The `h = 0` term. -/
theorem term_zero (Y : Finset ℕ) (x : ℚ) :
    eC (-(((0 : ℤ) : ℝ) * (x : ℝ))) * ∏ m ∈ Y, (1 + eC (((0 : ℤ) : ℝ) / m)) = (2 : ℂ) ^ Y.card := by
  simp only [Int.cast_zero, zero_mul, neg_zero, zero_div, eC_zero, one_mul, Finset.prod_const]
  norm_num

/-- Terms with small `|h|` have nonnegative real part. -/
theorem re_term_nonneg (Y : Finset ℕ) (x : ℚ) (h : ℤ)
    (hY : ∀ m ∈ Y, 0 < m ∧ 2 * |(h : ℝ)| ≤ m)
    (hsmall : |(h : ℝ) * ((recipSum Y : ℝ) / 2 - (x : ℝ))| ≤ 1 / 4) :
    0 ≤ (eC (-((h : ℝ) * (x : ℝ))) * ∏ m ∈ Y, (1 + eC ((h : ℝ) / m))).re := by
  -- the term is `e(h (recipSum Y / 2 - x)) * ∏ 2 cos (π h / m)`
  simp_rw [one_add_eC]
  rw [Finset.prod_mul_distrib, ← eC_sum, ← mul_assoc, ← eC_add, ← Complex.ofReal_prod,
    Complex.re_mul_ofReal]
  apply mul_nonneg
  · rw [eC_re]
    have hsum : ∑ m ∈ Y, (h : ℝ) / m / 2 = (h : ℝ) * (∑ m ∈ Y, (1 : ℝ) / m) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hrs : ((recipSum Y : ℚ) : ℝ) = ∑ m ∈ Y, (1 : ℝ) / m := by
      simp only [recipSum, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have hphi : -((h : ℝ) * (x : ℝ)) + ∑ m ∈ Y, (h : ℝ) / m / 2 =
        (h : ℝ) * ((recipSum Y : ℝ) / 2 - (x : ℝ)) := by
      rw [hsum, hrs]
      ring
    rw [hphi]
    obtain ⟨h1, h2⟩ := abs_le.mp hsmall
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]
  · apply Finset.prod_nonneg
    intro m hm
    obtain ⟨hm0, hm1⟩ := hY m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have habs : |(h : ℝ) / m| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hm', div_le_iff₀ hm']
      linarith
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    apply mul_nonneg (by norm_num)
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]

/-- Norm bound: factors with `h/m` at distance `≥ δ` from every integer save `1 - 4 δ²`. -/
theorem norm_term_le (Y J : Finset ℕ) (hJ : J ⊆ Y) (x : ℚ) (h : ℤ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 2) (hfar : ∀ m ∈ J, ∀ j : ℤ, δ ≤ |(h : ℝ) / m - j|) :
    ‖eC (-((h : ℝ) * (x : ℝ))) * ∏ m ∈ Y, (1 + eC ((h : ℝ) / m))‖ ≤
      2 ^ Y.card * (1 - 4 * δ ^ 2) ^ J.card := by
  rw [norm_mul, norm_eC, one_mul, norm_prod, ← Finset.prod_sdiff hJ]
  have hc : 0 ≤ 1 - 4 * δ ^ 2 := by nlinarith
  have h1 : ∏ m ∈ Y \ J, ‖1 + eC ((h : ℝ) / m)‖ ≤ 2 ^ (Y \ J).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun m _ => norm_one_add_eC_le_two _)
  have h2 : ∏ m ∈ J, ‖1 + eC ((h : ℝ) / m)‖ ≤ (2 * (1 - 4 * δ ^ 2)) ^ J.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun m hm => norm_one_add_eC_le_of_far _ _ hδ (hfar m hm))
  calc (∏ m ∈ Y \ J, ‖1 + eC ((h : ℝ) / m)‖) * ∏ m ∈ J, ‖1 + eC ((h : ℝ) / m)‖
      ≤ 2 ^ (Y \ J).card * (2 * (1 - 4 * δ ^ 2)) ^ J.card :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 2 ^ Y.card * (1 - 4 * δ ^ 2) ^ J.card := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Finset.card_sdiff_add_card_eq_card hJ]

end Croot
end

namespace Croot
open Finset
lemma abs_le_of_mem_window {P : ℕ} {h : ℤ} (hh : h ∈ Finset.Ico (-((P / 2 : ℕ) : ℤ))
    (-((P / 2 : ℕ) : ℤ) + P)) : |(h : ℝ)| ≤ (P : ℝ) / 2 := by
  rw [Finset.mem_Ico] at hh
  obtain ⟨h1, h2⟩ := hh
  have hP2 : ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self P 2
  have hP2' : (P : ℝ) - ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) / 2 + 1 / 2 := by
    have : (P : ℝ) ≤ 2 * ((P / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show P ≤ 2 * (P / 2) + 1 by omega)
    linarith
  have h1' : -((P / 2 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast h1
  have h2' : (h : ℝ) + 1 ≤ -((P / 2 : ℕ) : ℝ) + P := by
    have : h + 1 ≤ -((P / 2 : ℕ) : ℤ) + P := h2
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

lemma zero_mem_window {P : ℕ} (hP : 0 < P) :
    (0 : ℤ) ∈ Finset.Ico (-((P / 2 : ℕ) : ℤ)) (-((P / 2 : ℕ) : ℤ) + P) := by
  rw [Finset.mem_Ico]
  have : P / 2 < P := Nat.div_lt_self hP (by norm_num)
  constructor <;> omega

lemma card_window (P : ℕ) :
    (Finset.Ico (-((P / 2 : ℕ) : ℤ)) (-((P / 2 : ℕ) : ℤ) + P)).card = P := by
  rw [Int.card_Ico]
  simp

end Croot

open Real Finset Filter
open scoped Classical Topology
namespace Circle299
noncomputable abbrev span (P : ℕ) : Finset ℤ := Ico (-((P/2:ℕ):ℤ)) (-((P/2:ℕ):ℤ)+P)
noncomputable abbrev minor (P : ℕ) (K : ℝ) : Finset ℤ := (span P).filter fun h : ℤ => K/2 < |(h:ℝ)|
noncomputable abbrev interval (h : ℤ) (K : ℝ) := Icc (⌈(h:ℝ)-K/2⌉:ℤ) ⌊(h:ℝ)+K/2⌋
noncomputable def miss (A : Finset ℕ) (K : ℝ) (h : ℤ) : Finset ℕ :=
  A.filter fun n : ℕ => ∀ v∈interval h K, ¬(n:ℤ)∣v
noncomputable abbrev damp (A : Finset ℕ) (N : ℕ) (K : ℝ) (h : ℤ) :=
  exp (-((K/N)^2)*(miss A K h).card)
noncomputable abbrev term (A : Finset ℕ) (x : ℚ) (h : ℤ) :=
  Croot.eC (-((h:ℝ)*(x:ℝ))) * ∏ n ∈ A, (1+Croot.eC ((h:ℝ)/n))
lemma bound_term {A : Finset ℕ} {N : ℕ} {K : ℝ} (hN : 0<N) (hK : 0≤K) (hKN : K≤N)
    (hp : ∀ n∈A, 0<n ∧ n≤N) (x : ℚ) (h : ℤ) :
    ‖term A x h‖ ≤ (2:ℝ)^A.card*damp A N K h := by
  have npos : (0:ℝ)<N := by exact_mod_cast hN
  let δ := K/(2*N)
  have dp : 0≤δ := by dsimp [δ]; positivity
  have du : δ≤1/2 := by dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs : miss A K h ⊆ A := filter_subset _ _
  have far (n : ℕ) (hn : n ∈ miss A K h) (j : ℤ) : δ≤|(h:ℝ)/n-j| := by
    have pos : (0:ℝ)<n := by exact_mod_cast (hp n (hs hn)).1
    have nle : (n:ℝ)≤N := by exact_mod_cast (hp n (hs hn)).2
    have hh : K/2 < |(h:ℝ)-(n:ℝ)*j| := by
      by_contra! ne
      obtain ⟨lo,hi⟩ := abs_le.mp ne
      apply (mem_filter.mp hn).2 ((n:ℤ)*j) _ (dvd_mul_right _ _)
      apply mem_Icc.mpr
      constructor
      · apply Int.ceil_le.mpr
        push_cast
        linarith
      · apply Int.le_floor.mpr
        push_cast
        linarith
    rw [div_sub',abs_div,abs_of_pos pos,le_div_iff₀ pos] <;> try positivity
    dsimp [δ]
    have t := mul_le_mul_of_nonneg_left nle dp
    dsimp [δ] at t
    have e : K/(2*(N:ℝ))*N=K/2 := by field_simp
    rw [e] at t
    simpa [mul_comm] using t.trans hh.le
  have est := Croot.norm_term_le A (miss A K h) hs x h δ dp du far
  apply est.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have pos : 0≤1-4*δ^2 := by nlinarith [mul_nonneg dp (sub_nonneg.mpr du),sq_nonneg (δ-1/2)]
  have small : 1-4*δ^2 ≤ exp (-4*δ^2) := by linarith [Real.add_one_le_exp (-4*δ^2)]
  have pe := pow_le_pow_left₀ pos small (miss A K h).card
  rw [←Real.exp_nat_mul] at pe
  have e : 4*δ^2=(K/N)^2 := by dsimp [δ]; ring
  simpa only [damp,←neg_mul,neg_mul_eq_neg_mul, mul_comm (↑(miss A K h).card : ℝ)] using
    (pe.trans_eq (congrArg exp (show ((miss A K h).card:ℝ)*(-4*δ^2) = -((K/N)^2)*(miss A K h).card by rw [←e]; ring)))
lemma extract {A : Finset ℕ} {N d : ℕ} {K M : ℝ} (hN : 0<N) (hd : 0<d)
    (hK : 0≤K) (hKM : K≤M) (hMN : M≤N) (hM : 0<M)
    (ha : ∀ n∈A, 0<n ∧ M≤n ∧ n≤N) (hdP : d∣A.lcm id)
    (hh : (Croot.recipSum A:ℝ)<2/d) (hl : 2/(d:ℝ)-1/M≤Croot.recipSum A)
    (period : ((A.lcm id:ℕ):ℝ) < (2:ℝ)^A.card/2)
    (tail : ∑ h ∈ minor (A.lcm id) K, damp A N K h ≤ 1/2) :
    ∃ S ⊆ A, Croot.recipSum S = 1/d := by
  classical
  let P := A.lcm id
  let x : ℚ := 1/d
  have dr : (0:ℝ)<d := by exact_mod_cast hd
  have dq : 0<(d:ℚ) := by exact_mod_cast hd
  have ar (n : ℕ) (hn : n∈A) : 0<n ∧ n∣P := ⟨(ha n hn).1,dvd_lcm hn⟩
  have pp : 0<P := by
    change 0<A.lcm id
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun n hn => (ha n hn).1.ne')
  have xp : ∃ z : ℤ, x*P=z := by
    obtain ⟨j,hj⟩ := hdP
    refine ⟨j,?_⟩
    change (1/(d:ℚ))*(A.lcm id:ℕ)=_
    rw [hj]
    push_cast
    field_simp
  have count := Croot.fourier_count A P pp ar x xp (-((P/2:ℕ):ℤ))
  let Z := A.powerset.filter fun S => ∃ k : ℤ, Croot.recipSum S-x=k
  have ident : (∑ h ∈ span P, (term A x h).re) = (P:ℝ)*Z.card := by
    have e := congrArg Complex.re count
    simpa [term,span,Z,Complex.re_sum] using e
  have major {h : ℤ} (lo : |(h:ℝ)|≤K/2) : 0≤(term A x h).re := by
    apply Croot.re_term_nonneg
    · intro n hn
      exact ⟨(ha n hn).1, by linarith [(ha n hn).2.1]⟩
    · rw [show (2:ℝ)/d=2*(1/d) by ring] at hh hl
      have xval : (x:ℝ)=1/d := by simp [x]
      rw [xval,abs_mul,abs_of_nonpos (by linarith : (Croot.recipSum A:ℝ)/2-1/d≤0)]
      have h1 : -((Croot.recipSum A:ℝ)/2-1/d) ≤ 1/(2*M) := by
        have eq : 1/(2*M)=(1/M)/2 := by ring
        rw [eq]; linarith
      calc _ ≤ (M/2)*(1/(2*M)) := mul_le_mul (lo.trans (by linarith)) h1 (by linarith) (by positivity)
           _ = _ := by field_simp <;> norm_num
  have zero := Croot.term_zero A x
  have sumlow : (2:ℝ)^A.card/2 ≤ ∑ h ∈ span P, (term A x h).re := by
    let F := minor P K
    let R := span P \ F
    have zR : (0:ℤ)∈R := mem_sdiff.mpr ⟨Croot.zero_mem_window pp,by simp [F,minor,show 0≤K/2 by positivity]⟩
    have main : (2:ℝ)^A.card ≤ ∑ h ∈ R, (term A x h).re := by
      have nn (h : ℤ) (hh : h∈R) : 0≤(term A x h).re := by
        have he := mem_sdiff.mp hh
        exact major (le_of_not_gt (fun hlt => he.2 (mem_filter.mpr ⟨he.1,hlt⟩)))
      have sg := single_le_sum nn zR
      have z : (term A x 0).re=(2:ℝ)^A.card := by rw [show term A x 0=_ from zero]; norm_cast
      simpa only [z] using sg
    have err : -(∑ h ∈ F, (term A x h).re) ≤ (2:ℝ)^A.card/2 := by
      rw [←sum_neg_distrib]
      calc _ ≤ ∑ h ∈ F, (2:ℝ)^A.card*damp A N K h := by
             apply sum_le_sum
             intro h _
             exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
               (bound_term hN hK (hKM.trans hMN) (fun n hn => ⟨(ha n hn).1,(ha n hn).2.2⟩) x h))
           _ ≤ _ := by rw [←mul_sum]; nlinarith [mul_le_mul_of_nonneg_left tail (by positivity : 0≤(2:ℝ)^A.card)]
    have spl := sum_sdiff (f:=fun h => (term A x h).re) (show F⊆span P from filter_subset _ _)
    change (∑ h ∈ R, _)+(∑ h ∈ F, _) = _ at spl
    linarith
  by_contra! none
  have single : Z ⊆ {∅} := by
    intro S hS
    obtain ⟨sm,k,ek⟩ := mem_filter.mp hS
    have sa := mem_powerset.mp sm
    by_contra ne
    have sn : S.Nonempty := nonempty_iff_ne_empty.mpr (by simpa using ne)
    have positive : 0<Croot.recipSum S := sum_pos' (fun n _ => by positivity)
      (sn.imp (fun n hn => ⟨hn,one_div_pos.mpr (by exact_mod_cast (ha n (sa hn)).1)⟩))
    have b := Croot.recipSum_mono sa
    have aq : Croot.recipSum A < 2/(d:ℚ) := by
      apply (Rat.cast_lt (K:=ℝ)).mp
      push_cast
      exact hh
    rw [show (2:ℚ)/d=2*x by dsimp [x]; ring] at aq
    have x1 : x≤1 := by dsimp [x]; rw [div_le_iff₀ dq]; simpa only [one_mul] using (show (1:ℚ)≤d by exact_mod_cast hd)
    have : (k:ℚ)<1 := by linarith
    have : (-1:ℚ)<k := by linarith
    have kz : k=0 := by
      have kl : -1<k := by exact_mod_cast ‹(-1:ℚ)<k›
      have ku : k<1 := by exact_mod_cast ‹(k:ℚ)<1›
      omega
    apply none S sa
    rw [kz,Int.cast_zero] at ek
    exact sub_eq_zero.mp ek
  have card : Z.card≤1 := (card_le_card single).trans_eq (card_singleton _)
  have bound : (P:ℝ)*Z.card≤P := by simpa using mul_le_mul_of_nonneg_left (show (Z.card:ℝ)≤1 by exact_mod_cast card) (by positivity : (0:ℝ)≤P)
  change (P:ℝ)<_ at period
  linarith
end Circle299
namespace Circle299
lemma lcm_est {Y : ℝ} (hy : 0≤Y) {A : Finset ℕ} (ha : 0∉A)
    (smooth : ∀ n∈A, ∀ q : ℕ, IsPrimePow q → q∣n → (q:ℝ)≤Y) :
    log ((A.lcm id:ℕ):ℝ) ≤ 7*Y := by
  have hd : A.lcm id ∣ Nat.lcmUpto ⌊Y⌋₊ := by
    apply Finset.lcm_dvd
    intro n hn
    have nz : n≠0 := by rintro rfl; exact ha hn
    apply Croot.PPSmooth.dvd_lcmUpto _ nz
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have f : 0<n.factorization p := Nat.pos_of_ne_zero (by simpa only [←Finsupp.mem_support_iff,Nat.support_factorization] using hp)
    exact Nat.le_floor (smooth n hn (p^n.factorization p) (pr.isPrimePow.pow f.ne') (Nat.ordProj_dvd n p))
  have ppos : 0<A.lcm id := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun n hn h => ha (by simpa [id] using h ▸ hn))
  have logle := log_le_log (show (0:ℝ)<(A.lcm id:ℕ) by exact_mod_cast ppos)
    (show ((A.lcm id:ℕ):ℝ)≤Nat.lcmUpto ⌊Y⌋₊ by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) hd)
  rw [←Chebyshev.psi_eq_log_lcmUpto] at logle
  have hh := Chebyshev.psi_le_const_mul_self (x:=(⌊Y⌋₊:ℝ)) (by positivity)
  have l4 : log 4≤3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have f := Nat.floor_le hy
  nlinarith only [logle,hh,mul_le_mul_of_nonneg_right l4 (Nat.cast_nonneg ⌊Y⌋₊ : (0:ℝ)≤⌊Y⌋₊),f]
end Circle299

open Bloom298.Setup

noncomputable abbrev width (N : ℕ) : ℝ := (N:ℝ)^(3/4:ℝ)
noncomputable abbrev cutoff (N : ℕ) : ℝ := 1/(10*w N)
noncomputable abbrev misses (θ : ℝ) (N : ℕ) : ℝ := (N:ℝ)^(1-θ)/(w N)^2

def Fits (N n : ℕ) : Prop := N ≤ n ∧ n ≤ N^2 ∧
  (∀ q : ℕ, IsPrimePow q → q ∣ n → q < N) ∧
  (99/100:ℝ)*w N ≤ n.primeFactors.card ∧ (n.primeFactors.card:ℝ) ≤ 2*w N
open Real Finset Filter
open scoped Classical Topology
namespace Rough299
lemma select : ∀ᶠ N : ℕ in atTop,
  ∀ n q : ℕ, Fits N n →
    IsPrimePow q → q∣n → Nat.Coprime q (n/q) → ∃ d∈R N,
    width N < q*(d:ℝ) ∧ q*d∣n ∧ Nat.Coprime (q*d) (n/(q*d)) := by
  filter_upwards [Param299.wtop.eventually_gt_atTop 8,Mass377.logTop.eventually_gt_atTop 0,eventually_gt_atTop 1]
    with N hw hb hn
  intro n q reg qp qn cp
  obtain ⟨nM, nb, smooth, lower, count⟩ := reg
  have nz : 0 < n := by omega
  let m := n/q
  have mpos : 0 < m := Nat.div_pos (Nat.le_of_dvd nz qn) qp.pos
  have eqn : q*m=n := Nat.mul_div_cancel' qn
  let S := m.primeFactors.filter fun p : ℕ => X N < (p:ℝ)^m.factorization p
  let V := m.primeFactors \ S
  let F (p : ℕ) := p^m.factorization p
  let d := ∏ p∈S, F p
  let t := ∏ p∈V, F p
  have prod : d*t=m := by
    rw [mul_comm,show t*d = ∏ p∈m.primeFactors, F p from prod_sdiff (filter_subset _ _)]
    exact (Nat.prod_primeFactors_pow_factorization mpos.ne').symm
  have posprod : 0<d*t := prod.symm ▸ mpos
  have dpos : 0<d := by
    by_contra! he
    rw [show d=0 by omega,zero_mul] at posprod
    omega
  have tpos : 0<t := by
    by_contra! he
    rw [show t=0 by omega,mul_zero] at posprod
    omega
  have ddiv : d∣m := ⟨t,prod.symm⟩
  have mdiv : m∣n := ⟨q,by simpa [mul_comm] using eqn.symm⟩
  have split : Nat.Coprime d t := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro a ha
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp ha).1)).mpr (by rintro rfl; exact (mem_sdiff.mp ha).2 hp)).pow_left _).pow_right _
  have dR : d∈R N := by
    refine mem_filter.mpr ⟨mem_range.mpr (by have h := (Nat.le_of_dvd nz (ddiv.trans mdiv)).trans nb; omega),dpos,?_⟩
    intro p pd
    have pm := Nat.primeFactors_mono ddiv mpos.ne' pd
    have pp := Nat.prime_of_mem_primeFactors pd
    have pds := Nat.dvd_of_mem_primeFactors pd
    have npt := (pp.coprime_iff_not_dvd).mp (split.coprime_dvd_left pds)
    have e : m.factorization p=d.factorization p := by
      rw [←prod,Nat.factorization_mul_apply_of_coprime split,Nat.factorization_eq_zero_of_not_dvd npt,add_zero]
    rw [←e]
    constructor
    · by_contra! fail
      have pv : p∈V := mem_sdiff.mpr ⟨pm,by simpa [S,pm] using fail⟩
      exact npt ((dvd_pow_self _ (Finsupp.mem_support_iff.mp pm)).trans (dvd_prod_of_mem F pv))
    · have no := (pp.coprime_iff_not_dvd).mp (cp.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors pm))
      have eq : n.factorization p = m.factorization p := by
        rw [←eqn,Nat.factorization_mul_apply_of_coprime cp,Nat.factorization_eq_zero_of_not_dvd no,zero_add]
      rw [←eq]
      exact smooth _ (pp.isPrimePow.pow (Finsupp.mem_support_iff.mp (Nat.primeFactors_mono mdiv nz.ne' pm)))
        (Nat.ordProj_dvd n p)
  have nrep : (q*d)*t=n := by rw [mul_assoc,prod,eqn]
  have cop : Nat.Coprime (q*d) t := Nat.Coprime.mul_left (cp.coprime_dvd_right (show t∣m from ⟨d,by rw [mul_comm,prod]⟩)) split
  have divt : n/(q*d)=t := by rw [←nrep,Nat.mul_div_cancel_left _ (Nat.mul_pos qp.pos dpos)]
  refine ⟨d,dR,?_,⟨t,nrep.symm⟩,divt ▸ cop⟩
  have logt : log (t:ℝ) ≤ log N / w N := by
    have vp (p : ℕ) (hp : p∈V) : 0<(F p:ℝ) := by
      dsimp [F]
      positivity [(Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos]
    have val (p : ℕ) (hp : p∈V) : log (F p:ℝ)≤log N/(2*(w N)^2) := by
      have ne := (mem_sdiff.mp hp).2
      have h : (F p:ℝ)≤X N := by
        by_contra! no
        apply ne
        apply mem_filter.mpr
        exact ⟨(mem_sdiff.mp hp).1,by simpa [F] using no⟩
      exact (log_le_log (vp p hp) h).trans_eq (log_exp _)
    have vsub : V⊆n.primeFactors := (sdiff_subset).trans (Nat.primeFactors_mono mdiv nz.ne')
    have card : (V.card:ℝ)≤2*w N := (by exact_mod_cast card_le_card vsub : (V.card:ℝ)≤n.primeFactors.card).trans count
    have eval : log (t:ℝ)=∑ p∈V, log (F p:ℝ) := by
      simp only [t,Nat.cast_prod]
      exact log_prod (fun p hp => (vp p hp).ne')
    rw [eval]
    calc _ ≤ ∑ _p∈V, log N/(2*(w N)^2) := sum_le_sum val
         _ ≤ 2*w N*(log N/(2*(w N)^2)) := by
           simp only [sum_const,nsmul_eq_mul]
           exact mul_le_mul_of_nonneg_right card (by positivity)
         _ = _ := by field_simp <;> ring
  have nr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have tr : (0:ℝ)<t := by exact_mod_cast tpos
  have upper : (t:ℝ)<(N:ℝ)^(1/4:ℝ) := by
    apply (log_lt_log_iff tr (rpow_pos_of_pos nr _)).mp
    rw [log_rpow nr]
    have wp : 0 < w N := by linarith
    have inv : 1/w N < (1/4:ℝ) := (div_lt_iff₀ wp).mpr (by linarith)
    exact logt.trans_lt (by rw [div_eq_mul_one_div, mul_comm (log N)]; exact mul_lt_mul_of_pos_right inv hb)
  have eqr : (q:ℝ)*d*t=n := by exact_mod_cast nrep
  have splitWidth : width N * (N:ℝ)^(1/4:ℝ) = N := by
    rw [width, ← rpow_add nr]
    norm_num
  apply (lt_of_mul_lt_mul_right _ (rpow_pos_of_pos nr (1/4:ℝ)).le)
  rw [splitWidth]
  exact (show (N:ℝ) ≤ n by exact_mod_cast nM).trans_lt
    (eqr ▸ (mul_lt_mul_of_pos_left upper (by exact_mod_cast Nat.mul_pos qp.pos dpos : 0<(q:ℝ)*d)))
end Rough299

open Real Filter Finset
open scoped Classical Topology
namespace Rough299
lemma divisor_sample {N : ℕ} {S : Finset ℕ} (hN : 0<N) (sm : S⊆Icc 1 N) :
    (∑ n∈S,(1:ℝ)/n) ≤ 1+log N := by
  have e := harmonic_floor_le_one_add_log (N:ℝ) (by exact_mod_cast hN)
  rw [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum] at e
  push_cast at e
  simpa [one_div] using (sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹) sm (fun _ _ _ => by positivity)).trans e
theorem result : ∀ᶠ N : ℕ in atTop, ∀ (A : Finset ℕ) (q : ℕ),
    (∀ n ∈ A, Fits N n) → IsPrimePow q →
    (log N)^(-(1/100:ℝ))/2 ≤ ∑ n ∈ Prune299.part A q, (q:ℝ)/n →
    ∃ (D : ℕ) (C : Finset ℕ), width N < D ∧ q ∣ D ∧
    (log N)^(-(1/99:ℝ)) ≤ Bloom298.Setup.mass C ∧
    (∀ m ∈ C, D*m ∈ A ∧ Nat.Coprime m D ∧
      (1-2/99:ℝ)*w N ≤ m.primeFactors.card ∧ (m.primeFactors.card:ℝ) ≤ 2*w N) := by
  classical
  filter_upwards [select,budget,Param299.wtop.eventually_gt_atTop 1000,eventually_gt_atTop 2,
    Mass377.logTop.eventually_gt_atTop 0] with N hsel estimate hw hn hb
  intro A q reg qp mass
  have pos {n : ℕ} (h : n ∈ A) : 0 < n := by have := (reg n h).1; omega
  let J := Prune299.part A q
  let K := width N
  let b := log (N:ℝ)
  let v (d : ℕ) := if (d.primeFactors.card:ℝ)≤w N/110 then b^(-(1/99:ℝ)) else 1+2*b
  let a := b^(-(1/99:ℝ))
  have ap : 0<a := rpow_pos_of_pos hb _
  have qp0 : 0<q := qp.pos
  have haveD {n : ℕ} (hn : n∈J) :=
    hsel n q (reg n (mem_filter.mp hn).1) qp (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2
  let f (n : ℕ) := if hn : n∈J then (haveD hn).choose else 1
  have spec {n : ℕ} (hn : n∈J) : f n∈R N ∧ K<q*(f n:ℝ) ∧ q*f n∣n ∧ Nat.Coprime (q*f n) (n/(q*f n)) := by
    simpa [f,hn,K] using (haveD hn).choose_spec
  let F (d : ℕ) := J.filter fun n => f n=d
  let C (d : ℕ) := (F d).image (fun n => n/(q*d))
  let m (S : Finset ℕ) := ∑ n∈S,(1:ℝ)/n
  have Dspec {d n : ℕ} (hn : n∈F d) : n∈A ∧ K<q*(d:ℝ) ∧ q*d∣n ∧ Nat.Coprime (q*d) (n/(q*d)) := by
    obtain ⟨j,e⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp j).1,e ▸ (spec j).2⟩
  have factor {d n : ℕ} (hn : n∈F d) : q*d*(n/(q*d))=n := Nat.mul_div_cancel' (Dspec hn).2.2.1
  have fiber (d : ℕ) (hd : d∈R N) : m (C d)/d=∑ n∈F d,(q:ℝ)/n := by
    have dp := (mem_filter.mp hd).2.1
    dsimp only [m,C]
    rw [sum_image,sum_div]
    · apply sum_congr rfl
      intro n hn
      have pos : 0<n := by exact pos (Dspec hn).1
      have rn : (0:ℝ)<n := by exact_mod_cast pos
      have rd : (0:ℝ)<d := by exact_mod_cast dp
      have rm : (0:ℝ)<(n/(q*d):ℕ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd pos (Dspec hn).2.2.1) (Nat.mul_pos qp0 dp)
      have re : (q:ℝ)*d*(n/(q*d):ℕ)=n := by exact_mod_cast factor hn
      field_simp
      linarith
    · intro n h m hm eq
      exact (factor h).symm.trans ((congrArg (q*d*·) eq).trans (factor hm))
  have total := sum_fiberwise_of_maps_to (s:=J) (t:=R N) (g:=f) (fun n hn => (spec hn).1) (fun n => (q:ℝ)/n)
  have win : ∃ d∈R N, v d < m (C d) := by
    by_contra! fail
    have le := sum_le_sum (s:=R N) (fun d hd => div_le_div_of_nonneg_right (fail d hd) (Nat.cast_nonneg d : (0:ℝ)≤d))
    change ∑ d∈R N, v d / d < b^(-(1/100:ℝ))/2 at estimate
    change b^(-(1/100:ℝ))/2≤∑ n∈J,(q:ℝ)/n at mass
    have eq : ∑ d∈R N, m (C d)/d = ∑ n∈J,(q:ℝ)/n := (sum_congr rfl fiber).trans total
    linarith
  obtain ⟨d,hd,win⟩ := win
  have dp := (mem_filter.mp hd).2.1
  have hbnd : C d ⊆ Icc 1 (N^2) := by
    intro s hs
    obtain ⟨n,h,rfl⟩ := mem_image.mp hs
    have pos : 0<n := by exact pos (Dspec h).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos (Dspec h).2.2.1) (Nat.mul_pos qp0 dp),
      (Nat.div_le_self _ _).trans (reg n (Dspec h).1).2.1⟩
  have low : (d.primeFactors.card:ℝ)≤w N/110 := by
    by_contra no
    have estimate := divisor_sample (pow_pos (show 0<N by omega) 2) hbnd
    rw [Nat.cast_pow, log_pow] at estimate
    have h : m (C d) ≤ 1+2*b := by simpa only [Nat.cast_ofNat] using estimate
    exact (not_lt_of_ge h) (by simpa only [v,if_neg no] using win)
  change (if _ then _ else _) < m (C d) at win
  rw [if_pos low] at win
  have non : (F d).Nonempty := by
    by_contra! empty
    have e : C d=∅ := by simp [C,empty]
    rw [e] at win
    change a < ∑ n∈(∅:Finset ℕ), (1:ℝ)/n at win
    simp at win
    linarith
  obtain ⟨n,hnF⟩ := non
  refine ⟨q*d,C d,by change K < ((q*d:ℕ):ℝ); rw [Nat.cast_mul]; exact (Dspec hnF).2.1,dvd_mul_right _ _,win.le,?_⟩
  intro s hs
  obtain ⟨n,h,rfl⟩ := mem_image.mp hs
  have e := factor h
  have data := Dspec h
  refine ⟨by rw [e]; exact data.1,data.2.2.2.symm,?_,?_⟩
  · let s := n/(q*d)
    have spos : 0<s := (mem_Icc.mp (hbnd (mem_image.mpr ⟨n,h,rfl⟩))).1
    have qc : q.primeFactors.card=1 := by
      obtain ⟨p,k,pr,pk,eq⟩ := (isPrimePow_nat_iff q).mp qp
      rw [←eq,Nat.primeFactors_prime_pow (by omega) pr,card_singleton]
    have card : n.primeFactors.card ≤ 1+d.primeFactors.card+s.primeFactors.card := by
      rw [←e,Nat.primeFactors_mul (Nat.mul_pos qp0 dp).ne' spos.ne']
      have ab := card_union_le (q*d).primeFactors s.primeFactors
      have first := card_union_le q.primeFactors d.primeFactors
      rw [Nat.primeFactors_mul qp0.ne' dp.ne'] at ab ⊢
      omega
    have realc : (n.primeFactors.card:ℝ) ≤ 1+d.primeFactors.card+s.primeFactors.card := by exact_mod_cast card
    have lower := (reg n data.1).2.2.2.1
    change 99/100*w N ≤ n.primeFactors.card at lower
    change (1-2/99)*w N ≤ s.primeFactors.card
    change 1000<w N at hw
    linarith
  · have sub := Nat.primeFactors_mono (show n/(q*d)∣n from ⟨_,e.symm.trans (Nat.mul_comm _ _)⟩) (pos data.1).ne'
    exact (show ((n/(q*d)).primeFactors.card:ℝ) ≤ n.primeFactors.card by exact_mod_cast card_le_card sub).trans (reg n data.1).2.2.2.2
end Rough299

namespace Selection

open FirstForce299

noncomputable abbrev primePowers (N : ℕ) : Finset ℕ := (range N).filter IsPrimePow

def Smooth (θ : ℝ) (N n : ℕ) : Prop :=
  ∀ q : ℕ, IsPrimePow q → q ∣ n → (q:ℝ) ≤ (N:ℝ)^θ

def admissible (θ : ℝ) (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ n ∈ A, Fits N n ∧ Smooth θ N n

def balanced (N : ℕ) (A : Finset ℕ) : Prop :=
  Prune299.stable (primePowers N) A (cutoff N)

noncomputable abbrev missing (A : Finset ℕ) (J : Finset ℤ) : Finset ℕ :=
  A.filter fun n => ¬ hits J n

def clustered (θ : ℝ) (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ t : ℝ, ((missing A (I t (width N))).card:ℝ) < misses θ N →
    ∃ x ∈ I t (width N), ∀ n ∈ A, (n:ℤ) ∣ x

lemma primePowers_mem {N : ℕ} {A : Finset ℕ} (fit : ∀ n ∈ A, Fits N n)
    {q : ℕ} (hq : q ∈ powers A) : q ∈ primePowers N := by
  obtain ⟨hq, n, hn, _, hd, _⟩ := power_mem hq
  exact mem_filter.mpr ⟨mem_range.mpr ((fit n hn).2.2.1 q hq hd), hq⟩

lemma powers_mono {A B : Finset ℕ} (h : A ⊆ B) : powers A ⊆ powers B := by
  intro q hq
  obtain ⟨n, hn, he⟩ := mem_biUnion.mp hq
  exact mem_biUnion.mpr ⟨n, h hn, he⟩

lemma powers_dvd {A : Finset ℕ} {x : ℤ} (hx : ∀ n ∈ A, (n:ℤ) ∣ x) :
    ∀ q ∈ powers A, (q:ℤ) ∣ x := by
  intro q hq
  obtain ⟨_, n, hn, _, hd, _⟩ := power_mem hq
  exact (show (q:ℤ) ∣ (n:ℤ) by exact_mod_cast hd).trans (hx n hn)

lemma dvd_of_powers {A : Finset ℕ} {n : ℕ} (hn : n ∈ A) (nz : 0 < n) {x y : ℤ}
    (h : ∀ q ∈ powers A, (q:ℤ) ∣ x ∨ (q:ℤ) ∣ y) : (n:ℤ) ∣ x*y := by
  apply Trapped299.product_dvd nz
  intro p hp
  apply h
  exact OMA.FactorMass.subset_powers hn nz.ne' (mem_image.mpr ⟨p,hp,rfl⟩)

lemma all_dvd {A : Finset ℕ} (pos : ∀ n ∈ A, 0 < n) {x : ℤ}
    (h : ∀ q ∈ powers A, (q:ℤ) ∣ x) : ∀ n ∈ A, (n:ℤ) ∣ x := by
  intro n hn
  simpa using dvd_of_powers hn (pos n hn) (y := 1) (fun q hq => Or.inl (h q hq))

lemma reciprocal_card {N : ℕ} (hN : 0 < N) {A : Finset ℕ} (lo : ∀ n ∈ A, N ≤ n) :
    mass A ≤ A.card / (N:ℝ) := by
  calc
    _ ≤ ∑ _n ∈ A, (1:ℝ)/N := sum_le_sum fun n hn =>
      one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast lo n hn)
    _ = _ := by simp [div_eq_mul_inv]

lemma part_scaled (q : ℕ) (A : Finset ℕ) :
    (∑ n ∈ Prune299.part A q, (q:ℝ)/n) = q * mass (Prune299.part A q) := by
  rw [mass,mul_sum]
  exact sum_congr rfl (fun n hn => by ring)

lemma heavy_point {N q : ℕ} {A U : Finset ℕ} {t : ℝ}
    (fit : ∀ n ∈ A, Fits N n) (hU : U = A.filter (hits (I t (width N))))
    (pp : IsPrimePow q)
    (co : ∀ (A : Finset ℕ) (q : ℕ), (∀ n ∈ A, Fits N n) → IsPrimePow q →
      (log N)^(-(1/100:ℝ))/2 ≤ ∑ n ∈ Prune299.part A q, (q:ℝ)/n →
      ∃ (D : ℕ) (C : Finset ℕ), width N < D ∧ q ∣ D ∧
        (log N)^(-(1/99:ℝ)) ≤ mass C ∧
        (∀ m ∈ C, D*m ∈ A ∧ Nat.Coprime m D ∧
          (1-2/99:ℝ)*w N ≤ m.primeFactors.card ∧ (m.primeFactors.card:ℝ) ≤ 2*w N))
    (en : ∀ C : Finset ℕ, (log N)^(-(1/99:ℝ)) ≤ mass C →
      (∀ m ∈ C, (1-2/99:ℝ)*w N ≤ m.primeFactors.card ∧ (m.primeFactors.card:ℝ) ≤ 2*w N) →
      (35/100:ℝ)*w N ≤ mass (powers C))
    (hlog : 0 < log (N:ℝ))
    (bulk : (log N)^(-(1/100:ℝ))/2 ≤ ∑ n ∈ Prune299.part U q,(q:ℝ)/n) :
    ∃ x ∈ I t (width N), (q:ℤ) ∣ x ∧ (35/100:ℝ)*w N ≤ mass (pix (powers A) x) := by
  subst U
  let J := I t (width N)
  let U := A.filter (hits J)
  have ua : U⊆A := filter_subset _ _
  obtain ⟨D,C,big,qd,cm,cf⟩ := co U q (fun n hn => fit n (ua hn)) pp bulk
  have cd := en C cm (fun m hm => (cf m hm).2.2)
  obtain ⟨m,hm⟩ := nonempty_of_ne_empty (s:=C) (fun eq => by
    have p := rpow_pos_of_pos hlog (-(1/99:ℝ))
    rw [eq] at cm
    exact p.not_ge (by simpa only [mass,sum_empty] using cm))
  obtain ⟨x,hx,dx⟩ := (mem_filter.mp (cf m hm).1).2
  have Dvd (m : ℕ) {y : ℤ} (hy : ((D*m:ℕ):ℤ)∣y) : (D:ℤ)∣y :=
    (show (D:ℤ) ∣ ((D*m:ℕ):ℤ) by exact_mod_cast (dvd_mul_right D m)).trans hy
  have uniq (y : ℤ) (hy : y∈J) (dy : (D:ℤ)∣y) : x=y := by
    have h : |x-y|<(D:ℤ) := by exact_mod_cast (distance x y hx hy).trans_lt big
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (dvd_sub (Dvd m dx) dy) h)
  have inc : powers C ⊆ pix (powers A) x := by
    intro r hr
    obtain ⟨pr,j,hj,j0,rj,cp⟩ := power_mem hr
    obtain ⟨inU,cop,_⟩ := cf j hj
    obtain ⟨inA,y,hy,divy⟩ := mem_filter.mp inU
    have rDj := rj.trans (dvd_mul_left j D)
    have prA : r ∈ powers A := by
      apply mem_biUnion.mpr
      have pos := (fit (D*j) inA).1
      have one : (1:ℝ) < N := by
        by_contra! h
        have hh : log (N:ℝ) ≤ 0 := log_nonpos (by positivity) h
        linarith
      have nz : D*j ≠ 0 := by
        have nn : 0 < N := by exact_mod_cast (show (0:ℝ)<N by linarith)
        exact (nn.trans_le pos).ne'
      refine ⟨D*j,inA,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨rDj,nz⟩,pr,?_⟩⟩
      rw [Nat.mul_div_assoc D rj]
      exact (cop.coprime_dvd_left rj).mul_right cp
    refine mem_filter.mpr ⟨prA,?_⟩
    rw [uniq y hy (Dvd j divy)]
    exact (show (r:ℤ) ∣ ((D*j:ℕ):ℤ) by exact_mod_cast rDj).trans divy
  exact ⟨x,hx,(show (q:ℤ)∣D by exact_mod_cast qd).trans (Dvd m dx),cd.trans (mono_mass inc)⟩

lemma part_bulk {θ : ℝ} {N q : ℕ} {A : Finset ℕ} {J : Finset ℤ}
    (hN : 0 < N) (wp : 0 < w N) (large : 20 ≤ w N)
    (fit : admissible θ N A) (bal : balanced N A) (hq : q ∈ powers A)
    (bound : ((missing A J).card:ℝ) < misses θ N) :
    cutoff N/2 ≤ ∑ n ∈ Prune299.part (A.filter (hits J)) q, (q:ℝ)/n := by
  obtain ⟨pp,n,hn,_,hd,hc⟩ := power_mem hq
  have qp : (0:ℝ) < q := by exact_mod_cast pp.pos
  have np : (0:ℝ) < N := by exact_mod_cast hN
  have qY := (fit n hn).2 q pp hd
  have active : q ∈ Prune299.active (primePowers N) A :=
    mem_filter.mpr ⟨primePowers_mem (fun n hn => (fit n hn).1) hq,
      ⟨n,mem_filter.mpr ⟨hn,hd,hc⟩⟩⟩
  have full := bal q active
  rw [div_le_iff₀ qp, mul_comm] at full
  rw [←part_scaled] at full
  let V := A.filter (hits J)
  let O := missing A J
  have split (p : ℕ → Prop) [DecidablePred p] :
      (Prune299.part A q).filter p = Prune299.part (A.filter p) q := by
    ext n
    simp [Prune299.part,and_assoc,and_left_comm,and_comm]
  have total := sum_filter_add_sum_filter_not (s := Prune299.part A q)
    (f := fun n : ℕ => (q:ℝ)/n) (hits J)
  rw [split, split] at total
  rw [part_scaled q O] at total
  have bm := reciprocal_card hN (A := O) (fun n hn => (fit n (filter_subset _ _ hn)).1.1)
  have missing_le : q * mass (Prune299.part O q) ≤ 1/(w N)^2 := by
    calc
      _ ≤ q * mass O := mul_le_mul_of_nonneg_left (mono_mass (filter_subset _ _)) qp.le
      _ ≤ q * (misses θ N/N) := mul_le_mul_of_nonneg_left
        (bm.trans (div_le_div_of_nonneg_right bound.le np.le)) qp.le
      _ ≤ (N:ℝ)^θ * (misses θ N/N) := mul_le_mul_of_nonneg_right qY (by positivity)
      _ = _ := by
        have prod : (N:ℝ)^θ*(N:ℝ)^(1-θ) = N := by
          rw [←rpow_add np, show θ+(1-θ)=1 by ring,rpow_one]
        rw [misses]
        calc
          _ = ((N:ℝ)^θ*(N:ℝ)^(1-θ))/((N:ℝ)*(w N)^2) := by field_simp
          _ = _ := by rw [prod]; field_simp
  have half : 1/(w N)^2 ≤ cutoff N/2 := by
    dsimp only [cutoff]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg wp.le (sub_nonneg.mpr large)]
  change (∑ n ∈ Prune299.part V q,(q:ℝ)/n) + q * mass (Prune299.part O q) = _ at total
  linarith

lemma remainder_bound {N : ℕ} {A : Finset ℕ} {t : ℝ} {x y : ℤ}
    (hN : 0 < N) (hK : 1 ≤ width N) (kN : width N ≤ N)
    (fit : ∀ n ∈ A, Fits N n)
    (xJ : x ∈ I t (width N)) (yJ : y ∈ I t (width N))
    {H : ℝ} (hH : 0 ≤ H)
    (divs : ∀ m : ℕ, 0 < m → m≤N^2 → (m.divisors.card:ℝ)≤H)
    (qsplit : ∀ q ∈ powers A, (q:ℤ) ∣ x ∨ (q:ℤ) ∣ y) :
    mass A ≤ mass (A.filter fun n : ℕ => (n:ℤ)∣x) + mass (A.filter fun n : ℕ => (n:ℤ)∣y) +
      ((missing A (I t (width N))).card:ℝ)/N + 2*width N*H/N := by
  let J := I t (width N)
  let U := A.filter (hits J)
  let O := missing A J
  let X := A.filter fun n : ℕ => (n:ℤ)∣x
  let Y := A.filter fun n : ℕ => (n:ℤ)∣y
  let V := U.filter fun n : ℕ => ¬(n:ℤ)∣x ∧ ¬(n:ℤ)∣y
  have ua : U⊆A := filter_subset _ _
  have va : V⊆A := (filter_subset _ _).trans ua
  have width_le (h : ℤ) (hh : h∈J) : (x-h).natAbs≤N ∧ (y-h).natAbs≤N := by
    constructor
    · exact_mod_cast (show ((x-h).natAbs:ℝ)≤N by simpa using (distance x h xJ hh).trans kN)
    · exact_mod_cast (show ((y-h).natAbs:ℝ)≤N by simpa using (distance y h yJ hh).trans kN)
  have membership (n : ℕ) (hn : n∈V) :
      (n:ℤ)∣x*y ∧ ¬(n:ℤ)∣x ∧ ¬(n:ℤ)∣y ∧ ∃ h∈J,(n:ℤ)∣h := by
    obtain ⟨inU,hx,hy⟩ := mem_filter.mp hn
    have na := ua inU
    exact ⟨dvd_of_powers na (hN.trans_le (fit n na).1) qsplit,hx,hy,(mem_filter.mp inU).2⟩
  have trapped := Trapped299.trapped V J hH width_le divs membership
  have massV : mass V ≤ 2*width N*H/N :=
    (reciprocal_card hN (fun n hn => (fit n (va hn)).1)).trans (div_le_div_of_nonneg_right
      (trapped.trans (mul_le_mul_of_nonneg_right (card_interval (t:=t) hK) hH)) (by positivity))
  have sub : A⊆((X∪Y)∪O)∪V := by
    intro n hn
    by_cases hx : (n:ℤ)∣x
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,hx⟩)))
    by_cases hy : (n:ℤ)∣y
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,hy⟩)))
    by_cases hit : hits J n
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hn,hit⟩,hx,hy⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,hit⟩))
  have mo := reciprocal_card hN (A := O) (fun n hn => (fit n (filter_subset _ _ hn)).1)
  change mass A ≤ mass X + mass Y + (O.card:ℝ)/N + _
  linarith only [mono_mass sub,union_mass X Y,union_mass (X∪Y) O,union_mass ((X∪Y)∪O) V,mo,massV]

end Selection

namespace Selection

open FirstForce299

lemma interval_nonempty (t K : ℝ) (hK : 1 ≤ K) : (I t K).Nonempty := by
  refine ⟨⌈t-K/2⌉,mem_Icc.mpr ⟨le_rfl,Int.le_floor.mpr ?_⟩⟩
  linarith [Int.ceil_lt_add_one (t-K/2)]

lemma concentration {θ : ℝ} {N : ℕ} {A : Finset ℕ} {t : ℝ}
    (hp : 0 < N) (wp : 0 < w N) (hK : 1 ≤ width N) (kN : width N ≤ N)
    (fit : admissible θ N A) (cap : mass (powers A) ≤ 501/500*w N)
    (overlap : ∀ x y : ℤ, x ≠ y → |(x:ℝ)-y| ≤ N →
      mass (pix (powers A) x ∩ pix (powers A) y) < w N/500)
    (heavy : ∀ q ∈ powers A, ∃ x ∈ I t (width N),
      (q:ℤ) ∣ x ∧ (35/100:ℝ)*w N ≤ mass (pix (powers A) x)) :
    (∃ x ∈ I t (width N), ∀ n ∈ A, (n:ℤ) ∣ x) ∨
    ∃ x ∈ I t (width N), ∃ y ∈ I t (width N), x ≠ y ∧
      ((35/100:ℝ)*w N ≤ mass (pix (powers A) x)) ∧ ((35/100:ℝ)*w N ≤ mass (pix (powers A) y)) ∧
      (mass (pix (powers A) x) ≤ 2/3*w N) ∧ (mass (pix (powers A) y) ≤ 2/3*w N) ∧
      (∀ q ∈ powers A, (q:ℤ) ∣ x ∨ (q:ℤ) ∣ y) := by
  let J := I t (width N)
  let F := pix (powers A)
  let heavyAt (x : ℤ) := (35/100:ℝ)*w N ≤ mass (F x)
  have pos (n : ℕ) (hn : n ∈ A) : 0 < n := hp.trans_le (fit n hn).1.1
  by_cases two : ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ heavyAt x ∧ heavyAt y
  · obtain ⟨x,hx,y,hy,ne,dx,dy⟩ := two
    obtain ⟨xu,yu,all⟩ := two_heavy wp J cap (fun z => filter_subset _ _)
      (fun u hu v hv hn => overlap u v hn ((distance u v hu hv).trans kN)) hx hy ne dx dy
    refine Or.inr ⟨x,hx,y,hy,ne,dx,dy,xu,yu,?_⟩
    intro q hq
    obtain ⟨z,hz,qd,th⟩ := heavy q hq
    rcases all z hz th with rfl | rfl
    · exact Or.inl qd
    · exact Or.inr qd
  · left
    by_cases nonempty : (powers A).Nonempty
    · obtain ⟨q,hq⟩ := nonempty
      obtain ⟨x,hx,_,dx⟩ := heavy q hq
      refine ⟨x,hx,all_dvd pos ?_⟩
      intro p pA
      obtain ⟨y,hy,hd,dy⟩ := heavy p pA
      have eq : x = y := by
        by_contra ne
        exact two ⟨x,hx,y,hy,ne,dx,dy⟩
      exact eq ▸ hd
    · obtain ⟨x,hx⟩ := interval_nonempty t _ hK
      exact ⟨x,hx,all_dvd pos (fun q hq => (nonempty ⟨q,hq⟩).elim)⟩

lemma two_point_mass {N : ℕ} {Q : Finset ℕ} {x y : ℤ}
    (wp : 0 < w N)
    (a : (35/100:ℝ)*w N ≤ mass (pix Q x))
    (b : (35/100:ℝ)*w N ≤ mass (pix Q y))
    (sm : mass (pix Q x ∩ pix Q y) < w N/500) :
    ¬ mass Q ≤ 2/3*w N := by
  intro h
  have u := mono_mass (union_subset
    (filter_subset (fun q : ℕ => (q:ℤ)∣x) Q)
    (filter_subset (fun q : ℕ => (q:ℤ)∣y) Q))
  change mass (pix Q x ∪ pix Q y) ≤ mass Q at u
  have e : mass (pix Q x ∪ pix Q y) + mass (pix Q x ∩ pix Q y) =
      mass (pix Q x) + mass (pix Q y) := sum_union_inter
  linarith

noncomputable abbrev divisorCap (N : ℕ) : ℝ := exp ((9/5:ℝ)*log N/w N)

lemma scales (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1/4) :
    ∀ᶠ N : ℕ in atTop,
      0 < N ∧ 20 ≤ w N ∧ 1 ≤ width N ∧ width N ≤ (N:ℝ) ∧
      0 < log (N:ℝ) ∧ (log N)^(-(1/100:ℝ)) ≤ cutoff N ∧
      (N:ℝ)^θ ≤ cutoff N*N ∧ misses θ N/N ≤ 1/12 ∧
      2*width N*divisorCap N/N ≤ 1/12 ∧ (1:ℝ)/N ≤ 1/12 := by
  let ncast : ℕ → ℝ := fun n => n
  have nt : Tendsto ncast atTop atTop := tendsto_natCast_atTop_atTop
  have cs := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/100:ℝ))).tendsto_div_nhds_zero.comp Mass377.logTop
  have sr := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).tendsto_div_nhds_zero.comp nt
  have err := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/8:ℝ))).comp nt
  filter_upwards [eventually_ge_atTop 12, Param299.wtop.eventually_ge_atTop 20,
    Mass377.logTop.eventually_gt_atTop 0, cs.eventually_lt_const (show (0:ℝ) < 1/10 by norm_num),
    sr.eventually_lt_const (show (0:ℝ) < 1/10 by norm_num),
    err.eventually_lt_const (show (0:ℝ) < 1/24 by norm_num)] with N hN wbig hb ce cr er
  have Npos : 0 < N := by omega
  have np : (0:ℝ) < N := by exact_mod_cast Npos
  have nr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have wp : 0 < w N := by linarith
  have kp : 1 ≤ width N := one_le_rpow nr (by norm_num)
  have kN : width N ≤ (N:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le nr (by norm_num : (3/4:ℝ) ≤ 1)
  refine ⟨Npos,wbig,kp,kN,hb,?_,?_,?_,?_,?_⟩
  · change w N/(log N)^(1/100:ℝ) < 1/10 at ce
    have expo := rpow_pos_of_pos hb (1/100:ℝ)
    rw [div_lt_iff₀ expo] at ce
    rw [rpow_neg hb.le, ←one_div]
    exact one_div_le_one_div_of_le (show 0 < 10*w N by positivity) (by linarith)
  · change log (N:ℝ)/(N:ℝ)^(1/2:ℝ) < 1/10 at cr
    rw [div_lt_iff₀ (rpow_pos_of_pos np _)] at cr
    have ww : w N ≤ log N := by
      have h := log_le_sub_one_of_pos hb
      dsimp only [Bloom298.Setup.w]
      linarith
    have half : ((N:ℝ)^(1/2:ℝ)) ≤ (N:ℝ)^(1-θ) :=
      rpow_le_rpow_of_exponent_le nr (by linarith)
    have bound : 10*w N ≤ (N:ℝ)^(1-θ) := by linarith
    rw [cutoff, div_mul_eq_mul_div₀,one_mul,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (N:ℝ)^θ * (N:ℝ)^(1-θ) := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = _ := by rw [←rpow_add np, show θ+(1-θ)=1 by ring, rpow_one]
  · have cap : (N:ℝ)^(1-θ) ≤ N := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le nr (by linarith : 1-θ≤1)
    have sq : (12:ℝ) ≤ (w N)^2 := by nlinarith [sq_nonneg (w N-20)]
    calc
      _ ≤ ((N:ℝ)/(w N)^2)/N := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right cap (by positivity)) np.le
      _ = 1/(w N)^2 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) sq
  · have hexp : (9/5:ℝ)/w N ≤ 1/8 := (div_le_iff₀ wp).mpr (by linarith)
    have Hle : divisorCap N ≤ (N:ℝ)^(1/8:ℝ) := by
      rw [divisorCap, rpow_def_of_pos np,exp_le_exp]
      calc
        _ = log (N:ℝ)*((9/5:ℝ)/w N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp hb.le
    have eq : width N*((N:ℝ)^(1/8:ℝ))/(N:ℝ) = (N:ℝ)^(-(1/8:ℝ)) := by
      rw [width, ←rpow_add np, ←rpow_sub_one np.ne']
      congr 1
      norm_num
    have ht : 2 * width N * divisorCap N / (N:ℝ) ≤ 2*(N:ℝ)^(-(1/8:ℝ)) := by
      calc
        _ ≤ 2*width N*(N:ℝ)^(1/8:ℝ)/N := by gcongr
        _ = _ := by rw [mul_assoc,mul_div_assoc,eq]
    change (N:ℝ)^(-(1/8:ℝ)) < 1/24 at er
    linarith
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)

lemma package (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1/4) :
    ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, admissible θ N A → balanced N A →
      ((mass (powers A) ≤ 2/3*w N → clustered θ N A) ∧
       (2-1/(N:ℝ) ≤ mass A → clustered θ N A ∨
         ∃ B ⊆ A, 4/5 ≤ mass B ∧ mass (powers B) ≤ 2/3*w N)) := by
  filter_upwards [scales θ ht ht', Rough299.result, OMA.FactorMass.density,
    Wigert299.divisor_bound, qmass, pair_overlap] with N sc co en db cap ov
  obtain ⟨hp,wlarge,hK,kN,hb,coeff,_,badSmall,tailSmall,invSmall⟩ := sc
  have wp : 0 < w N := by linarith
  intro A fit bal
  have pf (q : ℕ) (hq : q ∈ powers A) : IsPrimePow q ∧ q ≤ N :=
    ⟨(power_mem hq).1, (mem_range.mp (mem_filter.mp
      (primePowers_mem (fun n hn => (fit n hn).1) hq)).1).le⟩
  have conc (t : ℝ) (bound : ((missing A (I t (width N))).card:ℝ) < misses θ N) :=
    concentration hp wp hK kN fit (cap _ pf) (ov _ (fun q hq => (pf q hq).1))
      (t := t) (fun q hq => heavy_point (t := t) (A := A) (fun n hn => (fit n hn).1) rfl
        (pf q hq).1 co en hb
        ((div_le_div_of_nonneg_right coeff (by norm_num)).trans (part_bulk hp wp wlarge fit bal hq bound)))
  constructor
  · intro small t bound
    rcases conc t bound with win | ⟨x,hx,y,hy,ne,mx,my,_,_,_⟩
    · exact win
    · exact False.elim (two_point_mass wp mx my
        (ov _ (fun q hq => (pf q hq).1) _ _ ne ((distance x y hx hy).trans kN)) small)
  · intro large
    by_cases done : clustered θ N A
    · exact Or.inl done
    right
    obtain ⟨t,bound,no⟩ : ∃ t : ℝ, ((missing A (I t (width N))).card:ℝ) < misses θ N ∧
        ¬ ∃ x ∈ I t (width N), ∀ n ∈ A, (n:ℤ)∣x := by
      by_contra all
      apply done
      intro t inside
      by_contra absent
      exact all ⟨t,inside,absent⟩
    rcases conc t bound with win | ⟨x,hx,y,hy,ne,_,_,xu,yu,split⟩
    · exact (no win).elim
    have rem := remainder_bound hp hK kN (fun n hn => (fit n hn).1) hx hy
      (exp_pos _).le db split
    have err : ((missing A (I t (width N))).card:ℝ)/N ≤ 1/12 :=
      (div_le_div_of_nonneg_right bound.le (by positivity)).trans badSmall
    have either : ∃ z : ℤ, 4/5 ≤ mass (A.filter fun n : ℕ => (n:ℤ)∣z) ∧
        mass (pix (powers A) z) ≤ 2/3*w N := by
      by_cases h : 4/5 ≤ mass (A.filter fun n : ℕ => (n:ℤ)∣x)
      · exact ⟨x,h,xu⟩
      · exact ⟨y,by linarith,yu⟩
    obtain ⟨z,mz,pz⟩ := either
    let B := A.filter fun n : ℕ => (n:ℤ)∣z
    have sub : B ⊆ A := filter_subset _ _
    exact ⟨B,sub,mz,(mono_mass (show powers B ⊆ pix (powers A) z from
      fun q hq => mem_filter.mpr ⟨powers_mono sub hq,powers_dvd (fun n hn => (mem_filter.mp hn).2) q hq⟩)).trans pz⟩

end Selection

namespace Selection

open FirstForce299

def smallBlock (N : ℕ) (B : Finset ℕ) : Prop :=
  balanced N B ∧ (2/3:ℝ)-1/(N:ℝ) ≤ mass B ∧ mass B < 2/3 ∧
    mass (powers B) ≤ 2/3*w N

lemma trim_at {θ : ℝ} {N : ℕ} {A : Finset ℕ} (hp : 0 < N) (wp : 0 < w N)
    (fit : admissible θ N A) (hY : (N:ℝ)^θ ≤ cutoff N*N)
    (cap : mass (primePowers N) ≤ 501/500*w N)
    {t : ℝ} (ht : 2/3 ≤ t) (htA : t+11/100 ≤ mass A) :
    ∃ B ⊆ A, balanced N B ∧ mass B < t ∧ t-1/(N:ℝ) ≤ mass B := by
  let P := powers A
  have psub : P ⊆ primePowers N := fun q hq =>
    primePowers_mem (fun n hn => (fit n hn).1) hq
  have hcost : cutoff N*mass P ≤ 11/100 := by
    have m := mul_le_mul_of_nonneg_left ((mono_mass psub).trans cap) (by positivity : 0 ≤ cutoff N)
    have e : cutoff N*(501/500*w N) = 501/5000 := by dsimp only [cutoff]; field_simp <;> ring
    linarith
  obtain ⟨B,sub,stable,upper,lower⟩ := Prune299.trim P A (cutoff N) N t
    (by positivity) (by exact_mod_cast hp)
    (fun q hq => by
      obtain ⟨pp,n,hn,_,dv,_⟩ := power_mem hq
      exact ⟨pp.pos, ((fit n hn).2 q pp dv).trans hY⟩)
    (fun n hn => by exact_mod_cast (fit n hn).1.1) (by linarith) (by linarith)
  refine ⟨B,sub,?_,upper,lower⟩
  intro q hq
  obtain ⟨pp,⟨n,hn⟩⟩ := mem_filter.mp hq
  have hh := mem_filter.mp hn
  have a : q ∈ powers A := mem_biUnion.mpr ⟨n,sub hh.1,mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hh.2.1,(hp.trans_le (fit n (sub hh.1)).1.1).ne'⟩,
      (mem_filter.mp pp).2, hh.2.2⟩⟩
  exact stable q (mem_filter.mpr ⟨a,⟨n,hn⟩⟩)

lemma union_mass_le (F : Finset (Finset ℕ)) :
    mass (F.biUnion id) ≤ ∑ B ∈ F, mass B := biMass F id

lemma choose_six {N : ℕ} {C : Finset ℕ} (hm : 6 < mass C) (invSmall : (1:ℝ)/N ≤ 1/12)
    (chooseBlock : ∀ A ⊆ C, 8/3 < mass A → ∃ B ⊆ A, smallBlock N B) :
    ∃ F : Finset (Finset ℕ), F.card = 6 ∧
      (∀ B ∈ F, B ⊆ C ∧ smallBlock N B) ∧
      (∀ B ∈ F, ∀ D ∈ F, B ≠ D → Disjoint B D) := by
  let good (F : Finset (Finset ℕ)) := (∀ B ∈ F, smallBlock N B) ∧
    (∀ B ∈ F, ∀ D ∈ F, B ≠ D → Disjoint B D)
  let families := (C.powerset.powerset).filter good
  have nonempty : families.Nonempty := ⟨∅,mem_filter.mpr ⟨by simp,by simp [good]⟩⟩
  obtain ⟨F,hF,maximal⟩ := exists_max_image families card nonempty
  have fc := mem_powerset.mp (mem_filter.mp hF).1
  obtain ⟨small,sep⟩ := (mem_filter.mp hF).2
  have six : 6 ≤ F.card := by
    by_contra! few
    let U := F.biUnion id
    have uc : U ⊆ C := by
      intro n hn
      obtain ⟨B,hB,hn⟩ := mem_biUnion.mp hn
      exact mem_powerset.mp (fc hB) hn
    let A := C \ U
    have mum : mass U ≤ F.card*(2/3:ℝ) := (union_mass_le _).trans (by
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=F) fun B hB => ((small B hB).2.2.1).le))
    have f5 : (F.card:ℝ) ≤ 5 := by exact_mod_cast (show F.card ≤ 5 by omega)
    have sum_eq := sum_sdiff (f := fun n : ℕ => (1:ℝ)/n) uc
    change mass A + mass U = mass C at sum_eq
    obtain ⟨B,ba,sb⟩ := chooseBlock A sdiff_subset (by linarith)
    have hd (D : Finset ℕ) (hD : D ∈ F) : Disjoint B D := by
      apply disjoint_left.mpr
      intro n nb nd
      exact (mem_sdiff.mp (ba nb)).2 (mem_biUnion.mpr ⟨D,hD,nd⟩)
    have new : B ∉ F := by
      intro h
      have empty := (disjoint_self_iff_empty B).mp (hd B h)
      have zero : mass B = 0 := by simp [empty]
      linarith [sb.2.1]
    have more : insert B F ∈ families := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr (ba.trans sdiff_subset)) fc),?_,?_⟩
      · intro D hD
        rcases mem_insert.mp hD with rfl | mem
        · exact sb
        · exact small _ mem
      · intro D hD E hE ne
        rcases mem_insert.mp hD with eq | hD
        · rw [eq]
          exact hd E (mem_of_mem_insert_of_ne hE (by simpa [eq] using ne.symm))
        · rcases mem_insert.mp hE with eq | hE
          · rw [eq]
            exact (hd D hD).symm
          · exact sep _ hD _ hE ne
    have bad := maximal _ more
    rw [card_insert_of_notMem new] at bad
    omega
  obtain ⟨G,gF,cg⟩ := exists_subset_card_eq six
  exact ⟨G,cg,fun B hB => ⟨mem_powerset.mp (fc (gF hB)),small B (gF hB)⟩,
    fun B hB D hD hne => sep B (gF hB) D (gF hD) hne⟩

noncomputable abbrev common (P : Finset ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  P.filter fun q => ∀ B ∈ F, q ∈ powers B

lemma common_three {P : Finset ℕ} {F : Finset (Finset ℕ)} {W : ℝ}
    (wp : 0 < W) (six : F.card = 6) (cap : mass P ≤ 501/500*W)
    (sub : ∀ B ∈ F, powers B ⊆ P)
    (lower : ∀ B ∈ F, (35/100:ℝ)*W ≤ mass (powers B)) :
    ∃ G ⊆ F, G.card = 3 ∧ W/500 ≤ mass (common P G) := by
  let T := F.powersetCard 3
  let f (q : ℕ) : ℝ := 1/q
  let present (q : ℕ) := F.filter fun B => q ∈ powers B
  have one : ∑ B ∈ F, mass (powers B) = ∑ q ∈ P, (present q).card * f q := by
    calc
      _ = ∑ B ∈ F, ∑ q ∈ P, if q ∈ powers B then f q else 0 := by
        apply sum_congr rfl
        intro B hB
        rw [←sum_filter]
        have eq : P.filter (fun q => q ∈ powers B) = powers B := by
          ext q
          exact mem_filter.trans (and_iff_right_of_imp (fun hq => sub B hB hq))
        rw [eq]
      _ = _ := by
        rw [sum_comm]
        simp only [present, ←sum_filter, sum_const, nsmul_eq_mul]
  have three : ∑ G ∈ T, mass (common P G) =
      ∑ q ∈ P, ((present q).card.choose 3 : ℝ) * f q := by
    calc
      _ = ∑ G ∈ T, ∑ q ∈ P, if ∀ B ∈ G, q ∈ powers B then f q else 0 := by
        apply sum_congr rfl
        intro G hG
        rw [←sum_filter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro q hq
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        have eq : (T.filter fun G => ∀ B ∈ G, q ∈ powers B) = (present q).powersetCard 3 := by
          ext G
          simp only [T, present, mem_filter, mem_powersetCard, subset_iff]
          aesop
        rw [eq,card_powersetCard]
  have point (q : ℕ) :
      ((present q).card:ℝ) ≤ 2 + ((present q).card.choose 3 : ℝ) := by
    have b := (card_filter_le F (fun B => q ∈ powers B)).trans_eq six
    change (present q).card ≤ 6 at b
    generalize (present q).card = k at *
    exact_mod_cast (show k ≤ 2 + k.choose 3 by interval_cases k <;> decide)
  have total : (6:ℝ)*(35/100*W) ≤ ∑ B ∈ F, mass (powers B) := by
    simpa only [sum_const,nsmul_eq_mul,six,Nat.cast_ofNat] using (sum_le_sum (s:=F) lower)
  have compare : (∑ B ∈ F, mass (powers B)) ≤ 2*mass P + ∑ G ∈ T, mass (common P G) := by
    rw [one,three,mass,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro q hq
    simpa only [f,add_mul] using mul_le_mul_of_nonneg_right (point q) (by positivity : 0 ≤ f q)
  by_contra! no
  have upper : (∑ G ∈ T, mass (common P G)) ≤ 20*(W/500) := by
    have tc : T.card = 20 := by
      change (F.powersetCard 3).card = 20
      rw [card_powersetCard,six]
      decide
    have e := sum_le_sum (s:=T) (g := fun _ => W/500) (fun G hG => by
      obtain ⟨gf,cg⟩ := mem_powersetCard.mp hG
      exact (no G gf cg).le)
    simpa only [sum_const,nsmul_eq_mul,tc,Nat.cast_ofNat] using e
  linarith

end Selection

namespace Selection

open FirstForce299

lemma common_clusters {θ : ℝ} {N : ℕ} {F G : Finset (Finset ℕ)}
    (gf : G ⊆ F) (cg : G.card = 3)
    (clean : ∀ B ∈ F, clustered θ N B)
    (large : w N/500 ≤ mass (common (primePowers N) G))
    (short : width N ≤ (N:ℝ))
    (overlap : ∀ Q : Finset ℕ, (∀ q ∈ Q, IsPrimePow q) →
      ∀ x y : ℤ, x ≠ y → |(x:ℝ)-y| ≤ N → mass (pix Q x ∩ pix Q y) < w N/500) :
    clustered θ N (G.biUnion id) := by
  intro t bound
  let J := I t (width N)
  have all : ∀ B ∈ G, ∃ x ∈ J, ∀ n ∈ B, (n:ℤ) ∣ x := by
    intro B hB
    have sub : B ⊆ G.biUnion id := fun n hn => mem_biUnion.mpr ⟨B,hB,hn⟩
    have le : ((missing B J).card:ℝ) ≤ (missing (G.biUnion id) J).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ sub)
    exact clean B (gf hB) t (le.trans_lt bound)
  obtain ⟨B,hB⟩ : G.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,dx⟩ := all B hB
  refine ⟨x,hx,?_⟩
  intro n hn
  obtain ⟨D,hD,nd⟩ := mem_biUnion.mp hn
  obtain ⟨y,hy,dy⟩ := all D hD
  have eq : x = y := by
    by_contra ne
    let Q := primePowers N
    have s : common Q G ⊆ pix Q x ∩ pix Q y := by
      intro q hq
      obtain ⟨qp,how⟩ := mem_filter.mp hq
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨qp,powers_dvd dx q (how B hB)⟩,
        mem_filter.mpr ⟨qp,powers_dvd dy q (how D hD)⟩⟩
    exact (not_lt_of_ge (large.trans (mono_mass s)))
      (overlap Q (fun q hq => (mem_filter.mp hq).2) x y ne ((distance x y hx hy).trans short))
  exact eq ▸ dy n nd

lemma selection (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1/4) :
    ∀ᶠ N : ℕ in atTop, ∀ C : Finset ℕ, admissible θ N C → 6 < mass C →
      ∃ D ⊆ C, clustered θ N D ∧ 2-3/(N:ℝ) ≤ mass D ∧ mass D < 2 := by
  have ct := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/99:ℝ))).comp Mass377.logTop
  filter_upwards [scales θ ht ht',package θ ht ht',qmass,pair_overlap,OMA.FactorMass.density,
    ct.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with N sc pkg cap ov dens tiny
  obtain ⟨hp,wlarge,hK,kN,hb,_,hY,_,_,invSmall⟩ := sc
  have wp : 0 < w N := by linarith
  have np : (0:ℝ) < N := by exact_mod_cast hp
  have cp := cap (primePowers N) (fun q hq =>
    ⟨(mem_filter.mp hq).2,(mem_range.mp (mem_filter.mp hq).1).le⟩)
  intro C reg heavy
  have inherit {A : Finset ℕ} (sub : A ⊆ C) : admissible θ N A :=
    fun n hn => reg n (sub hn)
  by_contra nobody
  have chooseBlock (A : Finset ℕ) (ac : A ⊆ C) (ma : 8/3 < mass A) :
      ∃ B ⊆ A, smallBlock N B := by
    obtain ⟨E,ea,bal,up,lo⟩ := trim_at hp wp (inherit ac) hY cp (t := 2) (by norm_num) (by linarith)
    have ec := ea.trans ac
    rcases (pkg E (inherit ec) bal).2 lo with yes | ⟨V,ve,vm,vp⟩
    · have lo' : 2-3/(N:ℝ) ≤ mass E := by
        rw [show (3:ℝ)/N = 3*(1/N) by ring]
        linarith only [lo,one_div_pos.mpr np]
      exact (nobody ⟨E,ec,yes,lo',up⟩).elim
    obtain ⟨B,bv,bB,uB,lB⟩ := trim_at hp wp (inherit (ve.trans ec)) hY cp
      (t := 2/3) le_rfl (by linarith)
    exact ⟨B,bv.trans (ve.trans ea),bB,lB,uB,(mono_mass (powers_mono bv)).trans vp⟩
  obtain ⟨F,six,fb,sep⟩ := choose_six heavy invSmall chooseBlock
  have local_lower (B : Finset ℕ) (hB : B ∈ F) : (35/100:ℝ)*w N ≤ mass (powers B) := by
    obtain ⟨bc,bal,lo,up,pp⟩ := fb B hB
    have ct : (log N)^(-(1/99:ℝ)) ≤ mass B := by
      change (log N)^(-(1/99:ℝ)) < 1/2 at tiny
      linarith
    apply dens B ct
    intro n hn
    have r := (reg n (bc hn)).1
    constructor
    · linarith [r.2.2.2.1]
    · exact r.2.2.2.2
  obtain ⟨G,gf,cg,commonMass⟩ := common_three wp six cp
    (fun B hB q hq => primePowers_mem (fun n hn => (reg n ((fb B hB).1 hn)).1) hq) local_lower
  let D := G.biUnion id
  have dc : D ⊆ C := by
    intro n hn
    obtain ⟨B,hB,bn⟩ := mem_biUnion.mp hn
    exact (fb B (gf hB)).1 bn
  have yes := common_clusters gf cg
    (fun B hB => (pkg B (inherit (fb B hB).1) (fb B hB).2.1).1 (fb B hB).2.2.2.2)
    commonMass kN ov
  have sumD : mass D = ∑ B ∈ G, mass B := by
    exact sum_biUnion (fun B hB E hE ne => sep B (gf hB) E (gf hE) ne)
  have low : (3:ℝ)*(2/3-1/(N:ℝ)) ≤ mass D := by
    rw [sumD]
    simpa only [sum_const,nsmul_eq_mul,cg,Nat.cast_ofNat] using
      (sum_le_sum (s:=G) fun B hB => (fb B (gf hB)).2.2.1)
  have high : mass D < (3:ℝ)*(2/3) := by
    rw [sumD]
    have ne : G.Nonempty := card_pos.mp (by omega)
    simpa only [sum_const,nsmul_eq_mul,cg,Nat.cast_ofNat] using
      (sum_lt_sum_of_nonempty ne (fun B hB => (fb B (gf hB)).2.2.2.1))
  have low' : 2-3/(N:ℝ) ≤ mass D := by
    rw [show (3:ℝ)/N = 3*(1/N) by ring]
    linarith only [low]
  exact nobody ⟨D,dc,yes,low',by linarith only [high]⟩

end Selection

namespace FourierFinish

open Selection
open FirstForce299

def Regular (θ δ : ℝ) (N n : ℕ) : Prop :=
    N ≤ n ∧ (n : ℝ) ≤ (N : ℝ) ^ (1 + δ) ∧
    (∀ q ∈ n.divisors, IsPrimePow q → (q : ℝ) ≤ (N : ℝ) ^ θ) ∧
    |(n.primeFactors.card : ℝ) - Real.log (Real.log n)| ≤
      (Real.log (Real.log n)) ^ (3 / 4 : ℝ) ∧
    |(n.primeFactorsList.length : ℝ) - Real.log (Real.log n)| ≤
      (Real.log (Real.log n)) ^ (3 / 4 : ℝ)

lemma interval_le {N n : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hd : δ ≤ 1)
    (h : (n:ℝ) ≤ (N:ℝ)^(1+δ)) : n ≤ N^2 := by
  have nn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have e := h.trans (rpow_le_rpow_of_exponent_le nn (show 1+δ ≤ (2:ℝ) by linarith))
  rw [rpow_two] at e
  exact_mod_cast e

lemma fit_eventually (θ δ : ℝ) (ht : θ < 1) (hd : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, Regular θ δ N n → Fits N n ∧ Smooth θ N n := by
  have htend := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp Param299.wtop
  filter_upwards [eventually_ge_atTop 2, Mass377.logTop.eventually_gt_atTop 0,
    Param299.wtop.eventually_ge_atTop 2, htend.eventually_ge_atTop 200] with N hN hp wbig wpower
  intro n reg
  obtain ⟨nn,up,sm,hcount,_⟩ := reg
  have pos : 0 < n := by omega
  have np : (0:ℝ) < n := by exact_mod_cast pos
  have nr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have smooth : Smooth θ N n := fun q hq dq => sm q (Nat.mem_divisors.mpr ⟨dq,pos.ne'⟩) hq
  have nb := interval_le (by omega : 1 ≤ N) hd up
  have llo : log (N:ℝ) ≤ log (n:ℝ) := log_le_log (by linarith) (by exact_mod_cast nn)
  have lhi : log (n:ℝ) ≤ 2*log N := by
    have le := log_le_log np (show (n:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast nb)
    simpa [log_pow] using le
  have wl : w N ≤ log (log n) := log_le_log hp llo
  have wh : log (log n) ≤ w N+1 := by
    have t := log_le_log (hp.trans_le llo) lhi
    rw [log_mul (by norm_num) hp.ne'] at t
    change log (log ↑n) ≤ log (log ↑N)+1
    linarith [Real.log_two_lt_d9]
  have wp : 0 < w N := by linarith
  have pow_bound : (log (log n))^(3/4:ℝ) ≤ w N/100 := by
    change (200:ℝ) ≤ (w N)^(1/4:ℝ) at wpower
    have join : (w N)^(1/4:ℝ)*(w N)^(3/4:ℝ) = w N := by
      rw [←rpow_add wp]
      norm_num
    have two : (2:ℝ)^(3/4:ℝ) ≤ 2 := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (3/4:ℝ) ≤ 1)
    calc
      _ ≤ (2*w N)^(3/4:ℝ) := rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2:ℝ)^(3/4:ℝ)*(w N)^(3/4:ℝ) := mul_rpow (by norm_num) wp.le
      _ ≤ 2*(w N)^(3/4:ℝ) := mul_le_mul_of_nonneg_right two (by positivity)
      _ ≤ w N/100 := by
        have e := mul_le_mul_of_nonneg_right wpower (rpow_pos_of_pos wp (3/4:ℝ)).le
        rw [join] at e
        linarith
  refine ⟨⟨nn, nb, ?_, ?_, ?_⟩, smooth⟩
  · intro q hq dv
    have l : (q:ℝ) < N := (smooth q hq dv).trans_lt
      (by simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt nr ht)
    exact_mod_cast l
  · linarith [(abs_le.mp hcount).1, pow_bound]
  · linarith [(abs_le.mp hcount).2, pow_bound]

lemma unique_multiple {A : Finset ℕ} {N : ℕ} {h x : ℤ}
    (nlarge : (0:ℝ) < N) (short : width N ≤ (N:ℝ)/3) (pn : (N:ℝ) ≤ A.lcm id)
    (hh : h ∈ Circle299.minor (A.lcm id) (width N))
    (hx : x ∈ I (h:ℝ) (width N)) (dx : ∀ n ∈ A, (n:ℤ) ∣ x) : False := by
  let P := A.lcm id
  have dp : (P:ℤ) ∣ x := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    refine lcm_dvd fun n hn => ?_
    change n ∣ x.natAbs
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (dx n hn)
  obtain ⟨hr,hl⟩ := mem_filter.mp hh
  have hb := Croot.abs_le_of_mem_window hr
  have dist : |(x:ℝ)-(h:ℝ)| ≤ width N/2 := by
    exact abs_le.mpr ⟨by linarith [Int.ceil_le.mp (mem_Icc.mp hx).1],
      by linarith [Int.le_floor.mp (mem_Icc.mp hx).2]⟩
  have xabs : |(x:ℝ)| < (P:ℝ) := calc
    _ = |(x:ℝ)-(h:ℝ)+(h:ℝ)| := by rw [sub_add_cancel]
    _ ≤ |(x:ℝ)-(h:ℝ)|+|(h:ℝ)| := abs_add_le _ _
    _ < _ := by change (N:ℝ) ≤ (P:ℝ) at pn; change |(h:ℝ)| ≤ (P:ℝ)/2 at hb; linarith
  have iszero := Int.eq_zero_of_abs_lt_dvd dp (by exact_mod_cast xabs)
  rw [iszero,Int.cast_zero,zero_sub,abs_neg] at dist
  exact (not_lt_of_ge dist) hl

lemma scales (θ δ : ℝ) (ht : 0 < θ) (hd : 0 < δ) (hs : θ+δ < 1/4) :
    ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧ width N ≤ (N:ℝ)/3 ∧ 1 ≤ (N:ℝ)^θ ∧ 32*(N:ℝ)^θ ≤ N ∧
      8*(w N)^2 ≤ (N:ℝ)^(1/2 - 2*θ - 2*δ) ∧ 0 < w N := by
  let t : ℝ := 1/2 - 2*θ - 2*δ
  have tp : 0 < t := by dsimp [t]; linarith
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have et := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp nt
  have ft := (tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).comp nt
  have lt := (isLittleO_log_rpow_rpow_atTop 2 tp).tendsto_div_nhds_zero.comp nt
  filter_upwards [eventually_ge_atTop 3,et.eventually_ge_atTop 3,ft.eventually_ge_atTop 32,
    lt.eventually_lt_const (show (0:ℝ)<1/8 by norm_num),Param299.wtop.eventually_gt_atTop 0,
    Mass377.logTop.eventually_gt_atTop 0] with N hN p3 p32 little wp bp
  have nr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have nn : (0:ℝ) < N := by linarith
  have rpos (r : ℝ) : 0 < (N:ℝ)^r := rpow_pos_of_pos nn r
  change (3:ℝ) ≤ (N:ℝ)^(1/4:ℝ) at p3
  change (32:ℝ) ≤ (N:ℝ)^(1/2:ℝ) at p32
  have hwidth : width N ≤ (N:ℝ)/3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<3)]
    calc
      _ ≤ width N*(N:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_left p3 (rpos _).le
      _ = _ := by rw [width,←rpow_add nn,show (3/4:ℝ)+1/4=1 by norm_num,rpow_one]
  have yy : (N:ℝ)^θ ≤ (N:ℝ)^(1/2:ℝ) := rpow_le_rpow_of_exponent_le nr (by linarith)
  have size : 32*(N:ℝ)^θ ≤ N := calc
    _ ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ) := mul_le_mul p32 yy (rpos θ).le (rpos (1/2)).le
    _ = _ := by rw [← rpow_add nn]; norm_num
  change (log (N:ℝ))^(2:ℝ)/(N:ℝ)^t < (1/8:ℝ) at little
  rw [rpow_two,div_lt_iff₀ (rpos t)] at little
  have wle : w N ≤ log N := by
    change log (log N) ≤ log N
    linarith [log_le_sub_one_of_pos bp]
  have sq : (w N)^2 ≤ (log (N:ℝ))^2 := pow_le_pow_left₀ wp.le wle _
  exact ⟨hN,hwidth,one_le_rpow nr ht.le,size,by dsimp only [t] at little; linarith,wp⟩

lemma damp_bound {θ δ : ℝ} {N U : ℕ} {A : Finset ℕ} {h : ℤ}
    (nlarge : (0:ℝ) < N) (wp : 0 < w N) (u : 0 < U) (uN : (U:ℝ) ≤ (N:ℝ)^(1+δ))
    (large : 8*(w N)^2 ≤ (N:ℝ)^(1/2-2*θ-2*δ))
    (miss : misses θ N ≤ (Circle299.miss A (width N) h).card) :
    Circle299.damp A U (width N) h ≤ exp (-8*(N:ℝ)^θ) := by
  have up : (0:ℝ) < U := by exact_mod_cast u
  have kp : 0 < width N := rpow_pos_of_pos nlarge _
  have ratio : (N:ℝ)^(-(1/4+δ)) ≤ width N/(U:ℝ) := calc
    _ = width N/(N:ℝ)^(1+δ) := by
      rw [width,← rpow_sub nlarge]
      congr 1
      ring
    _ ≤ _ := div_le_div_of_nonneg_left kp.le up uN
  have e : ((N:ℝ)^(-(1/4+δ)))^2 * misses θ N =
      (N:ℝ)^θ * ((N:ℝ)^(1/2-2*θ-2*δ)/(w N)^2) := by
    unfold misses
    calc
      _ = ((N:ℝ)^(-(1/4+δ))*(N:ℝ)^(-(1/4+δ))*(N:ℝ)^(1-θ))/(w N)^2 := by ring
      _ = _ := by
        rw [←rpow_add nlarge, ←rpow_add nlarge,
          show -(1/4+δ)+(-(1/4+δ))+(1-θ) = θ+(1/2-2*θ-2*δ) by ring,
          rpow_add nlarge, mul_div_assoc]
  have lo : 8 ≤ (N:ℝ)^(1/2-2*θ-2*δ)/(w N)^2 := (le_div_iff₀ (by positivity)).mpr large
  have mulLo := mul_le_mul_of_nonneg_left lo (rpow_pos_of_pos nlarge θ).le
  have comp := mul_le_mul (pow_le_pow_left₀ (rpow_pos_of_pos nlarge _).le ratio 2)
    miss (by positivity : 0 ≤ misses θ N) (by positivity : 0 ≤ (width N/(U:ℝ))^2)
  rw [e] at comp
  apply exp_le_exp.mpr
  change -((width N/(U:ℝ))^2)*(Circle299.miss A (width N) h).card ≤ -8*(N:ℝ)^θ
  linarith

lemma extract_eventually (θ δ : ℝ) (ht : 0 < θ) (hd : 0 < δ) (hs : θ+δ < 1/4) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      (∀ n ∈ A, Regular θ δ N n) → clustered θ N A →
      2-3/(N:ℝ) ≤ mass A → mass A < 2 →
      ∃ S ⊆ A, (∑ n ∈ S, (1/n:ℚ)) = 1 := by
  filter_upwards [scales θ δ ht hd hs] with N sc
  obtain ⟨hN,short,ylo,ny,large,wp⟩ := sc
  intro A reg cl low high
  let U := ⌊(N:ℝ)^(1+δ)⌋₊
  let Y := (N:ℝ)^θ
  let P := A.lcm id
  have hpN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have nr : (1:ℝ) ≤ N := by linarith
  have np (n : ℕ) (hn : n ∈ A) : 0 < n := by have := (reg n hn).1; omega
  have sm (n : ℕ) (hn : n ∈ A) : Smooth θ N n := fun q hq dq =>
    (reg n hn).2.2.1 q (Nat.mem_divisors.mpr ⟨dq,(np n hn).ne'⟩) hq
  have yn : 0 ≤ Y := (rpow_pos_of_pos hpN θ).le
  have uN : (U:ℝ) ≤ (N:ℝ)^(1+δ) := Nat.floor_le (by positivity)
  have nub (n : ℕ) (hn : n ∈ A) : n ≤ U := Nat.le_floor (reg n hn).2.1
  have lowcard : (N:ℝ) ≤ A.card := by
    have v := reciprocal_card (show 0 < N by omega) (fun n hn => (reg n hn).1)
    have n3 : (3:ℝ) ≤ N := by exact_mod_cast hN
    have low' : (1:ℝ) ≤ mass A := by
      have e := (div_le_one hpN).mpr n3
      linarith
    have := (le_div_iff₀ hpN).mp (low'.trans v)
    simpa only [one_mul] using this
  have ane : A.Nonempty := card_pos.mp (by
    by_contra! z
    have rz : (A.card:ℝ) = 0 := by simp [show A.card = 0 by omega]
    linarith)
  obtain ⟨m,ma⟩ := ane
  have u : 0 < U := (np m ma).trans_le (nub m ma)
  have ppos : 0 < P := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun n hn => (np n hn).ne')
  have pp : (0:ℝ) < P := by exact_mod_cast ppos
  have pn : (N:ℝ) ≤ P := by
    exact_mod_cast (reg m ma).1.trans (Nat.le_of_dvd ppos (dvd_lcm (f := id) ma))
  have lp : log (P:ℝ) ≤ 7*Y := Circle299.lcm_est yn (fun h => (np 0 h).false) sm
  have cgl : log (2:ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  have clg : (1/2:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have period : (P:ℝ) < (2:ℝ)^A.card/2 := by
    apply (log_lt_log_iff pp (by positivity)).mp
    rw [log_div (by positivity) (by norm_num),log_pow]
    have e := mul_le_mul lowcard clg (by norm_num) (by positivity : 0 ≤ (A.card:ℝ))
    change (32:ℝ)*Y ≤ N at ny
    change (1:ℝ) ≤ Y at ylo
    linarith
  have mult : (P:ℝ) * exp (-8*Y) ≤ 1/2 := by
    rw [← exp_log pp, ← exp_add]
    calc
      _ ≤ exp (-(log 2)) := by
        apply exp_le_exp.mpr
        change (1:ℝ) ≤ Y at ylo
        linarith
      _ = _ := by rw [exp_neg,exp_log (by norm_num)]; norm_num
  have tail : ∑ h ∈ Circle299.minor P (width N), Circle299.damp A U (width N) h ≤ 1/2 := by
    have lower (h : ℤ) (hh : h ∈ Circle299.minor P (width N)) :
        misses θ N ≤ (Circle299.miss A (width N) h).card := by
      by_contra! less
      have eq : Circle299.miss A (width N) h = missing A (I (h:ℝ) (width N)) := by
        ext n
        simp [Circle299.miss,Circle299.interval,hits,I]
      rw [eq] at less
      obtain ⟨x,hx,dx⟩ := cl (h:ℝ) less
      exact unique_multiple hpN short pn hh hx dx
    have e := sum_le_sum (s := Circle299.minor P (width N))
      (g := fun _ => exp (-8*Y)) (fun h hh => damp_bound hpN wp u uN large (lower h hh))
    rw [sum_const,nsmul_eq_mul] at e
    apply e.trans
    apply le_trans _ mult
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have cc : (Circle299.minor P (width N)).card ≤ P :=
      (card_le_card (filter_subset _ _)).trans_eq (Croot.card_window P)
    exact_mod_cast cc
  have mp : 0 < (N:ℝ)/3 := by positivity
  have mr : (N:ℝ)/3 ≤ (U:ℝ) := by
    have v : (N:ℝ) ≤ (m:ℝ) := by exact_mod_cast (reg m ma).1
    have v' : (m:ℝ) ≤ U := by exact_mod_cast nub m ma
    linarith
  have hb (n : ℕ) (hn : n ∈ A) : 0 < n ∧ (N:ℝ)/3 ≤ (n:ℝ) ∧ n ≤ U := by
    have v : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast (reg n hn).1
    exact ⟨np n hn,by linarith,nub n hn⟩
  have eq : (Croot.recipSum A:ℝ) = mass A := by
    simp only [Croot.recipSum,mass,Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  have aHigh : (Croot.recipSum A:ℝ) < 2/((1:ℕ):ℝ) := by simpa only [eq,Nat.cast_one,div_one] using high
  have aLow : 2/((1:ℕ):ℝ)-1/((N:ℝ)/3) ≤ (Croot.recipSum A:ℝ) := by
    rw [eq,Nat.cast_one,div_one,show (1:ℝ)/((N:ℝ)/3) = 3/N by ring]
    exact low
  obtain ⟨S,sa,unit⟩ := Circle299.extract (d := 1) u one_pos (rpow_pos_of_pos hpN _).le
    short mr mp hb (one_dvd P) aHigh aLow period tail
  exact ⟨S,sa,by simpa [Croot.recipSum] using unit⟩

theorem result (θ δ : ℝ) (ht : 0 < θ) (hd : 0 < δ) (hs : θ+δ < 1/4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ C : Finset ℕ, (∀ n ∈ C, Regular θ δ N n) →
      6 < (∑ n ∈ C, (1/n:ℚ)) → ∃ S ⊆ C, (∑ n ∈ S, (1/n:ℚ)) = 1 := by
  apply eventually_atTop.mp
  filter_upwards [fit_eventually θ δ (by linarith) (by linarith),
    Selection.selection θ ht (by linarith),extract_eventually θ δ ht hd hs] with N fit sel fourier
  intro C reg heavy
  have hr : admissible θ N C := fun n hn => fit n (reg n hn)
  have real_heavy : 6 < mass C := by
    change (6:ℝ) < ∑ n ∈ C, (1:ℝ)/n
    simpa only [Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      using (Rat.cast_lt (K := ℝ)).mpr heavy
  obtain ⟨A,ac,cluster,low,high⟩ := sel C hr real_heavy
  obtain ⟨S,sa,unit⟩ := fourier A (fun n hn => reg n (ac hn)) cluster low high
  exact ⟨S,sa.trans ac,unit⟩

end FourierFinish


end RegularUnitFractions

theorem OMA.solution : OMA.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R1.H2 := by
  exact RegularUnitFractions.FourierFinish.result
