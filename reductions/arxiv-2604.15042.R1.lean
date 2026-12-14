import OMAStatements.S_arxiv_2604_15042
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
open OMA.S_arxiv_2604_15042
open scoped BigOperators

namespace OMA.R_arxiv_2604_15042_R1

/-!
# Short-interval prime-factor reduction via first-moment averaging, primorials, and deficit control

For any integer interval `I = (N - H, N]` with `16 ≤ N - H` and `1 ≤ H`:
1. **First-moment pigeonhole**: if the interval sum satisfies
   `H * logLog N ≤ ∑ n ∈ I, ω(n)`, then some `n ∈ I` automatically satisfies `logLog n ≤ ω(n)`.
2. **Prime-incidence double counting and small-prime floor bound**:
   `∑ n ∈ I, ω(n) = ∑ p ∈ P(I), #{n ∈ I : p ∣ n}`, and every prime `p ≤ H` divides at least
   `H / p` integers in `I`.
3. **Unconditional primorial interval bound**: every interval `(x - P_k, x]` of length equal to
   the `k`-th primorial `P_k = ∏_{i < k} p_i` (with `x ≥ 16 + P_k`) contains an integer `n ≥ 16`
   having at least `k` distinct prime factors.
4. **Continuous-to-discrete reduction**: using `log 16 > e` (so `log x * √(logLog x) > 1` for
   all `x ≥ 16`) and the elementary bound `log x * √(logLog x) ≤ 16 √x`, the conjecture reduces
   to two discrete integer-interval statements on windows of length `H = ⌊C log N √(logLog N)⌋`:
   - `H1`: uniform lower bound on the short-interval average of `ω` (no interval falls more than
     `(logLog N)^(1/4)` below `logLog N`);
   - `H2`: fluctuation above the mean on intervals whose average lies in
     `[logLog N - (logLog N)^(1/4), logLog N)`.
-/

private theorem exp_one_lt_log_sixteen : Real.exp 1 < Real.log (16 : ℝ) := by
  have h1 : Real.exp (Real.exp 1) < (16 : ℝ) := by
    have he : Real.exp 1 < (2.72 : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have hpow : Real.exp (Real.exp 1) < Real.exp (2.72 : ℝ) := Real.exp_lt_exp.mpr he
    have h272 : Real.exp (2.72 : ℝ) < (16 : ℝ) := by
      have hsq : Real.exp (2.72 : ℝ) ≤ Real.exp (2.75 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h4 : (Real.exp (2.75 : ℝ)) ^ 4 = Real.exp 11 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h11 : Real.exp 11 < (16 : ℝ) ^ 4 := by
        have h1 : Real.exp 1 < (2.72 : ℝ) := by
          have := Real.exp_one_lt_d9; linarith
        have hpow11 : (Real.exp 1) ^ 11 < (2.72 : ℝ) ^ 11 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
        rw [← Real.exp_nat_mul, mul_one] at hpow11
        norm_num at hpow11 ⊢
        linarith
      have hlt4 : (Real.exp (2.75 : ℝ)) ^ 4 < (16 : ℝ) ^ 4 := h4.symm ▸ h11
      have hlt : Real.exp (2.75 : ℝ) < 16 := by
        by_contra hge
        push Not at hge
        have : (16 : ℝ) ^ 4 ≤ (Real.exp (2.75 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) hge 4
        linarith
      linarith
    linarith
  have hlog : Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
  rw [hlog]
  exact Real.log_lt_log (Real.exp_pos _) h1

/-- For all `x ≥ 16`, `1 < logLog x`. -/
theorem one_lt_logLog {x : ℝ} (hx : 16 ≤ x) : 1 < logLog x := by
  unfold logLog
  have hlog16 : Real.exp 1 < Real.log x :=
    lt_of_lt_of_le exp_one_lt_log_sixteen (Real.log_le_log (by norm_num) hx)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.log x) := Real.log_lt_log (Real.exp_pos 1) hlog16

/-- For all `x ≥ 16`, `1 < Real.log x * Real.sqrt (logLog x)`. -/
theorem one_lt_log_mul_sqrt_logLog {x : ℝ} (hx : 16 ≤ x) :
    1 < Real.log x * Real.sqrt (logLog x) := by
  have hll : 1 < logLog x := one_lt_logLog hx
  have hsqrt : 1 < Real.sqrt (logLog x) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hll
  have hlog : 1 < Real.log x := by
    have he : 1 < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    exact lt_trans he (lt_of_lt_of_le exp_one_lt_log_sixteen (Real.log_le_log (by norm_num) hx))
  nlinarith

/-- Monotonicity of `logLog` on `[16, ∞)`. -/
theorem logLog_mono {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) : logLog x ≤ logLog y := by
  unfold logLog
  have hlog_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1)
    (lt_of_lt_of_le exp_one_lt_log_sixteen (Real.log_le_log (by norm_num) hx))
  exact Real.log_le_log hlog_pos (Real.log_le_log (by linarith) hxy)

/-- Elementary growth bound: `log x * √(logLog x) ≤ 16 * √x` for all `x ≥ 16`. -/
theorem log_mul_sqrt_logLog_le {x : ℝ} (hx : 16 ≤ x) :
    Real.log x * Real.sqrt (logLog x) ≤ 16 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hll_gt : 1 < logLog x := one_lt_logLog hx
  have hlog_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1)
    (lt_of_lt_of_le exp_one_lt_log_sixteen (Real.log_le_log (by norm_num) hx))
  have hsqrt_le : Real.sqrt (logLog x) ≤ Real.log x := by
    have h1 : Real.sqrt (logLog x) ≤ logLog x := by
      have hsq : Real.sqrt (logLog x) ^ 2 ≤ (logLog x) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (logLog x)]
    have h2 : logLog x ≤ Real.log x := by
      unfold logLog
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    exact h1.trans h2
  have hlog_le : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
    have heq : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
      rw [Real.log_sqrt hs1.le, Real.log_sqrt hxpos.le]; ring
    rw [heq]
    linarith [Real.log_le_sub_one_of_pos hs2]
  have hprod : Real.log x * Real.sqrt (logLog x) ≤ (Real.log x) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsqrt_le hlog_pos.le
  have hsq : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
    have h4 : (Real.log x) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt x)) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 2
    have hr : (4 * Real.sqrt (Real.sqrt x)) ^ 2 = 16 * Real.sqrt x := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]; ring
    exact hr ▸ h4
  exact hprod.trans hsq

/-- First-moment pigeonhole criterion: if the average number of distinct prime factors on
`(N - H, N]` is at least `logLog N`, then some `n ∈ (N - H, N]` satisfies `logLog n ≤ ω(n)`. -/
theorem exists_of_sum_primeFactors_ge {N H : ℕ} (hH : 1 ≤ H) (hN : 16 + H ≤ N)
    (hsum : (H : ℝ) * logLog (N : ℝ) ≤ ∑ n ∈ Finset.Ioc (N - H) N, (n.primeFactors.card : ℝ)) :
    ∃ n ∈ Finset.Ioc (N - H) N, logLog (n : ℝ) ≤ (n.primeFactors.card : ℝ) := by
  have hcard : (Finset.Ioc (N - H) N).card = H := by
    rw [Nat.card_Ioc]; omega
  by_contra h
  push Not at h
  have hlt : ∑ n ∈ Finset.Ioc (N - H) N, (n.primeFactors.card : ℝ) <
      ∑ _n ∈ Finset.Ioc (N - H) N, logLog (N : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun n hn => ?_
    · exact Finset.card_pos.mp (by rw [hcard]; omega)
    · have h16n : 16 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        omega
      have hnN : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2
      have hmono : logLog (n : ℝ) ≤ logLog (N : ℝ) :=
        logLog_mono (by exact_mod_cast h16n) hnN
      exact lt_of_lt_of_le (h n hn) hmono
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlt
  linarith

/-- Prime-incidence double counting on an integer interval `I`: the sum of `ω(n)` over `I`
equals the sum over primes `p` of the number of multiples of `p` in `I`. -/
theorem sum_primeFactors_eq_sum_multiples (I : Finset ℕ) :
    ∑ n ∈ I, n.primeFactors.card =
      ∑ p ∈ I.biUnion Nat.primeFactors, (I.filter fun n => p ∈ n.primeFactors).card := by
  classical
  calc ∑ n ∈ I, n.primeFactors.card
      = ∑ n ∈ I, ∑ p ∈ I.biUnion Nat.primeFactors, if p ∈ n.primeFactors then 1 else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_boole]
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun h => ⟨⟨n, hn, h⟩, h⟩, fun h => h.2⟩
    _ = ∑ p ∈ I.biUnion Nat.primeFactors, ∑ n ∈ I, if p ∈ n.primeFactors then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ I.biUnion Nat.primeFactors, (I.filter fun n => p ∈ n.primeFactors).card := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]

/-- Small-prime floor bound: every interval `(a, a + H]` contains at least `H / p` multiples of
any positive integer `p`. -/
theorem card_multiples_Ioc_ge (a H p : ℕ) (hp : 0 < p) :
    H / p ≤ ((Finset.Ioc a (a + H)).filter fun n => p ∣ n).card := by
  classical
  let q := a / p
  let f : ℕ ↪ ℕ := ⟨fun j => (q + j + 1) * p, fun j₁ j₂ h => by
    have h1 : q + j₁ + 1 = q + j₂ + 1 := Nat.eq_of_mul_eq_mul_right hp h
    omega⟩
  have hsub : (Finset.range (H / p)).map f ⊆ (Finset.Ioc a (a + H)).filter fun n => p ∣ n := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
    have hjlt : j < H / p := Finset.mem_range.mp hj
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    change (a < (q + j + 1) * p ∧ (q + j + 1) * p ≤ a + H) ∧ p ∣ (q + j + 1) * p
    refine ⟨⟨?_, ?_⟩, dvd_mul_left p _⟩
    · have ha : a < (q + 1) * p := by
        have := Nat.lt_div_mul_add hp (a := a)
        dsimp [q]; linarith
      have hle : (q + 1) * p ≤ (q + j + 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    · have hqle : q * p ≤ a := Nat.div_mul_le_self a p
      have hHle : (j + 1) * p ≤ (H / p) * p := Nat.mul_le_mul_right p (by omega)
      have hdiv : (H / p) * p ≤ H := Nat.div_mul_le_self H p
      have hexp : (q + j + 1) * p = q * p + (j + 1) * p := by ring
      omega
  calc H / p = (Finset.range (H / p)).card := (Finset.card_range _).symm
    _ = ((Finset.range (H / p)).map f).card := (Finset.card_map _).symm
    _ ≤ ((Finset.Ioc a (a + H)).filter fun n => p ∣ n).card := Finset.card_le_card hsub

/-- Unconditional primorial interval bound: for every `k : ℕ`, let `P_k` be the product of the
first `k` primes. Every `x ≥ 16 + P_k` satisfies that `(x - P_k, x]` contains an integer `n ≥ 16`
with `k ≤ n.primeFactors.card`. -/
theorem exists_primorial_multiple (k : ℕ) (x : ℝ)
    (hx : (16 : ℝ) + ((∏ i ∈ Finset.range k, Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ x) :
    ∃ n : ℕ, 16 ≤ n ∧ k ≤ n.primeFactors.card ∧
      x - ((∏ i ∈ Finset.range k, Nat.nth Nat.Prime i : ℕ) : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ x := by
  let P : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i
  have hnth_prime : ∀ i : ℕ, (Nat.nth Nat.Prime i).Prime :=
    fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hPpos : 0 < P := Finset.prod_pos fun i _ => (hnth_prime i).pos
  let N : ℕ := Nat.floor x
  have h16PN : 16 + P ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNP : P ≤ N := by omega
  let m : ℕ := N / P
  have hmpos : 1 ≤ m := Nat.div_pos hNP hPpos
  let n : ℕ := m * P
  have hn_pos : 0 < n := Nat.mul_pos hmpos hPpos
  have hsub : (Finset.range k).image (Nat.nth Nat.Prime) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hnth_prime i, ?_, hn_pos.ne'⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) m
  have hinj : Set.InjOn (Nat.nth Nat.Prime) ↑(Finset.range k) := fun i _ j _ h =>
    Nat.nth_injective Nat.infinite_setOfPred_prime h
  have hkcard : k ≤ n.primeFactors.card := by
    calc k = (Finset.range k).card := (Finset.card_range k).symm
      _ = ((Finset.range k).image (Nat.nth Nat.Prime)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ n.primeFactors.card := Finset.card_le_card hsub
  have hn_le_N : n ≤ N := Nat.div_mul_le_self N P
  have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn_le_N).trans (Nat.floor_le (by linarith))
  have hN_lt : N < n + P := by
    have := Nat.lt_div_mul_add hPpos (a := N)
    dsimp [n, m]; omega
  have h16n : 16 ≤ n := by omega
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hgt : x - (P : ℝ) < (n : ℝ) := by
    have hcast : (N + 1 : ℝ) ≤ (n : ℝ) + (P : ℝ) := by exact_mod_cast hN_lt
    linarith
  exact ⟨n, h16n, hkcard, hgt, hn_le_x⟩

/-- Uniform lower bound on the short-interval average of `ω(n)` on windows of length
`H = ⌊C log N √(logLog N)⌋` (for all sufficiently large `C` and `N`). -/
def H1 : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C →
    ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      let H : ℕ := Nat.floor (C * Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ)))
      (H : ℝ) * (logLog (N : ℝ) - (logLog (N : ℝ)) ^ ((1 : ℝ) / 4)) ≤
        ∑ n ∈ Finset.Ioc (N - H) N, (n.primeFactors.card : ℝ)

/-- Upper fluctuation on moderate-deficit windows: whenever a short interval `(N - H, N]` of
length `H = ⌊C log N √(logLog N)⌋` has average `ω` within `(logLog N)^(1/4)` below `logLog N`,
some `n ∈ (N - H, N]` achieves `ω(n) ≥ logLog n`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ C : ℝ, C₂ ≤ C →
    ∃ N₂ : ℕ, 16 ≤ N₂ ∧ ∀ N : ℕ, N₂ ≤ N →
      let H : ℕ := Nat.floor (C * Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ)))
      (H : ℝ) * (logLog (N : ℝ) - (logLog (N : ℝ)) ^ ((1 : ℝ) / 4)) ≤
          ∑ n ∈ Finset.Ioc (N - H) N, (n.primeFactors.card : ℝ) →
        (∑ n ∈ Finset.Ioc (N - H) N, (n.primeFactors.card : ℝ)) < (H : ℝ) * logLog (N : ℝ) →
          ∃ n ∈ Finset.Ioc (N - H) N, logLog (n : ℝ) ≤ (n.primeFactors.card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2604_15042.main := by
  rintro ⟨C₁, hC₁pos, hH1⟩ ⟨C₂, hC₂pos, hH2⟩
  let C₀ : ℝ := max 1 (max C₁ C₂)
  have hC₀ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀pos : 0 < C₀ := by linarith
  obtain ⟨N₁, hN₁16, havg⟩ := hH1 C₀ ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨N₂, hN₂16, hfluct⟩ := hH2 C₀ ((le_max_right _ _).trans (le_max_right _ _))
  let M : ℕ := Nat.ceil ((32 * (C₀ + 1)) ^ 2) + 64
  let N₀ : ℕ := max (max N₁ N₂) M
  refine ⟨C₀ + 1, (N₀ : ℝ), by linarith, ?_, ?_⟩
  · have : 16 ≤ N₀ := le_trans hN₁16 ((le_max_left _ _).trans (le_max_left _ _))
    exact_mod_cast this
  · intro x hx
    let N : ℕ := Nat.floor x
    have hN₀le : N₀ ≤ N := Nat.le_floor hx
    have hN₁le : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN₀le
    have hN₂le : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN₀le
    have hMle : M ≤ N := (le_max_right _ _).trans hN₀le
    have h16N : 16 ≤ N := le_trans hN₁16 hN₁le
    have h16N_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16N
    let H : ℕ := Nat.floor (C₀ * Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ)))
    have hH_pos : 1 ≤ H := by
      have hgt1 : 1 < Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ)) :=
        one_lt_log_mul_sqrt_logLog h16N_real
      have hge1 : (1 : ℝ) ≤ C₀ * (Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ))) := by nlinarith
      exact Nat.le_floor (by rw [Nat.cast_one, mul_assoc]; exact hge1)
    have hH_le_half : 16 + H ≤ N := by
      have hbound : C₀ * Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ)) ≤
          16 * C₀ * Real.sqrt (N : ℝ) := by
        have := log_mul_sqrt_logLog_le h16N_real
        rw [mul_assoc]; nlinarith
      have hHle : (H : ℝ) ≤ 16 * C₀ * Real.sqrt (N : ℝ) :=
        (Nat.floor_le (by
          have := one_lt_log_mul_sqrt_logLog h16N_real
          rw [mul_assoc]; nlinarith)).trans hbound
      have hsqrtN : 32 * (C₀ + 1) ≤ Real.sqrt (N : ℝ) := by
        have hsq : (32 * (C₀ + 1)) ^ 2 ≤ (N : ℝ) := by
          have h1 : (32 * (C₀ + 1)) ^ 2 ≤ (Nat.ceil ((32 * (C₀ + 1)) ^ 2) : ℝ) := Nat.le_ceil _
          have h2 : Nat.ceil ((32 * (C₀ + 1)) ^ 2) ≤ N := by omega
          exact h1.trans (by exact_mod_cast h2)
        rw [Real.le_sqrt (by linarith) (by linarith)]
        exact hsq
      have hhalf : 16 * C₀ * Real.sqrt (N : ℝ) ≤ (N : ℝ) / 2 := by
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt (by linarith)
        nlinarith
      have h64 : (64 : ℝ) ≤ (N : ℝ) := by
        have : 64 ≤ N := by omega
        exact_mod_cast this
      have hreal : (16 : ℝ) + (H : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast hreal
    have hlow := havg N hN₁le
    have hex : ∃ n ∈ Finset.Ioc (N - H) N, logLog (n : ℝ) ≤ (n.primeFactors.card : ℝ) := by
      by_cases hge : (H : ℝ) * logLog (N : ℝ) ≤
          ∑ n ∈ Finset.Ioc (N - H) N, (n.primeFactors.card : ℝ)
      · exact exists_of_sum_primeFactors_ge hH_pos hH_le_half hge
      · push Not at hge
        exact hfluct N hN₂le hlow hge
    obtain ⟨n, hnI, hω⟩ := hex
    have h16n : 16 ≤ n := by
      have := (Finset.mem_Ioc.mp hnI).1
      omega
    have hn_le_x : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hnI).2).trans (Nat.floor_le (by linarith))
    have hH_le_x : (H : ℝ) ≤ C₀ * Real.log x * Real.sqrt (logLog x) := by
      have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hlog : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hNx
      have hll : logLog (N : ℝ) ≤ logLog x := logLog_mono h16N_real hNx
      have hsqrt : Real.sqrt (logLog (N : ℝ)) ≤ Real.sqrt (logLog x) := Real.sqrt_le_sqrt hll
      have hpos1 : 0 ≤ Real.log (N : ℝ) := (lt_trans (Real.exp_pos 1)
        (lt_of_lt_of_le exp_one_lt_log_sixteen (Real.log_le_log (by norm_num) h16N_real))).le
      have hpos2 : 0 ≤ Real.sqrt (logLog (N : ℝ)) := Real.sqrt_nonneg _
      have hmul : Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ)) ≤
          Real.log x * Real.sqrt (logLog x) :=
        mul_le_mul hlog hsqrt hpos2 (hpos1.trans hlog)
      have hfl : (H : ℝ) ≤ C₀ * Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ)) :=
        Nat.floor_le (mul_nonneg (mul_nonneg hC₀pos.le hpos1) hpos2)
      have hmulC : C₀ * Real.log (N : ℝ) * Real.sqrt (logLog (N : ℝ)) ≤
          C₀ * Real.log x * Real.sqrt (logLog x) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul hC₀pos.le
      exact hfl.trans hmulC
    have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1_lt : 1 < Real.log x * Real.sqrt (logLog x) :=
      one_lt_log_mul_sqrt_logLog (h16N_real.trans (Nat.floor_le (by linarith)))
    have hn_gt_NH : (N : ℝ) - (H : ℝ) < (n : ℝ) := by
      have hnat : N - H < n := (Finset.mem_Ioc.mp hnI).1
      have hsub : ((N - H : ℕ) : ℝ) = (N : ℝ) - (H : ℝ) := Nat.cast_sub (by omega)
      rw [← hsub]
      exact_mod_cast hnat
    refine ⟨n, h16n, hω, ?_, hn_le_x⟩
    linarith

end OMA.R_arxiv_2604_15042_R1
