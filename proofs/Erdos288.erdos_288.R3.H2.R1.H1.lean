import OMAReductions.R_Erdos288_erdos_288_R3_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Nagura's prime interval theorem

For every natural number `x ≥ 25`, there is a prime in `(x, 6*x/5]`.
Nagura proved the theorem in Proc. Japan Acad. 28 (1952), 177–183.

The large-input proof uses fourteen factorial terms with arguments
`k*x/90`. Their floor combination has period one and is bounded above by
the indicator of `[1/108, 1/90)` on the first period. A finite certificate
checks this property at every possible breakpoint. The factorial
expansion in von Mangoldt weights isolates the required interval.
Chebyshev bounds control the repeated periods and the prime powers.
For the smaller inputs, a list of 88 verified primes covers the range.
-/

open Finset

private def plus : Finset ℕ := {2, 5, 7, 11, 18, 30, 45, 108}
private def minus : Finset ℕ := {9, 15, 22, 36, 54, 90}

private def floorWeight (a b : ℕ) : ℤ :=
  (∑ k ∈ plus, ((k * a / b : ℕ) : ℤ)) -
    (∑ k ∈ minus, ((k * a / b : ℕ) : ℤ))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem floorCertificate : ∀ a b : Fin 109, (a : ℕ) < b →
    floorWeight a b ≤ (if (b : ℕ) ≤ 108 * a ∧ 90 * (a : ℕ) < b then 1 else 0) := by
  decide +kernel

private theorem inPlus (k : ℕ) (hk : k ∈ plus) : k ∈ Icc 1 108 := by
  simp [plus] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem inMinus (k : ℕ) (hk : k ∈ minus) : k ∈ Icc 1 108 := by
  simp [minus] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Below one, the floor values agree with the left endpoint of a finite interval. -/
private theorem floorWeight_unit (a b : ℕ) (hb : 0 < b) (ha : a < b) :
    floorWeight a b ≤ (if b ≤ 108 * a ∧ 90 * a < b then 1 else 0) := by
  let f : ℕ → ℚ := fun i => ((i * a / b : ℕ) : ℚ) / i
  obtain ⟨k, hk, hmax⟩ := (Icc 1 108).exists_max_image f ⟨1, by decide⟩
  obtain ⟨hkpos, hkbound⟩ := mem_Icc.mp hk
  let j := k * a / b
  have hjk : j < k := (Nat.div_lt_iff_lt_mul hb).2 (Nat.mul_lt_mul_of_pos_left ha hkpos)
  have hf (i : ℕ) (hi : i ∈ Icc 1 108) : i * a / b = i * j / k := by
    have hip := (mem_Icc.mp hi).1
    apply le_antisymm
    · have h := (div_le_div_iff₀ (by exact_mod_cast hip : (0 : ℚ) < i)
        (by exact_mod_cast hkpos : (0 : ℚ) < k)).1 (hmax i hi)
      apply (Nat.le_div_iff_mul_le hkpos).2
      rw [Nat.mul_comm i j]
      exact_mod_cast h
    · apply (Nat.le_div_iff_mul_le hb).2
      apply Nat.le_of_mul_le_mul_right _ hkpos
      calc
        i * j / k * b * k = (k * (i * j / k)) * b := by ac_rfl
        _ ≤ i * j * b := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
        _ = i * (b * j) := by ac_rfl
        _ ≤ i * (k * a) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ = i * a * k := by ac_rfl
  have heq : floorWeight a b = floorWeight j k := by
    unfold floorWeight
    congr 1
    · exact sum_congr rfl fun i hi => by rw [hf i (inPlus i hi)]
    · exact sum_congr rfl fun i hi => by rw [hf i (inMinus i hi)]
  have h108 : b ≤ 108 * a ↔ k ≤ 108 * j := by
    simpa [hf 108 (by decide)] using
      ((Nat.le_div_iff_mul_le (x := 1) (y := 108 * a) hb).symm.trans
        (show 1 ≤ 108 * a / b ↔ k ≤ 108 * j by
          rw [hf 108 (by decide), Nat.le_div_iff_mul_le hkpos, one_mul]))
  have h90 : 90 * a < b ↔ 90 * j < k := by
    simpa only [one_mul] using (show 90 * a < 1 * b ↔ 90 * j < 1 * k by
      rw [← Nat.div_lt_iff_lt_mul hb, ← Nat.div_lt_iff_lt_mul hkpos, hf 90 (by decide)])
  have hfin := floorCertificate ⟨j, by omega⟩ ⟨k, by omega⟩ hjk
  simpa only [heq, h108, h90] using hfin

private theorem slopes : (∑ k ∈ plus, (k : ℤ)) = ∑ k ∈ minus, (k : ℤ) := by
  decide

private theorem floorWeight_period (a b : ℕ) (hb : 0 < b) :
    floorWeight a b = floorWeight (a % b) b := by
  have hterm (k : ℕ) : k * a / b = k * (a % b) / b + k * (a / b) := by
    conv_lhs => rw [← Nat.mod_add_div a b]
    rw [Nat.mul_add, show k * (b * (a / b)) = b * (k * (a / b)) by ac_rfl,
      Nat.add_mul_div_left _ _ hb]
  unfold floorWeight
  conv_lhs => simp only [hterm, Nat.cast_add, Nat.cast_mul, sum_add_distrib, ← sum_mul]
  rw [slopes]
  ring

private theorem floorWeight_bound (x d : ℕ) (hd : 0 < d) :
    floorWeight x (90*d) ≤
      (if d ≤ x / 90 then 1 else 0) + (if x < d ∧ 5 * d ≤ 6 * x then 1 else 0) := by
  have hb : 0 < 90 * d := by omega
  rw [floorWeight_period _ _ hb]
  apply (floorWeight_unit _ _ hb (Nat.mod_lt _ hb)).trans
  by_cases hs : d ≤ x / 90
  · rw [if_pos hs]
    split <;> split <;> omega
  · rw [if_neg hs, zero_add, Nat.mod_eq_of_lt (by omega : x < 90 * d)]
    have heq : (90 * d ≤ 108 * x ∧ 90 * x < 90 * d) ↔ x < d ∧ 5 * d ≤ 6 * x := by omega
    simp only [heq, le_refl]

open Finset Real

private theorem factorialMangoldt (b : ℕ) (a : ℕ) (ha : a ≤ b) :
    log (a.factorial : ℝ) = ∑ d ∈ Icc 1 b, (a / d : ℕ) * ArithmeticFunction.vonMangoldt d := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
      ih (by omega)]
    have hdivisors : (Icc 1 b).filter (fun d => d ∣ a + 1) = (a + 1).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans ha⟩, h⟩
    conv_rhs =>
      simp only [Nat.succ_div, Nat.cast_add, add_mul, sum_add_distrib]
    have hcast (d : ℕ) : (((if d ∣ a + 1 then 1 else 0 : ℕ) : ℝ) *
        ArithmeticFunction.vonMangoldt d) =
        if d ∣ a + 1 then ArithmeticFunction.vonMangoldt d else 0 := by
      split <;> simp_all
    simp only [hcast, ← sum_filter, hdivisors, ArithmeticFunction.vonMangoldt_sum]
    ring

private noncomputable def phi (t : ℝ) : ℝ := t * log t - t

private theorem phiUpper {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    phi v ≤ phi u + (v - u) * log v := by
  have hv : 0 < v := hu.trans_le huv
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hu)) hu.le
  rw [Real.log_div hv.ne' hu.ne', show u * (v / u - 1) = v - u by
    field_simp] at h
  unfold phi
  linarith only [h, show v * log v - u * log u - (v-u)*log v =
    u * (log v - log u) by ring]

private theorem factorialLogSum (n : ℕ) :
    ∑ i ∈ range n, log ((i : ℝ) + 1) = log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one, add_comm]

private theorem factorialIntegrals (n : ℕ) (hn : 1 ≤ n) :
    phi (n : ℝ) + 1 ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ phi ((n : ℝ) + 1) + 1 := by
  have mono (m : ℕ) : MonotoneOn log (Set.Icc (1 : ℝ) (1 + m)) :=
    Real.strictMonoOn_log.monotoneOn.mono (fun _ h => lt_of_lt_of_le zero_lt_one h.1)
  constructor
  · have h := (mono (n-1)).integral_le_sum
    have hlen : (1 : ℝ) + ↑(n - 1) = n := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      ring
    rw [hlen, integral_log, Real.log_one, mul_zero, sub_zero] at h
    have hsum := factorialLogSum n
    rw [show n = (n - 1) + 1 by omega, sum_range_succ', Nat.sub_add_cancel hn] at hsum
    have hsum' : ∑ i ∈ range (n - 1), log ((1 : ℝ) + ↑(i + 1)) =
        log (n.factorial : ℝ) := by
      simpa [Nat.cast_add, Real.log_one, add_assoc, add_left_comm, add_comm] using hsum
    rw [hsum'] at h
    exact h
  · have h := (mono n).sum_le_integral
    rw [show (∑ i ∈ range n, log (1 + (i : ℝ))) = log (n.factorial : ℝ) by
      simpa only [add_comm] using factorialLogSum n, integral_log, Real.log_one, mul_zero,
      sub_zero] at h
    simpa [phi, add_comm] using h

private theorem factorialError (x k : ℕ) (hx : 90 ≤ x) (hk : 1 ≤ k) (hku : k ≤ 108) :
    |log (((k * x / 90).factorial : ℕ) : ℝ) - phi ((k : ℝ) * x / 90)| ≤
      1 + log (2 * (x : ℝ)) := by
  let n := k * x / 90
  let t : ℝ := (k : ℝ) * x / 90
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le (by decide)).2
    (by simpa using hx.trans (Nat.le_mul_of_pos_left _ hk))
  have ht : (n : ℝ) ≤ t := by
    dsimp [n, t]
    exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := k*x) (n := 90))
  have htn : t < (n : ℝ) + 1 := by
    have hlt := (Nat.div_lt_iff_lt_mul (k := 90) (x := k*x) (y := n+1) (by decide)).1
      (by change n < n + 1; omega)
    dsimp [t]
    apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 90)).2
    exact_mod_cast hlt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have htpos := hnpos.trans_le ht
  have htupper : t + 1 ≤ 2 * (x : ℝ) := by
    have hx' : (90 : ℝ) ≤ x := by exact_mod_cast hx
    have hk' : (k : ℝ) ≤ 108 := by exact_mod_cast hku
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_right hk' (by positivity : (0 : ℝ) ≤ x)]
  have hlog₀ : 0 ≤ log t := Real.log_nonneg ((by exact_mod_cast hn : (1 : ℝ) ≤ n).trans ht)
  have hlog₁ : 0 ≤ log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hl₀ : log t ≤ log (2 * (x : ℝ)) := Real.log_le_log htpos (by linarith)
  have hl₁ : log ((n : ℝ) + 1) ≤ log (2 * (x : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h₀ := phiUpper hnpos ht
  have h₁ := phiUpper htpos htn.le
  have hb := factorialIntegrals n hn
  have hm₀ : (t - (n : ℝ)) * log t ≤ log t := by
    simpa using mul_le_mul_of_nonneg_right (show t - (n : ℝ) ≤ 1 by linarith) hlog₀
  have hm₁ : ((n : ℝ) + 1 - t) * log ((n : ℝ) + 1) ≤ log ((n : ℝ) + 1) := by
    simpa using mul_le_mul_of_nonneg_right (show (n : ℝ) + 1 - t ≤ 1 by linarith) hlog₁
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

open scoped ArithmeticFunction
open Chebyshev

private noncomputable def factorialBlock (x : ℕ) : ℝ :=
  (∑ k ∈ plus, Real.log (((k*x/90).factorial : ℕ) : ℝ)) -
    (∑ k ∈ minus, Real.log (((k*x/90).factorial : ℕ) : ℝ))

private theorem factorialBlockUpper (x : ℕ) :
    factorialBlock x ≤ ψ ((x / 90 : ℕ) : ℝ) + ψ ((6 * x / 5 : ℕ) : ℝ) - ψ x := by
  let b := 6*x/5
  let a := x/90
  have hxb : x ≤ b := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have hax : a ≤ x := Nat.div_le_self _ _
  have expand (S : Finset ℕ) (hS : S ⊆ Icc 1 108) :
      (∑ k ∈ S, Real.log (((k * x / 90).factorial : ℕ) : ℝ)) =
        ∑ d ∈ Icc 1 b, (∑ k ∈ S, ((k * x / (90*d) : ℕ) : ℝ)) * Λ d := by
    calc
      _ = ∑ k ∈ S, ∑ d ∈ Icc 1 b, ((k * x / (90*d) : ℕ) : ℝ) * Λ d := by
        apply sum_congr rfl
        intro k hk
        have hk' := (mem_Icc.mp (hS hk)).2
        have hle : k*x/90 ≤ b := by
          apply (Nat.div_le_div_right (Nat.mul_le_mul_right x hk')).trans
          omega
        simpa only [Nat.div_div_eq_div_mul] using factorialMangoldt b (k*x/90) hle
      _ = _ := by rw [sum_comm]; simp only [sum_mul]
  unfold factorialBlock
  rw [expand plus inPlus, expand minus inMinus, ← sum_sub_distrib]
  have fold : ∀ d ∈ Icc 1 b,
      (∑ k ∈ plus, ((k*x/(90*d) : ℕ) : ℝ)) * Λ d -
      (∑ k ∈ minus, ((k*x/(90*d) : ℕ) : ℝ)) * Λ d =
      (floorWeight x (90*d) : ℝ) * Λ d := by
    intro d _
    simp only [floorWeight, Int.cast_sub, Int.cast_sum, Int.cast_natCast, sub_mul]
  rw [sum_congr rfl fold]
  have hbound (d : ℕ) (hd : d ∈ Icc 1 b) :
      (floorWeight x (90*d) : ℝ) * Λ d ≤
        (if d ≤ a then Λ d else 0) + (if d ≤ x then 0 else Λ d) := by
    obtain ⟨hd₀, hd₁⟩ := mem_Icc.mp hd
    have hdlast : 5*d ≤ 6*x := by
      have h := (Nat.le_div_iff_mul_le (by decide)).1 hd₁
      omega
    have hw := floorWeight_bound x d hd₀
    have hprod (m : ℤ) (hm : floorWeight x (90*d) ≤ m) :
        (floorWeight x (90*d) : ℝ) * Λ d ≤ (m : ℝ) * Λ d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ArithmeticFunction.vonMangoldt_nonneg
    by_cases hda : d ≤ a
    · have hdx := hda.trans hax
      have hnot : ¬ (x < d ∧ 5 * d ≤ 6 * x) := by omega
      simpa [hda, hdx] using hprod 1 (by simpa [a, hda, hnot] using hw)
    · by_cases hdx : d ≤ x
      · have hnot : ¬ (x < d ∧ 5 * d ≤ 6 * x) := by omega
        simpa [hda, hdx] using hprod 0 (by simpa [a, hda, hnot] using hw)
      · have hlt : x < d := lt_of_not_ge hdx
        simpa [hda, hdx] using hprod 1 (by simpa [a, hda, hlt, hdlast] using hw)
  refine (sum_le_sum hbound).trans ?_
  have hfilter (c : ℕ) (hc : c ≤ b) : (Icc 1 b).filter (fun d => d ≤ c) = Icc 1 c := by
    ext d
    simp only [mem_filter, mem_Icc]
    omega
  rw [sum_add_distrib, ← sum_filter, hfilter a (hax.trans hxb)]
  have hsplit := sum_filter_add_sum_filter_not (s := Icc 1 b) (p := fun d => d ≤ x)
    (fun d => Λ d)
  rw [hfilter x hxb] at hsplit
  have hbnd (n : ℕ) : Ioc 0 n = Icc 1 n := by
    ext d
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [Chebyshev.psi, Nat.floor_natCast, hbnd]
  change _ ≤ (∑ d ∈ Icc 1 a, Λ d) + (∑ d ∈ Icc 1 b, Λ d) - ∑ d ∈ Icc 1 x, Λ d
  have he : (∑ d ∈ Icc 1 b, if d ≤ x then (0 : ℝ) else Λ d) =
      ∑ d ∈ (Icc 1 b).filter (fun d => ¬d ≤ x), Λ d := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hd : d ≤ x <;> simp [hd]
  rw [he]
  linarith

private noncomputable def logSlope : ℝ :=
  (∑ k ∈ plus, (k : ℝ) * log k) - ∑ k ∈ minus, (k : ℝ) * log k

set_option maxRecDepth 20000 in
private theorem logSlope_bound : (5 / 2 : ℝ) ≤ logSlope := by
  let p := ∏ k ∈ plus, k ^ k
  let q := ∏ k ∈ minus, k ^ k
  have hp : 0 < p := by decide
  have hq : 0 < q := by decide
  have hpq : 14*q ≤ p := by decide +kernel
  have hlog (S : Finset ℕ) (hS : S ⊆ Icc 1 108) :
      log ((∏ k ∈ S, k^k : ℕ) : ℝ) = ∑ k ∈ S, (k : ℝ) * log k := by
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow]
    · intro k hk
      have hk' := (mem_Icc.mp (hS hk)).1
      positivity
  have h₁ : log 14 + log (q : ℝ) ≤ log (p : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hpq
  have h₂ : 15 * log 2 ≤ 4 * log 14 := by
    have hpow : log ((2 : ℝ)^15) ≤ log ((14 : ℝ)^4) :=
      Real.log_le_log (by positivity) (by norm_num)
    simpa [Real.log_pow] using hpow
  change (5/2 : ℝ) ≤ (∑ k ∈ plus, (k : ℝ) * log k) -
    ∑ k ∈ minus, (k : ℝ) * log k
  rw [← hlog plus inPlus, ← hlog minus inMinus]
  change (5/2 : ℝ) ≤ log (p : ℝ) - log (q : ℝ)
  linarith [Real.log_two_gt_d9]

private theorem factorialBlockLower (x : ℕ) (hx : 90 ≤ x) :
    (5 / 2 : ℝ) * x / 90 - 14 * (1 + log (2 * x)) ≤ factorialBlock x := by
  let u : ℝ := (x : ℝ) / 90
  let E : ℝ := 1 + log (2 * x)
  have hu : 0 < u := by dsimp [u]; positivity
  have hphi (k : ℕ) (hk : 1 ≤ k) :
      phi ((k : ℝ)*u) = u*((k : ℝ)*log k) + k*(u*log u-u) := by
    unfold phi
    rw [Real.log_mul (by positivity) hu.ne']
    ring
  have phiSum (S : Finset ℕ) (hS : S ⊆ Icc 1 108) :
      (∑ k ∈ S, phi ((k : ℝ)*u)) =
        u * (∑ k ∈ S, (k : ℝ)*log k) + (∑ k ∈ S, (k : ℝ)) * (u*log u-u) := by
    calc
      _ = ∑ k ∈ S, (u*((k : ℝ)*log k) + k*(u*log u-u)) :=
        sum_congr rfl fun k hk => hphi k (mem_Icc.mp (hS hk)).1
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  have hslopes : (∑ k ∈ plus, (k : ℝ)) = ∑ k ∈ minus, (k : ℝ) := by
    simpa only [Int.cast_sum, Int.cast_natCast] using
      congrArg (fun r : ℤ => (r : ℝ)) slopes
  have combine :
      (∑ k ∈ plus, phi ((k : ℝ)*u)) - (∑ k ∈ minus, phi ((k : ℝ)*u)) = u*logSlope := by
    rw [phiSum plus inPlus, phiSum minus inMinus, hslopes, logSlope]
    ring
  have approx (S : Finset ℕ) (hS : S ⊆ Icc 1 108) :
      ((∑ k ∈ S, phi ((k : ℝ)*u)) - (S.card : ℝ)*E ≤
        ∑ k ∈ S, log (((k*x/90).factorial : ℕ) : ℝ)) ∧
      ((∑ k ∈ S, log (((k*x/90).factorial : ℕ) : ℝ)) ≤
        (∑ k ∈ S, phi ((k : ℝ)*u)) + (S.card : ℝ)*E) := by
    have hb (k : ℕ) (hk : k ∈ S) :=
      abs_le.mp (factorialError x k hx (mem_Icc.mp (hS hk)).1 (mem_Icc.mp (hS hk)).2)
    constructor
    · rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      apply sum_le_sum
      intro k hk
      have h := (hb k hk).1
      dsimp [E, u]
      rw [mul_div_assoc] at h
      linarith
    · rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      apply sum_le_sum
      intro k hk
      have h := (hb k hk).2
      dsimp [E, u]
      rw [mul_div_assoc] at h
      linarith
  have hp := (approx plus inPlus).1
  have hm := (approx minus inMinus).2
  rw [show plus.card = 8 by decide] at hp
  rw [show minus.card = 6 by decide] at hm
  have hmain := mul_le_mul_of_nonneg_left logSlope_bound hu.le
  dsimp [factorialBlock, u, E] at *
  linarith

private theorem largeBranch (x : ℕ) (hx : 100000000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 5*p ≤ 6*x := by
  let a := x / 90
  let b := 6 * x / 5
  have hax : (a : ℝ) ≤ (x : ℝ) / 90 := Nat.cast_div_le
  have hbx : (b : ℝ) ≤ (6 / 5 : ℝ) * x := by
    have h := Nat.cast_div_le (α := ℝ) (m := 6*x) (n := 5)
    push_cast at h
    linarith
  have hxb : x ≤ b := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have ha₁ : (1 : ℝ) ≤ a := by
    exact_mod_cast (show 1 ≤ a by dsimp [a]; omega)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hx₀ : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hxlarge : (100000000 : ℝ) ≤ x := by exact_mod_cast hx
  let s := √(x : ℝ)
  let L := log (2 * (x : ℝ))
  have hsnonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s^2 = x := Real.sq_sqrt hx₀.le
  have hslarge : (10000 : ℝ) ≤ s := by
    calc
      _ = √((10000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ s := Real.sqrt_le_sqrt (by linarith only [hxlarge])
  have hLnonneg : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlogConstant : log (200000000 : ℝ) ≤ 20 := by
    calc
      _ ≤ log ((2 : ℝ) ^ 28) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 28 * log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hL : L ≤ s / 500 := by
    let w := s / 10000
    have hw : 1 ≤ w := by dsimp [w]; linarith
    have he : 2 * (x : ℝ) = 200000000 * w ^ 2 := by dsimp [w]; nlinarith only [hss]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < w by linarith)
    dsimp [L]
    rw [he, Real.log_mul (by norm_num : (200000000 : ℝ) ≠ 0)
      (pow_ne_zero _ (show w ≠ 0 by linarith)), Real.log_pow]
    norm_num
    dsimp [w] at hlog
    linarith
  have hsx : s ≤ (x : ℝ) / 10000 := by
    nlinarith only [hss, mul_nonneg (sub_nonneg.mpr hslarge) hsnonneg]
  have hfactorialError : 14 * (1 + L) ≤ (x : ℝ) / 1000 := by linarith
  have hlog4 : log (4 : ℝ) ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hloga : log (a : ℝ) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlogb : log (b : ℝ) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hsa : √(a : ℝ) ≤ s / 9 := by
    calc
      _ ≤ √((s / 9) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hss, hax, hx₀])
      _ = s / 9 := Real.sqrt_sq (by positivity)
  have hsb : √(b : ℝ) ≤ 3 * s / 2 := by
    calc
      _ ≤ √((3 * s / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hss, hbx, hx₀])
      _ = 3 * s / 2 := Real.sqrt_sq (by positivity)
  have hsmall : ψ (a : ℝ) ≤ (7 / (5 * 90) + 1 / 2250 : ℝ) * x := by
    calc
      _ ≤ log 4 * (a : ℝ) + 2 * √(a : ℝ) * log a := Chebyshev.psi_le ha₁
      _ ≤ (7/5) * ((x : ℝ) / 90) + 2 * (s/9) * (s/500) := by
        gcongr
        exact hloga.trans hL
      _ = _ := by nlinarith only [hss]
  have hpowers : ψ (b : ℝ) - θ (b : ℝ) ≤ (3 / 500 : ℝ)*x := by
    calc
      _ ≤ 2 * √(b : ℝ) * log b := Chebyshev.psi_sub_theta_le hb₁
      _ ≤ 2 * (3*s/2) * (s/500) := by
        gcongr
        exact hlogb.trans hL
      _ = _ := by nlinarith only [hss]
  by_contra! h
  have hset : Nat.primesLE b = Nat.primesLE x := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hprime⟩
      refine ⟨le_of_not_gt fun hlt => ?_, hprime⟩
      have hr := h p hprime hlt
      dsimp [b] at hp
      omega
    · exact fun hp => ⟨hp.1.trans hxb, hp.2⟩
  have htheta : θ (b : ℝ) = θ (x : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, hset]
  have hup := factorialBlockUpper x
  change factorialBlock x ≤ ψ (a : ℝ) + ψ (b : ℝ) - ψ (x : ℝ) at hup
  have hlow := factorialBlockLower x (by omega)
  change (5 / 2 : ℝ) * x / 90 - 14 * (1 + L) ≤ factorialBlock x at hlow
  linarith only [hup, hlow, hsmall, hpowers, htheta, Chebyshev.theta_le_psi (x : ℝ),
    hfactorialError, hx₀]


/-- This prime list certifies contiguous intervals starting at 25. -/
private def primeWindows : List ℕ := [
  29, 31, 37, 43, 47, 53, 61, 73, 83,
  97, 113, 131, 157, 181, 211, 251, 293, 349,
  409, 487, 577, 691, 829, 991, 1187, 1423, 1699,
  2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609,
  10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221,
  53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977,
  273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081, 1176089,
  1411297, 1693553, 2032253, 2438693, 2926421, 3511693, 4214009, 5056781, 6068137,
  7281751, 8738101, 10485721, 12582853, 15099419, 18119291, 21743131, 26091727, 31310047,
  37572053, 45086453, 54103739, 64924481, 77909357, 93491221, 112189457]

private def covers : ℕ → List ℕ → Prop
  | _, [] => True
  | a, p :: ps => p.Prime ∧ a < p ∧ 5*p ≤ 6*a ∧ covers p ps

private theorem covers_sound {a x : ℕ} (ps : List ℕ) (hc : covers a ps)
    (hax : a ≤ x) (hxt : x < ps.getLastD a) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 5*p ≤ 6*x := by
  induction ps generalizing a with
  | nil => simp at hxt; omega
  | cons p ps ih =>
    obtain ⟨hp, hap, hratio, htail⟩ := hc
    by_cases hxp : x < p
    · exact ⟨p, hp, hxp, by omega⟩
    · have hlast : (p :: ps).getLastD a = ps.getLastD p := by cases ps <;> rfl
      exact ih htail (by omega) (hlast ▸ hxt)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem covers_checked : covers 25 primeWindows := by
  norm_num [primeWindows, covers]

private theorem finiteBranch (x : ℕ) (hx : 25 ≤ x) (hlarge : x < 100000000) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 5*p ≤ 6*x :=
  covers_sound primeWindows covers_checked hx (hlarge.trans_le (by decide))

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R1.H1 := by
  intro x hx
  by_cases h : 100000000 ≤ x
  · exact largeBranch x h
  · exact finiteBranch x hx (lt_of_not_ge h)
