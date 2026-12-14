import OMAStatements.S_oeis_a165660

/-!
Reduction of the A165660 prime-remainder ratio to a finite ten-window check and two
explicit bounds for Chebyshev's theta function. For primes above 10,000,000, nineteen
quotient intervals suffice. On interval k the signed weight changes sign at 3p/(3k+1).

Credit: @BulletproofXXII for the prime-window identities, general Abel estimate and
upper quotient-bucket bound in the original A165660 R1 reduction.
-/

namespace OMA.R_oeis_a165660_R2

open Finset OMA.S_oeis_a165660

private def primes (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime

private def countPrimes (x : ℕ) : ℤ := (primes x).card

private def sumPrimes (x : ℕ) : ℤ := ∑ q ∈ primes x, (q : ℤ)

private def window (p K : ℕ) : ℤ :=
  let c := p / (K + 1)
  (p : ℤ) * (countPrimes p - countPrimes c) -
    ∑ k ∈ Icc 1 K, (sumPrimes (p / k) - sumPrimes c)

private theorem mem_primes {q x : ℕ} : q ∈ primes x ↔ q ≤ x ∧ q.Prime := by
  simp only [primes, mem_filter, mem_range, Nat.lt_succ_iff]

private theorem primes_mono : Monotone primes := by
  intro x y h q hq
  exact mem_primes.mpr ⟨(mem_primes.mp hq).1.trans h, (mem_primes.mp hq).2⟩

private theorem quotient_weight (p q K : ℕ) (hq : 0 < q) (hcut : p / (K + 1) < q) :
    ((p % q : ℕ) : ℤ) = (p : ℤ) - ∑ k ∈ Icc 1 K, if q ≤ p / k then (q : ℤ) else 0 := by
  have hK : p / q ≤ K := by
    by_contra! h
    have hmul := (Nat.le_div_iff_mul_le hq).mp (show K + 1 ≤ p / q by omega)
    have hle : q ≤ p / (K + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < K + 1)).mpr (by simpa [Nat.mul_comm] using hmul)
    exact (not_le_of_gt hcut) hle
  have hfilter : (Icc 1 K).filter (fun k => q ≤ p / k) = Icc 1 (p / q) := by
    ext k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hk, _⟩, h⟩
      exact ⟨hk, (Nat.le_div_iff_mul_le hq).mpr (by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp h)⟩
    · rintro ⟨hk, h⟩
      exact ⟨⟨hk, h.trans hK⟩, (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).mp h)⟩
  rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp only [Nat.add_sub_cancel_right]
  have h := (show ((p % q : ℕ) : ℤ) + (q : ℤ) * ((p / q : ℕ) : ℤ) = p by
    exact_mod_cast Nat.mod_add_div p q)
  rw [mul_comm (↑(p / q) : ℤ) (q : ℤ)]
  omega

private theorem prime_window_identity (p K : ℕ) :
    let c := p / (K + 1)
    (∑ q ∈ primes p \ primes c, ((p % q : ℕ) : ℤ)) = window p K := by
  classical
  let c := p / (K + 1)
  let Q := primes p \ primes c
  change (∑ q ∈ Q, ((p % q : ℕ) : ℤ)) = window p K
  have hc : c ≤ p := Nat.div_le_self _ _
  have hcard : (Q.card : ℤ) = countPrimes p - countPrimes c := by
    have h := card_sdiff_add_card_eq_card (primes_mono hc)
    change Q.card + (primes c).card = (primes p).card at h
    have hi : (Q.card : ℤ) + (primes c).card = (primes p).card := by exact_mod_cast h
    change (Q.card : ℤ) = ((primes p).card : ℤ) - (primes c).card
    omega
  have hpart (k : ℕ) (hk : k ∈ Icc 1 K) :
      (∑ q ∈ Q, if q ≤ p / k then (q : ℤ) else 0) =
        sumPrimes (p / k) - sumPrimes c := by
    have hle : c ≤ p / k := Nat.div_le_div_left (by
      have := (mem_Icc.mp hk).2
      omega) (by have := (mem_Icc.mp hk).1; omega)
    have hx : p / k ≤ p := Nat.div_le_self _ _
    have he : Q.filter (fun q => q ≤ p / k) = primes (p / k) \ primes c := by
      ext q
      simp only [Q, mem_filter, mem_sdiff, mem_primes]
      constructor
      · exact fun ⟨⟨⟨_, hp⟩, hn⟩, hq⟩ => ⟨⟨hq, hp⟩, hn⟩
      · exact fun ⟨⟨hq, hp⟩, hn⟩ => ⟨⟨⟨hq.trans hx, hp⟩, hn⟩, hq⟩
    rw [← sum_filter, he]
    have h := sum_sdiff (s₁ := primes c) (s₂ := primes (p / k)) (f := fun q => (q : ℤ)) (primes_mono hle)
    change (∑ x ∈ primes (p / k) \ primes c, (x : ℤ)) + sumPrimes c = sumPrimes (p / k) at h
    omega
  calc
    (∑ q ∈ Q, ((p % q : ℕ) : ℤ)) = ∑ q ∈ Q,
        ((p : ℤ) - ∑ k ∈ Icc 1 K, if q ≤ p / k then (q : ℤ) else 0) := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨hqp, hn⟩ := mem_sdiff.mp hq
      have hp := (mem_primes.mp hqp).2
      exact quotient_weight p q K hp.pos
        (lt_of_not_ge fun h => hn (mem_primes.mpr ⟨h, hp⟩))
    _ = window p K := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, mul_comm _ (p : ℤ), sum_comm]
      unfold window
      dsimp only
      congr 1
      exact sum_congr rfl hpart

private theorem prime_remainders_bounded (p K : ℕ) :
    let total := ∑ q ∈ primes p, ((p % q : ℕ) : ℤ)
    window p K ≤ total ∧ total ≤ window p K + sumPrimes (p / (K + 1)) := by
  let c := p / (K + 1)
  let tail := ∑ q ∈ primes c, ((p % q : ℕ) : ℤ)
  have tail_nonneg : 0 ≤ tail := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have tail_le : tail ≤ sumPrimes c := by
    apply sum_le_sum
    intro q hq
    exact_mod_cast (Nat.mod_lt p (mem_primes.mp hq).2.pos).le
  have heq := sum_sdiff (s₁ := primes c) (s₂ := primes p) (f := fun q => ((p % q : ℕ) : ℤ))
    (primes_mono (Nat.div_le_self p (K + 1)))
  have hi := prime_window_identity p K
  dsimp only at hi
  rw [hi] at heq
  change window p K ≤ (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) ∧
    (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) ≤ window p K + sumPrimes c
  change window p K + tail = (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) at heq
  omega

private theorem nth_primes_image (n : ℕ) :
    (range (n + 1)).image (Nat.nth Nat.Prime) = primes (Nat.nth Nat.Prime n) := by
  ext q
  simp only [mem_image, mem_range, Nat.lt_succ_iff, mem_primes]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.nth_monotone Nat.infinite_setOfPred_prime hi,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
  · rintro ⟨hle, hq⟩
    have he := Nat.nth_count hq
    refine ⟨Nat.count Nat.Prime q, ?_, he⟩
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp (he.symm ▸ hle)

private theorem sequence_as_prime_sum (n : ℕ) :
    (S n : ℤ) = sumPrimes (Nat.nth Nat.Prime n) - (Nat.nth Nat.Prime n : ℤ) := by
  unfold sumPrimes
  rw [← nth_primes_image, sum_image (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn]
  rw [sum_range_succ, add_sub_cancel_right]
  unfold S
  push_cast
  rfl

private theorem sequence_as_remainders (n : ℕ) :
    (R n : ℤ) = ∑ q ∈ primes (Nat.nth Nat.Prime n), ((Nat.nth Nat.Prime n % q : ℕ) : ℤ) := by
  rw [← nth_primes_image, sum_image (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn]
  rw [sum_range_succ]
  simp only [Nat.mod_self, Nat.cast_zero, add_zero]
  unfold R
  push_cast
  rfl

private theorem remainder_pos (n : ℕ) (hn : 1 ≤ n) : 0 < R n := by
  let p := Nat.nth Nat.Prime n
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have h2 : 2 < p := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hmod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2.ne'
  have hl : ((p % 2 : ℕ) : ℤ) ≤ ∑ q ∈ primes p, ((p % q : ℕ) : ℤ) := by
    apply single_le_sum (f := fun q => ((p % q : ℕ) : ℤ)) (fun q _ => Int.natCast_nonneg _)
    exact mem_primes.mpr ⟨h2.le, Nat.prime_two⟩
  have hr := sequence_as_remainders n
  change (R n : ℤ) = ∑ q ∈ primes p, ((p % q : ℕ) : ℤ) at hr
  omega

end OMA.R_oeis_a165660_R2

namespace A165660R2ThetaWeights

open Finset MeasureTheory intervalIntegral Real

/-- Transfer relative Chebyshev bounds to a decreasing differentiable weight on an interval. -/
theorem abel_weight_bounds (f : ℝ → ℝ) {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hfa : 0 ≤ f a) (hfb : f b = 0)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (deriv f t) t)
    (hcont : ContinuousOn (deriv f) (Set.Icc a b))
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (ht : ∀ t ∈ Set.Icc a b, (1 - ε) * t ≤ Chebyshev.theta t ∧
      Chebyshev.theta t ≤ (1 + ε) * t) :
    let W := ∑ q ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f q * log q
    let I := ∫ t in a..b, f t
    (1 - ε) * I - 2 * ε * (a * f a) ≤ W ∧
      W ≤ (1 + ε) * I + 2 * ε * (a * f a) := by
  let c : ℕ → ℝ := fun q => if q.Prime then log q else 0
  have hsum (x : ℝ) : (∑ k ∈ Icc 0 ⌊x⌋₊, c k) = Chebyshev.theta x := by
    simp only [Chebyshev.theta_eq_sum_Icc, sum_filter, c]
  have hderiv : IntegrableOn (deriv f) (Set.Icc a b) := hcont.integrableOn_Icc
  have hTheta : IntervalIntegrable (fun t => deriv f t * Chebyshev.theta t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [hsum] using integrableOn_mul_sum_Icc c ha hderiv (m := 0)
  have hMain : IntervalIntegrable (fun t => deriv f t * t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hcont.mul continuous_id.continuousOn).integrableOn_Icc
  have hI : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (show ContinuousOn f (Set.Icc a b) from fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt).integrableOn_Icc
  have hD : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hderiv
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab (fun t ht => (hd t ht).differentiableAt) hderiv
  simp only [hsum, hfb, zero_mul, zero_sub, ← integral_of_le hab] at hAbel
  have hc : (∑ q ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f q * log q) =
      ∑ q ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f q * c q := by
    rw [sum_filter]
    exact sum_congr rfl fun q _ => by by_cases h : q.Prime <;> simp [c, h]
  rw [← hc] at hAbel
  have hparts := integral_deriv_mul_eq_sub
    (u := f) (v := fun t : ℝ => t) (u' := deriv f) (v' := fun _ : ℝ => 1)
    (fun t ht => hd t (by simpa only [Set.uIcc_of_le hab] using ht))
    (fun t _ => hasDerivAt_id t) hD intervalIntegrable_const
  simp only [hfb, zero_mul, zero_sub, mul_one] at hparts
  rw [integral_add hMain hI] at hparts
  have left := integral_mono_on hab hTheta (hMain.const_mul (1 - ε))
    (fun t ht' => by
      have hi := mul_le_mul_of_nonpos_left (ht t ht').1 (hdec t ht')
      simpa only [mul_left_comm] using hi)
  have right := integral_mono_on hab (hMain.const_mul (1 + ε)) hTheta
    (fun t ht' => by
      have hi := mul_le_mul_of_nonpos_left (ht t ht').2 (hdec t ht')
      simpa only [mul_left_comm] using hi)
  rw [intervalIntegral.integral_const_mul] at left right
  have lower := mul_le_mul_of_nonneg_left (ht a ⟨le_rfl, hab⟩).1 hfa
  have upper := mul_le_mul_of_nonneg_left (ht a ⟨le_rfl, hab⟩).2 hfa
  have hLeft := congrArg ((1 - ε) * ·) hparts
  have hRight := congrArg ((1 + ε) * ·) hparts
  dsimp only
  rw [hAbel]
  constructor <;> nlinarith only [left, right, lower, upper, hLeft, hRight]

end A165660R2ThetaWeights

namespace A165660R2ThetaWeights

open Finset MeasureTheory intervalIntegral Real

private noncomputable def bucketWeight (p k : ℝ) : ℝ :=
  ∑ q ∈ (Ioc ⌊p / (k + 1)⌋₊ ⌊p / k⌋₊).filter Nat.Prime, (p - k * q)

/-- Bound a single quotient interval by its continuous weight and the Chebyshev error. -/
theorem bucket_bounds (p k a ε : ℝ) (ha : 1 < a) (hk : 1 ≤ k)
    (hal : a ≤ p / (k + 1)) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hθ : ∀ t ≥ a, (1 - ε) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + ε) * t) :
    let J := p ^ 2 / (2 * k * (k + 1) ^ 2)
    let E := 2 * ε * (p / (k + 1)) ^ 2 / log a
    (1 - ε) * (J / log p) - E ≤ bucketWeight p k ∧
      bucketWeight p k ≤ (1 + ε) * (J / log a) + E := by
  let l := p / (k + 1)
  let u := p / k
  let g := fun t : ℝ => p - k * t
  let f := fun t : ℝ => g t / log t
  let D := fun t : ℝ => ((-k) * log t - g t * t⁻¹) / (log t)^2
  let J := p ^ 2 / (2 * k * (k + 1) ^ 2)
  let E := 2 * ε * l ^ 2 / log a
  have k0 : 0 < k := by linarith
  have p0 : 0 < p := by
    have h := (le_div_iff₀ (show 0 < k + 1 by positivity)).mp hal
    exact (mul_pos (by linarith : 0 < a) (by positivity : 0 < k + 1)).trans_le h
  have hlu : l ≤ u := div_le_div_of_nonneg_left p0.le k0 (by linarith)
  have hup : u ≤ p := div_le_self p0.le hk
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have haPos : 0 < log a := log_pos ha
  have huEq : k * u = p := by simp [u, mul_div_cancel₀ _ k0.ne']
  have hlEq : g l = l := by
    dsimp [g, l]
    field_simp
    ring
  have gp (t : ℝ) (ht : t ∈ Set.Icc l u) : 0 ≤ g t := by
    have h := mul_le_mul_of_nonneg_left ht.2 k0.le
    change 0 ≤ p - k*t
    linarith
  have tp (t : ℝ) (ht : t ∈ Set.Icc l u) : 1 < t := ha.trans_le (hal.trans ht.1)
  have logP (t : ℝ) (ht : t ∈ Set.Icc l u) : 0 < log t := log_pos (tp t ht)
  have hd (t : ℝ) (ht : t ∈ Set.Icc l u) : HasDerivAt f (D t) t := by
    have hnum : HasDerivAt g (-k) t := by
      have hg : g = (fun _ : ℝ => p) - (fun y : ℝ => k * y) := by rfl
      rw [hg]
      simpa only [id_eq, mul_one, zero_sub] using
        (hasDerivAt_const t p).sub ((hasDerivAt_id t).const_mul k)
    exact hnum.div (hasDerivAt_log (by linarith [tp t ht])) (logP t ht).ne'
  have hcont : ContinuousOn (deriv f) (Set.Icc l u) := by
    apply ContinuousOn.congr (f := D)
    · intro t ht
      apply ContinuousAt.continuousWithinAt
      have ht0 : t ≠ 0 := by linarith [tp t ht]
      have hlog : log t ≠ 0 := (logP t ht).ne'
      have hlogSq : log t ^ 2 ≠ 0 := pow_ne_zero _ hlog
      have hlogC := continuousAt_log ht0
      dsimp [D, g]
      fun_prop
    · exact fun t ht => (hd t ht).deriv
  have hdec (t : ℝ) (ht : t ∈ Set.Icc l u) : deriv f t ≤ 0 := by
    rw [(hd t ht).deriv]
    dsimp [D]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k0.le) (logP t ht).le
    have ht0 : 0 ≤ t := by linarith [tp t ht]
    have h₂ := mul_nonneg (gp t ht) (inv_nonneg.mpr ht0)
    linarith
  have hfl : 0 ≤ f l := div_nonneg (gp l ⟨le_rfl, hlu⟩) (logP l ⟨le_rfl, hlu⟩).le
  have hfu : f u = 0 := by simp [f, g, huEq]
  have hAbel := abel_weight_bounds f hl0 hlu hfl hfu
    (fun t ht => by rw [(hd t ht).deriv]; exact hd t ht) hcont hdec
    (fun t ht => hθ t (hal.trans ht.1))
  dsimp only at hAbel
  have hW :
      (∑ q ∈ (Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime, f q * log q) = bucketWeight p k := by
    unfold bucketWeight
    apply sum_congr rfl
    intro q hq
    have qp := (mem_filter.mp hq).2
    have hqlog : log (q : ℝ) ≠ 0 := (log_pos (by exact_mod_cast qp.one_lt)).ne'
    exact div_mul_cancel₀ _ hqlog
  rw [hW] at hAbel
  have hG : IntervalIntegrable g volume l u :=
    (show Continuous g from by dsimp [g]; fun_prop).intervalIntegrable _ _
  have hF : IntervalIntegrable f volume l u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlu]
    exact (show ContinuousOn f (Set.Icc l u) from fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt).integrableOn_Icc
  have hIntegral : (∫ t in l..u, g t) = J := by
    unfold g
    have hlin : IntervalIntegrable (fun t : ℝ => k * t) volume l u :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hlin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    dsimp [l, u, J]
    field_simp
    ring
  have low := integral_mono_on hlu (hG.div_const (log p)) hF
    (fun t ht => div_le_div_of_nonneg_left (gp t ht) (logP t ht)
      (log_le_log (by linarith [tp t ht]) (ht.2.trans hup)))
  have high := integral_mono_on hlu hF (hG.div_const (log a))
    (fun t ht => div_le_div_of_nonneg_left (gp t ht) haPos
      (log_le_log (by linarith) (hal.trans ht.1)))
  rw [intervalIntegral.integral_div, hIntegral] at low high
  have hErr : l * f l ≤ l^2 / log a := by
    have hlog := log_le_log (by linarith : 0 < a) hal
    have he : l * f l = l^2 / log l := by dsimp [f]; rw [hlEq, pow_two]; ring
    rw [he]
    exact div_le_div_of_nonneg_left (sq_nonneg _) haPos hlog
  change (1 - ε) * (J / log p) - E ≤ bucketWeight p k ∧
    bucketWeight p k ≤ (1 + ε) * (J / log a) + E
  have h1 := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hε')
  have h2 := mul_le_mul_of_nonneg_left high (by linarith : 0 ≤ 1 + ε)
  have h3 := mul_le_mul_of_nonneg_left hErr (by positivity : 0 ≤ 2 * ε)
  have he : 2 * ε * (l ^ 2 / log a) = E := by dsimp [E]; ring
  rw [he] at h3
  exact ⟨by linarith only [hAbel.1, h1, h3], by linarith only [hAbel.2, h2, h3]⟩

end A165660R2ThetaWeights

namespace OMA.R_oeis_a165660_R2

open Finset A165660R2ThetaWeights Real

private theorem buckets_sum_window (p K : ℕ) :
    (∑ k ∈ Icc 1 K, bucketWeight p k) = (window p K : ℝ) := by
  let c := p / (K + 1)
  let Q := primes p \ primes c
  have hq {q : ℕ} : q ∈ Q ↔ c < q ∧ q ≤ p ∧ q.Prime := by
    simp only [Q, mem_sdiff, mem_primes]
    constructor
    · rintro ⟨⟨hle, hp⟩, hn⟩
      exact ⟨lt_of_not_ge fun h => hn ⟨h, hp⟩, hle, hp⟩
    · exact fun ⟨hgt, hle, hp⟩ => ⟨⟨hle, hp⟩, fun h => (not_le_of_gt hgt) h.1⟩
  have maps (q : ℕ) (hqQ : q ∈ Q) : p / q ∈ Icc 1 K := by
    obtain ⟨hc, hle, hqp⟩ := hq.mp hqQ
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hqp.pos).mpr (by simpa using hle), ?_⟩
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < K+1)).mp hc
    have := (Nat.div_lt_iff_lt_mul hqp.pos).mpr (by simpa [Nat.mul_comm] using hlt)
    omega
  have fiber (k : ℕ) (hk : k ∈ Icc 1 K) :
      Q.filter (fun q => p / q = k) = (Ioc (p / (k+1)) (p / k)).filter Nat.Prime := by
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    have hc : c ≤ p / (k+1) := Nat.div_le_div_left (by have := (mem_Icc.mp hk).2; omega) (by omega)
    ext q
    simp only [mem_filter, mem_Ioc, hq]
    have ih (hqp : q.Prime) :
        p / q = k ↔ p / (k + 1) < q ∧ q ≤ p / k := by
      have low : k ≤ p / q ↔ q ≤ p / k := by
        rw [Nat.le_div_iff_mul_le hqp.pos, Nat.le_div_iff_mul_le hk0, Nat.mul_comm k q]
      have high : p / q < k + 1 ↔ p / (k + 1) < q := by
        rw [Nat.div_lt_iff_lt_mul hqp.pos, Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1), Nat.mul_comm k.succ q]
      omega
    constructor
    · rintro ⟨⟨_, _, hp⟩, he⟩
      exact ⟨(ih hp).mp he, hp⟩
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨⟨hc.trans_lt hlo, hhi.trans (Nat.div_le_self _ _), hp⟩, (ih hp).mpr ⟨hlo, hhi⟩⟩
  have hCast : ((window p K : ℤ) : ℝ) = ∑ q ∈ Q, ((p % q : ℕ) : ℝ) := by
    have h := prime_window_identity p K
    change (∑ q ∈ Q, ((p % q : ℕ) : ℤ)) = window p K at h
    simpa only [Int.cast_sum, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) h.symm
  rw [hCast, ← sum_fiberwise_of_maps_to maps (fun q => ((p % q : ℕ) : ℝ))]
  apply sum_congr rfl
  intro k hk
  unfold bucketWeight
  simp only [← Nat.cast_add_one, Nat.floor_div_eq_div]
  rw [← fiber k hk]
  apply sum_congr rfl
  intro q hqQ
  have he := (mem_filter.mp hqQ).2
  have hh := (show ((p % q : ℕ) : ℝ) + q * ((p / q : ℕ) : ℝ) = p by
    exact_mod_cast Nat.mod_add_div p q)
  rw [he] at hh
  linarith

end OMA.R_oeis_a165660_R2

namespace A165660R2Signed

open Finset Real MeasureTheory intervalIntegral OMA.R_oeis_a165660_R2 A165660R2ThetaWeights

private noncomputable def P (x : ℝ) : ℝ :=
  ∑ q ∈ Icc 0 ⌊x⌋₊, if q.Prime then (q : ℝ) else 0

private theorem P_eq (x : ℝ) : P x = (sumPrimes ⌊x⌋₊ : ℝ) := by
  simp only [P, sumPrimes, primes, Int.cast_sum, sum_filter, apply_ite, Int.cast_natCast, Int.cast_zero]
  congr 1
  ext q
  simp

private theorem P_nonneg (x : ℝ) : 0 ≤ P x :=
  sum_nonneg (fun _ _ ↦ by split <;> positivity)

private theorem P_le_theta {a : ℝ} (ha : 4 ≤ a) : P a ≤ a / log a * Chebyshev.theta a := by
  rw [P, Chebyshev.theta_eq_sum_Icc, sum_filter, mul_sum]
  apply sum_le_sum
  intro q hq
  split_ifs with hp
  · have hqa : (q : ℝ) ≤ a := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hq).2
    have hqp : (0 : ℝ) < q := by exact_mod_cast hp.pos
    have h2 := hp.two_le
    have hratio : log a / a ≤ log q / q := by
      by_cases h3 : 3 ≤ q
      · have hx : exp 1 ≤ (q : ℝ) := exp_one_lt_three.le.trans (by exact_mod_cast h3)
        exact log_div_self_antitoneOn hx (hx.trans hqa) hqa
      · have hq2 : q = 2 := by omega
        subst q
        have h := log_div_self_antitoneOn (show exp 1 ≤ (4:ℝ) by linarith [exp_one_lt_three])
          (show exp 1 ≤ a by linarith [exp_one_lt_three]) ha
        have hf : log (4:ℝ) = 2 * log 2 := by
          rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
        dsimp at h
        norm_num
        linarith
    have h := (div_le_div_iff₀ (by linarith : 0 < a) hqp).mp hratio
    rw [div_mul_eq_mul_div, le_div_iff₀ (log_pos (by linarith))]
    linarith
  · simp

private noncomputable abbrev primesI (l u : ℝ) := (Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime

private theorem interval_sum (l u : ℝ) (hlu : l ≤ u) :
    ∑ q ∈ primesI l u, (q:ℝ) = P u - P l := by
  rw [eq_sub_iff_add_eq, sum_filter]
  unfold P
  rw [← sum_union (show Disjoint (Ioc ⌊l⌋₊ ⌊u⌋₊) (Icc 0 ⌊l⌋₊) by
    exact disjoint_left.mpr (fun k hk hk' ↦ (not_lt_of_ge (mem_Icc.mp hk').2) (mem_Ioc.mp hk).1))]
  congr 1
  ext k
  have := Nat.floor_mono hlu
  simp only [mem_union, mem_Icc, mem_Ioc, zero_le, true_and]
  omega

private theorem affine_abel (l u b d : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) :
    (∑ q ∈ primesI l u, (b - d*q) * log q) =
      (b - d*u)*Chebyshev.theta u - (b - d*l)*Chebyshev.theta l +
      d * ∫ t in l..u, Chebyshev.theta t := by
  let c (q : ℕ) : ℝ := if q.Prime then log q else 0
  let f (t : ℝ) := b-d*t
  have hd (t : ℝ) : HasDerivAt f (-d) t := by
    have he : f = (fun _ : ℝ ↦ b) - (fun y : ℝ ↦ d*y) := rfl
    rw [he]
    simpa only [id_eq, mul_one, zero_sub] using
      (hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul d)
  have hD : deriv f = fun _ ↦ -d := funext fun t ↦ (hd t).deriv
  have hsum (t : ℝ) : (∑ k ∈ Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
    simp only [Chebyshev.theta_eq_sum_Icc, c, sum_filter]
  have hder : IntegrableOn (deriv f) (Set.Icc l u) := by
    rw [hD]
    exact continuousOn_const.integrableOn_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c hl hlu (fun t _ ↦ (hd t).differentiableAt) hder
  simp_rw [hsum, hD, ← integral_of_le hlu] at h
  rw [intervalIntegral.integral_const_mul] at h
  rw [sum_filter]
  calc
    _ = ∑ k ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, f k * c k := sum_congr rfl fun q _ ↦ by
      by_cases hq : q.Prime <;> simp [f, c, hq]
    _ = _ := by rw [h]; dsimp [f]; ring

private theorem theta_integrable {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    IntervalIntegrable Chebyshev.theta volume l u := by
  let c (q : ℕ) : ℝ := if q.Prime then log q else 0
  have hsum (t : ℝ) : (∑ k ∈ Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
    simp only [Chebyshev.theta_eq_sum_Icc, c, sum_filter]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlu]
  simpa only [one_mul, hsum] using integrableOn_mul_sum_Icc c hl
    (g := fun _ : ℝ ↦ (1:ℝ)) continuousOn_const.integrableOn_Icc (m := 0)

private theorem theta_integral_bounds {l u e h : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hθ : ∀ t ∈ Set.Icc l u, (1-e)*t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1+h)*t) :
    (1-e)*((u^2-l^2)/2) ≤ (∫ t in l..u, Chebyshev.theta t) ∧
      (∫ t in l..u, Chebyshev.theta t) ≤ (1+h)*((u^2-l^2)/2) := by
  have hI : IntervalIntegrable (fun t : ℝ ↦ t) volume l u := continuous_id.intervalIntegrable ..
  have ht := theta_integrable hl hlu
  have lo := integral_mono_on hlu (hI.const_mul (1-e)) ht (fun t h' ↦ (hθ t h').1)
  have hi := integral_mono_on hlu ht (hI.const_mul (1+h)) (fun t h' ↦ (hθ t h').2)
  rw [intervalIntegral.integral_const_mul, integral_id] at lo hi
  exact ⟨lo,hi⟩

private theorem prime_mass_lower {a x : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (hθ : ∀ t ∈ Set.Icc a x, (1-0.007)*t ≤ Chebyshev.theta t ∧
      Chebyshev.theta t ≤ (1+0.007)*t) :
    (0.993*x^2 - 1.007*a^2 - 1.007*((x^2-a^2)/2))/log x ≤ P x := by
  have h := affine_abel a x 0 (-1) (by linarith) hax
  simp only [neg_one_mul, zero_sub, neg_neg] at h
  have hI := (theta_integral_bounds (by linarith : 0 ≤ a) hax hθ).2
  have hx := mul_le_mul_of_nonneg_left (hθ x ⟨hax, le_rfl⟩).1 (by linarith : 0 ≤ x)
  have hL := mul_le_mul_of_nonneg_left (hθ a ⟨le_rfl, hax⟩).2 (by linarith : 0 ≤ a)
  have hw := sum_le_sum (s := primesI a x) (fun q hq ↦ by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.pos
    have hqx := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp
      (mem_Ioc.mp (mem_filter.mp hq).1).2
    exact mul_le_mul_of_nonneg_left (log_le_log hq0 hqx) hq0.le)
  rw [← sum_mul, interval_sum a x hax] at hw
  have hlog := log_pos (ha.trans_le hax)
  apply (div_le_iff₀ hlog).mpr
  have hPa := mul_nonneg (P_nonneg a) hlog.le
  linarith only [h, hI, hx, hL, hw, hPa]

/-- The estimate required for the elementary route to A165660. -/
private abbrev ThetaBand := ∀ t : ℝ, 500000 ≤ t → |Chebyshev.theta t-t| ≤ t/200

private noncomputable def logRatio (k : ℕ) : ℝ := if k = 1 then 41/40 else 5/4

private noncomputable def coeff (k : ℕ) : ℝ :=
  let r := (k:ℝ)
  let l := 1/(r+1)
  let u := 1/r
  let hi := (1/200:ℝ)
  let lo := (1/200:ℝ)
  (u-l)*(2*l-u) - 2*(hi*(u^2+2*l^2) + lo*(3*r+1)*(u^2-l^2)/2)

private theorem signed_bucket (x : ℝ) (k : ℕ) (hx : 10000000 ≤ x) (hk : k ∈ Icc 1 19)
    (hs : ThetaBand) (ratio : log x / log (x/20) ≤ 5/4)
    (ratioOne : log x / log (3*x/4) ≤ 41/40) :
    x^2 / (2*log x) * min (coeff k) (logRatio k * coeff k) ≤
      3*bucketWeight x k - (P (x/k)-P (x/((k:ℝ)+1))) := by
  let r : ℝ := k
  let l := x/(r+1)
  let u := x/r
  let z := 3*x/(3*r+1)
  let hi := (1/200:ℝ)
  let lo := (1/200:ℝ)
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast (mem_Icc.mp hk).1
  have hr' : r ≤ 19 := by dsimp [r]; exact_mod_cast (mem_Icc.mp hk).2
  have hp : 0 < x := by linarith
  have hr0 : 0 < r := by linarith
  have hrd : 0 < 3*r+1 := by positivity
  have hrl : 0 < r+1 := by positivity
  have hxl : x/20 ≤ l := div_le_div_of_nonneg_left hp.le hrl (by linarith)
  have hlz : l ≤ z := by
    dsimp [l,z]; rw [div_le_div_iff₀ hrl hrd]; nlinarith
  have hzu : z ≤ u := by
    dsimp [u,z]; rw [div_le_div_iff₀ hrd hr0]; nlinarith
  have hlu := hlz.trans hzu
  have hux : u ≤ x := div_le_self hp.le hr
  have hl1 : 1 < l := by linarith
  have hlogz : 0 < log z := log_pos (hl1.trans_le hlz)
  have hlogx : 0 < log x := log_pos (by linarith)
  have hloga : 0 < log (x/20) := log_pos (by linarith)
  have leq : (r+1)*l = x := by simp [l, mul_div_cancel₀ _ hrl.ne']
  have ueq : r*u = x := by simp [u, mul_div_cancel₀ _ hr0.ne']
  have zeq : (3*r+1)*z = 3*x := by simp [z, mul_div_cancel₀ _ hrd.ne']
  have lval : 3*x-(3*r+1)*l = 2*l := by linarith only [leq]
  have uval : 3*x-(3*r+1)*u = -u := by linarith only [ueq]
  have hθ (t : ℝ) (ht : t ∈ Set.Icc l u) :
      (1-lo)*t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1+hi)*t := by
    have h := abs_le.mp (hs t (by linarith [ht.1]))
    dsimp [lo,hi]
    constructor <;> linarith
  have hA := affine_abel l u (3*x) (3*r+1) (by linarith) hlu
  rw [lval,uval] at hA
  have hInt := (theta_integral_bounds (by linarith : 0 ≤ l) hlu hθ).1
  have hIL := mul_le_mul_of_nonneg_left hInt hrd.le
  have hL := mul_le_mul_of_nonneg_left (hθ l ⟨le_rfl,hlu⟩).2 (show 0 ≤ 2*l by linarith)
  have hU := mul_le_mul_of_nonneg_left (hθ u ⟨hlu,le_rfl⟩).2 (show 0 ≤ u by linarith)
  have hCalc :
      x^2/2 * coeff k =
        -(1+hi)*u^2 - 2*(1+hi)*l^2 + (3*r+1)*(1-lo)*((u^2-l^2)/2) := by
    dsimp [coeff,l,u,lo,hi,r]
    field_simp [show (k:ℝ) ≠ 0 from hr0.ne']
    ring
  have hw : x^2/2 * coeff k ≤ ∑ q ∈ primesI l u, (3*x-(3*r+1)*q)*log q := by
    rw [hA, hCalc]
    calc
      _ = -(u*((1+hi)*u)) - 2*l*((1+hi)*l) +
        (3*r+1)*((1-lo)*((u^2-l^2)/2)) := by ring
      _ ≤ -(u*Chebyshev.theta u) - 2*l*Chebyshev.theta l +
        (3*r+1)*(∫ t in l..u, Chebyshev.theta t) :=
          add_le_add (sub_le_sub (neg_le_neg hU) hL) hIL
      _ = _ := by ring
  have hSign (q : ℕ) (hq : q ∈ primesI l u) :
      (3*x-(3*r+1)*q)*log q ≤ (3*x-(3*r+1)*q)*log z := by
    have hpos : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.pos
    by_cases hqz : (q:ℝ) ≤ z
    · exact mul_le_mul_of_nonneg_left (log_le_log hpos hqz)
        (by linarith only [zeq, mul_le_mul_of_nonneg_left hqz hrd.le])
    · exact mul_le_mul_of_nonpos_left (log_le_log (by linarith : 0 < z) (le_of_not_ge hqz))
        (by linarith only [zeq, mul_le_mul_of_nonneg_left (le_of_not_ge hqz) hrd.le])
  have hv := hw.trans (sum_le_sum hSign)
  rw [← sum_mul] at hv
  have hwSum : (∑ q ∈ primesI l u, (3*x-(3*r+1)*q)) =
      3*bucketWeight x k - (P u-P l) := by
    rw [← interval_sum l u hlu]
    unfold bucketWeight
    change _ = 3*(∑ q ∈ primesI l u, (x-r*q)) - _
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [hwSum] at hv
  have hxratio : 1 ≤ log x / log z :=
    (one_le_div hlogz).mpr (log_le_log (by linarith) (hzu.trans hux))
  have hzratio : log x / log z ≤ logRatio k := by
    by_cases hk1 : k = 1
    · subst k
      rw [logRatio, if_pos (show (1:ℕ) = 1 from rfl)]
      simpa only [z,r,Nat.cast_one,mul_one,show (3:ℝ)+1=4 by norm_num] using ratioOne
    · rw [logRatio,if_neg hk1]
      exact (div_le_div_of_nonneg_left hlogx.le hloga
        (log_le_log (by linarith) (hxl.trans hlz))).trans ratio
  have hscale : min (coeff k) (logRatio k * coeff k) ≤ (log x/log z)*coeff k := by
    by_cases hn : 0 ≤ coeff k
    · exact (min_le_left ..).trans (le_mul_of_one_le_left hn hxratio)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hzratio (le_of_not_ge hn))
  calc
    _ ≤ x^2/(2*log x)*((log x/log z)*coeff k) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (x^2/2*coeff k)/log z := by field_simp
    _ ≤ _ := (div_le_iff₀ hlogz).mpr hv
set_option maxHeartbeats 1500000 in
private theorem windows (p : ℕ) (hp : 10000000 ≤ p) (hs : ThetaBand) :
    sumPrimes p - p < 3*window p 19 ∧ 2*(window p 19 + sumPrimes (p/20)) ≤ sumPrimes p-p := by
  let x : ℝ := p
  let a := x / 20
  let L := log x
  let Lₐ := log a
  let M := x ^ 2 / (2 * L)
  let scaleFactor := L / Lₐ
  let c (k : ℕ) : ℝ := 1 / ((k : ℝ) * ((k : ℝ) + 1)^2)
  let d (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1)^2)
  have hx : (10000000 : ℝ) ≤ x := by
    change (10000000 : ℝ) ≤ (p : ℝ)
    exact_mod_cast hp
  have hx0 : 0 < x := by linarith
  have a_min : (10000000 : ℝ) / 20 ≤ a := div_le_div_of_nonneg_right hx (by norm_num)
  have a_pos : 1 < a := by linarith
  have ex13 : exp 13 < (10000000 : ℝ) / 20 := by
    calc
      exp 13 = exp 1 ^ 13 := by rw [← exp_nat_mul]; norm_num
      _ < (68/25 : ℝ) ^ 13 := by
        gcongr
        exact exp_one_lt_d9.trans (by norm_num)
      _ < _ := by norm_num
  have hl_a : 13 < Lₐ := (lt_log_iff_exp_lt (by linarith : 0 < a)).mpr (ex13.trans_le a_min)
  have log20_lo : (2 : ℝ) < log 20 := by
    apply (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 20)).mpr
    calc
      exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
      _ < (3 : ℝ)^2 := by gcongr; exact exp_one_lt_three
      _ < _ := by norm_num
  have log20_hi : log 20 < (13 : ℝ) / 4 := by
    apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 20)).mpr
    exact lt_of_lt_of_le (show (20:ℝ) < ∑ j ∈ range 6, (13/4:ℝ)^j / j.factorial by
        norm_num [sum_range_succ, Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 13/4) 6)
  have log_add : L = Lₐ + log 20 := by
    dsimp [L, Lₐ, a]
    rw [log_div hx0.ne' (by norm_num)]
    ring
  have L0 : 15 < L := by linarith
  have aL0 : 0 < Lₐ := by linarith
  have M0 : 0 < M := div_pos (sq_pos_of_pos hx0) (by linarith)
  have ratioBound : scaleFactor < (5:ℝ)/4 := (div_lt_iff₀ aL0).mpr (by linarith)
  have ratioNonneg : 0 ≤ scaleFactor := div_nonneg (by linarith) aL0.le
  have hset : Icc (1:ℕ) 19 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19} := by decide
  have hax : a ≤ x := div_le_self hx0.le (by norm_num)
  have hxP : P x = (sumPrimes p : ℝ) := by simp [P_eq, x]
  have haP : P a = (sumPrimes (p / 20) : ℝ) := by
    rw [P_eq]
    simp only [a, x, show (20 : ℝ) = ↑(20:ℕ) by norm_num, Nat.floor_div_eq_div]
  have hθ (t : ℝ) (ht : a ≤ t) :
      (1-0.007)*t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1+0.007)*t := by
    have h := abs_le.mp (hs t (by linarith))
    constructor <;> linarith
  have haM : a^2 / (2 * Lₐ) = M * scaleFactor / 400 := by
    dsimp [a, M, scaleFactor]
    field_simp [ne_of_gt (show 0 < L by linarith)]
    ring
  have haF : a * (a / log a) = 2*(M * scaleFactor / 400) := by
    rw [← haM]; change _ = 2*(a^2/(2*log a)); ring
  have ht := (P_le_theta (show 4 ≤ a by linarith)).trans
    (mul_le_mul_of_nonneg_left (hθ a le_rfl).2 (by dsimp [Lₐ] at aL0; positivity))
  rw [show a / log a * ((1+0.007)*a) = (1+0.007)*(a*(a/log a)) by ring, haF, haP] at ht
  have hScaled := mul_le_mul_of_nonneg_left ratioBound.le M0.le
  have tail : (sumPrimes (p/20):ℝ) ≤ M*(13/2000) := by linarith only [ht,hScaled,M0]
  have ratioOne : log x / log (3*x/4) ≤ 41/40 := by
    have hg : 13 < log (3*x/4) := hl_a.trans_le
      (log_le_log (by linarith : 0 < a) (by dsimp [a]; linarith))
    have gap : log x = log (3*x/4) + log (4/3) := by
      rw [← log_mul (by positivity) (by norm_num), show 3*x/4*(4/3) = x by ring]
    have hi : log (4/3:ℝ) < 3/10 := by
      apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 4/3)).mpr
      exact lt_of_lt_of_le (show (4/3:ℝ) < ∑ j ∈ range 3, (3/10:ℝ)^j / j.factorial by
          norm_num [sum_range_succ, Nat.factorial])
        (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/10) 3)
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hw := sum_le_sum (s := Icc 1 19) (fun k hk ↦ signed_bucket x k hx hk hs ratioBound.le ratioOne)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum] at hw
  have hWin : (∑ k ∈ Icc (1:ℕ) 19, bucketWeight x k) = (window p 19:ℝ) :=
    buckets_sum_window p 19
  rw [hWin] at hw
  have hc : (∑ k ∈ Icc 1 19, min (coeff k) (logRatio k * coeff k)) ≥ (7/1000:ℝ) := by
    norm_num [hset, coeff, logRatio, sum_insert, min_def]
  have htelescope : (∑ k ∈ Icc (1:ℕ) 19, (P (x/k) - P (x/((k:ℝ)+1)))) = P x - P a := by
    norm_num [hset, sum_insert, a]
    ring
  rw [htelescope, hxP, haP] at hw
  have hcl := mul_le_mul_of_nonneg_left hc M0.le
  change M * _ ≤ _ at hw
  have first : (sumPrimes p : ℝ) - x < 3 * (window p 19 : ℝ) := by
    linarith only [hw, hcl, tail, M0, hx0]
  have hsumLow := prime_mass_lower a_pos hax (fun t ht ↦ hθ t ht.1)
  have pm : (0.993*x^2-1.007*a^2-1.007*((x^2-a^2)/2))/log x = M*(390593/400000) := by
    dsimp [M,L,a]
    ring
  rw [pm, hxP] at hsumLow
  have bound (k : ℕ) (hk : k ∈ Icc 1 19) :
      bucketWeight p k ≤ M * scaleFactor * ((1 + 0.007) * c k + 0.028 * d k) := by
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have k_bound : (k : ℝ) + 1 ≤ 20 := by
      have h : (k : ℝ) ≤ 19 := by exact_mod_cast (mem_Icc.mp hk).2
      linarith
    have ak : a ≤ x / ((k : ℝ) + 1) := div_le_div_of_nonneg_left hx0.le (by positivity) k_bound
    have bw := bucket_bounds x (k : ℝ) a (0.007) a_pos k1 ak (by norm_num) (by norm_num)
      (fun t ht => hθ t ht)
    dsimp only at bw
    have e₂ : M * scaleFactor * c k = x ^ 2 / (2 * (k : ℝ) * ((k : ℝ) + 1) ^ 2) / Lₐ := by
      dsimp [M, scaleFactor, c]
      field_simp [ne_of_gt (show 0 < L by linarith)]
    have e₃ : M * scaleFactor * (0.028 * d k) = 2 * (0.007) * (x / ((k : ℝ) + 1))^2 / Lₐ := by
      dsimp [M, scaleFactor, d]
      field_simp [ne_of_gt (show 0 < L by linarith)]
      ring
    change bucketWeight x (k : ℝ) ≤ _
    rw [mul_add, show M * scaleFactor * ((1 + 0.007) * c k) =
      (1 + 0.007) * (M * scaleFactor * c k) by ring, e₂, e₃]
    exact bw.2
  have wu := sum_le_sum (fun k hk ↦ bound k hk)
  rw [hWin, ← mul_sum] at wu
  have cWin : (∑ k ∈ Icc (1:ℕ) 19, ((1+0.007)*c k+0.028*d k)) ≤ (3/8:ℝ) := by
    norm_num [hset,c,d,sum_insert]
  have wUpper : (window p 19 : ℝ) ≤ M*(5/4)*(3/8) := wu.trans
    (mul_le_mul hScaled cWin (sum_nonneg (fun k _ ↦ by dsimp [c,d]; positivity))
      (by positivity))
  have logp : L ≤ 2 * (√x - 1) := by
    have h := log_le_sub_one_of_pos (sqrt_pos.2 hx0)
    rw [log_sqrt hx0.le] at h
    simpa [L] using (show log x ≤ 2 * (√x - 1) by linarith)
  have sqrt_big : (400 : ℝ) < √x := by
    have h := sq_sqrt hx0.le
    by_contra! h'
    nlinarith [mul_nonneg (by linarith : 0 ≤ (400:ℝ) + √x) (sub_nonneg.mpr h')]
  have psmall : x < M / 100 := by
    have ratio : 2 * L < x / 100 := by
      have h := mul_lt_mul_of_pos_right sqrt_big (sqrt_pos.2 hx0)
      rw [← pow_two, sq_sqrt hx0.le] at h
      linarith
    dsimp [M]
    rw [lt_div_iff₀ (by norm_num : 0 < (100:ℝ)), lt_div_iff₀ (by linarith : 0 < 2 * L)]
    nlinarith only [mul_lt_mul_of_pos_right ratio (show 0 < 100*x by positivity)]
  constructor
  · change (sumPrimes p:ℝ) - (p:ℝ) < 3 * (window p 19 : ℝ) at first
    exact_mod_cast first
  · exact_mod_cast (show 2*((window p 19:ℝ)+(sumPrimes (p/20):ℝ)) ≤ (sumPrimes p:ℝ)-p by
      change _ ≤ (sumPrimes p:ℝ)-x
      linarith only [wUpper,tail,hsumLow,psmall,M0])

end A165660R2Signed

namespace OMA.R_oeis_a165660_R2

open Finset OMA.S_oeis_a165660 A165660R2Signed

/-- Check the first ten quotient layers through the explicit cutoff. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 10000000 →
    sumPrimes p - p < 3 * window p 10 ∧
      2 * (window p 10 + sumPrimes (p / 11)) ≤ sumPrimes p - p

/-- The half-percent theta bound on the closed intermediate interval. -/
def H2 : Prop :=
  ∀ x : ℝ, 500000 ≤ x → x ≤ 450_000_000 → |Chebyshev.theta x - x| ≤ x / 200

/-- The half-percent theta bound on the unbounded interval. -/
def H3 : Prop :=
  ∀ x : ℝ, 450_000_000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a165660.main := by
  intro finite mid tail
  have band : ThetaBand := by
    intro x hx
    rcases le_total x 450_000_000 with below | above
    · exact mid x hx below
    · exact tail x above
  intro n hn hn2
  have hPos : (0 : ℚ) < R n := by exact_mod_cast remainder_pos n hn
  by_cases h1 : n = 1
  · subst n
    norm_num [S,R]
  have hn3 : 3 ≤ n := by omega
  let p := Nat.nth Nat.Prime n
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hp7 : 7 ≤ p := by
    rw [← Nat.nth_prime_three_eq_seven]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime hn3
  have hs := sequence_as_prime_sum n
  have hr := sequence_as_remainders n
  change (R n : ℤ) = ∑ q ∈ primes p, ((p % q : ℕ) : ℤ) at hr
  change (S n : ℤ) = sumPrimes p - p at hs
  have combine (k : ℕ) (h : sumPrimes p-p < 3*window p k ∧
      2*(window p k+sumPrimes (p/(k+1))) ≤ sumPrimes p-p) :
      2*(R n:ℤ) ≤ S n ∧ (S n:ℤ) < 3*R n := by
    have H := prime_remainders_bounded p k
    change window p k ≤ (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) ∧
      (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) ≤ window p k + sumPrimes (p/(k+1)) at H
    omega
  have H : 2*(R n:ℤ) ≤ S n ∧ (S n:ℤ) < 3*R n := by
    by_cases hc : p ≤ 10000000
    · exact combine 10 (finite p hp hp7 hc)
    · exact combine 19 (windows p (by omega) band)
  exact ⟨(le_div_iff₀ hPos).mpr (by exact_mod_cast H.1),
    (div_lt_iff₀ hPos).mpr (by exact_mod_cast H.2)⟩

end OMA.R_oeis_a165660_R2

/-!
Finite prime windows for [OEIS A165660](https://oeis.org/A165660).

The endpoints divide each dyadic interval above 1024 into 512 equal parts. Each endpoint
stores the prime count and prime sum strictly below it. A segmented Eratosthenes sieve
checks the differences between consecutive entries. To count long stretches of bits,
the proof separates positions modulo 32 and recovers each count and position sum by
reducing modulo (2^32 − 1)^2. Monotonicity encloses both inequalities on each interval.
-/

namespace A165660

open Finset

private def bitSum (x n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, if x.testBit i then f i else 0

private theorem bitSum_split (x n : ℕ) (f : ℕ → ℕ) :
    bitSum x (n+n) f = bitSum (x % 2^n) n f + bitSum (x >>> n) n (fun i ↦ f (n+i)) := by
  rw [bitSum, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [Nat.testBit_mod_two_pow, mem_range.mp hi]
  · simp [bitSum, Nat.testBit_shiftRight]

private theorem bitSum_offset (x n b : ℕ) :
    bitSum x n (fun i ↦ b+i) = b * bitSum x n (fun _ ↦ 1) + bitSum x n id := by
  unfold bitSum
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases x.testBit i <;> simp

/-- The number of set bits and the sum of their positions in a byte. -/
private def byte (x : ℕ) : ℕ × ℕ :=
  let v := (0x721c76ddb669da66599565d96619855d9755956461d865d975599655555455955515444d534491235dd76599655595551544519454d53449524451134d935495244551441103415043d0f3390e334cd259d6655955519454d5344d9354952445514411034992545514415043d0f33d4f4390e3350d330cc245915415043d4f4390e3394e4350d3310c32ccb2354d4310c32d0b328ca2290a324c9220c821c87155d56519454d935495244992545514415043d0f345915415043d4f4390e3394e4350d3310c32ccb2419053d4f4394e4350d3354d4310c32d0b328ca2314c42d0b3290a324c922509320c821cc72188613d8f5394e4354d4310c3314c42d0b3290a324c922d4b4290a32509320c82210831cc7218c6214851294a425093210831cc721d07318c6214c52108411906314c5210c420c8310cc32088210481100400 >>> (10 * (x % 256))) % 1024
  (v % 16, v / 16)

private theorem byte_spec (x : ℕ) :
    byte x = (bitSum x 8 (fun _ ↦ 1), bitSum x 8 id) := by
  have h (f : ℕ → ℕ) : bitSum (x % 256) 8 f = bitSum x 8 f := by
    apply sum_congr rfl
    intro i hi
    change (if (x % 2^8).testBit i then f i else 0) = _
    rw [Nat.testBit_mod_two_pow x 8 i]
    simp [mem_range.mp hi]
  let y : Fin 256 := ⟨x % 256, Nat.mod_lt _ (by decide)⟩
  have check : ∀ i : Fin 256, byte i = (bitSum i 8 (fun _ ↦ 1), bitSum i 8 id) := by
    decide +kernel
  simpa [byte, y, h] using check y

private def width (h : ℕ) := 8 * 2^h

/-- Divide a bit interval by bytes. The second component uses local positions. -/
private def moments : ℕ → ℕ → ℕ × ℕ
  | 0, x => byte x
  | h+1, x =>
    let w := width h
    let (c,s) := moments h (x % 2^w)
    let (d,t) := moments h (x >>> w)
    (c+d, s+w*d+t)

private theorem moments_spec (h x : ℕ) :
    moments h x = (bitSum x (width h) (fun _ ↦ 1), bitSum x (width h) id) := by
  induction h generalizing x with
  | zero => exact byte_spec x
  | succ h ih =>
    have w : width (h+1) = width h + width h := by simp [width, pow_succ]; omega
    simp only [moments, ih, w, bitSum_split, id_eq, bitSum_offset, Prod.mk.injEq, true_and]
    omega

private def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => let a := multiples d h; a ||| (a <<< (d * 2^h))

private theorem multiples_spec {d : ℕ} (_hd : 0 < d) (h i : ℕ) :
    (multiples d h).testBit i = true ↔ ∃ j < 2^h, i = d*j := by
  induction h generalizing i with
  | zero =>
    simp only [multiples, pow_zero, Nat.lt_one_iff, exists_eq_left, mul_zero]
    exact Nat.testBit_one_eq_true_iff_self_eq_zero
  | succ h ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft]
    constructor
    · rintro (⟨j,hj,rfl⟩ | hr)
      · exact ⟨j, by rw [pow_succ]; omega, rfl⟩
      · obtain ⟨hle,hbit⟩ := Bool.and_eq_true_iff.mp hr
        have hle' := of_decide_eq_true hle
        obtain ⟨j,hj,he⟩ := (ih _).mp hbit
        refine ⟨2^h+j, by rw [pow_succ]; omega, ?_⟩
        rw [Nat.mul_add]
        omega
    · rintro ⟨j,hj,rfl⟩
      by_cases hsmall : j < 2^h
      · exact .inl ⟨j,hsmall,rfl⟩
      · right
        have hle : d * 2^h ≤ d*j := Nat.mul_le_mul_left _ (by omega)
        simp only [hle, decide_true, Bool.true_and]
        apply (ih _).mpr
        exact ⟨j-2^h, by rw [pow_succ] at hj; omega, (Nat.mul_sub ..).symm⟩

/-- Encode the count and first moment of one residue class modulo 32 in a single remainder.
For M = 2^32 − 1, the identity (1 + M)^j ≡ 1 + j*M modulo M² records both moments. -/
private abbrev laneBase : ℕ := 2^32
private abbrev laneMod : ℕ := 4294967295
private def laneWord (x r : ℕ) := (x >>> r) &&& multiples 32 11
private def occ (x r j : ℕ) := (x.testBit (32*j+r)).toNat
private def cLane (x r n : ℕ) := ∑ j ∈ range n, occ x r j
private def sLane (x r n : ℕ) := ∑ j ∈ range n, j * occ x r j
private def pLane (x r n : ℕ) := ∑ j ∈ range n, laneBase^j * occ x r j

private theorem lane_digit (x r j : ℕ) (hj : j < 2048) :
    (laneWord x r / laneBase^j) % laneBase = occ x r j := by
  rw [show laneBase^j = 2^(32*j) by rw [pow_mul], ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, laneWord, Nat.testBit_and,
      Nat.testBit_shiftRight]
  have stripe : (multiples 32 11).testBit (32*j+i) = decide (i%32 = 0 ∧ 32*j+i < 32*2048) := by
    apply Bool.eq_iff_iff.mpr
    rw [multiples_spec (by decide : 0 < 32), decide_eq_true_eq]
    norm_num
    constructor
    · rintro ⟨k,hk,h⟩
      omega
    · intro h
      exact ⟨(32*j+i)/32, by omega, by omega⟩
  rw [stripe,occ,Nat.testBit_bool_toNat]
  by_cases small : i < 32
  · by_cases zero : i = 0
    · subst i
      simp [Nat.add_comm (32*j) r, show 32*j < 32*2048 by omega]
    · have hm : i % 32 ≠ 0 := by omega
      simp [small,hm,zero]
  · have nz : i ≠ 0 := by omega
    simp [small,nz]

private theorem lane_poly (x r n : ℕ) (hn : n ≤ 2048) :
    laneWord x r % laneBase^n = pLane x r n := by
  induction n with
  | zero => simp [pLane, Nat.mod_one]
  | succ n ih =>
    rw [Nat.mod_pow_succ, ih (by omega), lane_digit x r n (by omega)]
    simp only [pLane, sum_range_succ]

private theorem lane_pow {j : ℕ} :
    laneBase^j ≡ 1 + laneMod*j [MOD laneMod^2] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ]
    calc
      _ ≡ (1+laneMod*j)*laneBase [MOD laneMod^2] := ih.mul_right _
      _ = (1+laneMod*(j+1)) + j*laneMod^2 := by
        change (1+laneMod*j)*(laneMod+1) = _
        ring
      _ ≡ 1+laneMod*(j+1) [MOD laneMod^2] := by
        unfold Nat.ModEq
        rw [Nat.add_mul_mod_self_right]

private theorem lane_mod (x r n : ℕ) :
    pLane x r n ≡ cLane x r n + laneMod*sLane x r n [MOD laneMod^2] := by
  induction n with
  | zero => simp [pLane,cLane,sLane,Nat.ModEq]
  | succ n ih =>
    calc
      pLane x r (n+1) = pLane x r n + laneBase^n * occ x r n := by simp [pLane, sum_range_succ]
      _ ≡ (cLane x r n + laneMod*sLane x r n) + (1+laneMod*n)*occ x r n [MOD laneMod^2] :=
        ih.add ((lane_pow (j := n)).mul_right _)
      _ = _ := by simp only [cLane,sLane,sum_range_succ]; ring

private def residue (x r n : ℕ) := laneWord x r % (2^(32*n)) % (laneMod^2)
private theorem residue_val (x r n : ℕ) (hn : n ≤ 2048) :
    residue x r n = cLane x r n + laneMod*sLane x r n := by
  have c : cLane x r n ≤ n := by
    calc
      _ ≤ ∑ _j ∈ range n, 1 := sum_le_sum (fun j _ ↦ Bool.toNat_le _)
      _ = n := by simp
  have s : sLane x r n ≤ n*n := by
    calc
      _ ≤ ∑ _j ∈ range n, n := sum_le_sum (fun j h ↦
        (Nat.mul_le_mul_left j (Bool.toNat_le _)).trans (by simpa using (mem_range.mp h).le))
      _ = n*n := by simp
  have bound := s.trans (Nat.mul_le_mul hn hn)
  have ub : cLane x r n + laneMod*sLane x r n < laneMod^2 := by
    norm_num [laneMod] at bound ⊢
    omega
  change laneWord x r % (2^(32*n)) % (laneMod^2) = _
  rw [pow_mul, lane_poly x r n hn]
  exact (show pLane x r n % laneMod^2 = (cLane x r n + laneMod*sLane x r n) % laneMod^2 from lane_mod x r n).trans (Nat.mod_eq_of_lt ub)

private theorem lane_moment_sums (x n : ℕ) :
    (∑ r ∈ range 32, cLane x r n) = bitSum x (32*n) (fun _ ↦ 1) ∧
    (∑ r ∈ range 32, (32*sLane x r n + r*cLane x r n)) = bitSum x (32*n) id := by
  induction n with
  | zero => simp [cLane, sLane, bitSum]
  | succ n ih =>
    have c (r : ℕ) : cLane x r (n+1) = cLane x r n + occ x r n := by simp [cLane, sum_range_succ]
    have w (r : ℕ) : 32*sLane x r (n+1)+r*cLane x r (n+1) =
        (32*sLane x r n+r*cLane x r n)+(32*n+r)*occ x r n := by
      simp only [sLane,cLane,sum_range_succ]
      ring
    rw [show 32*(n+1) = 32*n+32 by omega]
    have split (f : ℕ → ℕ) : bitSum x (32*n+32) f = bitSum x (32*n) f +
        ∑ r ∈ range 32, (if x.testBit (32*n+r) then f (32*n+r) else 0) := by
      rw [bitSum, sum_range_add]
      rfl
    constructor
    · simp only [c, sum_add_distrib, ih.1, split]
      apply congrArg (_ + ·)
      apply sum_congr rfl
      intro r _
      unfold occ
      cases x.testBit (32*n+r) <;> rfl
    · simp only [w, sum_add_distrib, ih.2, split]
      apply congrArg (_ + ·)
      apply sum_congr rfl
      intro r _
      unfold occ
      cases x.testBit (32*n+r) <;> simp


private def fastPair (x n : ℕ) : ℕ × ℕ :=
  (∑ r ∈ range 32, residue x r n % laneMod,
   ∑ r ∈ range 32, (32 * (residue x r n / laneMod) + r * (residue x r n % laneMod)))

private theorem fastPair_spec (x n : ℕ) (hn : n ≤ 2048) :
    fastPair x n = (bitSum x (32*n) (fun _ ↦ 1), bitSum x (32*n) id) := by
  have hc (r : ℕ) : cLane x r n < laneMod := by
    calc
      cLane x r n ≤ ∑ _j ∈ range n, 1 := sum_le_sum (fun _ _ ↦ Bool.toNat_le _)
      _ = n := by simp
      _ < laneMod := hn.trans_lt (by decide)
  have getC (r : ℕ) : residue x r n % laneMod = cLane x r n := by
    rw [residue_val x r n hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc r)]
  have getS (r : ℕ) : residue x r n / laneMod = sLane x r n := by
    rw [residue_val x r n hn, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hc r), Nat.zero_add]
  simpa only [fastPair, getC, getS, Prod.mk.injEq] using lane_moment_sums x n


private def first (b d : ℕ) := max d ((b+d-1)/d)
private def span := 65536
private def strike (b d : ℕ) :=
  multiples d ((span / d).log2 + 1) <<< (d * first b d - b)

private theorem first_ge (b : ℕ) {d : ℕ} (hd : 0 < d) : b ≤ d * first b d := by
  have h := Nat.mod_lt (b+d-1) hd
  have e := Nat.div_add_mod (b+d-1) d
  have h' := Nat.mul_le_mul_left d (le_max_right d ((b+d-1)/d))
  unfold first
  omega

private theorem first_le {b d v : ℕ} (hd : 0 < d) (hdv : d ≤ v) (hv : b ≤ d*v) :
    first b d ≤ v := by
  apply max_le hdv
  apply (Nat.div_le_iff_le_mul hd).mpr
  rw [Nat.mul_comm v d]
  omega

private theorem strike_spec (b : ℕ) {d i : ℕ} (hd : 0 < d) (hi : i < span) :
    (strike b d).testBit i = true ↔ ∃ v, d ≤ v ∧ b+i = d*v := by
  have hb := first_ge b hd
  rw [strike, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, multiples_spec hd]
  constructor
  · rintro ⟨hle,j,_,hj⟩
    refine ⟨first b d+j, (le_max_left ..).trans (Nat.le_add_right ..), ?_⟩
    rw [Nat.mul_add]
    omega
  · rintro ⟨v,hdv,hv⟩
    have hf : first b d ≤ v := first_le hd hdv (by omega)
    have hm := Nat.mul_le_mul_left d hf
    have he : i - (d*first b d-b) = d*(v-first b d) := by rw [Nat.mul_sub]; omega
    have hj : v-first b d ≤ span/d := (Nat.le_div_iff_mul_le hd).mpr (by
      rw [Nat.mul_comm, ← he]
      omega)
    exact ⟨by omega,v-first b d,hj.trans_lt Nat.lt_log2_self,he⟩

/-- Trial divisors for all integers below 8192². The coverage proof checks this list. -/
private def bases : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
  967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
  1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
  1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
  1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017,
  2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
  2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
  2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
  2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713,
  2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
  2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181,
  3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
  3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467,
  3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
  3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739,
  3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
  3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049,
  4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
  4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349,
  4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513,
  4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
  4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813,
  4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973,
  4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113,
  5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297,
  5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
  5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591,
  5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743,
  5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879,
  5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073,
  6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221,
  6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359,
  6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551,
  6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
  6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857,
  6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997,
  7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187,
  7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349,
  7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529,
  7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669,
  7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829,
  7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009,
  8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171,
  8179, 8191
]
private def unionBits (xs : List ℕ) (f : ℕ → ℕ) : ℕ :=
  xs.foldr (fun x rest ↦ f x ||| rest) 0

private theorem union_spec (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (unionBits xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih =>
    change ((f x ||| unionBits xs f).testBit i = true) ↔ _
    simp [ih]


private theorem base_ge {d : ℕ} (hd : d ∈ bases) : 2 ≤ d := by
  have h : bases.all (fun n ↦ decide (2 ≤ n)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)

private theorem prime_mem_base {d : ℕ} (hp : d.Prime) (hle : d < 8192) : d ∈ bases := by
  let small := List.range' 2 90
  let names := unionBits bases (fun n ↦ 2^n)
  let strikes := unionBits small (strike 0)
  have cover : ((3 ||| names ||| strikes) &&& (2^8192-1)) = 2^8192-1 := by decide +kernel
  have h := congrArg (fun x : ℕ ↦ x.testBit d) cover
  have top : (2^8192-1).testBit d = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hle
  have low : (3 : ℕ).testBit d = false := by
    have h := Nat.testBit_two_pow_sub_one 2 d
    simpa only [show 2^2-1 = 3 by decide, show ¬ d < 2 by have := hp.two_le; omega,
      decide_false] using h
  simp only [Nat.testBit_and, Nat.testBit_or, top, low, Bool.false_or, Bool.and_true,
    Bool.or_eq_true] at h
  rcases h with named | hit
  · obtain ⟨a,ha,he⟩ := (union_spec bases _ d).mp named
    have eq : a = d := of_decide_eq_true (Nat.testBit_two_pow ▸ he)
    exact eq ▸ ha
  · obtain ⟨a,ha,he⟩ := (union_spec small _ d).mp hit
    obtain ⟨k,_,hk⟩ := List.mem_range'.mp ha
    have ha2 : 2 ≤ a := by omega
    obtain ⟨v,hv,eq⟩ := (strike_spec 0 (by omega : 0 < a) (by unfold span; omega : d < span)).mp he
    simp only [zero_add] at eq
    have e := hp.eq_one_or_self_of_dvd a ⟨v,eq⟩
    rcases e with h1 | h1
    · omega
    · have t := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (show a*v = a*1 by omega)
      omega

private def mask (b : ℕ) : ℕ :=
  let bad := (3 >>> b) ||| unionBits (bases.filter (fun d ↦ d*d < b+span)) (strike b)
  (2^span-1) ^^^ ((2^span-1) &&& bad)

private theorem mask_spec {b i : ℕ} (hi : i < span) (hm : b+i < 8192^2) :
    (mask b).testBit i = true ↔ (b+i).Prime := by
  have top : (2^span-1).testBit i = true := by simpa [Nat.testBit_two_pow_sub_one] using hi
  have low : (3 >>> b).testBit i = decide (b+i < 2) := by
    rw [Nat.testBit_shiftRight]
    exact Nat.testBit_two_pow_sub_one 2 (b+i)
  simp only [mask, Nat.testBit_xor, top, Nat.testBit_and, Bool.true_and, Bool.true_xor,
    Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff, low, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hs,hclean⟩
    by_contra hnp
    let d := (b+i).minFac
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hsq : d^2 ≤ b+i := Nat.minFac_sq_le_self (by omega) hnp
    have hd : d < 8192 := by
      by_contra! he
      have h := Nat.mul_self_le_mul_self he
      rw [pow_two] at hsq hm
      omega
    have mem := prime_mem_base hp hd
    obtain ⟨v,hv⟩ := Nat.minFac_dvd (b+i)
    have dv : d ≤ v := Nat.le_of_mul_le_mul_left (by rwa [← hv, ← pow_two]) hp.pos
    have small : d*d < b+span := by rw [← pow_two]; omega
    have hit := (union_spec (bases.filter (fun t ↦ t*t < b+span)) (strike b) i).mpr
      ⟨d,List.mem_filter.mpr ⟨mem,decide_eq_true small⟩,(strike_spec b hp.pos hi).mpr ⟨v,dv,hv⟩⟩
    simp [hclean] at hit
  · intro hp
    refine ⟨by have := hp.two_le; omega, ?_⟩
    by_contra! hit
    obtain ⟨d,hd,hbit⟩ := (union_spec _ _ i).mp (by simpa using hit)
    have htwo := base_ge (List.mem_filter.mp hd).1
    have hpos : 0 < d := by omega
    obtain ⟨v,hdv,hv⟩ := (strike_spec b hpos hi).mp hbit
    have h := hp.eq_one_or_self_of_dvd d ⟨v,hv⟩
    rcases h with h|h
    · omega
    · have e := Nat.eq_of_mul_eq_mul_left hpos (show d*v = d*1 by omega)
      omega

private def binLevel (j : ℕ) :=
  if j < 2048 then j / 512 - 1 else (j - 2048) / 256 + 4

private def edge (j : ℕ) :=
  if j < 512 then j else if j < 2048 then (512 + j % 512) * 2 ^ binLevel j
  else (256 + (j - 2048) % 256) * 2 ^ binLevel j

private def smallMom (h x : ℕ) : ℕ × ℕ :=
  if h < 3 then (bitSum x (2^h) (fun _ ↦ 1), bitSum x (2^h) id)
  else moments (h-3) x

private theorem smallMom_spec (h x : ℕ) :
    smallMom h x = (bitSum x (2^h) (fun _ ↦ 1), bitSum x (2^h) id) := by
  unfold smallMom
  split
  · rfl
  · rw [moments_spec]
    have w : width (h-3) = 2^h := by
      rw [width, show (8 : ℕ) = 2^3 by decide, ← pow_add]
      congr 1
      omega
    rw [w]

private def fastSmall (h x : ℕ) : ℕ × ℕ :=
  if 8 ≤ h ∧ h ≤ 16 then fastPair x (2^(h-5)) else smallMom h x

private theorem fastSmall_spec (h x : ℕ) :
    fastSmall h x = (bitSum x (2^h) (fun _ ↦ 1), bitSum x (2^h) id) := by
  unfold fastSmall
  split
  · rename_i hh
    have bound : 2^(h-5) ≤ 2048 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show h-5 ≤ 11 by omega)
    have width_eq : 32 * 2^(h-5) = 2^h := by
      rw [show (32 : ℕ) = 2^5 by decide, ← pow_add]
      congr 1
      omega
    rw [fastPair_spec x _ bound, width_eq]
  · exact smallMom_spec h x

private def blockMom (j : ℕ) : ℕ × ℕ :=
  let a := edge j
  let o := a % span
  fastSmall (binLevel j) (mask (a-o) >>> o)

private def pc (n : ℕ) := ∑ k ∈ range n, if k.Prime then 1 else 0
private def ps (n : ℕ) := ∑ k ∈ range n, if k.Prime then k else 0

private theorem block_eq (j : ℕ)
    (hw : edge (j+1) = edge j + 2^(binLevel j))
    (hfit : edge j % span + 2^(binLevel j) ≤ span)
    (hend : edge (j+1) ≤ 8192^2) :
    pc (edge (j+1)) = pc (edge j) + (blockMom j).1 ∧
    ps (edge (j+1)) = ps (edge j) + edge j * (blockMom j).1 + (blockMom j).2 := by
  let a := edge j
  let o := a % span
  let x := mask (a-o) >>> o
  let w := 2^(binLevel j)
  have ho : o ≤ a := Nat.mod_le .. 
  have bit {i : ℕ} (hi : i < w) : x.testBit i = true ↔ (a+i).Prime := by
    have h : (a-o)+(o+i) = a+i := by omega
    have hfit' : o+w ≤ span := hfit
    have hend' : a+w ≤ 8192^2 := hw ▸ hend
    change (mask (a-o) >>> o).testBit i = true ↔ _
    rw [Nat.testBit_shiftRight, mask_spec (by omega) (by omega), h]
  have val (f : ℕ → ℕ) :
      (∑ i ∈ range w, if (a+i).Prime then f i else 0) = bitSum x w f := by
    apply sum_congr rfl
    intro i hi
    simp only [bit (mem_range.mp hi)]
  rw [hw]
  have m : blockMom j = (bitSum x w (fun _ ↦ 1),bitSum x w id) := fastSmall_spec .. 
  rw [m]
  constructor
  · exact (sum_range_add _ a w).trans (congrArg (pc a + ·) (val (fun _ ↦ 1)))
  · change (∑ k ∈ range (a+w), if k.Prime then k else 0) = _
    rw [sum_range_add, val (fun i ↦ a+i), bitSum_offset]
    exact (Nat.add_assoc ..).symm


/-- The linear count predictor and the integrated quadratic moment predictor use exact
division by powers of two. Each lane contains biased residuals checked by the sieve below. -/
private def decodePage (base stride c₀ s₀ dc moment cb sb m cw width cm sm bits j : ℕ) : ℕ × ℕ :=
  let lane := bits >>> (j * width)
  let linear := (dc * j) >>> m
  let count := linear + (lane &&& cm) - cb
  let distance := stride * j
  let sum := s₀ + (base + distance) * count + ((moment * j * j) >>> (m+m)) +
    ((lane >>> cw) &&& sm) - (distance * linear + sb)
  (c₀ + count, sum)

private def grounded {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with | 0 => f 0 | k+1 => f k.succ

private theorem grounded_eq {α : Type} (n : ℕ) (f : ℕ → α) : grounded n f = f n := by
  cases n <;> rfl

private def page16 : ℕ → ℕ × ℕ :=
  decodePage 1024 2 172 80189 18 1064 0 118 6 2 9 3 127 0x30392c80142c2712466552846a28f65904f6b5199a542d52fa4d8a5743addc57f54739dc9259340fd9edf77336bb6c67d7ad6f52e39de2dfb4bc0ec68773d5d8f17b3e4e8753b1d8
private def page17 : ℕ → ℕ × ℕ :=
  decodePage 1152 2 190 99685 17 1079 1 121 6 2 10 3 255 0x1c4f05a001204f95d42a2a922664663694e6f8aa4597e1fcef55dbe35d3b669ed4596a6e601509897251555591725325c9a97655a639bd7957e695c95c9956c5cd639aa705d56b9c2745d9729d6789e5
private def page18 : ℕ → ℕ × ℕ :=
  decodePage 1280 2 207 120348 15 719 0 168 6 3 11 7 255 0x412b25c0c412727c550b51124528fd2b20663a8c923a5c42689d1da4d2148711713e20284911a33400c4591b3468ac6e16c3f8a10bea0d538c7122ac4666e6d7635c7890b245c1c8e72ea794a29b542a98d09a434e6a0540
private def page19 : ℕ → ℕ × ℕ :=
  decodePage 1408 2 222 140267 20 1178 1 115 6 3 10 7 127 0x34a02c847a66aba0e9529880b48e3300d1384f1347224c6d4c9132b5f25bca98b94b015ca22b2b7286abad4a23b0f5b96eebdce93c4b7aacb12dcbd2ccb82f4b52e6bd1d8789e8351da781d8b7ae4b99
private def page20 : ℕ → ℕ × ℕ :=
  decodePage 1536 2 242 169605 19 1171 0 119 6 2 10 3 255 0x1d104640342f14400489445951b8f65f86e3b96e1ccf75c9e640d76785065c9d5429696f20c545a07a1385f1bc7f1696b5ed5b5a97716d685d5801a5731ec695c97a1b1735e47d1d0771e8751d8771dc
private def page21 : ℕ → ℕ × ℕ :=
  decodePage 1664 2 261 199960 17 1159 1 107 6 2 9 3 127 0x23366c00142402f02c52453105566cf75a9e84dd4ecdd9ee75630db2ee1bb31c0f220b51ccbba6b70d24268b7dd8cc6c38ddcd5b03a0a2d82f18ca2d76eb85b15db159ecbe9b5bad
private def page22 : ℕ → ℕ × ℕ :=
  decodePage 1792 2 278 229407 15 1071 2 92 6 2 10 3 255 0xc8b45d960ecbf4e9b21bce2549be24d075ddde9093366dff979626ea0994161691e08613c5d1a876208545856c1d84d561625b14b95a5f59d4c9565c5856654e5997a62556599725f9625a96e5c972
private def page23 : ℕ → ℕ × ℕ :=
  decodePage 1920 2 293 257358 16 1098 2 91 6 3 11 7 255 0x646d19b431366ad59bb328890d99412376a8dc5c62476c4df14a2556dce154da614e861ccb8602e26004685c2d45dc410572c41b03a8502b458cb614f4b298935a544b6580b29534b2979312586ba97caf9594b496d2da
private def page24 : ℕ → ℕ × ℕ :=
  decodePage 2048 4 309 289176 33 4219 2 237 6 3 11 7 255 0x74600e090738a432a4111a9524c6409429245ea551b2940686389aa8e274a389ea8c2786149ea8648ae39a931b8c30cabc44db1d19ed2d8296ee4e60a9e790eb26abba7b8f1e733d69e4f8dfa9e45e2ba178ae95dcbb176a
private def page25 : ℕ → ℕ × ℕ :=
  decodePage 2304 4 342 360979 33 4095 1 271 6 3 12 7 511 0x4890b24880b14500803f80483a002035800133902234104a3620ab3c314c45b1fb4d328353b30b5a33ac62b44b69a4c331c5643e460349c68b54472c60c7cb6bb84373a87977288179a8a27f28da83a8e98598c883888081986183a882879879
private def page26 : ℕ → ℕ × ℕ :=
  decodePage 2560 4 375 441106 34 4706 4 206 6 3 12 7 511 0x3250064ae1a56042fd71b4048045248fc6459fc75db0d89d6459b5775ac58a6bd49adcb5ab5d8cb8ce0bc1ce7bc9becacd2aeacc1af2c91adac51a98bc8a21b389b1ab9961a4191280a8c97c28617727fa7437ba70a7426cb6e268369366c674
private def page27 : ℕ → ℕ × ℕ :=
  decodePage 2816 4 409 532852 30 3800 1 208 6 2 10 3 255 0x4aafd3c6b52fa7d25a451b6010f9d6099a10096db3541a2101914e2898e389cf6868ee804dd756c570aa96ca966da8a71a8a75a8a77a8179a7e7ca7ebd682bdaa3c4acec8ae6cbb02cd715cb722cfb41
private def page28 : ℕ → ℕ × ℕ :=
  decodePage 3072 4 439 621132 29 3939 2 180 6 2 10 3 255 0x33eb22ba7921a39145e800595c8566bc957b694fb2d52aa525987998eb728bb5688b3581b0d7baddef6bae4691d3259c3639b41f09d2f48e6b988a9984a8286e8688a72ae66aa8a77abe9fb2ec3b4ad2
private def page29 : ℕ → ℕ × ℕ :=
  decodePage 3328 4 468 714159 34 4546 3 228 6 3 11 7 255 0x71400e258e3a06752e929bce6d8f893faed3187bc471333244e0c993f52e51d4d14d53e969d5b6d76c9d4da07226a5b89aa6e4789c521b776a3211b148e6df26a4156d9231fed1d97b692a6e14b899731eeb4d39b937ef23
private def page30 : ℕ → ℕ × ℕ :=
  decodePage 3584 4 502 831857 30 3786 1 191 6 2 10 3 255 0x39abd2da862363d15a0a10dea0c9c10399600d7ebb972b1549a25269a9279ad3b9a94b9895397b5e98b569ab4999b2d96b1e9ab19976f595ae194aded8aeed76fad5702d3705ce2f9c52e9c06f1bf6fd
private def page31 : ℕ → ℕ × ℕ :=
  decodePage 3840 4 532 943163 32 4048 2 138 6 3 11 7 255 0xb5084153ea034ec40137a016e0815b69034ce815b430e8dec61b8a1a4dc8653280f2ae424a690348e815a4b0d69ac5e2c42aacf0ee39c4eb04d7645365512995411614fc991c026b7069c140a7470adf5c538871ca29452
private def page32 : ℕ → ℕ × ℕ :=
  decodePage 4096 16 564 1070091 121 63429 5 747 6 3 13 7 1023 0xa7e48f1eb6ccc546a2d8db84730ea68aad9531879cae050444f21018016a1932c86537cd7c8a254459b34b1b69ca9e4d8e1e6efc6be2f31538974b0ad3ce6991fb85ebe91c68d2c622d2327ab34d962485644f2f79dbd09b199824b99d8d2bfb65fb4b5bf6ded75d
private def page33 : ℕ → ℕ × ℕ :=
  decodePage 5120 16 685 1629136 116 61046 6 711 6 4 15 15 2047 0x46aa68948b308e6000ac6d53f21e552b2a37d9deb359760b0af213fd54d9a2b3345e3b34136762d7b16bc250f6988f1a9b39b61f6b90b5e1a9126ac2c6077356c2b54459f0b979b11addb5b16b50d322a5fb3b3874eca668d5909ce5234a1d9bf4476c7078de89b9246d68ccd1af233246188b9d164aac76
private def page34 : ℕ → ℕ × ℕ :=
  decodePage 6144 16 801 2284102 115 58055 2 821 6 3 13 7 1023 0x95db070c26004bde4975aba8ce2336cb6d4b1ec6799deb5a76248a5b3911a9a7bb1dc589a268f3c154ea9fb6c4c48e5aa6522ea15511cee6170136e1ac0900313171d30915a898c919c45612b0b78afe4db259904c6661f3947c0bd88e86b3a7b89d34668b2e59aa
private def page35 : ℕ → ℕ × ℕ :=
  decodePage 7168 16 916 3048717 112 57108 4 779 6 4 15 15 2047 0x4088400c0022d753e4a4354119ab5338263690062a804366a411c36c2d86462c63d87bbb2844f4a7754a6b33f5576c901cf2cbca76d70c39d5d3c6157e4ae4d99c34ae68c6d0659e22cef4900501c9c7945f17a20d441670b6115ea2a64928a2e545728a5913b2ada35708ab99613b105624ac25183a30b4
private def page36 : ℕ → ℕ × ℕ :=
  decodePage 8192 32 1028 3908641 226 229268 3 1871 6 4 16 15 4095 0x38250006423508a646e40cf4488514d754e827a766083a87755649377fa553b529065d0635d765f43f1772a751b883d763c88e946af49255704494a374a598047a945df47c23611480a569e585e36fe489a375669066804595a385759a338a4379c2858174717cd16e537500683371a46a2271136c33732573547693761374f3
private def page37 : ℕ → ℕ × ℕ :=
  decodePage 10240 32 1254 5989301 215 220197 6 2587 6 4 16 15 4095 0x50567aa429b556067fc634845be582f43ac662c587443f545ef41b363a93558010b42d4347e20894257441840ab728a7466513c62e5600061a9735570c7725e73be516082f67451723e7390717f62b683fb725f839394c473647447754c8449956086488581864d7590763586ef86a8976aa7fc87d4a880a93ca976a9ea9a1b6
private def page38 : ℕ → ℕ × ℕ :=
  decodePage 12288 32 1469 8411098 212 209226 1 2822 6 4 16 15 4095 0x4a3263727eb2222540c55ea409e72c464c760098212742c8000921f840565e361e283db85af71e1634934ac40e1524e53c05081722973a950bb622e63b6853762b0743d75b963b595327683649c65fc875b75e27718682166a54771586f6953583f692f5a18696c7a5c5b1c4a994b384bab3b2a2b571b781b101b061b010b061
private def page39 : ℕ → ℕ × ℕ :=
  decodePage 14336 32 1681 11225380 219 219677 1 2368 6 3 15 7 4095 0x41a2d9a4799a71c06f86b3188a10b6521a2690f2580052d5ab4d895b27ec1b1e929c66fa1b66858763d8769994557aecb1302b7354a5cd755297b5758898cf720392eda7356a7eda913eca6112e3a9669b7558458e5f6206bd0d8c5901fa44dce018d152dca330c9f28e07266258cc8eb973528624ec4a01
private def page40 : ℕ → ℕ × ℕ :=
  decodePage 16384 64 1900 14584641 412 848196 7 4270 6 4 17 15 8191 0x435cbfe98f12eeb0738c437cd4c30ec4f48f41a7bcdf0287d04675a189617a0d13134c88b4dc4bca49c10146899f8800063fa440128b524f73235f941b593eb9517afd5b66be46badd8b72cc97e344d56207d334c6ad9b4a422a26d2788a8accb5e2a8cf7066a3d2d554e63af432593cb4ead63e4b2734944ac471e34f10f168833c221e1b6f0ae7
private def page41 : ℕ → ℕ × ℕ :=
  decodePage 20480 64 2312 22183045 413 846563 5 2272 6 4 17 15 8191 0x3db1f9dc000e74c7024e222ac4d98a1b81a83a8262166a9b857d4a23019ccc876d25fa9156555bae562756044105d67f30a96592abdb554f2af137556b3a5553acad9d489eab515e1e4cdca68a1c3ab62468ef0158c6abad1e2fcd3e15890acd9da25c92a137c99c2c81c4e2f0146aaa38149d104cd726730ac4855f269fa24c41231511d4a8e05
private def page42 : ℕ → ℕ × ℕ :=
  decodePage 24576 64 2725 31487848 399 834879 8 2697 6 4 17 15 8191 0x291d850922c2010769942091d88d1e41e6aa07598aad03343a332cc0dbd0104b0962927f899da6fb5295422de99d8af25d9b26440ca278cf71e7cfe350fe2e0c98b32d45272716efaf9835db42f449305899764d46aef192ee698344c7a9e660ebc4965b2b190d959acd8535e49939cbbca5364fe537b41bbe8dc846c8045f82ad8995b0ca898
private def page43 : ℕ → ℕ × ℕ :=
  decodePage 28672 64 3124 42128551 388 803476 7 3396 6 4 17 15 8191 0x48b42cb7b48199524cb17a1ba06ea837c2a40c0e1c050eb086f0c604e4a2b3816461327cd9684ec5556b243cca61cf126c699c24dc0e74c73c63a022515ca80853c935e112df8d7446b8c25c1a2f15582ccc5356362b07857046b2a459632c891660cb64741ec2425d34f2ab6a5c1bb01618dd0cde766d23311997eccf78698bb559dab4ed447
private def page44 : ℕ → ℕ × ℕ :=
  decodePage 32768 128 3512 54056763 776 3127586 0 22090 6 4 19 15 32767 0x69520c7ac18330af0e15c108bc61d7f8330f762d2ca5cf18c22b99f78378ec75458ede19e6140ef0c20d4c3c49086d714f4a2e9d06ce4905f900016154f4506c8d35a207f24ee68c0051bc481e06e44e5c960a93ee62b72a5f398d0521b76521dea528a8c5351c84a403d291ba140dd2cc6a548d8bc5ed9becb7b49751cef666611954727a8f6b72e51a6fb2cfd72a41ab51292aa80d64a0
private def page45 : ℕ → ℕ × ℕ :=
  decodePage 40960 128 4288 82612317 763 3083535 3 29369 6 5 20 31 32767 0xd6842c7025b8d62a92e29ab028ada17bb826e5c462a66586864e74743b246b0805e30250a81448e138844312a72a206227061a4c5123a60bb87058a60000722d281ef691c3691a2cc1a44a19b2c1a64c1da2e20d6e2400d26aed27eec2cab14af2d4e70c4f289521aa5616c5994c5ec0c662d0707d37d7148a53497a74a2730ba2d2c316cc982dcec8bd4a4bd7da7da567de045def65e0ec6e4986e4e64e5723
private def page46 : ℕ → ℕ × ℕ :=
  decodePage 49152 128 5051 116948332 763 3142217 10 11457 6 5 19 31 16383 0xb2cd55fda2ad54d1aa798b4b18f95fe7136a035fd48a61111f939de8290e02f370197012b1a348c487a890c98295168256524219c5fd184f830000e8d0a507539d287358d05951ca3441364a25c1443aa475b40cf2a1699226a2117f52472c4b858a0a3156d6acb0c5ddd8bfda96c532b36850a149d4a535d4b374c6cc1ce6fbdf2c742ef08fe1b2b4b26f96d024ca5b5b564aeb946d982a
private def page47 : ℕ → ℕ × ℕ :=
  decodePage 57344 128 5814 157593525 728 2948130 1 15427 6 4 18 15 16383 0x9524edea360cd201709da8516926689212a337bd978271b7251909734b4f2fc64f5e1014404c55270129d0b633468083124288d108620dd9cb2680001c6fb4352583b792a958ff6214a0ca67609aa4a0aa42f64a5383f2dd5d184382581da509a5a94a8a37616eba23f2f728b41eb2727bf1cf1f70d3a173006da7dfa5f4e6be3c3b4ebf8fcb74f7087bfb0eef47c431
private def page48 : ℕ → ℕ × ℕ :=
  decodePage 65536 256 6542 202288087 1467 11984769 4 28040 6 4 19 15 32767 0xcb34974cdab8534fed28cd80ebb4d8ba8280a33b2e24cf0843e00035458f2a96f5d0ed41fc3b3cf6e5ffcc805209f540ac3006a600005000bb005ec93cdd14a3a2b08425ee7ede0e5631b57a34aee64ca4ec369fd7b4387499e321c64c3ab78b3b30e3560340bb2e36eb06cd4855fc025bc24a908958d93933b54f76e2b2f55b62d76cc8ada23d15291eb29b584b7b400f7fcb33b4e6d884
private def page49 : ℕ → ℕ × ℕ :=
  decodePage 81920 256 8009 310414168 1430 11668484 9 15645 6 5 21 31 65535 0x106f81328b8000202df51306cb0849d0a992c89e1428b1c2237d9797ec84f9357be835fabd3b222c1aef737f7aaff41ad7e500231677e93cabb619398ce5466f4933beaa978ad6d1b6871984aceab1982d6e3d4c5acd430851d1b508944054aaa116bc80ba50a68e4c2704717d520cad4e424e724b9515722c7f65242fe6251f50dab247e618462291b996109130915d43af29214861363b8967125436e30bd71a3734e88187a3a9
private def page50 : ℕ → ℕ × ℕ :=
  decodePage 98304 256 9439 439228252 1407 11429093 2 39013 6 5 21 31 65535 0x8a1213ff791d7346d6f0565065313b25638409dfa649345a24918f8a926d8852f6a3953d9c97aca423a719bc38b25b05e0923020c17fa48b9424503ca1ea680c93404a39812b4a0000801ed6837eb83089a1b10b0ef3306bf243891622fea131438af3b46a912369e71d7f50f461079d904098a23f6616233cde4e6880b1508e82c9ab17e096c920867943b4219daf390e0da6741e43da5b205b550e4a98ea644994165734b30ca2
private def page51 : ℕ → ℕ × ℕ :=
  decodePage 114688 256 10846 588971073 1405 11485979 6 18523 6 4 19 15 32767 0x86773054a9ee0bb90466a0f4d3d3193043012a56f30a01e110819a8e62de503c9c84051015a7000140072806ed0248b06d76b42696904aca8b5c490bc469847531b3b69576d669da9bdb7a5c749bcf97f20addc1cb88aa3b1f9e63c9dc7f5586364faa1a91f2cf383923810fed60cd23f7a57af4af64e5fd2541fc7817ed01f1e0323bf226802d30ad2a3916498038e6a91b9d6341bc85b6
private def page52 : ℕ → ℕ × ℕ :=
  decodePage 131072 512 12251 761593692 2748 44773492 5 74525 6 5 22 31 131071 0x809021c62e75f35a14828d45ecacf1d6e30e338a18cc1bf42c468ad0af1b81e6f3071c3c098af00005cd2cd43501c8d8d35387058eb7383f9165166774b3761444b350c7c53fb515079c1412b04d1da1121073cf5a96980b54f025409ac4cdca11e7c441caa4f89aa3cabb8f812d4209cd28fb655d15977e5565b9cdabf2e6e77be09088867846348ce91c43e62a709f263a87145a159267680098788e5dcc4967e9a60b2898458a53b6293380e463a5
private def page53 : ℕ → ℕ × ℕ :=
  decodePage 163840 512 14999 1166553040 2705 44338905 16 22060 6 5 22 31 131071 0x5451af42a6d4c03f3219bae8ce2f74c0c68a9cd43f364d4bfd1653251112545ac569c7ab7848255990f579cde24695b79bf6a3e55ba5b35ace6d19639c287bf1ad87c2e864c9fbf46a658faf81aacdacd9c2a5aba016be40d2a438eaea12ebd327ae21a260d30a0804689b069c18020536d8442321e4ef87b3a5da8af7aa331e9c4b6969a19e5ab661825842e54cac8d0c3233b2214dcd4d309540c45ab2be1289fd4f23ab308a65327e650ac590
private def page54 : ℕ → ℕ × ℕ :=
  decodePage 196608 512 17704 1654079145 2675 43815801 8 53693 6 5 21 31 65535 0xb60a3495685aae8c9ad03a27d3426099b3d54ab9c73b06447c59dd5fcec8aa74b0731b95321b20ee2d475d893252128e5548e9d86576801a1c0863c4c0000333b210e5a18372580a2ed06767a41db50625c7d44c3d5e9a529665b72d4c8d7b69cc624ac32299fe8f8bf43b5768d2790e89a4b44ee8e36df38b2dfc36e1e3a69405ace12ae9c9470e89faa5d07216a440f448c8a5316d5a5aebae9b83eaec8e0667202b450d1a37a8
private def page55 : ℕ → ℕ × ℕ :=
  decodePage 229376 512 20379 2223821346 2621 42800201 13 34569 6 5 22 31 131071 0x3892c0bf5542a094c93b36239b5488fb82424d8856331e0f5c70cb61f05f097d7e2b876cbe3d62d2960c5cfb323e50c9f9b375bf0f881d44d9e5c23146e7461da5fb7e746e19b9c8bbce635cd38b6b422f0b2897aca1d2338459ba0f1937fd1a9e1f8f71f8b1b73706a53c19a26b5d671d4afe65e8ea14e706476114f2be6314b0083841175f98385870681280da0d04eb4c1216c0184ac0001002b05024f3512676477797287864d44fd3f28d90e12d
private def page56 : ℕ → ℕ × ℕ :=
  decodePage 262144 1024 23000 2867816043 5223 171140799 20 391907 6 6 25 63 524287 0xb0cca8521124ad49b9949d2cf97fbe9d48e14674bba95bbcd09f1606475811e5d4505085d808c26243d0060d9af602d628c25a3082b154c1d4e90929107d25362e72440644eead928186c42ef4a299b13148a350224a68216a76405a6c3847011610a05000000784c5a68190736265b9c10d60c86b2a4c55eeb22ca8a32596f415bf794b983c87b4ca743e77123a2475481abcac7ba16293f234c29a1bedec6f3b6617f1014c6d24b65607533cd4e8aa2993583d3a2e9fd3377badabd212bdf5c266fc66257eb8d4
private def page57 : ℕ → ℕ × ℕ :=
  decodePage 327680 1024 28223 4408134954 5112 167437148 22 332274 6 6 25 63 524287 0x9a2125474a52a0ab20ae768c2647f802c3372d3f9218c4a289586b24a63f11901e7966ee88c2ffc889437730826ea86706542d92ab139f92473b61629d58a0b4d06022c45800002c2a61e31997120e8a1847d624440651f20ab0d0fd2d807dc1b45d1060341d361d2ff8cfb104486e4eb4cf6362b409a1719f4adde862734df0bae2e81e51b3ef94c1e7f9b4f411996a0a1f3b1851198c830bc6ccb623834b51a5b168e82f049a8b8658e33b362ed99c4f8cce773767696313fa09aa1524d5106d62851bad447c96
private def page58 : ℕ → ℕ × ℕ :=
  decodePage 393216 1024 33335 6250672262 5033 164746761 21 47729 6 6 25 63 524287 0xad5af8080678559cb813fb1900000d8af509c5069d22582e828a68e904f87c7211d06a08ef375af9ab303cd67815eb116e66d0672b539e85979cbef1b86378dcf63dce4be4f7957276e2292b9b1d17f36e70f5314a6e979a4be5481e14a5c7e211b1f5587e7acc8c2e522842a301fe90874eeac03855e1aba20fb9f0c731426bb3d241b86e96c360c561aee92d6cf31474e18a0c9474559031cb8500cd590852548524eba60ea702c5db19e2c30d2142c6d0a5aa585c6626291353130baa0a83d6c57efb02e9c55
private def page59 : ℕ → ℕ × ℕ :=
  decodePage 458752 1024 38368 8394475151 5022 164556290 17 121440 6 6 24 63 262143 0x52329072d91552c64f6c6f0e4c0c9166fb1146684a55a3802991883da6081a93c9290f0e0a074a1f130e00000d14c6cf2be4d3151c572cec8c13174e25a6d416079c37015c2c4e5e4544d53746d94ecdd947209b5cb9d24aa15159e38f6cb8555f9e1470e6d3638dd56dde0a595b4a5e7f4f58851f72739e740f5b8b05df8ba99ca0f25da07958b0735db6eb64c91855d49714cdaccfd81b16d477d3d87689cd5990cbd1c8b85682b214c9aa3a86a031c18c6d827ffd87787149745511769811
private def page60 : ℕ → ℕ × ℕ :=
  decodePage 524288 2048 43390 10862883985 9838 643009210 8 653879 6 6 26 63 1048575 0x874eb09b8504357afa15814d44493321cbf87c019820208a8909171296c37661b1d0ea5c43425105c896000002217ca4b05f6dad1ab2ebcd6a3343c203b8f3e4683f5f5b958b7685862a8d64bb276e65495bed6e36f8ed81c0abe784b5e9a1a82e0863ab72605e679f17fb68441199f5077ab21659aa3be5e9ec057a4bdd3eb5c451a982f3e8c2b86a436a12783b07981594a4e2296994501e527f11904cf46557a8a935f73641d1898b2061a35d30b8dfef3633a5cb90ffb424c150f92a1b3a55eb0f99df5466fa88e9ff5d367e8dc8
private def page61 : ℕ → ℕ × ℕ :=
  decodePage 655360 2048 53228 16663838539 9718 635870198 13 650107 6 6 26 63 1048575 0x92ec13618cb137949229b4050b5fa40355855d76a966598e96135bc6b415190124a21c2cf90e0e4b98a1ced05802df313891518619368182ff2ca00000182caf0a0622088204d230d2899c43a223162249cb151622fdbe80cf7c673860e98f5a7a8427717153e016534006158e6e65c1957d91936c6ddc2a9d1c6eb86a007a2a56d98ad25562510958a78b763c465a9c8335a7a2a959edc7768bfb1ca57fb5e9b8256a87eb6ec6c613adbe21eb12fcfab7664ea9e24aa7a4a26a20f0fa999d56a6d986a75a23a9607c2a1077167adecd
private def page62 : ℕ → ℕ × ℕ :=
  decodePage 786432 2048 62946 23668497217 9601 627046437 0 555374 6 6 26 63 1048575 0x58df80d2fe690484dc6d18a8593f3aa28cc2f082505f146ec54b1419f544617d30fc79543866d50bbea402af19c0af256827f4570b012643842da0eaae443987990d31838313f5c0f264784b7198134a9584c515011b183c36b6ca098d13419988601acf200000110099e3804dc5101c5b40169e5408989442cc8550ec8a5c57b8581fa1394ac4318321005cefcee047d6c793e3216533633d52820255693395b268b59bbc2d77398f605b7158bb24d6a03b2db38690745b161e55b92807ec2e12580e87d851a22ae4188fe1121e5b80
private def page63 : ℕ → ℕ × ℕ :=
  decodePage 917504 2048 72547 31846077286 9478 620075928 19 613630 6 6 26 63 1048575 0x728035dc7fc5c6ed7369af02d36a0c981af41a16e4d189bbfad7726a6a9df7e26634f3a9a062656e936a1ce6624744cb89de45df7a30d7df3679c7e80b99feb4937bf3f498a74965e2e1395657094e3fa2d0e5e803892018bf53ca2610c107cbe95195ed2c4f4c0c00a693c00001d025b38826ed620f3b99c54e35716942705ee4a01b60378776558125233c41bbd20f2637c4d145f187938c794c9f21b1784a0736731f19a8f40aac44654891c49e64fb27ad68a923627d685b121ec75f89a60a00ae8b6a0823e1858927f46a573f93
private def page64 : ℕ → ℕ × ℕ :=
  decodePage 1048576 4096 82025 41162256126 18761 2452010379 13 2195246 6 7 29 127 4194303 0x6a3d4873021964d5a4562c9d94b9b492c61522aa727cff55e3c58a3da12965b9a947d88b89efa3504842b24217e2510e456060359cb52135791f054889000d8ee64000006805b24b6064575b003625041d4bc7c1a9bab9106635d8b8a9f3c861a7aa5b9f7d932c356d201a936132b06a4af514495ecc85c32ae9f05b5e7986ddeca4573359d8bacd7489dd7a84cf0595237a58b14bf44fab9fe2536d099852b88611d1c5e2a8c647c5277325c5b69feb0d5d0188c9686af631441369ca399f87d047f42a7ac331f3cc73169a029454ba0060a507da031ef40008aaed41c4034c1a1778e130bf970d
private def page65 : ℕ → ℕ × ℕ :=
  decodePage 1310720 4096 100786 63286600841 18482 2418138090 8 1149497 6 7 28 127 2097151 0x71f07025c4e286475fc96370d29040ee00a2ed818f1a9a10d0c2c29800000180da641c08f76a9098b6300b893392b894b835694c03d7173d429fe2841b4c275c8ea365fb032c5e0cea45df662671e409e6bf27a26957da36be7231700ce2b820c4a78532d2184aa3a2850f59e94554a596280a2968d597907ff0a890cc078a94a058085d877fd91ab82bd79e859dea398eba30a21191c9efb18c9d19f16a5d228fa7c631ca68df09a012d899cbd1069f44c0b9af77059732906918728591a110b92cdf9593a0f098fd90828dff6018fe3a94936a29390ae2068cc23008c51c88
private def page66 : ℕ → ℕ × ℕ :=
  decodePage 1572864 4096 119268 89929465971 18256 2394267654 35 802248 6 6 27 63 2097151 0x4e950baae7af616892c32c6440d3ff7ca88d6d77132830926f01d436a4c126fb0c38dccd819bffa9321791a845731148563a00eb000c02b3710000003c1f85340b6d8b40dce9382215b58513cd00b78297076623a1c6bd9458854e90033af1ab28dc4eff0c8de94d9a323fb448956eea7fec9d753f34b392dad64b95e8ece83fa0f0277c63ca728b058c1193db964059334c4e82291b494d27a719254eaaccb685ec9bdeee943ca99e98234dd17409a9a342a32ad36565305edcab7ca38f88b9908e9b2de955a5390a01068a9d34c945f798a51b1b0f7223
private def page67 : ℕ → ℕ × ℕ :=
  decodePage 1835008 4096 137524 121037938809 18087 2364907189 28 1203319 6 7 28 127 2097151 0x73e6da958fcb2f5b2329e3f9e3af267f8ad3002b3c20521b72dd69be1cb49bc0b18aaa13c6734058783d1715f4910edcc30d302d022db5431d897c12f03ccb2c231c72a4a9cb3a636c03589cb42ba3c3536d12ba2a9fea82e08e251e489a511346a4128fc9c000002305a1ead02f16c2069cdca18ae0c720abcc534c0648407f14a48a6eca59fc53d5f5414674f48467a2d1b37bcf43b8bf913e8fe053690c662c95a962994c54b6a1bc53ba87d3b4acd28b1b5644abb84dfa8c033d26c1629aec6476aecba58a2c9242a0c89d996bf5b884b473207aa7d3889ab000092e3b9c
private def page68 : ℕ → ℕ × ℕ :=
  decodePage 2097152 8192 155611 156592635694 35697 9332291097 0 9809332 6 7 31 127 16777215 0x8928b50ef8c7e249c8e2bcfb46e9ea367cca826bab99235486f04a23bb1215440c541475dd3c90cfce417167f63942b209e444834129474be3100b33a6a510440f4220a91cac31ace1d84b04bad05dcfc580df546b40c84bd6008b0235000000700586b0dc09a59a4811f68c7024f30780b77bcb81851b5f831dbeb7057608720c301b0c2e9f12106d068c010765a962b5f69807ba17329239175729fce2a462a4cba4f2219ad21068a5345e4256092861cd93df50e429c8af3f55fead5eb49a2b157cc5b5a32aa69456b4a787ce1f73d25dc4aadfbf0d7ac783fee955100b1ec22e2c291476b8fa690c0c41f25e92c4253fb0864ad6da00
private def page69 : ℕ → ℕ × ℕ :=
  decodePage 2621440 8192 191308 240786961735 35241 9210819299 4 10342976 6 7 31 127 16777215 0x8e75a41b0276e255f06824f37b2379062c38e28bb4fb4ad4ed66d024358b1a43b79b1c6b8c3234a801f4a931178241ce18e443610bab85110e99878bc349112fc3841b0a0518232b05b8590adbe06c8267a074124f811b465880f9193d000000aa0934e7341440fac052a664e0b55efaa19350d4448db6ee8a80fd5a181ca2ce42711fc89b3137696f29d7a38c055ec812be1bd2304835a777b35e5392d59ab0220ed15fcdd19ac70c23c5cadfd6abdd7b2f98528058323f5fb566f39b76d2755ac9baf655d3a4c48607bedb6870163bace14c665bc4cc54a58bd5cf411bbce88e4bde2184bbd58229a66834d37dff056766b9c04ee92004
private def page70 : ℕ → ℕ × ℕ :=
  decodePage 3145728 8192 226549 342379948074 34829 9094102861 8 16551221 6 8 32 255 16777215 0xe4d86500d59dff04c8e34127bef1b433af989d3ca75418269dd96b25922f920884d6740170183310629c1604566b7e1c4b49910e3f999a0d2e155b1423921e191b4eb91a13ad21360f25c84505b7694d02704642009fd7460000006702b8897802893a7b09287b9111fb05971b20639622ba54822502967c2b98fc83329a0472385f416a3d54d96e3eca29644380d85f481cdf5b4a818b575084d4745546cd7c5c43ff7264d8087b6d076479761ad6777b443e6a84edc3828f72737c9a31de7aa3f91379ac476973b577f76ebf5fbf6fca652c71d3b2a25edb6e4064e446b35aebcda855f12fe137f4e04b27f668e125f92cc21afa6c2a0cfc5c0719fc8d3508
private def page71 : ℕ → ℕ × ℕ :=
  decodePage 3670016 8192 261378 461036611447 34569 9041292573 19 9392318 6 7 31 127 16777215 0x7f21e02eea9b3a01afabc0b323e018a5abf0c02a0c5da0d18e8b401b7c0d2230f48d445af10f10ad42dd894ab0dc127c1467e4bacbafc7780f9a0de0f23d1a8a018036536f386ac0f9c0bd8632513f8964014f588741a80ac80150479c003da8640000011c068809f01120b4e0087feb00b6d3188293b62c87135a5e122d9d8e29cb4d3061d86240bea69581c66f98c3db1e704851cd231254e54829b28ca65dd5a978c9439ae1b995ad33d2034bc85e6e33518d97d7246858364ac37d78987e3d013e772daa96413445786b7c0bf728f8199109ecb7364c5c75d59aaaf694a0f9fd34c97c1f2e8bf8863015b1622a8a239a2ad847a85f13
private def page72 : ℕ → ℕ × ℕ :=
  decodePage 4194304 16384 295947 596946687124 68248 35713088674 5 15072599 6 8 32 255 16777215 0xbd07f611a5db82127f21d10569133e1c5984ce313e9b583f3520bb382b4b343d1731cb5614b9fe5404eb0c5d0465275e07af84750000007108a062841517188313185d7119f87c6f1559b7681c89c0742749ab7321d9325523c9d54e24a464501cf165461e64fc48189e744a1b95345a22b67067237dbb6f321b177d3f07e16f43e7d5755226ed6c545ee3565adef75c66f428666de9086e7bde716288e870638f4a2d659b67d15b9f395549ab734363bc912079cbdcd57cdc28b45bea4e8d51f2237940f695401fef4d9503eb42f114e9ad8b19e2189d02dfc2e617df0ab500dc54d80fda4b770bd908c419dcd7021ddf835d14e0d3a41be49d7d18e5fd5705
private def page73 : ℕ → ℕ × ℕ :=
  decodePage 5242880 16384 364195 918912635190 67307 35232719711 19 21638936 6 7 32 127 33554431 0x94dfa50683e98b07720eda8868ea1d8059bfd7224cca520d47effdb33e3c1e3234005b2d310721b228a1183e202f2fa51df8e13e168dfd4210ad43ca12fceef310c800db0ce52ecd0f7ccf580db84f690e22bdee1513b2f115f0a3e21377ccc914e500af0e2426a70925a5bb082a7a3a03db0fc400ba2138017107c40000004d017fcbdb06a338db09df68620b9325580e8287370cf2653e0cf0954d11aebfe114628a60180d52601ef054e323e298662779bcdd2f12a8f0343c05e83c22cbef45b86fee4dd94d7357460aee60d16a6b6877f3606f2e515677ca54e87f7c80ca851c62508c195b4e9132893a9588c64a9adfcd3b9e24d4bba2022ca9a5178c13
private def page74 : ℕ → ℕ × ℕ :=
  decodePage 6291456 16384 431502 1307027879061 66675 34907315801 16 9400908 6 8 32 255 16777215 0x790c6a256457d1295388463642f76b3a412bae3231aca8322197bc3a146de33d08eb60490bf79a4d06c1275d02bacf60000000720712b08c1b5ed97d20d5237b256d9687314b168738d40e724549935a489e81694cebf973555306755d4ecf5a6afdf1576e7530627364ae6e7b052d6380b2556088f0fb3e866ac83c8451753a80a596317caf364285058b4c8853703d8860f74188e6144085eb47228452cf1c7fa8eb277c71f12e7db1b334825f0a5b8c0ad63a8db42d3b8cf1b81e89c2211c8627f71b85d6341881f8fd207bfa4c0075b6201271c4ca126d9a6b006a440a13679b6e1664697008642ab9246c52fb3a7525943a80bce73b8914a83e8f724c10
private def page75 : ℕ → ℕ × ℕ :=
  decodePage 7340032 16384 498177 1761418023662 65986 34554303200 6 14328073 6 7 31 127 16777215 0xb7bd21014fbaf68e6d2aa43c5da369b7eccff44e4492e559bf01492d4f70215487ef60991d9495175c8559dbef29e3242e22652481e78747954a0acf1c340be3f72204c4d69c000001f81dcc04503d4456a0531811017262e48607fb5114a6b5b8373ce94493df671172b39d737d583b682e54f9939370adab6b89585762ccaab4863abd73035a12f05c4215e3df378c4972ae59ee0c1eb79be6c97c1b3ca10e255f5a497261f4da208bfa3c63b75550db6eac5322d9dc58caa6b8cb3813708ee86aefb4a16de52070ab9d86d1f74263e3ef30c595e04f3714c512625b98b7945741563ca68b1d609d3feee3db3a744276fe6b05ed508486
private def page76 : ℕ → ℕ × ℕ :=
  decodePage 8388608 32768 564163 2280311678414 65523 34285550823 273 22626399 5 9 37 511 268435455 0x52fb6f40025fef1e80d13a7ab6347d0660123394056e1d99e0cef52abe17ee0ba5628a705926a2f32b091bc5a59a67e987a6d43a1bd297a99ded1a3c4b71b5ea1252544f8d9231902d7c8f4f8b33d8652a3d2082b280bf1111e150b988788026d4c36a4aea9416c2957510a542b4a804640cb5441c35bda740b9a8a32e03c91dca10144409d2c053fbfa6a00191cd490000000ae004eb01da8083454306068a5076d0410f35bc82e19dbdf41eb54f3221544883960ceb02dc10790746e08444048aba2569a975d146eea4b28aec2ee5645b1531a762eb399d1d170089f880b08e663e455da2f62a2b280bf11

private def smallEntry (i : ℕ) : ℕ := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x1200fa89007d44403702201b81000be88005f44002fa20017d1000be88005f43c02901e01480f00a407805203c02901e01480e008c87004643802321c01190d007706803b830018a1800c50c006286003142c01401600a00b005005802802c01401600a00a004085002042400c812006409003204801902400c8120064080026840013420009a10004d07001d03800e81800520c002906001483000a41400380a001c0400088200044100022080011030005018002808000a0400050100010000000000000000000 else 0x1e031c8f018e4780c723c06391e031c8f018e4780c723c06391e031c8f018e4780c723c06391e031c8f018e4740b903a05c81d02e40e81720700ab638055b1b02780d813c06c09e03604f01a02448d012246408483204241902120c810906007863003c31801e18c00f0c6007863003c31801e18c00f0c5c06d42e036a1701b50b80da85c06d42e036a16018b8b00c5c58062e2c03171501640a80b205405902a02c81501640a80b205004fe28027f13011c09808e04c04702602381200fa89007d44803ea2401f5) else (if i < 3 then 0x2a06bb95035dca81aee540d772a06bb95035dca81aee540d772a06bb95035dca41984520cc2280607940303ca0181e500c0f280607940303c9c16c44e0b622705b11382d889c16c44e0b6226055d9302aec9815764c0abb25050c12828609414304a0a1825050c12828609012f648097b2404bd92025ec9012f648097b230472118239088109e44084f220427910213c88109e44084f220427910213c88109e44084f2103e21081f10800e7640073b20039d9001cec800e7640073b1f035c0f81ae07c0d703e06b8 else 0x360be09b05f04d82f826c17c1350b631a85b18d42d8c6a16c6350b631a85b18d42d8c6a16c6350b631a85b18d02baa6815d5330a731985398cc29cc6614e6330a731985398c827fa6413fd3209fe9904ff4c4263062131830091a98048d4c0246a6012352f08ab1784558bc22ac5e11562f08ab1784558bc22ac5e11562f08ab1784558bc22ac5e11562e0841970420cb821065c10832e0841970420cb821065c10832e0841970420cb821065c10832d07de1683ef0b01dee580ef72c077b9603bdcac1c6c560e36)) else (if i < 6 then (if i < 5 then 0x421299a1094cd0447ec8223f64111fb2088fd900457a8022bd3f10c31f88618fc430c7e21863e10299f0814cf840a67c20533e10299f0814cf840a67c20533e10299f0814cf840a67c20533e10299f0814cf43e5c7a1f2e3d0f971e87cb8f43e5c7a1f2e3d0f971e87cb8f43e5c7a1f2e3c0f099e0784cec39f4761cfa3b0e7d1d873e8e837ca741be53a0df29d06f94e837ca741be5390d6b1c86b58e033927019c9380ce49c06724e033927019c9370c611b86308dc31846e18c2370c611b86308d82f826c17c1 else 0x4b18d7258c6b92c635c9631ae4a1819a50c0cd2860669430334a1819a50c0cd245d7c922ebe49175f248baf9245d7c922ebe4816a7a40b53d205a9e902d4f4816a7a40b53d205a9e902d4f4715f4238afa11c57d08e2be84715f4238afa118550e8c2a87461543a30aa1d1452548a292a4413e7a209f3d104f9e8827cf4413e7a209f3d104f9e8827cf4413e7a209f3d0c4cfc86267e43133f21899f90c4cfc86267e421299a1094cd084a66842533421299a1094cd084a66842533421299a1094cd084a66842533) else (if i < 7 then 0x5621c1ab10e0d588706ac43835520e42a90721548390aa41c8542008aa10045508022a84011542008aa100454c7cc0a63e60521e58a90f2c5487962a43cb1521e58a90f2c5487962a43cb1521e58a90f2c5447618a23b0c501cb4a80e5a54072d2a03969501cb4a80e5a54072d2a03969501cb4a80e5a53c6fa09e37d04f1be8278df413c6fa09e37d04f1be8278df41386c7e9c363f4e1b1fa70d8fd3469649a34b24d1a59268d2c93469649a34b24d1a59268d2c930665a98332d4c1996a60ccb530665a98332d else 0x612c0a309605180ac2ec05617602b0bb01585d80ac2ec056175f2a102f950817ca840be54205e2916af148b578a45abc522d5e2916af148b578a45abc522d5d28212e9410974a084ba50425c272dae1396d709cb6b84e5b5c272dae1396d709cb6b84e5b5b263e2d931f16c98f8b64c7c5b263e2d931f16c98f8b64c7c5b263e2d931f16c98f8b64c7c5a2554ad12aa5689552b44aa959246d2c92369608e1ab0470d582386ac11c355c8a88ae45445722a22b915115c8a88ae45445722a22b91511588706ac4383))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x69349e349a4f1a4d278d2693c683380b419c059cc990ce64c867326433993219cc990ce64c866314ab318a5598c52acc629566314ab318a5594c0d0ca606865303432981a194c0d0ca606865303432981a194c0d0ca6068642f22b21791590bc8ac85e45642f22b2179158cb850c65c28632e1431970a18cb850c65c28632e1431970a18cb850c65c28632e1431970a18cb850c65c28632e1431970a18cb850c65c28622d0eb11687584b028c25814612c0a309605184b028c25814612c0a309605184b028c25814 else 0x73406c39a0361cd01b0e680d873406c39a0361cd01b0e680d8723f30b91f985c8fcc2e47e61723f30b91f985c8fcc2e47e61723f30b91f985c8fcc2e47e61713dfb389efd9c0f31ae0798d703cc6b81e635bcee50de77286f3b94379dca1bcee50de77286e3a64b71d325b8e992dc74c96e3a64b71d325b4e4e0da72706c380cb61c065b0e032d870196c380cb61c065acdb90d66dc86b36e4359b721acdb90d66dc86a35beb51adf5a8d6fad46b7d6a35beb51adf5a8d6fad46b7d6a35beb51adf5a4d278d2693c) else (if i < 11 then 0x7e4ebcbf275e5f53578fa9abc7d4d5e3ea6af1f53578fa9abc7d4d5e3ea6af1f53578fa9abc7c4c04be26025f13012f898097c4c04be26025f13012f898097b4aaf3da5579ed2abcf6955e7b4aaf3da5579e92572f492b97a495cbd24ae5e52030f2901879480c3ca4061e52030f2901879480c3ca4061e52030f2901879480c3ca4061e11b06f08d837745783ba2bc1dd15e0ee8af07745783ba2bc1d910c6ec8863764431bb2218dd910c6ec88637542ee3aa1771d50bb8ea85dc7441acba20d65cd01b0e680d8 else 0x875bb443adda21d6ed10eb768875bb443adda21968df0cb46f865a37c32d1be1562f50ab17a8558bd42ac5ea1562f50ab17a845745c22ba2e115d1708ae8b845745c22ba2e115d1708ae8b8355d241aae920d574906aba4825460c12a30609518304a8c1825460c12a306054bc902a5e48152f240a9792054bc902a5e4805186c028c3601461b00a30d805186c028c3601461b00a30d7f501f3fa80f9fd407cfea03e7f501f3fa80f9fd407cfea03e7f501f3fa80f9f93af2fc9d797e4ebcbf275e5f93af2fc9d79)) else (if i < 14 then (if i < 13 then 0x916b6b48b5b5a41a73320d3998f682f47b417a3da0bd1ed05e8e6693c73349e3593e51ac9f28d64f946b27ca3593e51ac9f28d64f946b27ca3593e51ac9f28c6363c631b1e2d873d16c39e8b61cf45b0e7a2d873d16c39e8b61cf45b0e7a2d873d16c39e8b61cf45b0e7a29810314c0818a6040c53020629810314c0818a6040c53020629810314c081895eb744af5ba257add12bd6e895eb744af5ba257add12bd6e895eb744af5ba257add12bd6e895eb744af5ba2174d310ba69885d34c42e9a61d6ed10eb768 else 0x9a7aa6cd3d53669ea9b34f54d9a7aa6cd3d53669ea9b34f54d9978eb4cbc75a65e3ad32f1d6987731cc3b98e5dd5e52eeaf29775794bbabca59cf0b2ce7859673c2cb39e1659cf0b2ce7859673c2cb39e1659cf0b2ce7859673c2cb39e1659cf0b2ce7859572134ab909a55c84d2ae426947065ca3832e4dbae526dd72936eb949b75ca49b43b24da1d926d0ec93687649b43b24da1d926d0ec93687649b43b24da1d926d0ec93687649b43b24da1d916b6b48b5b5a45adad22d6d6916b6b48b5b5a45adad22d6d6) else (if i < 15 then 0xa28930d1449868a24c3451261a28930d144986861d51430ea8a1875450c3aa2861d51430ea8a0857ad042bd68215eb410af5a0857ad042bd67e0e913f07489f83a44fc1d227a073f3d039f9e81cfcf40e7e7a073f3d039f9e81cfcf40e7e75fffd3afffe9d7fff4ebfffa75fffd3afffe9d7fff4ebfffa75fffd3afffe9c7e33ce3f19e71f8cf38fc679c7e33ce3f19e71f8cf38fc679b7c6c4dbe3626df1b136f8d89a7aa6cd3d53669ea9b34f54d9a7aa6cd3d53669ea9b34f54d9a7aa6cd3d53669ea9b34f54d else (if i < 16 then 0xac9c9ed64e4f6ae6a81573540aa98a2d54c516aa628b553145aa98a2d54c516a65aa1532d50a996a854cb542a252bf51295fa894afd44a57ea252bf51295fa894afd44a57ea252bf51295fa894afd44a57e9e4af54f257aa792bd53c95ea9e4af54f257aa690cdd34866e9a43374d219ba690cdd34866e9a43374d219ba58ee252c7712963b894b1dc4a58ee252c77129233e74919f3a48cf9d2467ce9233e74919f3a38b1451c58a28e2c51471628a28930d1449868a24c3451261a28930d1449868a24c3451261 else 0x159393d)))))

private def tableEntry (n : ℕ) : ℕ × ℕ := grounded n (fun j ↦
  if j < 1025 then
    let r := (smallEntry (j / 64) >>> (25 * (j % 64))) % 2^25
    (r >>> 17, r % 2^17)
  else if j < 4915 then
    let i := j / 64
    (if i < 46 then (if i < 31 then (if i < 23 then (if i < 19 then (if i < 17 then page16 else (if i < 18 then page17 else page18)) else (if i < 21 then (if i < 20 then page19 else page20) else (if i < 22 then page21 else page22))) else (if i < 27 then (if i < 25 then (if i < 24 then page23 else page24) else (if i < 26 then page25 else page26)) else (if i < 29 then (if i < 28 then page27 else page28) else (if i < 30 then page29 else page30)))) else (if i < 38 then (if i < 34 then (if i < 32 then page31 else (if i < 33 then page32 else page33)) else (if i < 36 then (if i < 35 then page34 else page35) else (if i < 37 then page36 else page37))) else (if i < 42 then (if i < 40 then (if i < 39 then page38 else page39) else (if i < 41 then page40 else page41)) else (if i < 44 then (if i < 43 then page42 else page43) else (if i < 45 then page44 else page45))))) else (if i < 61 then (if i < 53 then (if i < 49 then (if i < 47 then page46 else (if i < 48 then page47 else page48)) else (if i < 51 then (if i < 50 then page49 else page50) else (if i < 52 then page51 else page52))) else (if i < 57 then (if i < 55 then (if i < 54 then page53 else page54) else (if i < 56 then page55 else page56)) else (if i < 59 then (if i < 58 then page57 else page58) else (if i < 60 then page59 else page60)))) else (if i < 69 then (if i < 65 then (if i < 63 then (if i < 62 then page61 else page62) else (if i < 64 then page63 else page64)) else (if i < 67 then (if i < 66 then page65 else page66) else (if i < 68 then page67 else page68))) else (if i < 73 then (if i < 71 then (if i < 70 then page69 else page70) else (if i < 72 then page71 else page72)) else (if i < 75 then (if i < 74 then page73 else page74) else (if i < 76 then page75 else page76)))))) (j % 64)
  else (0,0))

private def tc (j : ℕ) := (tableEntry j).1
private def ts (j : ℕ) := (tableEntry j).2

private def dataWith (j : ℕ) (m : ℕ × ℕ) : Bool :=
  let a := edge j
  let w := 2 ^ binLevel j
  let (c,s) := m
  decide (edge (j+1) = a+w ∧ a%span+w ≤ span ∧ edge (j+1) ≤ 8192^2 ∧
          tc (j+1) = tc j+c ∧ ts (j+1) = ts j+a*c+s)

private def dataOK (j : ℕ) : Bool := dataWith j (blockMom j)

private theorem extendData {j : ℕ} (ok : dataOK j = true)
    (hc : pc (edge j) = tc j) (hs : ps (edge j) = ts j) :
    pc (edge (j+1)) = tc (j+1) ∧ ps (edge (j+1)) = ts (j+1) := by
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at ok
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := of_decide_eq_true ok
  obtain ⟨a,b⟩ := block_eq j h₁ h₂ h₃
  change tc (j+1) = tc j + (blockMom j).1 at h₄
  change ts (j+1) = ts j + edge j*(blockMom j).1 + (blockMom j).2 at h₅
  rw [hc] at a
  rw [hs] at b
  exact ⟨a.trans h₄.symm,b.trans h₅.symm⟩

private def last := 4914
private def previous (n : ℕ) :=
  if n < 1024 then n else if n < 4096 then
    let h := n.log2 - 9
    512 * h + (n >>> h)
  else
    let h := n.log2 - 8
    2048 + 256 * (h - 4) + (n >>> h) - 256
private def following (n : ℕ) :=
  let j := previous n
  if edge j = n then j else j+1
private def high (j : ℕ) := edge (j+1) - 1
private def below (j k : ℕ) := previous (edge j/k+1)
private def above (j k : ℕ) := following (high j/k+1)

/-- Check both rounded endpoints used to bound the argument ⌊p/k⌋. -/
private def coordinate (j k : ℕ) : Bool :=
  decide (below j k ≤ last ∧ above j k ≤ last ∧
    edge (below j k) ≤ edge j/k+1 ∧ high j/k+1 ≤ edge (above j k))

private def cl (j k : ℕ) : ℤ := tc (below j k)
private def cu (j k : ℕ) : ℤ := tc (above j k)
private def sl (j k : ℕ) : ℤ := ts (below j k)
private def su (j k : ℕ) : ℤ := ts (above j k)
private def wl (j : ℕ) : ℤ := (edge j : ℤ)*(cl j 1-cu j 11) -
  ∑ k ∈ Icc 1 10, (su j k-sl j 11)
private def wu (j : ℕ) : ℤ := (high j : ℤ)*(cu j 1-cl j 11) -
  ∑ k ∈ Icc 1 10, (sl j k-su j 11)

private def boundsOK (j : ℕ) : Bool :=
  if high j < 7 ∨ (edge j = high j ∧ ¬ (edge j).Prime) then true else
  (List.range' 1 11).all (coordinate j) &&
    decide (su j 1 - edge j < 3*wl j ∧ 2*(wu j + su j 11) ≤ sl j 1 - high j)

private def boundsFast (bits j : ℕ) : Bool :=
  if high j < 7 ∨ (edge j = high j ∧ bits.testBit (edge j % span) = false) then true else
  (List.range' 1 11).all (coordinate j) &&
    decide (su j 1 - edge j < 3*wl j ∧ 2*(wu j + su j 11) ≤ sl j 1 - high j)

private theorem pc_mono : Monotone pc := by
  intro x y h
  exact sum_le_sum_of_subset (range_mono h)
private theorem ps_mono : Monotone ps := by
  intro x y h
  exact sum_le_sum_of_subset (range_mono h)

private def pcount (n : ℕ) : ℤ := pc (n+1)
private def total (n : ℕ) : ℤ := ps (n+1)
private def win (p : ℕ) : ℤ := (p : ℤ)*(pcount p-pcount (p/11)) -
  ∑ k ∈ Icc 1 10, (total (p/k)-total (p/11))

private theorem enclose {j p k : ℕ}
    (tab : ∀ i ≤ last, pc (edge i) = tc i ∧ ps (edge i) = ts i)
    (hlo : edge j ≤ p) (hhi : p ≤ high j) (ok : coordinate j k = true) :
    cl j k ≤ pcount (p/k) ∧ pcount (p/k) ≤ cu j k ∧
    sl j k ≤ total (p/k) ∧ total (p/k) ≤ su j k := by
  obtain ⟨hl,hu,bl,bu⟩ := of_decide_eq_true (show decide (_ ∧ _ ∧ _ ∧ _) = true from ok)
  obtain ⟨lc,ls⟩ := tab (below j k) hl
  obtain ⟨uc,us⟩ := tab (above j k) hu
  have mp : edge (below j k) ≤ p/k+1 := bl.trans (Nat.add_le_add_right (Nat.div_le_div_right hlo) _)
  have pm : p/k+1 ≤ edge (above j k) := (Nat.add_le_add_right (Nat.div_le_div_right hhi) _).trans bu
  unfold cl cu sl su pcount total
  rw [← lc,← uc,← ls,← us]
  exact ⟨by exact_mod_cast pc_mono mp, by exact_mod_cast pc_mono pm,
    by exact_mod_cast ps_mono mp, by exact_mod_cast ps_mono pm⟩

private theorem inBin {j p : ℕ}
    (tab : ∀ i ≤ last, pc (edge i) = tc i ∧ ps (edge i) = ts i)
    (lo : edge j ≤ p) (hi : p ≤ high j) (hp : p.Prime) (seven : 7 ≤ p)
    (ok : boundsOK j = true) :
    total p - p < 3*win p ∧ 2*(win p+total (p/11)) ≤ total p-p := by
  have active : ¬(high j < 7 ∨ (edge j = high j ∧ ¬ (edge j).Prime)) := by
    rintro (h | ⟨h,e⟩)
    · omega
    · exact e (by rwa [show edge j=p by omega])
  simp only [boundsOK,if_neg active,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  have all (k : ℕ) (lk : 1 ≤ k) (uk : k ≤ 11) := enclose tab lo hi (List.all_eq_true.mp ok.1 k
    (List.mem_range'.mpr ⟨k-1, by omega, by omega⟩))
  obtain ⟨a,b,c,d⟩ := all 1 (by decide) (by decide)
  simp only [Nat.div_one] at a b c d
  obtain ⟨e,f,g,h⟩ := all 11 (by decide) (by decide)
  have positive : 0 ≤ pcount p - pcount (p/11) := by
    apply sub_nonneg.mpr
    unfold pcount
    exact_mod_cast pc_mono (Nat.add_le_add_right (Nat.div_le_self ..) 1)
  have l : wl j ≤ win p := by
    apply sub_le_sub
    · calc
        _ ≤ (edge j : ℤ)*(pcount p-pcount (p/11)) := by
          apply mul_le_mul_of_nonneg_left (sub_le_sub a f)
          positivity
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast lo) positive
    · apply sum_le_sum
      intro k hk
      have hk' := mem_Icc.mp hk
      exact sub_le_sub (all k hk'.1 (by omega)).2.2.2 g
  have u : win p ≤ wu j := by
    apply sub_le_sub
    · calc
        _ ≤ (high j : ℤ)*(pcount p-pcount (p/11)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hi) positive
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (sub_le_sub b e)
          positivity
    · apply sum_le_sum
      intro k hk
      have hk' := mem_Icc.mp hk
      exact sub_le_sub (all k hk'.1 (by omega)).2.2.1 h
  have lo' : (edge j : ℤ) ≤ p := by exact_mod_cast lo
  have hi' : (p : ℤ) ≤ high j := by exact_mod_cast hi
  obtain ⟨low,up⟩ := ok.2
  omega

private theorem locate {p n : ℕ} (h : p < edge n) :
    ∃ j < n, edge j ≤ p ∧ p < edge (j+1) := by
  induction n with
  | zero => simp [edge] at h
  | succ n ih =>
    by_cases h' : p < edge n
    · obtain ⟨j,hj,lo,hi⟩ := ih h'
      exact ⟨j,by omega,lo,hi⟩
    · exact ⟨n,by omega,by omega,h⟩

private theorem finiteWindow
    (data : ∀ j < last, dataOK j = true)
    (bounds : ∀ j < last, boundsOK j = true) : OMA.R_oeis_a165660_R2.H1 := by
  have tab (j : ℕ) (hj : j ≤ last) : pc (edge j) = tc j ∧ ps (edge j) = ts j := by
    induction j with
    | zero => decide +kernel
    | succ j ih =>
      obtain ⟨hc,hs⟩ := ih (by omega)
      exact extendData (data j (by omega)) hc hs
  intro p hp hseven hend
  have hlast : 10000000 < edge last := by decide +kernel
  obtain ⟨j,hj,lo,hi⟩ := locate (hend.trans_lt hlast)
  have good := inBin tab lo (show p ≤ high j by unfold high; omega) hp hseven (bounds j hj)
  have count_cast (x : ℕ) : (((range (x+1)).filter Nat.Prime).card : ℤ) = pcount x := by
    rw [card_filter]
    rfl
  have sum_cast (x : ℕ) : (∑ q ∈ (range (x+1)).filter Nat.Prime, (q : ℤ)) = total x := by
    simp [sum_filter,total,ps,Nat.cast_sum]
  let window (x : ℕ) : ℤ := (x : ℤ) *
      ((((range (x+1)).filter Nat.Prime).card : ℤ) - ((range (x/11+1)).filter Nat.Prime).card) -
      ∑ k ∈ Icc 1 10, ((∑ q ∈ (range (x/k+1)).filter Nat.Prime, (q : ℤ)) -
        ∑ q ∈ (range (x/11+1)).filter Nat.Prime, (q : ℤ))
  change (∑ q ∈ (range (p+1)).filter Nat.Prime, (q : ℤ)) - p < 3*window p ∧
    2*(window p + ∑ q ∈ (range (p/11+1)).filter Nat.Prime, (q : ℤ)) ≤
      (∑ q ∈ (range (p+1)).filter Nat.Prime, (q : ℤ)) - p
  simp only [window, count_cast, sum_cast]
  exact good


private def together (j : ℕ) := dataOK j && boundsOK j
private def Covered (a b : ℕ) := ∀ j, a ≤ j → j < b → together j = true

private def inBlock (b bits j : ℕ) : Bool :=
  decide (b = edge j - edge j % span) &&
    (dataWith j (fastSmall (binLevel j) (bits >>> (edge j % span))) && boundsFast bits j)

private def blockOK (a z b : ℕ) : Bool :=
  grounded (mask b) (fun bits ↦ (List.range' a (z-a)).all (fun j ↦ grounded j (inBlock b bits)))

private theorem ofBlock {a z b : ℕ} (h : blockOK a z b = true) : Covered a z := by
  intro j hlo hhi
  simp only [blockOK, grounded_eq] at h
  have mem : j ∈ List.range' a (z-a) := List.mem_range'.mpr ⟨j-a,by omega,by omega⟩
  have hh := List.all_eq_true.mp h j mem
  simp only [inBlock, Bool.and_eq_true] at hh
  obtain ⟨hb, data, bounds⟩ := hh
  have e : b = edge j - edge j % span := of_decide_eq_true hb
  subst b
  have data' : dataOK j = true := data
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at data'
  obtain ⟨hj, _, hend, _, _⟩ := of_decide_eq_true data'
  have hm : edge j < 8192^2 := by
    have pos : 0 < (2 : ℕ)^binLevel j := by positivity
    omega
  have he : edge j - edge j % span + edge j % span = edge j :=
    Nat.sub_add_cancel (Nat.mod_le ..)
  have hbit := mask_spec (b := edge j - edge j % span) (i := edge j % span)
    (Nat.mod_lt _ (by decide : 0 < span)) (by rwa [he])
  rw [he] at hbit
  have hfalse : (mask (edge j - edge j % span)).testBit (edge j % span) = false ↔
      ¬ (edge j).Prime :=
    Bool.eq_false_iff.trans (not_congr hbit)
  have ok : boundsOK j = true := by simpa only [boundsOK, boundsFast, hfalse] using bounds
  exact Bool.and_eq_true_iff.mpr ⟨data, ok⟩

private theorem joinRuns {a b c : ℕ} (left : Covered a b) (right : Covered b c) : Covered a c := by
  intro j hlo hhi
  by_cases small : j < b
  · exact left j hlo small
  · exact right j (by omega) hhi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part0 : Covered 0 64 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part64 : Covered 64 128 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part128 : Covered 128 192 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part192 : Covered 192 256 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part256 : Covered 256 320 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part320 : Covered 320 384 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part384 : Covered 384 448 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part448 : Covered 448 512 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part512 : Covered 512 576 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part576 : Covered 576 640 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part640 : Covered 640 704 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part704 : Covered 704 768 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part768 : Covered 768 832 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part832 : Covered 832 896 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part896 : Covered 896 960 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part960 : Covered 960 1024 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1024 : Covered 1024 1088 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1088 : Covered 1088 1152 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1152 : Covered 1152 1216 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1216 : Covered 1216 1280 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1280 : Covered 1280 1344 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1344 : Covered 1344 1408 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1408 : Covered 1408 1472 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1472 : Covered 1472 1536 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1536 : Covered 1536 1600 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1600 : Covered 1600 1664 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1664 : Covered 1664 1728 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1728 : Covered 1728 1792 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1792 : Covered 1792 1856 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1856 : Covered 1856 1920 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1920 : Covered 1920 1984 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part1984 : Covered 1984 2048 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2048 : Covered 2048 2112 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2112 : Covered 2112 2176 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2176 : Covered 2176 2240 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2240 : Covered 2240 2304 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2304 : Covered 2304 2368 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2368 : Covered 2368 2432 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2432 : Covered 2432 2496 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2496 : Covered 2496 2560 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2560 : Covered 2560 2624 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2624 : Covered 2624 2688 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2688 : Covered 2688 2752 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2752 : Covered 2752 2816 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2816 : Covered 2816 2880 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2880 : Covered 2880 2944 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part2944 : Covered 2944 3008 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3008 : Covered 3008 3072 := ofBlock (b := 0) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3072 : Covered 3072 3136 := ofBlock (b := 65536) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3136 : Covered 3136 3200 := ofBlock (b := 65536) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3200 : Covered 3200 3264 := ofBlock (b := 65536) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3264 : Covered 3264 3328 := ofBlock (b := 65536) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3328 : Covered 3328 3392 := ofBlock (b := 131072) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3392 : Covered 3392 3456 := ofBlock (b := 131072) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3456 : Covered 3456 3520 := ofBlock (b := 196608) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3520 : Covered 3520 3584 := ofBlock (b := 196608) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3584 : Covered 3584 3648 := ofBlock (b := 262144) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3648 : Covered 3648 3712 := ofBlock (b := 327680) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3712 : Covered 3712 3776 := ofBlock (b := 393216) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3776 : Covered 3776 3840 := ofBlock (b := 458752) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3840 : Covered 3840 3872 := ofBlock (b := 524288) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3872 : Covered 3872 3904 := ofBlock (b := 589824) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3904 : Covered 3904 3936 := ofBlock (b := 655360) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3936 : Covered 3936 3968 := ofBlock (b := 720896) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part3968 : Covered 3968 4000 := ofBlock (b := 786432) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4000 : Covered 4000 4032 := ofBlock (b := 851968) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4032 : Covered 4032 4064 := ofBlock (b := 917504) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4064 : Covered 4064 4096 := ofBlock (b := 983040) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4096 : Covered 4096 4112 := ofBlock (b := 1048576) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4112 : Covered 4112 4128 := ofBlock (b := 1114112) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4128 : Covered 4128 4144 := ofBlock (b := 1179648) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4144 : Covered 4144 4160 := ofBlock (b := 1245184) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4160 : Covered 4160 4176 := ofBlock (b := 1310720) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4176 : Covered 4176 4192 := ofBlock (b := 1376256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4192 : Covered 4192 4208 := ofBlock (b := 1441792) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4208 : Covered 4208 4224 := ofBlock (b := 1507328) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4224 : Covered 4224 4240 := ofBlock (b := 1572864) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4240 : Covered 4240 4256 := ofBlock (b := 1638400) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4256 : Covered 4256 4272 := ofBlock (b := 1703936) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4272 : Covered 4272 4288 := ofBlock (b := 1769472) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4288 : Covered 4288 4304 := ofBlock (b := 1835008) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4304 : Covered 4304 4320 := ofBlock (b := 1900544) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4320 : Covered 4320 4336 := ofBlock (b := 1966080) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4336 : Covered 4336 4352 := ofBlock (b := 2031616) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4352 : Covered 4352 4360 := ofBlock (b := 2097152) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4360 : Covered 4360 4368 := ofBlock (b := 2162688) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4368 : Covered 4368 4376 := ofBlock (b := 2228224) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4376 : Covered 4376 4384 := ofBlock (b := 2293760) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4384 : Covered 4384 4392 := ofBlock (b := 2359296) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4392 : Covered 4392 4400 := ofBlock (b := 2424832) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4400 : Covered 4400 4408 := ofBlock (b := 2490368) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4408 : Covered 4408 4416 := ofBlock (b := 2555904) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4416 : Covered 4416 4424 := ofBlock (b := 2621440) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4424 : Covered 4424 4432 := ofBlock (b := 2686976) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4432 : Covered 4432 4440 := ofBlock (b := 2752512) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4440 : Covered 4440 4448 := ofBlock (b := 2818048) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4448 : Covered 4448 4456 := ofBlock (b := 2883584) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4456 : Covered 4456 4464 := ofBlock (b := 2949120) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4464 : Covered 4464 4472 := ofBlock (b := 3014656) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4472 : Covered 4472 4480 := ofBlock (b := 3080192) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4480 : Covered 4480 4488 := ofBlock (b := 3145728) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4488 : Covered 4488 4496 := ofBlock (b := 3211264) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4496 : Covered 4496 4504 := ofBlock (b := 3276800) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4504 : Covered 4504 4512 := ofBlock (b := 3342336) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4512 : Covered 4512 4520 := ofBlock (b := 3407872) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4520 : Covered 4520 4528 := ofBlock (b := 3473408) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4528 : Covered 4528 4536 := ofBlock (b := 3538944) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4536 : Covered 4536 4544 := ofBlock (b := 3604480) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4544 : Covered 4544 4552 := ofBlock (b := 3670016) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4552 : Covered 4552 4560 := ofBlock (b := 3735552) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4560 : Covered 4560 4568 := ofBlock (b := 3801088) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4568 : Covered 4568 4576 := ofBlock (b := 3866624) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4576 : Covered 4576 4584 := ofBlock (b := 3932160) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4584 : Covered 4584 4592 := ofBlock (b := 3997696) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4592 : Covered 4592 4600 := ofBlock (b := 4063232) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4600 : Covered 4600 4608 := ofBlock (b := 4128768) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4608 : Covered 4608 4612 := ofBlock (b := 4194304) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4612 : Covered 4612 4616 := ofBlock (b := 4259840) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4616 : Covered 4616 4620 := ofBlock (b := 4325376) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4620 : Covered 4620 4624 := ofBlock (b := 4390912) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4624 : Covered 4624 4628 := ofBlock (b := 4456448) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4628 : Covered 4628 4632 := ofBlock (b := 4521984) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4632 : Covered 4632 4636 := ofBlock (b := 4587520) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4636 : Covered 4636 4640 := ofBlock (b := 4653056) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4640 : Covered 4640 4644 := ofBlock (b := 4718592) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4644 : Covered 4644 4648 := ofBlock (b := 4784128) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4648 : Covered 4648 4652 := ofBlock (b := 4849664) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4652 : Covered 4652 4656 := ofBlock (b := 4915200) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4656 : Covered 4656 4660 := ofBlock (b := 4980736) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4660 : Covered 4660 4664 := ofBlock (b := 5046272) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4664 : Covered 4664 4668 := ofBlock (b := 5111808) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4668 : Covered 4668 4672 := ofBlock (b := 5177344) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4672 : Covered 4672 4676 := ofBlock (b := 5242880) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4676 : Covered 4676 4680 := ofBlock (b := 5308416) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4680 : Covered 4680 4684 := ofBlock (b := 5373952) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4684 : Covered 4684 4688 := ofBlock (b := 5439488) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4688 : Covered 4688 4692 := ofBlock (b := 5505024) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4692 : Covered 4692 4696 := ofBlock (b := 5570560) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4696 : Covered 4696 4700 := ofBlock (b := 5636096) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4700 : Covered 4700 4704 := ofBlock (b := 5701632) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4704 : Covered 4704 4708 := ofBlock (b := 5767168) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4708 : Covered 4708 4712 := ofBlock (b := 5832704) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4712 : Covered 4712 4716 := ofBlock (b := 5898240) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4716 : Covered 4716 4720 := ofBlock (b := 5963776) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4720 : Covered 4720 4724 := ofBlock (b := 6029312) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4724 : Covered 4724 4728 := ofBlock (b := 6094848) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4728 : Covered 4728 4732 := ofBlock (b := 6160384) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4732 : Covered 4732 4736 := ofBlock (b := 6225920) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4736 : Covered 4736 4740 := ofBlock (b := 6291456) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4740 : Covered 4740 4744 := ofBlock (b := 6356992) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4744 : Covered 4744 4748 := ofBlock (b := 6422528) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4748 : Covered 4748 4752 := ofBlock (b := 6488064) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4752 : Covered 4752 4756 := ofBlock (b := 6553600) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4756 : Covered 4756 4760 := ofBlock (b := 6619136) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4760 : Covered 4760 4764 := ofBlock (b := 6684672) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4764 : Covered 4764 4768 := ofBlock (b := 6750208) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4768 : Covered 4768 4772 := ofBlock (b := 6815744) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4772 : Covered 4772 4776 := ofBlock (b := 6881280) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4776 : Covered 4776 4780 := ofBlock (b := 6946816) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4780 : Covered 4780 4784 := ofBlock (b := 7012352) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4784 : Covered 4784 4788 := ofBlock (b := 7077888) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4788 : Covered 4788 4792 := ofBlock (b := 7143424) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4792 : Covered 4792 4796 := ofBlock (b := 7208960) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4796 : Covered 4796 4800 := ofBlock (b := 7274496) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4800 : Covered 4800 4804 := ofBlock (b := 7340032) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4804 : Covered 4804 4808 := ofBlock (b := 7405568) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4808 : Covered 4808 4812 := ofBlock (b := 7471104) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4812 : Covered 4812 4816 := ofBlock (b := 7536640) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4816 : Covered 4816 4820 := ofBlock (b := 7602176) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4820 : Covered 4820 4824 := ofBlock (b := 7667712) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4824 : Covered 4824 4828 := ofBlock (b := 7733248) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4828 : Covered 4828 4832 := ofBlock (b := 7798784) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4832 : Covered 4832 4836 := ofBlock (b := 7864320) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4836 : Covered 4836 4840 := ofBlock (b := 7929856) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4840 : Covered 4840 4844 := ofBlock (b := 7995392) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4844 : Covered 4844 4848 := ofBlock (b := 8060928) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4848 : Covered 4848 4852 := ofBlock (b := 8126464) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4852 : Covered 4852 4856 := ofBlock (b := 8192000) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4856 : Covered 4856 4860 := ofBlock (b := 8257536) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4860 : Covered 4860 4864 := ofBlock (b := 8323072) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4864 : Covered 4864 4866 := ofBlock (b := 8388608) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4866 : Covered 4866 4868 := ofBlock (b := 8454144) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4868 : Covered 4868 4870 := ofBlock (b := 8519680) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4870 : Covered 4870 4872 := ofBlock (b := 8585216) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4872 : Covered 4872 4874 := ofBlock (b := 8650752) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4874 : Covered 4874 4876 := ofBlock (b := 8716288) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4876 : Covered 4876 4878 := ofBlock (b := 8781824) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4878 : Covered 4878 4880 := ofBlock (b := 8847360) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4880 : Covered 4880 4882 := ofBlock (b := 8912896) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4882 : Covered 4882 4884 := ofBlock (b := 8978432) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4884 : Covered 4884 4886 := ofBlock (b := 9043968) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4886 : Covered 4886 4888 := ofBlock (b := 9109504) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4888 : Covered 4888 4890 := ofBlock (b := 9175040) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4890 : Covered 4890 4892 := ofBlock (b := 9240576) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4892 : Covered 4892 4894 := ofBlock (b := 9306112) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4894 : Covered 4894 4896 := ofBlock (b := 9371648) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4896 : Covered 4896 4898 := ofBlock (b := 9437184) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4898 : Covered 4898 4900 := ofBlock (b := 9502720) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4900 : Covered 4900 4902 := ofBlock (b := 9568256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4902 : Covered 4902 4904 := ofBlock (b := 9633792) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4904 : Covered 4904 4906 := ofBlock (b := 9699328) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4906 : Covered 4906 4908 := ofBlock (b := 9764864) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4908 : Covered 4908 4910 := ofBlock (b := 9830400) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4910 : Covered 4910 4912 := ofBlock (b := 9895936) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem part4912 : Covered 4912 4914 := ofBlock (b := 9961472) (by decide +kernel)

private theorem checkAll : Covered 0 last :=
  (joinRuns (joinRuns (joinRuns (joinRuns (joinRuns (joinRuns (joinRuns part0
              (joinRuns part64
                part128))
            (joinRuns part192
              (joinRuns part256
                part320)))
          (joinRuns (joinRuns part384
              (joinRuns part448
                part512))
            (joinRuns part576
              (joinRuns part640
                part704))))
        (joinRuns (joinRuns (joinRuns part768
              (joinRuns part832
                part896))
            (joinRuns part960
              (joinRuns part1024
                part1088)))
          (joinRuns (joinRuns part1152
              (joinRuns part1216
                part1280))
            (joinRuns (joinRuns part1344
                part1408)
              (joinRuns part1472
                part1536)))))
      (joinRuns (joinRuns (joinRuns (joinRuns part1600
              (joinRuns part1664
                part1728))
            (joinRuns part1792
              (joinRuns part1856
                part1920)))
          (joinRuns (joinRuns part1984
              (joinRuns part2048
                part2112))
            (joinRuns (joinRuns part2176
                part2240)
              (joinRuns part2304
                part2368))))
        (joinRuns (joinRuns (joinRuns part2432
              (joinRuns part2496
                part2560))
            (joinRuns part2624
              (joinRuns part2688
                part2752)))
          (joinRuns (joinRuns part2816
              (joinRuns part2880
                part2944))
            (joinRuns (joinRuns part3008
                part3072)
              (joinRuns part3136
                part3200))))))
    (joinRuns (joinRuns (joinRuns (joinRuns (joinRuns part3264
              (joinRuns part3328
                part3392))
            (joinRuns part3456
              (joinRuns part3520
                part3584)))
          (joinRuns (joinRuns part3648
              (joinRuns part3712
                part3776))
            (joinRuns part3840
              (joinRuns part3872
                part3904))))
        (joinRuns (joinRuns (joinRuns part3936
              (joinRuns part3968
                part4000))
            (joinRuns part4032
              (joinRuns part4064
                part4096)))
          (joinRuns (joinRuns part4112
              (joinRuns part4128
                part4144))
            (joinRuns (joinRuns part4160
                part4176)
              (joinRuns part4192
                part4208)))))
      (joinRuns (joinRuns (joinRuns (joinRuns part4224
              (joinRuns part4240
                part4256))
            (joinRuns part4272
              (joinRuns part4288
                part4304)))
          (joinRuns (joinRuns part4320
              (joinRuns part4336
                part4352))
            (joinRuns (joinRuns part4360
                part4368)
              (joinRuns part4376
                part4384))))
        (joinRuns (joinRuns (joinRuns part4392
              (joinRuns part4400
                part4408))
            (joinRuns part4416
              (joinRuns part4424
                part4432)))
          (joinRuns (joinRuns part4440
              (joinRuns part4448
                part4456))
            (joinRuns (joinRuns part4464
                part4472)
              (joinRuns part4480
                part4488)))))))
  (joinRuns (joinRuns (joinRuns (joinRuns (joinRuns (joinRuns part4496
              (joinRuns part4504
                part4512))
            (joinRuns part4520
              (joinRuns part4528
                part4536)))
          (joinRuns (joinRuns part4544
              (joinRuns part4552
                part4560))
            (joinRuns part4568
              (joinRuns part4576
                part4584))))
        (joinRuns (joinRuns (joinRuns part4592
              (joinRuns part4600
                part4608))
            (joinRuns part4612
              (joinRuns part4616
                part4620)))
          (joinRuns (joinRuns part4624
              (joinRuns part4628
                part4632))
            (joinRuns (joinRuns part4636
                part4640)
              (joinRuns part4644
                part4648)))))
      (joinRuns (joinRuns (joinRuns (joinRuns part4652
              (joinRuns part4656
                part4660))
            (joinRuns part4664
              (joinRuns part4668
                part4672)))
          (joinRuns (joinRuns part4676
              (joinRuns part4680
                part4684))
            (joinRuns (joinRuns part4688
                part4692)
              (joinRuns part4696
                part4700))))
        (joinRuns (joinRuns (joinRuns part4704
              (joinRuns part4708
                part4712))
            (joinRuns part4716
              (joinRuns part4720
                part4724)))
          (joinRuns (joinRuns part4728
              (joinRuns part4732
                part4736))
            (joinRuns (joinRuns part4740
                part4744)
              (joinRuns part4748
                part4752))))))
    (joinRuns (joinRuns (joinRuns (joinRuns (joinRuns part4756
              (joinRuns part4760
                part4764))
            (joinRuns part4768
              (joinRuns part4772
                part4776)))
          (joinRuns (joinRuns part4780
              (joinRuns part4784
                part4788))
            (joinRuns (joinRuns part4792
                part4796)
              (joinRuns part4800
                part4804))))
        (joinRuns (joinRuns (joinRuns part4808
              (joinRuns part4812
                part4816))
            (joinRuns part4820
              (joinRuns part4824
                part4828)))
          (joinRuns (joinRuns part4832
              (joinRuns part4836
                part4840))
            (joinRuns (joinRuns part4844
                part4848)
              (joinRuns part4852
                part4856)))))
      (joinRuns (joinRuns (joinRuns (joinRuns part4860
              (joinRuns part4864
                part4866))
            (joinRuns part4868
              (joinRuns part4870
                part4872)))
          (joinRuns (joinRuns part4874
              (joinRuns part4876
                part4878))
            (joinRuns (joinRuns part4880
                part4882)
              (joinRuns part4884
                part4886))))
        (joinRuns (joinRuns (joinRuns part4888
              (joinRuns part4890
                part4892))
            (joinRuns part4894
              (joinRuns part4896
                part4898)))
          (joinRuns (joinRuns part4900
              (joinRuns part4902
                part4904))
            (joinRuns (joinRuns part4906
                part4908)
              (joinRuns part4910
                part4912))))))))

theorem finite_prime_windows : OMA.R_oeis_a165660_R2.H1 := by
  apply finiteWindow
  · intro j hj
    exact (Bool.and_eq_true_iff.mp (checkAll j (Nat.zero_le _) hj)).1
  · intro j hj
    exact (Bool.and_eq_true_iff.mp (checkAll j (Nat.zero_le _) hj)).2

end A165660

namespace WheelTableA590
def index (n : Nat) : Nat := 8*(n/30) + ((703383147439395582067753010374709520 : Nat) >>> (4*(n%30)))%16
def packet (i : Nat) : Nat := (if i < 49 then (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x3ab60e119d9b6d2b63403944308218d32405aae037a522434c0a262c7570360b01689d1784d8c180345ada9c22287ce24050328618302abcad593d2030c2770494d45aa5a8602f214089851b7e3556002d62e1568bf88056a0702b99c742f3ad40648d102a0c41e22a6502b962402838dea735ca89501190266f8246c44cbf10b43024b307a4c570c944ab2022f02cdcdb50238f12c0211c383dc8219f6264e01f44c58b42aa71c8b5a01d64d33f3243e88518d01b999eb813c26c73811019ea0e3266581d892d2017b87588f9265aefb720162468c83e5081a96540142ef17c19b7171582101224f8cbcc8b37ac18c010454bf11453a2b4cb800e13a13f666e944fd2e00c1f8a154039ff0a3d9009f554c2ade2dade356007d56a61e78bd92676a0059a559dd3bd3d30ce600319eeda6eaf31e4fd50000f93ddbb67eefdffe else (if i < 2 then 0x6e2a1aab3e1522a44b506cc155941180896a81606b0b1474266d75888980693f40c0fd888a13367068030831c4901c11218066ae8021d1461b0180d064c5c788582a4742d9f0635a08ac312424892d5061f073110366302a4b006041b6614e808d83c6a05ebc476e0092ca50a6105ce4a84d62d2a8b935605b3c319653818c126cd059b91500ec0f60c2e06057e15a9d8d2182f54f0056a0931a610461a818205518bc61a44c88c27220536c760421da13859b20520104ac2b029c3d3000506a508e9861b26568204ee818992787024225d04d24c8ed84446e5c16c04bbb430300a25c31934049de34730e982b129e904831006c514dc3dcb1404672e644e1194e3471a044f2902ac8f81c5680a04301cb59861572ae6c3041838b14873440319e003fc32c8231e685da12703e5105574a88388099a03ca947a44d060391a67 else 0x9f0b7484c511415c01609d61a8596b4a171c00e09c12d050c8b409530c009a8197c9080613a698c098ed9364b110a8445650976866253324449301d095ab2f02e6f10089770094214780a82150eaae109291483817d0c62a4720913c280308cf932444108fe912809c930700d0608e5e0bb5812248c845908c938db21462d1ccc9208afc1834c29426c92b3089804002a54cd032bd3087d7e47c008a48aa32e08690c518403e11464280856903c80a0805a42c40841c525021058098e490827076a4626448f309c080d6b2520cf8291bc0807f33730adc5093211c107dd328a0cb018b1e12007bfa3d629317a25562c07aa022439c28252c20b0790750b88570ce409c407791063206c478c980b076250a0560e57012ca8074c840a61d07801915607347e08150c826b362007170ad654be00673ca306ff0ca5111855624559)) else (if i < 4 then 0xcd75a952b004238a29c0cc230860982146a41a90caa09532438eb84908c0c9728221601d91888810c81c45009c1612370160c6a04484ac5b842d1520c542145352a53c102600c3d5e80848b24268a1a0c20612c29522ec79b2c0c0ab618c242e1ca01800bf3b2f000a50c4409b30bdd230686435c3148060bc11aecd9f8078851140bac0c05b083829632030b9b02808f29811480420b81391b8914542e144d0b658ca9445083dddc830b515014462046a0a3520b37d11286981d9228d50b20442e88092671216c0b0ac88a3421c16342480af1d2692cf1064001da0ada898452e13c015aa00ac229ca1712421c40b60aad4872222704a918880a9923548144410652a10a866061d12c829004060a69a851a1197b5528e30a4f471023aae20ec48b0a335c2033c078e91eb40a20220891108190d51c0a08a1022e8a89109579 else (if i < 5 then 0xfb843047663443486d20fa66028088a811e1b000f9312a5510c8c02022c0f770ac891af329768430f620890ae31701848510f4da5208a1206a1ca280f3219e99312448f94a10f1963544a82996538180f02f30800c84c2ac2c50eed22860514324b021e0ed5cac44930a9342e040ec1d1800300025c605f0eab3101326344489b050e9393030404e496acac0e8018010ca0c2543c220e690472a44ad18459c00e512a2d9990a44135120e39ce4bc11c093338000e25062c8203074461540e0b319473a1482016f90df3b6c2644aa60269100ddcf9953002096585800dc1d14c62c8d991c3820dac206c0ee4203a500a0d9145c2ec1c1b220ccd0d7707e91cf0071849c80d608c30aaf430c54a000d4c1148b010c1853c220d361ac2144a1d1c26800d1f001e821b9016f3600d066e2e8c05a928c0540cef270445ada2c14a02 else 0x1289458300a4e80050c912745e009b10131a8508125fb0994855002a489112470eb264624015843712348051400a1968928a121c9160a29c4485981712074e0288dc9740601011f12d140009fa811ca411d681e5312936166d4811c4418240017e28070411ad258a73380c109415119b11740005c14502431187222442481990c8a311704ac18069a41a51521159aed22c04239040a6113e5f583b28a342cc1011259c9ba22404cd0878110b8cbb115a89c0641510f382a014a717d880e110dfd122480cb415402110c42a4f4cf12d18061610ab8b0844aa0a6274e91099116480b800322350108489a2d92078020740106e00d0470862cc392a1058083460e442811ad31041b424a48aa8268162102c04c505e00560a24e10148c594005f2a50e280ffddaa01c6043284e440fe35529094232cec38c0fd1a1c836400401f100))) else (if i < 9 then (if i < 7 then 0x154b8130c418eb9c2182153818204627062818a1151fb02c068d30997286150902615b108ce1821a14f3089255945026206714e14c9520184006ac0114cb4582e2412e4a144114b53303211c248ac1a8149eb2523081c168930a1483c6448743c4b7d041146b3c821851a278231c1458200599016194288c144552a9009a444209061431102f01e24a018454141d1a6165064c0710101401d1e5528e4c2c027313eb811449473813911113d5382a4a00b3c0866413be638c382c1231404713a5c3908ec1225ca988138d500229b20ea3970c1377003930646141d8171362c8907244460c8522134f841a8a05a12820d0133806c6c3412250b330131f0e1d8438a8a5284b130757008532344c82da12f1a11110813ae4503512df02180208849341b612c80196184788e8858a12b3a046a31781210192129c342d02a09d0b406c else (if i < 8 then 0x180d02c18a6c0341414417fd008d24240346140117e54a79b0a00508ce1a17cf88a1b3572000949817bc02c242484b10613417a60a8034aa1dd0069817968514240288082324177f58c2c1e4370116201767620e5c32d2b54001174d4869b242a46a4acc17392d9498517680010017233151512a86044c2a170d2a04060d934cb81116f760040b96e18e21a016e156c641181851842a16c8a0cf4116e2a2660116b55130304a120242ca169d318119a50c4cc8e4168392989600e8552d9c166c4243706a130d156016526134204eacba4b11163e4aa0412038b0322616282149d40980d2108f160f0e842afad040471515f95c2da8a01485109115e38121417c4100a8bb15d0014212c0c781246815bca43206846022d10315a3602a11d10e638678158b20d1ec17116452841579020919290540a20d156250249a370684c158 else 0x1ab8a00b01a5404212f51aa48801c1162a8c98a01a8fc111106515d83a001a7ea10421018422f0051a68140c9129080a966e1a52054248a32a7548a01a3b810494b29344e60a1a2475a420e0108d113c1a0e3499a440c6c9081819f6b9602a4d049409a919e146404891518968a419cf1a8448599a01410019bc8404e41038c6168019a64c54342111762091198a01bb921662a38b7119768220326a4518188a195f3220486e14e5a148194a715021138534601419344c4202889c0b653219254008a80cc061400a19118c640350311c088518ff1818d210208b005918e388e94452ab86b09718c9b221542a5861a39318b6531c86030130808618a14a2a81803d80b450188e65028509494118281877d25508a8165a80511865080619704008d584184c0fa0851a8347948a183b20250a2804142a43182053566841d82659c1)) else (if i < 10 then 0x1d6807184210d1841a211d530e2655410c42b0481d3e08c1e90a007228651d2c80240fe2070808881d14441b504538e0c4b41cfe0b19d54080141d921ce752c222889b8934881cd52060069c002168561cbe6647022591ba90081ca8099255073084642c1c900e580b1a8204ae931c7ca901c306162045601c681252b060091414a91c51c15072c550d00b281c3f4602ad0629108a001c2c240154048c70e2181c15e34769a00a10182a1bfe94ad3858022640591beb34050062460a138c1bd53d0074202d9859201bbbd94342a394d130911ba8042ec142401829921b8d086c4aacb06bf20a1b790e98210758a024a01b5f8935a391c5326c401b4b488822821a2390cc1b3622833434a809c1031b1d628426c38e518f201b089520af00858482321af674809c30231140401ae14010803d5a260ce41acd06180072c45c09c2 else (if i < 11 then 0x20121ad51590303a80421ffbad2588570083d0141fe81880c544624841191fd50231204986948e101fc10214ab53a81181201faa724f9810021163621f9a08d1082049c0120c1f83d4703c200308e5071f6ea182d9d0040a45a01f59142307726949a0001f3f5135780e4ba1888a1f29822064921c9632a41f1700ee52800a21240c1f02e902cc00c8714a041ee886543d7920486b901ecf088ca8f132091f941ebc35601212418c30821ea510c32282c92d311a1e92740603048432d0601e7a1c8b1cdd0290003e1e67220f64a1a30044041e4f59389298a46885811e3c542ec142086400b01e2704a1721888d780111e11530068424b8983921e009032040214170a211deb604cda310420a5121dd88a84602818a046491dbc196cb42307066bc31da761b411300aa68a041d90bcf04506460144831d7b2a440cc0d04c13a1 else 0x22ab48260a0540d037612299200a064f0518414422874025015c0488c0782272491b70042b406a80225bc86db4318008a2942249111710434c4a008422342a30953088027921222160301e2cc0082542220692764883108ec17721ef2a608ab410a9a26221d9c00025b851741c0b21c4c510a918d540224821ac64166880426b1995219406d821108a4b483f2181e10324011f40318021701048c1c01910803321630481864402802208214ea0109d198914168821364158116187642dc8211f383b8b85404b184021098258c61c0d03818920f69844260c44a4b80020e42750404648a4620020d03022c42c2513444820b4a59d091e2ae0266520a30b1c0a803324000c209028805bb0440443442079346396142158108e2064b1012c0c4a009ac9204dc02244cf04932133203d102801b0118a05142028c708e18020244ce1)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x2551ea8a1409f0a30846253c0764381220242716252930102235480540bc250fa8e04458c44ab1ba24fb70903428039c20c124e594104c48912ac8a624d232821e302303502024c008c104130382544624ad8065bc88330021022497418070757045806924862813f0020c408508247113b4124140211ea8245ac10640161c32aab424490a0708013418121a2434a744841043c064e024214d2192900220c819240a31322b056200cdc823f4135b0004665124a623e010670ca94880930223c6d62cc9904907794023b114e8058818883664239d6702188a01814a4923849d880a43d43081c72372310940a3008c07a0235a8a883266264d7104234b11820c208c40028323360478285f88029054231f02e21c5da022a12c230b4ad0d0015035142822ef1e8525a34252cd9322db9809330018a3812922c09eda4310215b88b8 else (if i < 14 then 0x27eb300a64000216888027d5e14226440261a39827c144088e911817c04127a91c2e94692e93810027930f01100d53145a85277b9b39083a34402cc22769000cc256488a894027562200350a054a602b2740005172e4109016ab272c876002ccb1205050271b12040360912a43042701a1860ca988d74e2426ef881885d2412c801026d9cc821993006c106926c1306a302a44ddb90026afc8820e0d10800863269b2340c15b60840914268a0cae02889180031026780b01082eb0c014422667418c072121182c002650043a58065066c871263d051832028291c02d2623627504a11c358969260e9250a604e838128425f7366144491161441e25e04cd220a48a63480b25c9d0013a49a43e244425b614a30256500050c525a69083406860816100258db27548a2034c8e48257b4326020a688c20c0256922c0898500c30720 else 0x2a71084c5a209601c60a2a5e0409282250b166c02a4941a5ac19c30a000a2a38d100901408a486a02a222678164040da0d092a0d28d244e40050a27129fda17008120c04123029eb468242100d71300229d0800a609ff9546c4529ba9f109123e410890229a7913100060a410cdc29978803042020500cb6297e0ba1764a8448a552296b34048218e02841d229557425d10d0202c6442942c600c49e10662008292e165101c8330600c32917a90069802286dea129058881d0146184040728ec28d37a4a0d30872028dc00208d056519004128ce00a008e48a02045028b8cb48bda26005060028a04c21a2e21632058d288c48169a054a224085287681a3c55048904507285cb8d25ec0146c2522284a30102b001119627028370e21443098017142281f4b4e842630a1064e280a850518515272011927f91438d10304e10800)) else (if i < 16 then 0x2d0b34aa80914c21404c2cf701b0860a2e9468012ce0f0421c20d904bc0a2cc73110848df51819952cb920c24800304015122ca1041d3134d143508b2c8c8440b3cb614680802c78259488011c21d6102c5d1eb2a3466b0098b12c486195146212d481402c37400647442120ca022c2248a91a010b3234142c0b4d482c0521a6624c2bf39241b33853042b882be3488010b02060053c2bce105a01688183b8922bbbd00050065f0909212ba690168287640988c42b942880415829a264402b820218f02c21c210092b6c075801b88214ae052b54c192cb072c2c88302b400341a3700056408d2b2c41a204a588cc180a2b15a4044e5064a879412b02108a8b80152234502af0800880bc11451a442add15252008e26005922acb850ba0031083880c2aae0d79e3464fd550082a9a8a144e85504881a02a8524200c57ac20a245 else (if i < 17 then 0x2f9851582a9289a0b8d02f851823c445890214222f70e3430806c23150092f6000482a9890040d822f477408f2b426e08c212f34140876402c9a20032f1dc2c122455da588402f08c61cc00330104af02ef224640981a0db230c2edbe207950642314c882ecad02c800a4410c1052eb3401aaa320442d3c52e9caad037602482540a2e8708604845079534322e772050c841811c00832e6628480034980107682e51c940450d0807022f2e3f46490200a65601112e27792041461222176d2e1600617432080149902dff4b1658a5961401222deb320444c29908a1622dd624459640253b40482dc622478100b20050602daecfa88668e04804132d9a0c886322700019f02d832f103108cd0acc122d73100106e8454410482d5c6646021e941343212d434c0e126c82aa96382d32044620a0a2c420432d1f4150a1130158a406 else 0x322680958a605434c4023212c81351807086091432010a4a8028c81a501031eb91505a08d8e9844031d7c120a7505930320031c2202ec9c002e1a40c31af028cd18c03811c08319197650d4a2678c55a317da81912526240c128316a324a4030028cd0253154202302478605325b313de5204110bc8e2982312870a10f110599410431148490a8b2a0060e8231025330109045028e8030f2809f000058840a1130d981e9d00e2a42d11530c64080762ac029988030b48018490d04804b9430a2628c02448c20c406308c82468193887544093077189806d26128408730637084507442000fa1304a36a3136620037924303520312847118898533024602063106804b021301000a3d0ac04b002742ffda90f1101930504402fe696b03708055007582fd411854804288d01612fc30983620200088c962fb01880202b03ed80a0))) else (if i < 21 then (if i < 19 then 0x34a40a2100e283380cc3348c84580c90391d1365347a4a25048018c2c02a34674200c4842855304b34540510b802a204cb143441a40680846ac18111342b852270602446a12b341c08407c20080d03083409870a0081c00f532033f508a4928c2288711233e0ecd308291010600733cf0ee00210860e404833be0009e8a01a0e060433aab13041304200b58a3398da8100885445220233858204035468b40930337016a491058712014c335561487404b2b662e933451004a1b104604a04332ec0270ad14ca18605331d142b04402a00a09c33063836422985902e6032edb34a038b0018687732d80444c6112893131632c68844019800a7306132b115450309102aa4d1329f0c02a384120558303288a89a34686f0a0401327992804c849009001232658250e8c12438082632500061169097e20318323a258a1c8c22642807 else (if i < 20 then 0x373620506da222d330243725ca2817a2000401183711509e8001642b80b036fb8379a15240d0051136e5aa30182c84018cf236d26640011a10a4cac036c010444e41b240303036a92e4434189980624b369051543a2963528b04367a6815827008a85e09366521d90404038271a3365180a36c825014b041363f1200a01639244a50362d4026547808c1900236158fd8210413d344053601418885a85432090635eda19c200038408d4d35d68b808474c705489235be23a04249c82d92b835a85514068f410bc09035944c421d0c382a2028357f23190990a1631424356d0c202883c11e8804355ecc014210222004683547112ae462288d109a3534091702430380a710351d5524e84835908930350912c811843a09460c34f602d8941228210e8234e482c10863c010225234ce2ca20ab440a14b0934b80410c2744d86388c else 0x39b118190402a640512a399dc29130081871049a3984241c899329b38960397344028c0908d252403960e000491308e1020f394ec08ca430030481983935c12ee831164e01d0391f21c984646a151881390c3224500058acb60038fbc22880584421188138ea18c00915b100805238d547155912908028a238c141752048244e248138b10c88030222e4010c389e16920748c182c400388bb0b2002588682a10387071080983193cd9b6385b264150c10790d026384b0c0990014a31008a3834997485616200850e38241011800550a200b9381232000326a085842638020000040e0d89265837e81572e15814a9a23137d4240948489f00526437c12104ad0742201c8237ae12c5005a025c24423797b08a58253041c1ac3786084150208a82612937714932188c0c381113375bd6420700748c3301374c02000ae884802446)) else (if i < 22 then 0x3c1c0a09d0c4004124543c09c2180991802158253bf70b882100514046ca3be61118014220c60ac83bd511080326cc0024343bc390840a415d1800513bb001442eca4401a3803b9934814318a03a97063b81ce82d084a0077c423b698c018848b246ee073b5b0400111022e80b803b488e889222289600213b380847404115011a103b2463208081fc0a40153b0d30ad5900aad003623afc291c5002614144083aeb08e0b601904801093adb0035208608830a483ac71e232004481439a83ab1135104a491ac25483a9d30186114891fc0023a8a2445d424250960103a76c45b440b08101e803a6343c819133000a8443a4ec58632800c038a8c3a381213242aac0681a63a20695424c542583a283a0e4320c180880072d43a0124800040a120c01639eb8b920d01e024106d39d54d90082191246c4739c31805c0061241c8c1 else (if i < 23 then 0x3e9b21b443953a8381393e83289a7660045355213e6cc0c0344f0e0c8cb03e56a308ca840c3818a63e45488d04080860c44a3e34414c048a291300843e2700012041b42049803e128993422424205c913dff0828e318898050073dea324450821384a4713dd6041022d1053730323dc146804a94152290783dab0c8a99a6222044e43d9d074801800032009c3d8a5880b1d0260094283d768c2b60080056e0833d5f102506834ac89ac93d4b44322001dd2043453d3652608878859a10183d23a087240012d026c43d0c19680e08d22cc6903cf90929a20570a20c403ce80490c14c4040bc043cd5093078c2011814233cbe4352641ba40720833cad50c083302a4814083c9269cf102898e652a23c7f04458452244603583c69e1808b502a8c408d3c5516aa1142414169103c4110a06463d040ac303c2d86242118b880b910 else 0x411b212c8504b418430341074264582ca832070040f828900c007341020440de578019f2c53002d940cd28b3a8620044110040b8818296408498742a40a4132148a8100d1439408d926a8490a88e4950407b3009c09084682432406285c7a03331911246404cc98c02083274a708403c3020b80062498030402984b204000e58482d401ac81108030c248c00400ba00209020138c1843ffa042210d000c3c1543fe44810c125131634633fd3c5018410021c48433fbba49e8af0008bd4203fa32a307134484dc88a3f8c826546864c9416033f782448680b0826a8153f606402412d3a98c13a3f4bc418001d00636e073f36830934838258058a3f221481b1421885124c3f0e30310422689a78013efe89160c60013010413eed2008c10b500f20603edc126108908b8050063ec86500082e2a045c623eb50280b3b0540c8205))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 0x439982882160041e0d4843843012e39014208d1c4370b30bf40800098031435e019600890e60a112434bd410800165840ac6433358e803a032a8517843230ac2010000c632254313464528020422241842fe090602d33089162c42eb0a3012484705483842d2c8222a8cd839159142be7206011ca82221a242ad00030c348819d10442962e4e052240a75608428344c0880a81488b13427020a44b65448002a442609a02000027024907424f3255084050440522423c253c0208910a03c142274a8ad4b00818027442106741f90570c2280041fd90102ba100284e4a41eb34a470a11c84000141d8a11083300815892a41c1b1060e80da04266a41aa51360a58608dc28241907246ce050428336e417e8152048101e018e44168104900d36340a3d44155143832804c208bc041410208554a218e3016412fc054324302802119 else (if i < 26 then 0x460ee2110c428041b81a45fc2360c2514083100645ec440c00c100b9021645d7ce818025fb00240845c484889648e108604445acac32631032490635459a0c18c02223481918458601f2548e0014182a4570c40caa0704b07121455d102044602da381384547e649180192512a60453548cc0402942c43104521818492a30e40426145112c618228a002801444fd1934100157a0830344e741680b1e01aa58c044d60287057c2310800044c4c4019118a242548044accca4072920580e174499089478c02640432444813c22e00620da1d2a4473008520431064090844660308088038200a2244512429599012488370443b015d940ce1551840442688809e18a40a40c74415480bd2120441180143ff2c4ac0084344693543e921503a2a432512d043d40212039d1d1aa03043c10c0411581c72016443abe00e44894b005a8a else 0x48790d83509190362023486540290698400ccb9248588003d8602000800548439858014284d3102e482a88870065c9992b70481440400e86d48d1b904808406012500860044047f00f0a9880e2a25a4947db5e3402229202424d47c711156151284c806847b511581130045d018847a29022044998500783478e04760217c1a58004477d40004d581402906a4766a38a05906241308f4757000800f91204a88447410001a1b05c4d8f884733808b704804100014471e8b23508d10b084504709821e62089433411246f820a0450100cb066246e821900921180034a246d21c8506295266640246b97c973244244b40c446a5a612033c41904c8046938282140641c81921467f94082306390030e5466f344012a40148a110465f8096e00040430a03464a0d552818421605544637c11010416ae0140d46222098412e8a0da412)) else (if i < 28 then 0x4afb000a1060414261164ae5396168045b2418814ad085328cd4c02549004abe22408a2c224360064aa6294d389878a114224a95542401134000a64c4a84a018c805148013414a6ca2a2344a2ac940ac4a59832208e094800ad14a497152051000010b844a36500ac600142352644a2708880019006238434a1605508410a010a0ce4a0101ba80152603190d49ee0e60824c8803c09149d9504060a8c34415b849c6d20c20185da0100349b208cf009899c0442449a0e004892180105827498b14111d0190708a534974608e626666044324495d1b28b2020711e4864948083310a28c11b8c849338214a501453a5320491f3a8b4ca890402140490da41c0c0e11900a0248fb9020a4325206219048e440ade0f1408e901848cfa171415a2003a52048bb52902e0e5540028248a845302841a02d48a0488e60c70f95aa482416 else (if i < 29 then 0x4d6550209829101851284d52041088a332d460824d3d00380d92700a8cc64d2cb01d0084408652084d1612fa03380c4310b04d042295500dc00013414cee052aae0c80015ba24cdb0400402c9eb984064cc9691204a3580040a84cb3ca8c01820564670a4ca51520081022c708004c8e0a01e074cf1425064c74a8b21e8710f030aa4c5f92026a44191830954c51400d46040a0220484c3a8b44c53171c308024c2442e8a241227406154c0c392481876021d2714bff25500002808a41044beb2b161e820441a0184bd83400a0c04502d2174bc9144080398030a0504baea5923d38f00444e34b9d80d00701220a0d0a4b8810358225204787444b7588217412038c08894b660105062c10b020604b544300c28ad90502404b400c2894a80b4a06064b3142407428020248054b1c1a459810e42c22904b0ac4a003614c401244 else 0x4fe1789991c5422b48804fcb2a53266202418cb04fb20a00362887ec93694f9e003645c170a290a04f8948e84141204372584f77a518d809001208c14f5ec0cd1cab2038431c4f4a5010123556208f804f33a743a040c70784144f21497100264a1120484f1562060008608202804efd08a2c14c31d9341c4ee8868ec122d34000614ed3130c9192d10c64084ec4110400505c0408784eb0aa8900142ad524044e9d7104184c509192104e8a50420511a88168624e79080254d12d2021204e63a481b18902c402ad4e510c8038e88606004c4e3a7c02b0511e001ec84e25a0b30240428625954e15280442048a948a804e006344a802450b28c14dec006412e4152926144dd961890193512028214dc888002fc0043a01114db790190090388244c14d9ca8411434c958dcb64d8a000460620d90b1324d7655280a51882ec004))) else (if i < 33 then (if i < 31 then 0x522e8034a61e80850a34521d0405189815c801225211054200821000242951fc09291b104240cf5051e9018e48244c02029d51d4b000506c22cb842951c4108048829835208251b39600e81a0404b00251a2488612c80610910251918594200c78060820517ccc011510c6686803516f8010209030880d04515987200324234078b35142911240c641e520cb51304048c088b103b120511d5e0400410d7055205107835f14a508c2088250f848818f018510001050e5980878c106a4038050d320900272011b381850c1912504498c18098050af04020c1095155065509d020d01a128491306508a20489034c3851a08507b18008012310822c55068c18058031861432150579ca08000a411090e5041a16660498c4ca0225030b150e38108102004501d3022453182a1e00450084c8a902f08a0484a4ff901101d2014266100 else (if i < 32 then 0x54a5d4640d08b40e0c0b5493c41c0236280086245482a700205c21821900546fe810026006998e085458142a454630388ac354415082455429699328542b4f01583082332486541b00492888411421545409a0a320003c0c194853f23a08d602e41d0d0253e108050060d0d0169153d2a5180104a100190253bf5800d2a81188262253a9e6440109a16274285397c3102080c642060d538410a148b00089c925536e985b10564d009106535799600e838a1c20c95342240c0c5b4905e08253300a811208b5924202531bc808cca92110286a530994108542b10402c452f7c01900247420197052e200d061246488bc1652cf82526008c3c4186052b9430ca1014912926752a8208105d0381260125296495c04261220148852821a0410e18270c6815270242238c542a20108525b11a087448a106c255243510312cb057500e9 else 0x5711da0334c1100818805703003840c10880486456ee222cd6803a00941656df610204162821408156cb0ac4a54084686a0856b848896b600420029956a30983825a864c21815692020302488d80146a567cc55a0b90502a081656620e0d8f34a8109574564f4048b9808086468a563cd20d94cb4040804056300801a00548c0044056231422c000808a0884560b43d6508e1844057855fb511088930814900255e36841c67008bb825255d1049410186323004e55c11aa08210150000ce55aab52342e0626308115594949aa05820591503557f21140aac12440cb3556a0630a355443c0260555444a8508c85a0a31c554201887d2051a10044552dc48d28702420a4c155204801002270041424550817eaa000c3cb602454f270c10e0e8290999054e06020090528b0230754ce0aca510d8208201454bc2e4101b1098100c4)) else (if i < 34 then 0x59760495891c98a504085962ce80310950580306594d208361e200c3443c593c9040a200280475a4592b020424020bcc10d85919100206c90d044a155905126788501312802c58f425138021201400ad58e10af40c200008a55658d0a030110210c2885958b81b18835e04c4942658a320d1588843b08a09589041104646f4030160587d740a0448be100340586e011e31109104042058568e889a03850c851b584448a180950442c2885835024112240c980109582381100c22056028b358130410e981080c2890580154200024b4c2660857e9828d809d107212a757d780401a486022e61857c331040b627240c04557ae2088002e829dc09b579712546862536131225781e20e0958558880625774180802108181120a57632a8020258280722157501420090b946a21905739b426406532c5424157238538740a4b034482 else (if i < 35 then 0x5be22f326408045050085bd413b35020804000405bc403464206a10848045bb128c04801848bd2505b95615508b3c0373a8d5b7a54950f19a12ccd885b6444138320726a106c5b5102002210cb1a54b45b3c1831060280253f435b2d4062008101b030155b1d04ac401d242100505b05c294ec2e38c206015af0014d152a1412a3c05ade0001d0271c0c49245acb1a610038401d35025ab740d52a0c80111b115a9fa120e500b10eaae45a9002008b21862830025a7f08500904e94128c05a6b0500b03a4544c18a5a56081d51a138c388015a4382c00216059454195a30c9800ac59880084a5a197222654600a52b425a0b088102902650402259f70c03c89903c3024259e24c2d20a04126219559ce48054310500ed5c059bfa182105c8010140259ac0826462152080f21599956502880192e10a0598a52c1050528003002 else 0x5e4b14e0048c9a6042165e36a087411041603e265e2294c1af110012404a5e0d04a48295082dc0c55df90981f060e1108ca05de629021443d180182a5dcf9048474420875b945dbd1a048998940221605daf0090211d084006885d9804548a4993428e495d86240892260ca984105d7414524022a2004c995d6a00841640420800025d57a04c2d88400b02865d40504b9881ad2053425d3088007015823048245d1f044118b8101060565d038caf62223a860de45cf405004028a1c130225ce08a236486118828485ccd03308a0c6011a9445cbb20881b0800b945145ca806c030909243480b5c974348802144340c905c80a4a2c1215a4e90885c6c0d5110240ac691815c57aa841a4d020c83815c48140a8816810001615c35246908450a10c4625c21c00905a87a0552015c0c0315a4f2051020d15bf4a838e01362410c7c)))) else (if i < 42 then (if i < 39 then (if i < 37 then 0x60a9e19448350840869060972009831ac1c1041260832034346c442530426079015020000892000660634c60c738810235186052801e248650907000603e5b750010a360000b602b042271d0200e94096019a40012420f84c025600061225c0a12b81b535fe8123008cf1c818ba65fd9200001e0045896145fc6c1ca1182c11004c85faf48109aab62648a145f9901a4237140225bc15f87360a9044018041335f740a1068e29800a4705f6224146512242808525f500a00950430a0a62a5f3d4b1d0901814552005f2c429400800542c0575f1ca00810c3040203c55f0890c2f4024c1131045ef29b850ec00fa082085ee0504a2400a41ab1105ed038641145222804005ebc8bc09088701700465eaa0a700e323108c8005e9735004804262991585e870ad00032490118115e7160b30882de0198215e5f100c02c0f4181262 else (if i < 38 then 0x6309620481430591302062f600e284c50270801e62e4a300d11802a4704062d15c900e0ad160081062bca4330903020703f062a61f18022e228c1ca06294c8a6120000c8a4c1627e062a0813dd225310626c0284de0021615600625b22501898880422c862478a1124c0a3486c08622b6585b1e018ad87a86219118a020cca40510c620602e170000b24b02961f3140a48c1a01a481361e310e580102091604261d30200c4025b8144c061c5110125802110829061b50d00220058035415619da338812aa612d03261920063400200088109617e234c45524108e18061665c28dab815193008615d0480280081402040614c4cc0a67062000101613598015a85320b0d8c612380b8c6106b090010611208113c04142485216100c52421422090123160e6022cd850bfc3243460d0480e452330d210ca60bd12910108345e0509 else 0x6550443c103161706303654004204324120a906865303328005002015431651b8230488f910514e0650c80080a0411a060e264f91841124d11b8002a64e608c541864106640964d241988202914084db64c0240048c332210b1464b3801020564004250864a0426320601d8125806489004e860e65a858c4647610078f00b8b80600646402ca0022e1d14440645182908903130845d0643a2c3d5b2012a41068642f0800050644180021641be3020a08c1549221640990082901c0b813a063f2706450a024eb470463e50808b480004428a063cd94240b40563c628763b81921b2860802c8c963a9a81100280c06090a639920d10624c6600040638a104ac5088014a10063752e01543830c2d50063650408e009202226236351422813c8d4060419633e25106ba110091940632ca44225400c13400d631aa213026400419298)) else (if i < 40 then 0x67c731c2244c900ca10067b07428cb1a348108a2679e1c814800324163446788ca159092b181006a6776808c32a9014024c467658102520056a108456752ac300040c5590909673b02f4246f02cca011672b1054a000192d408267136e0184d81e62310a67012554a8820944220166e8c6552630e30c4a8466d70c20c05440cc102566c438a962408312212066af9241108649e038386697550ea01c680520b76686064ad91002020360666d838860aeaba114c4665b435c0522904404426648209bd90050408894663780002232c403418e66290844000800bc80ca661656120d08602e0141660162c285700101716265ee28c10c8c88021e2465da0e291800c322421b65c4418062940ca286e965ae814b31406c90013d659d0826420219718202658ae40e0990a088085265794a8540c506401014656629458d080a403023 else (if i < 41 then 0x6a2081025035106640056a0c187520c24302444369f88034a0201e6ac08969e1829a0260045fa48d69cf22e060800a41972069baa430cac76812030069a500a3414d168a24266993004e7083001428a669810f8090518020c252696d2c3808712c4c1280695721025644690c2c8d694163f0040114cc19c269340454001130031900691e3a0c1e2800c03738690e000850224123286c690080100ad84244800168ec5492208604c301e168d9250375180842011668c5d0072462c8108e0868b241480bc01480330768a300c380900380821c68930911a014501602c0687d8b218c49a61809066869801c63a50808521568533160832ea004f82268440382640900490441682f84126113b5821244682008205bcc0880c000680f669344051240202067ff890c89500020410e67ed212e20d00ac4050467d908b1143004dbc801 else 0x6c8fa269006062d001a26c7e80053a88418081986c6ad3306541300520066c556e208349302111346c43438a008030c24a466c2e85ed2002946a28406c1d21185312000999206c0a156901028408d0b26bf911840c29405421116be73200a24c7030e0206bce6c2b0c59918950166bba864021b4005270276ba6c02015921424aa896b91d126036340a082456b7e08a27218269604206b6920362c414b8901d06b574574448124b008406b40524498103269b5226b2e61c5c412181000436b1919f00c42022602dc6b040d95414406ae0a206af109c0c324814c5c006adeba0222a4804033426ac9254407109921d0316ab34aa802750c9900566aa10103c188a84448616a8d07048c696208c0926a7a511c08132202cc146a69214081600f1409186a50e0a63609159130996a4320080496082980026a312a42920c28185240))) else (if i < 45 then (if i < 43 then 0x6ef1726010ac0a0356306edec297002458000ca96ec900d41b50b25603086eb6888c0121500246b96ea23248351208452c286e9210810405874032886e8036080482113981a06e6e082c0400a511c24e6e5e09542808030034c86e4a1d5010624450258c6e36b8b08231108b10a06e1e8d38232ce849b4006e091b36224601c8880a6df700248057c80788416de678040028060354706dd243991cb00a2226006dc7008c0880030088846db0fc299850082a03616d9905d1200a0e8e289d6d86504612040e18126a6d74850080c8b40421b16d5e344840098943a7706d496501618281a54a486d351289163070102a546d2161b68b0104a1c0046d0c8ba08544c68a41046cfc1014586080108e826ceb80168007083590906cd9300e0c280fa1c0006cc841c8140023415a086cb610f029218514a0026ca20d921080208e51cc else (if i < 44 then 0x714f9d0fc21044250415713c252a30400e9430187126111034e24571007971152008041520a542d17101008591503868760270e908c66908d344746470db08108a094012004e70c69d210b416c20858070b6801902188249700470a318a064c94084922270929018e0940c030821707d4481500d215a2616706d648e48040391080070575b2c1629155088017042340e50023c4a888c703282811100ab105028702222c5028884c40110700e044ea211c52a11406ff92440c25c83aa82426fe627409988509204246fd11e0425e0700644436fc341100922288490016fb00b007400609f14146f9ec00002c249019d616f8b9018848881b052516f7832c40c210688811c6f64090068b07a6520066f4f082430b89450a51a6f3f092b1021084642406f2c081292388c0e10856f1a8ae14c4610d000806f06202e60c0918c3103 else 0x73a087064302cd04402073920086016034090068737e2082143510f1068a736b4a419700e0204d08735ca5221040026040d07341014a140c6bd5709f733340140808861009687322470001d991801082730e14a605e19990240072f8490dc01a78834a2072e7c2c910034510808472d62080a1c34464060872c50328d002c08a141172b0318140ac9e208c11729cc1568044141db2007289486e11008923401c7276288114232a5222417262151198400012cd4b7251600a892404401871723b1220823eea90a02572267210088a06c8857872148420060e209b20317205024302050880374071f4ce9611008802104171dd97202582102ce31971d1281092041008408871be054220528902453371b119062040c0201088719f13200919511218a0718d0081d8440219214e717228838c9ab9145a477165c620000052206280)) else (if i < 47 then (if i < 46 then 0x760508100c293250849a75f2050441a43042473875e301198104041894a075ca28446c610de1368a75b8240e22914400499175a562c1110481a8106675932150c98e11034800758090442250a2124741756c9c0570b02a00830975550231d7442d4300277541214028c617a48250752e260a0c810800dbc47521060600090290c120750e82067000e04118ae74f9d80427a95028229074e9181008a240a2cb0074d409f3e2544900040674c29b0044a98160118074af22742804d100aa24749f20050a90196a100274880f5d9482404210ab7477868508800250491574617cb460264081442c744f9192010424868c287440e0800a05002122327427032a265b0d8081f5741940400c68091a210074074044852033a2148173edd881008be63c649573da281180531083c31473ca816042204242348873b20b4462ae14a89a03 else 0x784ff00300cc1e41a08078440000620460050190783406211100025273107822681b3800018462427817140021102110004378055129005144230ca077f1247024322218193477de984430065a8500c177c8126ac1043c33908477b1488a59553010570c77a10500992332004086778d47b808e9043800c07780e10402d2000808207765aa8b903a08d7e02c775459e402c0401500907740f0204d41a130a024772c38681100a6a2700a771f2005880123014042770f04049c8824226c007700900451220c40820c76ef0ec942008800313876dd610254248a480e1076c6a148210ca4bb885176b912008c651201000476a0410091aa4ab6326d768e40040e82e0248952767f0c931820140cc0007663ad61055c42db013e764f008128e103081f53763c0040a714b008d252762912049619354012067617048cc88520216608) else (if i < 48 then 0x7ab340988125510458047aa280e0180ac04e02847a916496aa22240002807a7b20e265602704c5227a6749914a09952100987a5410142201701989a37a4024409c10208b964a7a2c445324ad2106000b7a1d4e500102c00207107a079c38a2401c8a52a079ef9729742a0a1041a979e1088160400130232879ceb000a8819106321679b770af046c0290505c79a60384442892a220c0799286588451a16840817980002e822622431444796b0e4881264b08c099795a49860448590130407947e0060092b4153101793660a0570481508024791c26d5681508340e2f790a889803900320c78078f680039a301a8d115078e819000400ec52401078d9602124010008a9a278c2475ac0cd0019491178ae1a02c4ac1048d442789bac1c0802f0c21802788689d00011254684c7787045804b934024067c78620820010c20084cb8 else 0x7cf913400700890a50317ce708a12e66014180117cd54022c640380a19427cbf40e8598113c0510e7caa84040c3e58c02a837c91cf40a8b07608a0ca7c7980b092c544a91e897c6d8042021404411c007c5ba026462e002088987c43a25468c3a0a329507c36280182400a1806087c24268540034011306a7c1200088ee20708018e7bffdd1410044880982c7be90c110722e2d069287bd7b093428e000089117bc145406616400ce3c17bb10800d0951003a2487b9e8515b010635402207b91022080c0d20244807b7b612450103829c5657b67039a41304d0099907b5a30000080836c02097b494020080acc04ea057b3612844b459d2240007b260001141ac0a244457b1216092b61901842057b02740c0124280992007af7041880062000b0017ae5412148ca011520587ad5823600ca001281217ac442080dc80a90200e)))))) else (if i < 73 then (if i < 61 then (if i < 55 then (if i < 52 then (if i < 50 then 0x7f4318c50a84203953127f2dc0c04c345982428b7f1d80c080b0c10204557f0a14018024580b8e857ef729208428804f180b7ee202c630c80cc504e27ed16426405030044b047ec408064580214002427eb264110d902a1400297ea1020c06b0520883827e8b00a178831460c4dc7e7b18613008cc8130007e680a1512250b1422817e57b0708a10408a00157e472c040a080841d4507e320a4071a631041ea07e2215900123003888067e0d6890e21412041c697dfa9888122c250980257de9c236204890d800027dd3b2524853402872127dc064a148800e8886287dac414700a149a448c87d9c18a0142140102a897d89a808999204c404647d7984400102414624a57d65221414084a290e537d5441148000518ab0167d440a04824c12c081247d2f0500288f038056677d1950b024a2822e28d87d0a11850bc002284100 else (if i < 51 then 0x819e8426c0204220100d818a007ad114054831308175826442405a85a1838161c0006a84248509738152180c50000408906e813c8899d18ad8422440812809ac0700f65208018111a51b195410a0834980fc284890642404bc2e80ec506112018490007280d86006808f2414a81380c538440c1c0f20824880b46610113c4301000a80a404a0af2000446900808dc418c3041ee043a1807f1300201e401c0018806d802508c310708548805f120420c808980a04804d048a04c810726510803b20d4111272401406802c01202010116862078019258220d10484038d80050dc0e070889a80097ff0e9b04807821410627fe016108b14490180807fcb0e2513ac832145007fb9425c810701a320407fa4c129b083a22244097f93042a20071600c3187f8087080464a60240937f6be01018428911b23a7f58104a434850a32091 else 0x83fa40000f419411499483e7162689402281464283d80a09c00481844c8083c2158522e0211e845283ae409b89425482d004839828b81268e9014921838612022086807c2c128375404803823c3060a083617000c7100ec0c25483500c0c10284b12424483445b201d0040000008832ee82213e106435880831b80d240386045c0a283088271420099210d8182fb012804964180080282ea262113101511005882d86100e9820a000cca82c345440588962e608282af980b3844022102bc829b1022f620405c8434828b20c3240801883a02827b8104a44510982820826648a0929111a1017a8254001084a362562284823d5f158602c1004c59822a0105911300c7065182142a78811a0cd03908820083963803864080c281ef212820c4889a0a4081d72846c431bd29641081c2e90d90a84122142181ad19a91051201cc30c)) else (if i < 53 then 0x8635080921001048821686242000a230448c01798611911b8402085104a68603600650020b800a0885f050124382b01141d085da32211884acf2840685c8820934364030540885b51c40928b9520824085a4018c32850ea50000859701d280680008c10085860010022e52c121e08570b4100c8471814393855e006884042789a308854c0493219018102643853c8481191272048800852ac006282624834c208519046140508ed00d008504384004e60a503f2084f2030001095c25334284e0004088658d8a824884ce8c10003c11846ac084bb543882c21422600c84ac08062184300a1130849b9018001645032582848a8054242900291298847aa21008c60804e240846900288d4183409620845b8040051122850025844753113a129014088a8434310c20e0460c910c8421000b262681921819840c1b11182d40282da0 else (if i < 54 then 0x88873b704c86032884428871170c42c3118c0aa1885c06e0820436516138884e04040902b8821060883ac22c2c082012831b88310011089400080028881a194816428c8c7588880b508210e00d00a10287f9410082001932a98787ed020054500112006887d70898602d711258a187c4513c95021660080187ad4ca081733862061c87992ad03044e0c1202587891204102d411812428776c446250f880820608764020894c0b511112487512e020500d391400d873d58298a21826c080c872b2c30504020aa1548871327a305580688698c8702022022a808d08b4186ef6014a19a0187821086de12480421284b122486cdc84c009102c2684086bacd908b420048c01486a5a41e48a11604094586922bd0601601142424867d43a20a28864915c08669145a8094c422d00386552cc402010ab2072686424a89993062200822 else 0x8adf42c8858610e428408acb068dbad1201240408ab951001103080193f48aa806693000801149a88a984a9104a4482804028a8326624c498098a2128a7004a0803c01e1a2548a6101540008c19404618a4892218243657a41c98a3b040c08800a0816818a2a8028740840070d908a164805500408f49e128a01415aa8d10804225589f0048405c51400103e89db001b042b20c72a2c89c8d94484a0121c0e0089b4c0044122180543f589a408a88022a6902082898ee1463241d5008cc0897a8508491f8104295089660e29098c831080748952031449049247640a8943c280027220520003893741a902010020422089202c08c0444f188c3b8910f02040050ae0840288fcf00223000928ab9488eb042900619820261688d565463812c852228288c810858040800c410988b3312b419264244114889da0c8e11040c8f815))) else (if i < 58 then (if i < 56 then 0x8d2d0600f10c4b97b40c8d1a1a14400e847989008d00b44625d2388662838ced30800f211b1104328ce2a4400812021400208ccf4948361085004b508cbce000bb24288c00858cac008880704187001b8c963a004803d85c33a08c84c070a00834045b018c760001832004d802168c5fee41a10a30603e088c4e04840241f060460c8c38053861610022ce748c2833010704084d10028c1a200314c0412510088c0a61180c04099900068bf532208160a730c5608be90009040900c408898bd4848c0c70524062958bc3c1181280304309308bae9050142069832cb48b9d0390308a942006188b8cb2204504681001648b76400f194090d2a64c8b6380129d91210018aa8b520845a982520220118b3e143300d12e2648808b281442b6346484c00b8b132b434829108019398b01b6020a81e00720108af214015b900020c102 else (if i < 57 then 0x8f9448a0560d2002026a8f83a60e00093054040a8f70c8508500e60c4b008f5e4128da00408445258f4e0011b20a418311048f3d31c20e60922002408f2971684110051610178f1704024a48304a64328f048200a92c202176608eef4be9204101328e048ed9a8121a520c0785648ec6380086002652dc818eb152a758410830a8228ea001184c01242583068e893a4a095814d125228e79041e1400a18118448e6800d19018162228418e56cd2a1014200b01888e3ea4286710a107e4838e2a50050a2ac58808e18e1881424092403900d38e064001830832b091648df082984588aa5116058dda10601cf1020acb438dc5480261473a0c1e108db381824170075110098da2402034c086c0a1128d8e3310c90854028a468d7726238281336914648d62a88f88b408800ca48d53481c9008510802488d4588b280004002840d else 0x91f0500008211265008091dd98910056200d842691c942815ae1434c102091b544142642209aba0291a16cc10c003c027508918e0083d10760a018839179980982a9f11001159165e105302020c61d4891520482436a20cb000d913948d70887d0d0227191248316cc0088210bd2911026ca44640008a43c90ff0311b0928030180a90ea81440a934716849090d8240eb804424a120190c6b13201104a02112a90b610d21a2084c1080190a4a0220456200ea203908f74284c8438298148907b0885300941540e8d906a0001b1d236040d009053e902e1412423187490448101500288856480902d894360449568289a901a1424445a84244161900b348112a008a840108ffa89514801080030e38fe84608928a700824098fd51407034520845e208fc29060a510048915298fb44940204c010030918fa6022a08811490a004)) else (if i < 59 then 0x9429900840c028180800941a62055208810131009409611280bd8200480193f942402018a02a450593e881001a015282143993d32e288340c90a08a593c1ba1124205460840193b0811204546c30200393a00e2000d82320430493872898dc23a3f21402937391102c119450604b935dc10549532805d23093479aa824124c5600a59335316524008109124a93218400e74824843ac0930f00088634844a456292f92cc22c0d61924a0492e501782022106ec88392d640815052100e120192ca012000040412d90192b868002402d2b1850892a65206494108034a2192943a0c82c00c50061492840181148119e224009271416400724718c018925e942240250884458d92510822800ac1180012924200d0248808191411922eb0484888cc0703a0921f04c4140900c03054920e01545082a183006491fc028c82ca0602824a else (if i < 60 then 0x965e53000590425aa08596500900024402cac090963d0682111425121127962fc920400102c80803961e2244088009143166960f40000c80b843025895fd4e1941106881300295e5418013ca5772261495d58880938010a108c495c3a528704c0450200395b282505a80002093a895a4006000da90838040959548840298a01081129583e5413004d01600a0956c45791828903644899559280c823602c14d209548a04187000584381295310260744e1538aa6095220722281260804801951248081180b101124a94ffe2894421088620c194ec02151c221070c21694d541ad0b234409c68494c32c1a8416a040c00a94b0414470459180b84094a082600d80c0122830948f1c0b080c02828704947e4a1051ac8825008094698c2d2151214a220694564830021038468f11944981a810000501003694341095608292b10658 else 0x98ad49210084c06023099897802643197026a0a5988502491079b00a4048986c2a88a595730602c698581b3c13108108621898480430624414610c40983906d00300e200c021982712066a004190882b981852100805088062259808084b18010d08840697f5e44aa0901191500197e444b104610420a90497d6140528002808906897c20330c72001827d0897a890b7042ec84d9a9097948240ec1e740090429781064606b100629228976e0d0411858b10460c975a0fa02482454a48819745918b21c2144b0308973088ca4020234d083e971b40220861cb41332a971224100048000c08409701520595451000402a96e9c21acc822393202d96d91051a4190306014096c9842500846a2a040896bb0b10460604408c0096ab0012720890e12401969810220e0e44205ab09687622811441821402c96710387e190d9040c88)))) else (if i < 67 then (if i < 64 then (if i < 62 then 0x9b0f0a073421b894420b9af61ab08742626c241d9ae4a0b1c24020c408919acd3641b10e06cc08a29abe00a700cd411000509aa9a75680128182a3109a95300690a00d9340749a83805841a09a2620419a70091029528418aa909a5c950cb922162800819a4c0ce000224310808e9a35da344c240e0c150a9a2582028f0a941120009a1514880831304093109a03c04505962064020999f38c400290052c208c99dfa48970006064d94099cb1b028200a9c3410b99b7024520818a5ca43299a56108c4c311201980999240098e29028ac430997f05890402c0335047996d18148160212420ce995514b88125448d589c993fa02242708942f423992f61003e208408a220991b91302445509a0a06990c428640c10c81101098f7a110b905086246a298e9408914202014204a98d64008f8a50641443098bdab435468c61410ac else (if i < 63 then 0x9d5ab182570aa20428a49d4702550865104832929d3412502406e58098229d2802050110011302309d104c12888ac93638619cfc54182022f440064b9ce9d1260881084e48a09cda0051c104e61008209cc520633a0b108c04399cb551288094210920829ca54282c8401e0021069c8c871b489a51412ca29c7b86a40408904244949c6a5001100018c956e09c570d82a16a2c9090009c4200c032485505b8789c2e011c80c5842942559c2160010000a82924489c0e628905a0131012a29bfe18652580530004019be6382418564625494d9bd210c3b110811608ac9bbd01404c2d576401619bab000ccc0aa190a1229b9b38200518140884529b898d943027001402609b78431c8b10242020419b6a84984220248008849b590118113c260025069b4729840840ca290c229b34c1668000d03200e39b2504c6022080d88042 else 0x9f9c0ec100d00319f0309f8bc500c406a2800c219f78804c33934110a2809f67098140100c46813c9f56ae20c468060810209f416056344308a407509f2d020c8c918c0d11869f1a4a6c044801b8c1089f07011ca00a82a630839ef60a8088518214860a9ee564014825442204989ed1840b0320a8d530059ebfd3405020480884339ea5840ae7c20cae3a059e956820009405d0c0489e7f038809a4689152c59e6d03901c81000227d29e5b381708805841102c9e491a004128c38151149e3838c20080c61132019e2042764e1128a091c59e0d00c813b025ca44029dfa0c49882889054e409ded422108a8000e80109dde4191211200ca10409dcea2201254294601009dbd08003407034904699db424220102000240809da312c45044006172109d9209007032831064229d800c408883450c2b049d7094128104428208c8)) else (if i < 65 then 0xa1ea2c35f220182b0099a1d713420430404794a8a1c501a0580c8a141c18a1b434202f0309010130a1a6108118408c894008a193e2d020207124440ca17e06a5236040528711a16a35292054200488d5a157a6200214461c4087a14503300880c7942418a1382042414320042060a1272004d72890210068a1184bc0818450401800a105c920904ad140c204a0ed34366380542212bca0d731f0110406994495a0c39a432281052105a8a0b2e0060e101020d260a09c40c008c1ab68d306a08a86861c2182040c0aa0771ca9120333104102a06314834a852808d034a0508218c01e42026588a0400243106a05400452a02c4078210845302935a01642a2dd8810c34422a0070005490880212e059ff4900c95b1104409069fe318056a900020c41c9fd5100000004853d09a9fc40a840820531882c89fb01322028cd10d0036 else (if i < 66 then 0xa435445023480980b842a42120ac491c1521a050a40e4416f0052900444ca401112909020000a482a3f0901600640660118ca3da2a68d408824d44a2a3c621a03223c4700309a3af1430ab14558e01c2a39c5a81431c06321002a38c00570132c0421c00a379c60008b0e246a082a367049303e108091015a35128e2b100a3038934a3404812004a0da809c0a32d0440454a2ca48252a31e108e520093400208a30f82404411804114a2a2fe15802262214c4300a2ee6813900524880021a2df041192100501440ba2ce8a60460651042041a2bc3640a0049d008251a2ae424001480902a442a2980c1091106ad6422da28208900ba9021a4d87a2714424311004e8c300a26020429002a44c8918a24a60c1462202bc223aa239402e08912080e242a2280a6040211402a30ea212ec991504a0624c20a20188540c8320524084 else 0xa67a09e8800862208648a666609438a112021a49a653878165100a508501a640a00134a683682500a63040006181c0269206a61d542e0a9080407214a6052c42d519a2203664a5f200c18a23141c0951a5de049de0551a0208a0a5d32008450221801002a5c41201402205940c28a5b3230a890550100944a59e200e0968a462125aa58a8286051a02a10a4da57743cc09820628c480a5680d2220021a485100a5573150003c2c8c2001a5450b800c610124910ba5305260821304bb3102a51e2062858098580642a5060740f42a48456ac1a4f5401024986060221ba4e70823080032411148a4d318026744ec021414a4c4a100108804518072a4b1a118a304c0085886a49f060c8ac811202056a48f4019a02542330800a47c94d18240c30a0502a46be110087404050445a45bb0992000021809b0a447e8342080c841216a))) else (if i < 70 then (if i < 68 then 0xa8cef124160240699210a8bac4002853a404e192a8a6684241b10041133aa8918b441081c2f022a1a87f1144043b42220047a86d8c813a4140824608a85a10620664808d3086a847308000065989aea0a8397320040840042940a8255845828419722440a814025a201849421824a800160c9ca2020a414ca7eee003189232080505a7dd93c203042c084108a7c818047c239e90a010a7b705128049200e1194a7a63001112404b83124a791c3c9883202251086a782841901500002e700a76a0030ea94700f95b0a7540369505008932c96a7412a842007d4400938a72fb1060b02a5080203a71964a84874b0418628a703229d1115a0604a0ea6f058a8af0201106050a6dc40852a024660485da6ca0601564c85128820a6bc9010008107940908a6ae801e010868043001a69f000010a8088ad560a68b4897c10121f10005 else (if i < 69 then 0xab14000410ae0007088fab054290883011382100aaf20d0902c2540c8688aadc0c18365001da190eaacd10840e404d248800aabbb12a81c400201186aaab2008cd480098a042aa9a0a14181613004c09aa895c0124912140a880aa786481810058650a08aa6610805426c60a5005aa524110382988c085d8aa4200180b546004c380aa2a0661c2c1939a844caa190905882928175000aa0613c42148e0308602a9f17992006172485180a9df82816026e2142402a9c8c901620c162c2339a9b5c008801b04ac1a52a9a0040008998df3c428a9906a060c8009030c80a983402c0001b200408ca96e308f008226458e84a95c2068955a00122092a94c1812108143612201a93672340a1c4c247060a927524203881201002aa91b0280209800851081a90798201d18b1020e90a8f498b9824100890e10a8e2a0a0614c02502c24 else 0xad5e9882101000004c28ad4c190214814415224aad36012606c7a10a6a84ad2032a00d3c28b09304ad0b44880c0c61237c42acf78218090bd04ac980ace2340590b40a245270acd38021a00449151090acc0e812308c10c4b400acb10026058888080aa2aca244a448600418c004ac932948281591200020ac7f1205b39307082104ac6f4024180604c70809ac5b216050104518b8aaac47e1e0148a82152410ac38126c4101400940c0ac292000d008a1481650ac150e92c1922084224cac0441e9018090026045abef2d14c08628299c01abda13c1200e8644c08eabc850532400d8690028abb5240a26d000250353aba55c280004048a034cab9a2586041102000040ab85db009448a0506849ab770c2408502a820110ab602758120a4d0d40a9ab4f00f010ae54001881ab396028e05895922a50ab240a8050451623c62a)) else (if i < 71 then 0xaf95122448810d107050af8268008c128af1020aaf7245301e2011064400af642819130420605000af54003880408b00e8b0af3f0005760600853b39af2a111e600058a58217af1e400c80d008021060af03e40eb4295a420ee4aef2420100b09406cd04aee24015034510685800aecf0062933882c31401aec0010008290d1092c2aea865744d481c2e1102ae970480831087601528ae82260440b43bc60882ae6f82052ca024462311ae604409601204821481ae520003034408c1e100ae3d4bb000ac92318380ae2a241801da38030984ae194243d2a184210400ae0b4002043108f00241adfb08cc1249e4004008ade93c20300120068dc8add534189006c48f6002adc580c20067001404d1adb1a3448d90018102a3ad9f40ec15100930120cad8a2e42b00180761e08ad7ac180850004288a0bad6a010b60e028290204 else (if i < 72 then 0xb1d300189823448e0384b1c23810a0042c08190db1b360000e2044110961b1a1820880125980d185b1900464538004c0640ab17b49d8612c001322e0b16a88c1084214428511b15a200c9220088ac0e0b1449258653028018d0db131205046448f153010b120452821939000a110b10e20e2040c26c0b300b0fe4c8230302a040a40b0e9c20011b8d5422c42b0d6308e43c100c50920b0c30168043224483ca1b0b10384026d005810d8b09c255e014560225310b088280492498c81c452b077c146088408634480b0694850a8a080600300b0562484617010cb1081b03f0c62a4528289d909b02c01326e01050c26c0b01d0100c45a04111013b0101a2044e100010024affda155093898820880afec9400010b64502849afd7c110c1902e065131afc70022e32848420188afb2b144004706a081cbafa602582a8011002004 else 0xb41b861005440db49204b4054009033900fb512cb3f1a25a6c02aa045020b3de5450a50a860280c2b3c6d0ac035534cc08a4b3b404103240c210893db3a50a10482911800628b393130844c0300f2205b381084108849841e434b370e20744000822300db35e08d090a161424092b34f140010640e040ca1b33b9d904140c1045119b32b80c128400380a4c1b31e64000600c00050b1b307562312640143a474b2ede4c9189e81227468b2dc82281a2100604147b2ca40af48a406200848b2bb3153100245000118b2ac3800146013550200b29e60100c0604218141b2902203521c04801040b27ba3584c8002a4182eb26400f90ba2d10682c1b254d110600608025130b2430a020268281830a6b23202d0320403450c09b21f860a220420b25063b20910c215c9289a0552b1fac300290020306086b1e54509887853504144))))) else (if i < 85 then (if i < 79 then (if i < 76 then (if i < 74 then 0xb64e08a80703734c4094b639208a83213a008f51b62621089510808be103b6150080702a11a014d2b60a0060025000838041b5f91602c10c93428100b5e68309010282734628b5d2c2001bf100004f98b5c350020900400e4469b5b4210322120910c011b5a6b182200851801800b58e15104ac6e03628c5b578300f845888c99602b5662b40118022a042e8b5598270850010188400b5496c26481240004814b5311a90b50ec04b8194b51e7014488a0a81a418b50d9102601321156010b50118400050082a0540b4f00c82303d02341002b4df0880824061388607b4cb8592d8c426040508b4b22468856c690d51b0b49e0231422096e00798b48c574c810144822044b47e0041924919520000b472a092140848020002b464802c24000420a09ab457980a020420254400b4422f61d0200281a01eb42e68120a4742212889 else (if i < 75 then 0xb89c10710c481a910110b8875054e286090dc300b87848a8059101a00240b86307c4c81843e01248b854508038a850008019b842a001596212478200b83218836200e8085800b81f32e100210cf010a1b80c050c081a44819946b7fc22860e3081281200b7e80190199bc3102064b7d90c90a24a00108c40b7c8b400110240c1d0c1b7b3904b55102006983cb79ce0b3508183252270b78990106d4121281071b779020250ed18006028b763081f5405aa2506a0b755c2080ce005000308b74340b12025082301c5b7328052412820948503b720a221142d94010058b7078256aa09108ab1b6b6f81c01d9a880800008b6e04605442471743c89b6cc0810905a2564e20cb6b8919c09600ae1c008b6ac1221117000800c00b69339d0668186140f1ab6810566880159104142b672180408a4a242a010b66324404509c0061880 else 0xbae56305c8100a6544a2bad106d41130052a228ababe258a90022005d04dbaaa2300902c04895c17ba9b81902841104501a0ba8d230aa10400308006ba791cc156308042031cba670c0b04846a41220aba534981985082304383ba4001089886428d4948ba2b0c32065c2a01a183ba1a20112022c5848a0aba055072430e482e1011b9f4608813000281c664b9e50d00812918c04009b9d4800c044b30024e84b9c12080ca1154084e8cb9ac19c1e670410a3020b99d41041e6480308008b98dd060405481300a01b979066388b004a17022b96304d348182ad24423b951814813b011006942b9420110424324018234b931a62a211284148400b91c1032448893d80958b90c1032098e1024a020b8f9428e091138483012b8e92800ac00000622e7b8d30cd4b218060ce888b8c3642701300428d000b8ad1f489504848025a9)) else (if i < 77 then 0xbd2b0431312040090c16bd1b41a3404018602c20bd091028e204443800b3bcfd10a8505000800302bceaaa501c80b9401404bcd847e0830154180009bcc608199086486c0301bcb6006035600182450cbca58082028603880d2abc973460898008830010bc84760447009100d058bc72084a3520018026c9bc6308180ac190044211bc4fa024710542690a24bc3bb1a25016088a408cbc23730452a04e6089aabc10c20a869815010053bbfb380084a82b53105cbbe44601c529aa04262dbbd150810908900e2c96bbc00c01c17060421c80bbafa5180208200aad02bb9853102280403cae5bbb86802482db01144821bb745686024814504142bb660618298402200884bb4ed01d2f60c5440b10bb3ae8802192026ac260bb2914ea0604200c1094bb1ad232004184800842bb0b4400845851152010bafa2829c4012a885010 else (if i < 78 then 0xbf6e0ce3580c09524410bf5caa00350723c04004bf4b060130529422a808bf3b180100a070651828bf2c8380120200c1a0a8bf195841360002bc8a08bf02e6248c104118b943bef2600301c88480201ebee30008e1001a417220bece8f2508a2260241c8bebe492ae01018810060bead80c1020cc7462020be9498304caa14811fe2be8700180813000143c2be7a000240343068040cbe650101c928c9175083be4e0c31aa1b62700891be3bc194a0103c0841a1be292222461003c44d20be1432830e22808c9d01be0311488f1099001240bdf45284406029200052bde50006200770524024bdcfd728308394080c1cbdb8450e70642c240d25bda7204a50248a196800bd92406318090ce12691bd7d111228cc200e3351bd6c388102708010e422bd5c4682800882015443bd4b100483e02108e045bd3b842808a022451910 else 0xc1ae0008e80234a09458c19f00c84060044d8007c18e080140054170a790c17b520a448ad49020a0c16a00221001a2f8414cc15a2a14080d40826880c14806b9011a10580184c1338c9042a4104382e5c120142871300580e8a0c10f909006015110a4e0c103e110aa4021000000c0e96a045480337bc42ec0d6460d24a480a2044ac0c500d92c4212440580c0b72024081012c4408cc0a50d10104c8b062086c09250250428c89c3202c07f9458014144b14105c06b0a054790b20b0620c0574e04dc12e00124c0c0430ac8216b01660212c037210411800c021014c02189108228e3429523c00f7002100894750069bffeb1006e1158040102bfee0e88854102902202bfd629891c0782366883bfc7c6403000250c4804bfb6c821d02422440860bfa38429c45029540510bf8fc13000aa992904c1bf824144410078101080))) else (if i < 82 then (if i < 80 then 0xc3f81200441c90008072c3e75889414500293200c3d708c1249a00634020c3c055183218a042c1c7c3ad94011a1002a259a8c39ba6c9003004807016c38810c0228b0b940912c379c0242a0c28080111c3690020145c25330060c3522a09609870472e44c33dc29c9442c03a0d00c32d40824111044207c4c31e0242e42460004818c30e8a005080130d0590c2f851082209c1323ad1c2e41c41c46115288062c2d3cc410092a2840026c2c404a408b0d0500801c2b6080403a000ce1220c2a404c183402448043bc28ee10152c204511b29c27a820a2a8954a0c8c0c26754261800b20b0072c2544b448082aa0142a8c242418d0003824481c5c22f69b2807060005111c21b11d0b000610c152dc20a20c10a6800811c51c1ff3002804821104100c1ec0e000ab4bc016028c1d2845e309d18d01e07c1bf88288052e104025d else (if i < 81 then 0xc63a51c0a24006484980c6264420a2a10e2405b4c6190801140045468084c608da1120219a000068c5f54240899a84126182c5e22087401c89106152c5cf8840b48491030689c5b94a642350053a0645c5ab8014800460639001c5972202252e4149810bc588220158c90a040300c5790014480468395002c56434a08300960ab324c558048808b348200000c54698240a2077220480c5320831501132c51198c5253020440480406580c51309640202c240a513c5008172e61600028015c4ec202e508510e1d108c4d7629c018151a2122cc4c59134054822142c80c4b2f8912a40606002a0c49b12eb2460c18e1403c485509108e60599a340c476e1020a0424221880c460742855e520310052c44b8210849cc0964ca2c43c0e08a0a860020510c42c1c0251200c401289c41809c20008ec915930c406cb802c4608500218 else 0xc8611a4538080b8c3010c84f614220950d058101c84408c008140a080420c83129d8403160110425c81f9c3804a3c1000141c8111000d2021824ca00c7ff8483013a69009018c7ee0b91400958250021c7db01364089200b8a34c7cd4023010580880170c7bc6081419412142824c7a985cc8410106a2602c79704182245244d5840c7873fb1002880900800c77562434a0005201598c766901800444190a062c7586045032422400030c7450e57218008922a04c7360090314090624308c722958061c20a081259c71100100026a0d62817c6ff30422803c2018692c6ecb140850011ac0325c6d960e408a882823302c6c62a526809b1200806c6b088f08f8946040815c69e00100351580d1465c692ac01200400020131c6820ad2124204a12008c66f460428802831d815c65e30a84e000830111cc64b44103c00323468c4)) else (if i < 83 then 0xcaa60c80a0b3a3540881ca978150a010d0000e42ca835130024426814ca5ca748208412800cbc020ca6060013800c9291a53ca5103080098300d8850ca3c2ea08a8c90916410ca2c038620288260180aca1490452548306ec28eca0699801a0030201014c9f38440a0720d05c412c9de403312c381c02a1ac9cd0564c90104105046c9b6542b164496b10054c9a7840449034b400a00c995487d1320000260c8c98289a000127c821470c9728212115804920508c9610122420953018911c9510360401818188a82c942388406010e489000c92b654e3c3053072080c91754513c09200e8016c9024c83d830200ccb01c8eb9040c258a38a19b8c8da20a60620110cb0c0c8cb151cc40004204a02c8bb0427c14118500018c8a7e490800a7a202c09c89a5108010060228442c88a20193902140208d0c8743240b4744640982a else (if i < 84 then 0xccd20352266c820449a1ccbc3a5006c25191118acca822382a84d1801905cc960e69101406220708cc7fcdd3201e20842682cc6e80e8b0000404285dcc5c05a880c2504240d8cc4fa44060000c080918cc3c9800242345652218cc285302878840b4a030cc1a0448004804527202cc0e020298098000040bcbfb4b300b894034200ccbe504a02895584bc981cbd830090400c8018181cbc6c126462c11001222cbb484224a0209816a14cba300085ac89508d200cb9143015006388540e0cb8501808a5005002808cb701823b1e0404c94a0cb5c24e2b240a606001ccb4ac0000224ceb41301cb38a342430e01280105cb26028680f801013350cb1701406806c3204808cb0b062084020030a0c0cafc640310020482c340caee0122124028080435cae19050046608000038cacd204805901d043ba4caba22021e0809a8a162 else 0xcf0f102bd8201303351acef9ac02c00e23016665cee881610e9220080603ced788288204080906d9cec485c8300e02c23410ceb7100002c344300601cea2114065168c0da062ce922a0608b011085300ce846d0b402180010080ce7218a518d080702009ce6310223205240240e0ce570002852003052011ce4012362889db848290ce28076cc01a84879990ce181c41840111790010ce050817080be8201605cdf64314316100408804cde7a09461b200400081cdd5009801740d1068b0cdbfa3254008962994a2cdae104c028c053120c4cd985c605065128a8306cd842890449181715448cd730c00a481111c8492cd5dc10d821262e88b40cd4f051004022054a01ccd412a6000084d508020cd2c350ec200ecb20060cd1b5022482806036214cd08c042093249413484ccf28f003479104ca242cce75088001040028094)))) else (if i < 91 then (if i < 88 then (if i < 86 then 0xd14e0080293232808705d139123112148a0f5089d1288847022148c48041d11284486198a5942825d103460a426001085220d0f28115009c820102e2d0dd0914ac40d24c0712d0cc080c004108e855a8d0bb3002120a42449183d0a7a831502490a89b00d097a340044891844041d089108880409801e012d0752c10a83c61244841d065104ca490401a0007d05241a5309062248a04d03f0028a14466031d14d03000f20402806480c2d01e23026d5458110004d01054a8024088020442d0026440b00200101a0acfee03d0066195162108cfd98022c31404cb0ce4cfc90410054220594d02cfb509502208966190e2cfa1062400cd5109b0a4cf940023420428434010cf7d6c863c82108250e5cf6942c5306980048691cf55280e50270e088c30cf479d09010000508501cf3950403a00481c0810cf254034225d68046304 else (if i < 87 then 0xd390c404608660a60881d37d084382b104891036d36a42c40011f1231241d3581e009d0920480c84d349050138450001c0e0d337828121102d00619ad32512463a0280313108d318143e080040810280d30360465060a1aa0568d2f24c0a0c1002404cc9d2e11068022062446a82d2d11c2010a014a40168d2ba91295430455c208ed2aca310508801203800d291e310810ebc09cae5d281228601211441a204d26e808c4804c2054ea4d2591440a37b82024498d24a1c1208106041c101d237bdd3a20008103004d224a1210cc180c41c82d21202046303801f8230d2001068828c08286512d1ef8204113641502803d1de009c988315060810d1cb2c060862244a05a4d1bd22f8204002810410d1adc801580054180e20d19d860844430002c311d18a380086fc0482a048d1742451d00c43a6220ed15f80418833e07224c8 else 0xd5c99a11016040000897d5b844ad81010a80d100d5a31428814e8412cd0cd5946266008012192040d579931e4087a535ca82d56e0040091804412120d55c4152042068a600c9d54c8150893002048541d5410120021554820000d52930f0e02a608890b7d514317500a2430c1443d502c010278c68208052d4ec6a0909c01b639240d4df08024c8052100428d4d04060003024546904d4b9388931561a288ca0d4a58583c74a01140130d4954891040640c50218d4838416091108988862d4712688848185405460d45fa24609048a126044d44e0640b1086022c250d43a8c16711200a088c9d4280a212354c202a030d41201b404841b4910fad4008006080814bba206d3f0020410018918c534d3e0808539030001500bd3d0519020c0a062a040d3bdf101490116289300d3ab0ba1906e60040012d3a20002004040412c20)) else (if i < 89 then 0xd80048f5520306150a60d7f143040400a8a01903d7e80440114804000024d7d82244e830c2101200d7c4112429429700441bd7b4199092a2080f0000d7a1a890267429088801d78ec88348068098114ad77a20508c1b0182b807d76a0604413c24009112d7574183342571202201d748c6042842a0020414d7344912302438804d15d71f920b143c08906891d70c80c20e2090692708d6f3b3628ac2440f40a5d6e420281a0103311044d6cf4ac16c08a23020e2d6bf0998190211380084d6a8ac0309206880dea5d6938000f706c6494029d681891174460c80a008d66f2764a2080c111240d662082a100402024162d65202101c1290020c6cd643000d944011104d80d633002e4012102e0611d61d250b9456a9418082d60d0146564084800688d5fe004040c0158648b0d5ef02a0c43401022160d5d92754303881c02661 else (if i < 90 then 0xda3fec0e258089100600da3140a03181820a0201da21808900862809418cda1010aa9212044045a0da044002086288888200d9ea1474264cf1061aa5d9dc0048c00124730500d9cb2003850468910684d9b796188402050a6741d9a94420a32010870008d9938a536210a6170109d9820904020e49588228d972221060511022c112d9625806481121514002d94fa882d09111601640d93944250e21465c4ac0d9268d16a20048008d25d90e3449057a63c2011cd8fe8850068903c01180d8ef81080900c8286250d8e00068c60830002618d8c92d10b015b1c66820d8bb1000a020442aca10d8a8a0956100162c4128d8973209343086043100d881828108e94b248499d86f2040209120ac7306d86040401a1094b21008d84d614a902832847080d83d86040a03e1004212d8270810c9a24e4d90d0d8169329d40c00541000 else 0xdc810083002800c90089dc700004126711441238dc5e5120a11a4da00044dc4f00040a0c8628d110dc3d631001201030704fdc2a40500d60406e041bdc1808b3c10208078015dc040411550aa888e181dbf10282700c59880a51dbde8120c0d600824a55dbcb020a4829a8580558dbbe80010080b0734020dbae80009221d0602514db9b2821326114695400db862912140623823899db742a6010040514b4a2db6306728300842e0180db532c4206000188a306db3ba44c1d10108756aadb2bc01d804360000807db1ca428808308000724db0430a8826e07d180a3daf30180784a00152e08dae4c25008100800b292dad30aa1062008d07208dac1090100a548962047daaf040510714002c54bda9bb10a50b360a10101da883410a1640294c085da6e9b140e889060bc9bda60051401c84100a044da5140a108d822820500))) else (if i < 94 then (if i < 92 then 0xdec01042944012406210deaa6742408b483542a0de9611a8ac8a22208941de867403a91040800908de790020442c04132880de68001242a200953c12de55c228491ce8026010de3c1ea8967511281452de290249b18310117420de15c01004e3a148c0d1de01451510a03ac502c0ddef1a492220204845a4dddeca4400018300a163ddcb01088287241229d4ddbd40819e0100284140ddaa0208548e12c2404ddd961464004ab014ab50dd80212c512076cc0c90dd6e8168c03644120016dd6200d4004108108141dd4e0524858835898086dd3832a858398a312024dd2b8203a03090102002dd174988089892542305dd0524240241406a031ddcf502408120680e1c24dce1983006c5810030e3dcd59202040359000040dcc60a0c1608a2002510dcb10511b50828d2046adc9e0860b10907162308dc8dc098c2030a008864 else (if i < 93 then 0xe1021820296050090280e0f1141192444c0e1004e0e35a00044811302808e0ce27120016a41e2183e0bb146a01d4b0920220e0a78401552261c01e22e0970400831b21040c0de0850106ea0272800225e0758ca0022089904488e0631101104a92c8a222e04fa308038675206090e03e2a408ab088122204e02d409290200883484de01802802471332463c2e00859b0413000084841dff21ce06606c948ac00dfdfab051c2846019080dfd00020240c18851a03dfba64255950a281a04cdfa7c98038811322008edf9446810191106c0315df86001d8a10024003a0df778a4ac03088400108df6608821401c8e01219df54c2100805d8845884df3d2c208c34a1017556df260c9ce90262864682df1350542b8a50004c42df060402838208210428def684808310c9148108dee331224441d2401681dece505e60c0a40d4a01 else 0xe3312140a8004800c0d2e3220c05c21510808404e30c80138919914308eae2f386e1a38283504b45e2e019099292200cd840e2cf0a51403601821015e2bc00205a0b8025ac19e2aa2518c10a0580c062e2992427014800294528e2846158ad20c0307208e27708401428420c4011e26310320af268210151e25211a040548604140be24500230a4406090820e22e940c4058590782d5e2210804840019c0840ae21301c010a200701805e206035001008262c100e1f46424f10408c2c200e1e405506120200405aae1d369801005142c2230e1c02602a0c01d0a5160e1ac640508c40570f00ce19fa80404248280000de18f0a50104040646c42e179a8baa85522089021e166836140362240a019e1548a1046204c80aac0e142613c088268848104e12c3826548d90934120e11a8118002102d426c3e1108840001124000812)) else (if i < 96 then (if i < 95 then 0xe56d13b411584300488ee55d8181419002664060e54a00088660418b3525e5337174600419c99422e5239000c71300940250e5140c80424934003108e50601881082125100a8e4f20130185286626344e4e25009409104019924e4cf10a02142428f3405e4bd28b00c008c81a9c0e4ad4454c00981928100e49816a094e5a0205412e4872a04c13603033000e47404052ab03704084ae463cc08a0941c021480e4542340114880528014e44090203240c5311e48e43040002481b02c8311e421008c14a00c20520ae40b0e866c000167264ae3f9513894ab40480004e3e86912802410080f28e3d58001161aa05b4034e3c5a874042300010053e3b0306c200cd1217121e39b422051f01489360ae385ec8669800b404461e37800889340224800c0e367c121083120a28114e35322c947264250400ae33ff06042c219148501 else 0xe7a58900186091a4282be793820a451308861850e7875001062482201010e7760004018360e33e00e7660038b8001422051ce7520d32526062210b08e7422481012c8288e010e72f01106004d565818ae71a87060942818b6260e706704f082101394112e6f1a090d8048a92506ae6e0100012d0023c09c5e6cf2402204458091a94e6bd89081012064548b1e6aa806634ca401d0012e69e0120810180342220e68950ae412d14d80600e6772293593010002a06e6668844224172202484e656688841110001449ce64814a000080144d910e633e3972208063804c0e61e84104d8921271823e60b06ac0c04895a1024e5fd2c40100820e05022e5e817c8a5c80418001be5d64028604064a24a64e5c1ae1a1000a818898ee5b3c20010a604300821e5a70250421090108104e595208909301d2a0304e58204068490c0a52a0b) else (if i < 97 then 0xe9cea41440206b041423e9be1411a60280228148e9af010433944009080ce9a18462801240540820e98f30024e0501988930e981110461900084c180e977100010410240c410e95fe901283b8bc420a2e951102d10c063000011e94028300b314a009120e92ea72a80108089210ae91b10d04cadc00c1300e9096214210a04880ab2e8fa50c3000121730400e8e7c0c3008cf2046408e8d71e000808700a0817e8c2843549072084885ce8b400800400221c552ce8a40065048b405900c0e89411242c4280120185e8824c4090290d003344e8722001d08893240828e861009d0c20604e40c0e84ac03ce9161c484411e8349948076225070891e8214270224691150241e813501008402c0288a2e80122410d6824390042e7f10b10490130444884e7df848034124640a60ae7cb50b01851220c581ce7b83660014c000c908f else 0xe9e000004240111a4410)))))))

private def pop (w : Nat) : Nat :=
  let a := Nat.sub w (Nat.land (Nat.shiftRight w 1) 0x5555555555555555)
  let b := Nat.add (Nat.land a 0x3333333333333333) (Nat.land (Nat.shiftRight a 2) 0x3333333333333333)
  let c := Nat.land (Nat.add b (Nat.shiftRight b 4)) 0x0f0f0f0f0f0f0f0f
  Nat.land (Nat.shiftRight (Nat.mul c 0x0101010101010101) 56) 255

def rankIndex (j : Nat) (f : Nat → Nat) : Nat :=
  match j with | 0 => f 0 | m+1 => f m.succ

theorem rankIndex_eq (j : Nat) (f : Nat → Nat) : rankIndex j f = f j := by
  cases j <;> rfl

private def raw (j : Nat) : Nat :=
  let cell := Nat.shiftRight (rankIndex (Nat.div j 2048) packet) (Nat.mul 80 (Nat.div (Nat.mod j 2048) 64))
  let count := Nat.land (Nat.shiftRight cell 64) 65535
  let mask := Nat.sub (Nat.shiftLeft 1 (Nat.mod j 64)) 1
  Nat.add count (pop (Nat.land cell mask))

private def small (n : Nat) : Nat := if 5≤n then 3 else if 3≤n then 2 else if 2≤n then 1 else 0

private def indexNat (n : Nat) : Nat :=
  Nat.add (Nat.mul 8 (Nat.div n 30))
    (Nat.mod (Nat.shiftRight 703383147439395582067753010374709520 (Nat.mul 4 (Nat.mod n 30))) 16)

theorem indexNat_eq (n : Nat) : indexNat n = index n := rfl

def fast (n : Nat) : Nat := Nat.add (rankIndex (indexNat n) raw) (small n)
end WheelTableA590

namespace A165660FinCert
def width := 16384
def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]
def pulses (p n : Nat) := (2^(p*n)-1)/(2^p-1)
def pattern (p : Nat) := pulses p (width/p+1)
def phase (b p : Nat) := p*((b+p-1)/p)-b
def sieve (b : Nat) := (2^width - 1) ^^^ ((primes.foldl (fun acc p => acc ||| ((pattern p) <<< (phase b p))) 0) % 2^width)
def pop (w : Nat) : Nat :=
  let w1 := (w &&& pulses 2 8192) + ((w >>> 1) &&& pulses 2 8192)
  let w2 := (w1 &&& (3 * pulses 4 4096)) + ((w1 >>> 2) &&& (3 * pulses 4 4096))
  let w3 := (w2 &&& (15 * pulses 8 2048)) + ((w2 >>> 4) &&& (15 * pulses 8 2048))
  let w4 := (w3 &&& (255 * pulses 16 1024)) + ((w3 >>> 8) &&& (255 * pulses 16 1024))
  w4 % 65535

def segment (b len : Nat) : Nat :=
  ((List.range (len/width)).map (fun j => pop (sieve (b+j*width)))).sum +
    (if len%width=0 then 0 else pop (sieve (b+len/width*width) % 2^(len%width)))
-- Pages of 32 endpoint pairs store affine bases and fixed-width residuals.
private def gridPage (i : ℕ) : ℕ := (if i < 62 then (if i < 31 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x99bd16a760a81c0e0804828120904824180c0602c180c05830180c0582c140a0481c0a0028000000000090000a000000 else (if i < 2 then 0x9096e4924b6db769246ed4922526ed6db6d249b91248900018000800000c0c00080000a2 else 0xdef7bce739c62d694a318c6318c5ef8c631842106316b5ad29420e739d08318c621084108000000028000600004d940006000125)) else (if i < 5 then (if i < 4 then 0x9ce7394a52842107bdce6b58c4a54a421294a50839c842948421042108632104210821108210840028000600008b9400060001a1 else 0x84231842317bdad6b5ad7398c6314a5ad6b5ad4a6314a420c642108318c6294a518c8421021084002800060000c5140006000214) else (if i < 6 then 0x842108418c6b5ce6b5ad6316b4a50839d084a508420e7420e7420e7318e7318841082108400108422800060000fd140006000284 else 0xddccccddccaabbcccccceeccbb998877666666555544333344666666331100112000060001351000060002f4))) else (if i < 11 then (if i < 9 then (if i < 8 then 0xccbbbb997766444444667766668877555566667777775533333333221100001120000600016c100006000362 else 0xdadda4b76db6db6dadb5b6d291b49249b91b6c94926d24801800060001a18c00060003cd) else (if i < 10 then 0x7be107be107398c5296b5294a4a54a5290839ce739d29420c639cc6318e739ca5294a518c63084002800060001d4940006000433 else 0xaaaaaa9999aabb9999887788886666554455667777666666443344223322220020000600020b1000060004a0)) else (if i < 13 then (if i < 12 then 0x91b6e49246e449b91b6db4896db6db6d201b4a449224900918000600023f0c0006000508 else 0xfffdb6ffffedb76dbf92d92db646d26c92402490124926e418000600026f8c0006000569) else (if i < 14 then 0x77779988779999998877887799887766664444555544555555664433332211002000060002a39000060005d1 else 0xf7bbde737be737bdef7bce75ac6318bded6b5ab59ce31842107bdad5ace739cc6210842108418c002800040002d7140004000638)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0xccbb99888888997777667788aa99999988778877444455553344332233332200200006000306100006000696 else 0x92db6d936dad4a492dda46edda490991224024025224924018000600033c0c0006000702) else (if i < 18 then 0xf7bdee737bdef5ace718ad694a52318c5ef7bdce7bdad7398c52929420e739ce729484084420840028000400036d940004000765 else 0x666688556666446644553322333344444444555566554466553333331111000020000600039c1000060007c2)) else (if i < 21 then (if i < 20 then 0xb5ab5ad6b59ce7394a5294a108c63194a10841ef6b58c6b5ce6b5ad5ad4a4a4e7318a529442108002800040003d014000400082a else 0x7755665577885577888899aa778899996677665555555533888877440033331120000c0003fa90000c00087f) else (if i < 22 then 0x66667788886655666666779977aa99885555776666556666440044222244442220000c00045c90000c000943 else 0xce718c6339c6339d6b39ce6f7c635ace7189ce318c5ef6b56b5ad4a31863294c639c84294632100028000a0004c094000a000a0b))) else (if i < 27 then (if i < 25 then (if i < 24 then 0xef7ded6af7c6339ce6f7b5ab59ce31842317bdce6b5ad5ad8c4a4c6420e739ca529484108210840028000a00051d94000a000ac5 else 0xdef5ab5a738c63173a31739ef841ce739ad5ad8c4a484210842948418c6331863210c618c630840028000a00057d14000a000b84) else (if i < 26 then 0xbaeb2ca288e36db75d6594102cb14504108200004118630c3cf41041034d41055571c7df8e39659e7aeba2892486175d3000260005cc980026000c23 else 0x932614272e5cb960c11a3326470e0e1c3060e1c78f18301020a140000000204081028514288912244a95366cd1a3468f9f44892245ab58303800340006fd9c0034000e85)) else (if i < 29 then (if i < 28 then 0x1a1a24242d2d35353c3c46464e4e5b5b65656f6f7c7c868692929b9ba8a8adadb6b6acac9d9d8f8f808076766b6b5c5c4e4e46463a3a2f2f252518180f0f000040002a0008c4a0002a001213 else 0xce6d6bded6ad718b5ad6b5ab58c5ad6b5ce7bd8c631ad4a52952908294a518c420842118c4208400280014000a1c9400140014c3) else (if i < 30 then 0xc719e79659a67df69a6184d35146187df8e3a69baec71baea699247df92479e6595554101450000822cb41059671c7df300022000aba1800220015fe else 0xc6318bdf18c637be737bd6ad6ad6319ce31bded69cdef7bdad842109cd8c2940010842210422942128002a000be214002a00184e))))) else (if i < 46 then (if i < 38 then (if i < 34 then (if i < 32 then 0x8b16040850a1428911e3c6ad57af468d1a338709122244a142e5cb972a5448912241830000081060c0000000183060c2041c38d1a4e9d9b338002e000d219c002e001acd else (if i < 33 then 0x8d1a64c7efde3c62c59b36eddcb95ab583064c92a5264c285122468d183078f02040000000306102070e1e3ca952c58e1c40811a356ad7af380032000e9a9c0032001dbf else 0x808073736b6b676761615656515148483f3f313125251c1c19190f0f00000606121221211b1b13130c0c12121c1c272733333c3c45455353636362626b6b7575400042001011a000420020ad)) else (if i < 36 then (if i < 35 then 0xc6318a525273a108c5ef7be52631ce631085294a6b5ef949ef8414a4a4c618c00084a50004221000280028001265140028002554 else 0x841ef94a107be73ad5ce631ad8c58c6b56b6318c4a56b3194a841ce5294a42042210a50840018d292800280013ad9400280027e5) else (if i < 37 then 0xd6af794b18a52739cd8c5adce6b54a3194a4a54a4a56b6b56b39ce739c84294e74214a08421000002800280014f5140028002a74 else 0x7efe2446edd1a32a540000000102060c1831224489122458b2448c183468f9f3c7922448913a73264c18366cd9b4489122408132654a96ad38002e00162b9c002e002ce1))) else (if i < 42 then (if i < 40 then (if i < 39 then 0xc386fdfb76ec58ad5aa548f1e1c37cf99b35ebd4a952a50a13870c182448204000068d32653a76cd9bb78305fbf74e9a347cfa64cbd7ad5a38004600178e1c0046002fa6 else 0xb6dbefbefc71c719e79a6aaa9a69658618618a2cb2cf3b6dbae9247df7df6db65941030c2cb2cb1c718610400038e3cf30004c0019e898004c00345b) else (if i < 41 then 0x94a317be52949ce6b54a6b58c29442084844218c4a40031929421ce5ad6b5ace72110839d08294e728004e001c6014004e00394a else 0x6b5ad4210852a318c5ef9498c420e74a5294214a39c843198ca52b56b54a29484421ce7bca5000c6280050001ed3940050003e31)) else (if i < 44 then (if i < 43 then 0x4422446677aa77dd556699bbaabbdd99aa8877aa77bb7788dd9999553333440020004e00215610004e004336 else 0x739ad7bce74a442421ad420e76b6318c6739ce317be73c6339c6318c6231739ef6b56b294634200028004e0023c694004e004817) else (if i < 45 then 0xcf3d34f3c86175d8610001452494104925d771c5d74d35554514515965556db79e820820924924a699a6a69baec71cb2300052002625980052004cd5 else 0xa6a6858562624c4c2d2d2b2b333320202424000003030a0a1313191923232828323232323a3a3f3f4d4d52525b5b5c5c63636a6a71717676818189898a8a929240005c00288220005c00518e)))) else (if i < 54 then (if i < 50 then (if i < 48 then (if i < 47 then 0xb7b7a7a79b9b96968b8b8383737364645757575744443d3d2f2f25251919000018180d0d272741415b5b77779090a7a7c6c6dededbdbcecec7c7b7b7ababa9a9400082002b71a0008200576d else 0x1c1c15152c2c21210f0f00001313292944443d3d56566a6a8686a2a2bcbcb5b5afafa0a09797898986867a7a727262625757424241413a3a3131222213130e0e400080002fdea00080006047) else (if i < 49 then 0x82082071c65971c75d75d86179e86175d86175d75d75d61869a75d71c75d65951441030c24930c2081860002cb24930c3000980033eb180098006860 else 0x6db9e7a288e38a275d71c5555d75557df96579e6db965a2871c69a5d75d73cf51451438e4101452082491c71040000c33000940038b51800940071f4)) else (if i < 52 then (if i < 51 then 0x8a275d75d69a75d8e379e8615d738e30c18610420838e34d2cb24914524928a2cb30c2492cb2cb28a0820c3000104186300094003d5e180094007b46 else 0xaebaeb71c9248209249e7a288e38207df8617df69a5556db6184d334d4d355541038e28a1c700028a14524930c2cb3cf30009200420298009200848f) else (if i < 53 then 0x552a9188c3e1f0cc662391c5a2d0d86c0000178bcb85c29149008057abdd2e990c86ab55a3d1e733990c86211085429cee76d369a0d05baddc0e064b2568b4542a11c8e381c13c9e4800fc00465aa400fc008d3f else 0xb0584a251b8dc8e472994cb65b32994fe7f46a353098592c980c067b3dbadd793ca07038b45a3b1d974ba7d3eac562d56abadd70b85c8e46bb5d8cc65b8dc542a0d66b158ac00004800b2004e96a400b2009db7))) else (if i < 58 then (if i < 56 then (if i < 55 then 0xb76ed5ac58b3e7cf9f468d1a34e9ebd7dfb7efde3c76ec000040838712244082850a143a74d1a50a10a14a957af66cd9b35cb99b370e1fbf38009800540e1c009800a8a6 else 0xc8e46c96494ca5c8e4582c0ea751d0e800000783c361b148a47a3d2793cae57349a4ec764120922914da6d60b062311aed773b9de0f084422391c924926331a2d16ab55b0d86f3794800b000583da400b000b105) else (if i < 57 then 0x2cb1c72491862490001861c761865945134d38e5d779e82086179e9a679e61869a5144d334d41045128a30c2cb34d18630011e005ea118011e00bdcc else 0xa47159c67452cc8194012998c5ad0a299cf6314a41e0e1882041948390a27aeb06a1656114068a6728012200678e14011e00cfb1)) else (if i < 60 then (if i < 59 then 0x99fa21aa48de81c89c7986934ce20538d4912cc00208318638d65981e85e71979d6595135d75544d24512880801c450f30012000709f98011a00e193 else 0xb3b26f53b586b3586f1b1a19c748c98ce426744e80cc9bc53ce9b9a6b4b58e8a9249cb3ca39c830c620000012801240079b298011a00f34f) else (if i < 61 then 0xec367aef5dc62987aee4169b3f8a0cc597a6d464ad999ad14c42147088618000c238ce2d02980b1f329e25cb2801260082d11801180104fc else 0x5c860989679491a81495a95cbe5ae181999ca61a6591f9a0921a64aa66976126525d04cd4cf9a29224d31c5000107085300124008c05180116011685)))))) else (if i < 93 then (if i < 77 then (if i < 69 then (if i < 65 then (if i < 63 then 0xb287da69c6db71b65975e5962c85112c82052471000001c61c520840f38c2cb3cf79b99ebe6ba6ba4a1a854adf99e8db3001280095239801160127db else (if i < 64 then 0x4a51a2ecb419060000000c82d1404a24c8b330bd40cf028899314b7404f04c51e5954a67180705a67c5d48a60797234a626cb3ea1bf6ccccb00da333c4ee8ad28d942309fe588c610729ae5bd5845501500190009e362801740138e8 else 0xbd5995d23ce8a9d793a64d70e39f7ddb7df6cb19a481f8649e58a34d100044b3c44c8790a1c894712548a9ba15bdd90d30025400ab6a980226015192)) else (if i < 67 then (if i < 66 then 0x99c52ff6973c181cc4f65817c8498bad9b72eb771cbee607eebdba3c4e9e70f3281cc2de070d2a4d29c745284131869a3c000e1a30025600be131c021e0173ed else 0x8dc918aebaa791dbe97daa237dc8a081f40f3c910200028b8a961c8e49a98602cc5116d991f61340750d40b58a40854830025a00d0cb98021e0195fe) else (if i < 68 then 0x70f74fb9eb5eae1aa8d2c8209e671ca2e8a19217db75b81f6a0862aedbf4c35b77af4a747ec4164e04a225100118808030025800e3ad18021801b7f8 else 0xaab9630ed9bbb987cc71d23a106394d5c72d26d071d052a958c71d5218143d4c187b452ce720e7ab05aed00028025e00f67c18021801d984))) else (if i < 73 then (if i < 71 then (if i < 70 then 0x7a14559f3af296c39b1d36ea62639f0d36a23524d544c51465430440b2490c400049c86856015104620910540669738630025e01096818021401fafe else 0x9ed14261423920fea343de888f01feb847a0d75ceb2c6c0bd998acc5f6a6965a685449253fa36496825119eb3da6f0de99031e5a0a992f240400758ce1922d04507e0b0164140260000007b0cf3ea6ad75a837c2d4a734385804640119f22c03d0021827) else (if i < 72 then 0xeecca881f81fc34fbe7617de5d245459c08e0124e719c3ab3294ad63162f5ee15759e5cd4515d375458d20058f48474e3004c8013f9718041a02598f else 0xbe7d30bf1db7ebd9a3cadcebaa0b317e2aac9ba5a55e531a4dd6276673585a425451f08f35b4d700124051224c3884513004ca0165e4980410029b30)) else (if i < 75 then (if i < 74 then 0x2473404913ca39411000a0160d65215ac83f6b22636273a21dd15d9348b686769e7a42906e13526db7e596345038c1443004d2018c4c98040e02dc5c else 0x6d55927e175fa2e9eda6d82492e55a65e2192565194a84215f001f3282202a42e33de5a786e6ecab6af68678245562003004d401b2e3980404031d51) else (if i < 76 then 0xa50d6a306d0a9ad6baa2d6b9c2b1ac8dea773b5b9c3274b2a48f3cb0821a3a38d1c7b67172ef1c50d803134211638b982cb0070d3004dc01d9879c0406035d92 else 0x3a6ce243ea983652cd32c69018be8f4a5da9d9aa76abc6af0795ddd3714144652e0b2a48ad3ad3aa40001e78b262074a1d389cb203268b0d3804d802006a9c03f6039df4)))) else (if i < 85 then (if i < 81 then (if i < 79 then (if i < 78 then 0xeb1be0de3b2ed00a78c1a9d1b2590aa6887197e7c58a77157c06526d65935fb4e752143046b3a43862ee29e2261bd1710e00aa00000018112e3152742491d717513808e06c21b1a63a22dc52440d6c555f85e6aaa02800b85939d12a7aeafbd0600806021fe130068803d1a4 else 0xc961624a18da400722896588a55989cd1a838546a0d3471ab3d2623430cb52421698cd26d934c29db5d010266085c02a2191b4a03009c40267c81c07da04469e) else (if i < 80 then 0x5c18a0a029a1e18adb2879a37f19279d7a729736e1656c55e6a969619465e15f54d3d4d9224bd1345cf43c8d939cda378db328c82bcae2a0a625c981b4761405614059144691385a0b02f0381c000005009a402b60b2807b004c482 else 0x58c34c0f4acab5171aa0b509b149430cb19029c45324b80224a229496bc13e1a45971c9c83e39b5140e8475b4c534f80250106803009d403033e9c07c2053fa3)) else (if i < 83 then (if i < 82 then 0x7f1b64d282d15482bc61828b8e6cd38bda630784d59c8000020944c2dbd1b679d430aec13b88e44ad2bb9864c316fe37b58cea5b3809d40351d79807b205bbc1 else 0x2021ca87d1a3cb915164762f15a91a5c7062444c854499116449c59a005841e367c4052844b0e2e58c8e3a7490a2a44c8b465962342447003809dc03a0959c07aa06371d) else (if i < 84 then 0x954b6a0e026094c8101902879d71480315449133402019e1f21b64fd70594f2b14cd2c31a2640994d2c2530d41e688ce4e03f0273009e403ef6f9c07a606b1ab else 0x845a4c00e04a4213e7e8515824ae53409c50dcd2b803d269eb5a10b79a6e3ad68db963fb4825cf2adc95b6b4756508b1e5e38336b52a2d53111a2d283813ce044107a00f2c072fdd))) else (if i < 89 then (if i < 87 then (if i < 86 then 0x5a56e70e0f3af3769a2a10d4ad96b9367e5ea08168b170000080c69710b92b8644c48d50c2b30623c7870b8586030058a460b8f9e336e5a7c94d9e274013dc04df7c9c0f0e0822a5 else 0x90897155e521b2509d9314aa8a2952d84901a806171c613ad5105bd4472193b6905935368ce152c4c000324c100482ddbc4c65d3338258953813e2057e6e9c0ef2091391) else (if i < 88 then 0xd899a14f2b9e48bc2dcf521ba22d448cc0c10db29b84a38625cb4a078e1700186c9ca8a8e15201c90c1895a7235242d47d1002a0774414c7ea16dd353813ee061d69a00eda0a0277 else 0x7912249d5cdc2c62c6c6f8e2a8d18080152cd1468da2793476ac7d422c87751cc9a49eaae9acad2938036442faa8c7325d7049863013f406bd001c0ec60af05e)) else (if i < 91 then (if i < 90 then 0xa4c67a36a690002c18c0e121cc8550c421a1ced64455458cc166d7bd3a48e88366c01e248431c14551b332b17b56cea7bd84addaa7a3e4aa381400075c931c0eb80bdcba else 0x8bc5969bfa1b8e5cbbd3a4ce2a59f5aab08e272f723107a30006b09389294c77b0e69298c91c1a4830ec8d80c36235800000001d605721e7c58916fe42d0f6d2cdc9ac1c145c9d0be36289cd9ee6597916ab2969b1dc44554ef8f2e6887319294954d93278c74835363e3bb5be107e04317732d2781bbc07d9c5b814400c9576) else (if i < 92 then 0x4a0eb0e59a1344a76907108d2c9d7a32d61930195004b5d1a4a080b51d8c0efebe3c73d82903f66ff050c8169b5102ba2613dc67e56e260f0708a50038281208dd92a01d080e1090 else 0xa80da50dc02af187c68d08e0adc4869d1f1a690b8935032c80494514176b6b171e215378e3a469664e4c90242600041080e859400620f24a2a11c7023828260a1e13a01cda0fe0f9))))) else (if i < 108 then (if i < 100 then (if i < 96 then (if i < 94 then 0xa4b1fa6601241b322170a1e000032909b7289c90d32eed3466b80e6257c1c77695da7863b167889fcfe102dcd457d59fd7b5c9d3d622631f3828320b5f3d9c1ca211ae3e else (if i < 95 then 0xdf1a44658c52ac3ed43901c8400e4504a1a38acab014003aa32f8f5a3d3c12c455d838637d6da2661e196a79285729e8138a626a2867aeb538283a0ca0c69c1c76137856 else 0x928192837e838a9ba2ab99b67da589b678c772af6fba6cbb5b946db25b9a5eb2347f36962c712b60476c3037353f2b1e190300061300180b140445375333796d40283c0de296201c44153fae)) else (if i < 98 then (if i < 97 then 0x9c6308d919099151c004c3c712242e1e168840d9b80276d135af9e4939a45700eaa685c54b0a768a1fe8cf2d8b4f1ee2459c2285a4c6e8471e1b32283828440f24b2201c2c170464 else 0xa2e3c09ce5bd8ae56367251e8f1ac88c37c8413fb5cdf1256d4eb169376f17381b42b926186e44bcb64601b54eaef826fa6db51eab2f0820d7243a5ea5c19fa4994b5e20444ecce26209e5d98d0d25084de8db61ac84be06b612e0000000086796b636849373d2ca75af7d823e031d89d4583810784a24103e49b8337c188f4b) else (if i < 99 then 0x3208840007c0a4e07191c0415c34dc6475002f05200391438871c518d2a071a826c02f691bc0c8dbc4f0763b33f5821ebee9364a7cb2ca98a1296cf3142200f128ca56014050be12b9b62437a61c0141 else 0x692c7158735c432d4f613d4b82aa71ba62cc3873289c3a6e117a3582247219641d6729650030314224410500203b2847030730393151366e61a86d7c584959244050c2153f8aa037261f7b4c))) else (if i < 104 then (if i < 102 then (if i < 101 then 0x3e6d332873aabd21d5dca6decad532db60b1dbb8d7417b231550a3682232adb4ca05c949a83b9f42a7d6eac305b59da201bb9c69181891bb1e08c02f052b9653800000004bc12a12d04fc3bc1088a3032019608343d692e08ea2af14806302e5ce42684a030e444689f3098f70537817be08b438b622e43b else 0x8e58430055423a27561f3c423c42002713321d230a3a2f703b51334e52874489586349683c6143514b925aa05b9377c26ea55678463b48348771733e551272404050de1a60a9a036942677e2) else (if i < 103 then 0x525c9418e802b2b08049d58f3e35772ac44e350caadda654002a90fea7f383e8efa5b67beeb81aeaf38a458d8420ecf64544e2e9f08707168d1f8c173850e41ce7e5a0364429e18a else 0x88e35acb3da1e8ebdb619230cbfb17f60522636c3a23756cc4db1891d2521436ae1b54123086d4848f0000000000d0608c20cec088809c506834680c44f441252b3e271119ee16d08f2b4d08c8ad275764e59413cab72a3dc97e013900d000a98170ba5b3d3ca030e9608b9a1551578ddcc9374756cce043dff692c609d95a6711c5b596886b0c1ee645c047742c9067)) else (if i < 106 then (if i < 105 then 0x751be2c9c4629d3cfd7153681e35c7adb1a64f76d05c841824a1e856831ba60909f9c6426a901321c3886cb25a279c8f221457fc99906565539892a49094cd25311209600001686f40a1ec22d52d286b5631cf36 else 0x7804c41fe7566fe90604bc7315ea02f33581b3d26a9d32d1dac67b442d8a9342d38751a90bc1801aa8730086214b84f1e50b566c8f33449457e8e84452bb10cd2052be0040a20427e49ea46aa03884e7) else (if i < 107 then 0xdb8d1bd249a2f5b49145e00000000007ce0ac43d7051b177620b47de0ae927523750bb6903236d84a84fb1152f46265dc13839a33558a725176e9f3f658c8735b6c24a375909d09f5129b08548b1ca349aed094b8c516726b3d6a442d7cab03b847b43eebf2ef9bd04c396fe7f2e3c1ead383120f6df46ee78a9e22cbe323c6f083ee814 else 0x4c049784a6d1d25cb8731c19c879d43eed48784a685af674f1916c785deb1dc997160d956063a9a017866a2dbe5f65d6593023c86cba2927c948536285207c00124585e170d4d00040a210324209a86952461c91)))) else (if i < 116 then (if i < 112 then (if i < 110 then (if i < 109 then 0x2e372c0000344e764c59aaf484c70acc690f6ef5731e5d358907a92c48ed3cfe22f51e874ad4d734b95ea140ace3d721faf560971e637c52c29c80598c482a1b38a2143752ae2468c84cb1a8 else 0x471c0380035068079162f191bcd17a8eef3d6c8d378016a0cc6229e1ed4de37ea58f77dac870a4f7eb5435dc327e0cee44eb2b55a2c14a17290fb007a7aba30cb8b0882b40a21e3c633d24685a533de8) else (if i < 111 then 0x9cb58dbcbbbc2264835e331912d5e87536074135aabdf61d352f00684772fd3a2b6f796c1a47c884c7022785e5f08aac777e414f2bc1a9d45cb04934d40a2566458fc5ae147351547344e9a9177944eca689ea648b8dc11f9c6070d01281855a10aa1e285b50a52208829c07e4000000139071a7793f04414d2638cc1a599210 else 0x97068d882903e1b14e8c6193d709a7eeba7f90a393df17199dfa6272aa94e8994a012a1b5a9493e233983961d73a5e8014246645494b4155dc122674dcb88c6210610f2c127658004144404b6d59a8cdf066865f)) else (if i < 114 then (if i < 113 then 0xb218adc9cd43da893ec34d3b96e9b5772580d184af25e828dade0c4e6bcb9a900554814a2b6e87df5757fcc581145b0a168596b58d998367d2902713b269239f3be707781002ac44414426558f46a8cca67364f2 else 0x343e20469d6d125910618a43090155a684e9931642a80da9d96db8e5f4c45b7b5168ac41ebb7a7e32b9d7152984f8829ccf82ad5257c49eab44a3efd69dd2ccebdcb9cf4e302d1b8f3966a839ad0d0fe3ab8b65f6c05322041575887e4562e00000000065c03c8067dc3f504e8a30503439200e20a7142893984c278b6be70ee687c4070895e405f7c8c40dbc67feebe) else (if i < 115 then 0x19070a0ad7e58a51eb26688b5d8687c5b207508288e0d39818e6285f9e4ba07669863a8879abde274aca6a5a8bb4b32163f8a8e1ee0ab6900159923488113629494b8d2562a800004144286a9c3128ca828de2f9 else 0xb82da0cf1c864f8daae68e671bdb87966dc39a69ce1b23a5919591938c3b2a1dab62ea73f0b79ca62b0a4ec28c9da42aa458f97a3a05ad89145d62a3c8e8a60004ce8007d20aa8a041440274bd3328c9689a8a4e))) else (if i < 120 then (if i < 118 then (if i < 117 then 0x94e316f0846843ade1614c8d2308fac226b77758c322b936d8087b5197773f1c2bc0f1d24256302d585272d7613651a252bc767d57d378436dca8889177d93a7249c99185cc3ea909c49177e23a9587d4a1395c1f5a84e1a0000000000c5dc1e700c6391e96494cc16f9a63344f4a63e01498fe253445bc995b3fb5846c677de9566f9db13143e05a98e3221b5d40bd29c02de029a0a7a7c8a11c9432ca44305 else 0x503a2630154e2281b8494c880ca891773f3d0a886d0307de2003844dabad1f389ef6a8645b7b6a74f122d2e18264032c6e94b24e9237454068070abacd87904a9279003ae8e7048c71008004287ac8f50c5ad8e38bb7a45) else (if i < 119 then 0xf0053c91c429b742a3c64aa46730534ace73ba981b93483e43abed45bf5183651ab8f1a38a16c27645283b4622746767cf0654c24fc315a45c5a4743aba109ab0442d628a202e1c70a8b61a0c2000004a8772a38df52d8b8ed45d28 else 0x947b6c9e938d0de31a90e6c635d60c1a043b3f3767bb77b271e570e97ed65d182d8bad826d67a44c392bb9c504804f4d103d64f5e0000000000f6f84b203e92133d8bbe039801f4f498ce4e3897cd8bba738ec1b5da84f23e8d12fae8cbe2aa25392a5f00aafccd0825dc89c5eccb23bd671b58d83fc3aa871b3a7d0de5b0f09b1cff7a3285a8fdca3b564f292c5c4b6a095c5af58ebb081)) else (if i < 122 then (if i < 121 then 0x2f04060b0000c4c1284b865164788aa5a28a5799eeb1c6cc2572f623bcd5ab9a6cb6fb6dbfedd96eb9ddc626b99eaee7ee997a871f0a89a72d67fbe88de1243b370c0a6171f074004286decde7e7a9873107f71e else 0x3781c4c2d5187b800894caea2e1f43e3989cb41a0b2230b0c8291409b2323662608b506bbeab67c9cf78e124dd1a20670ba0c379ce4a842a2b723c8bc75d3b18b55bc31ac09447d367898c004a86ace21e97a98591206942) else (if i < 123 then 0x80f8d9a23ee5449121d9913f5e0252afe1b37a347ac855d6272a8a89440abf34ce170e50b112e40e4e7113a80000000000177941c4085db207066119431515c2ee7038324753a08caa91941150b029088312bc5dc3e703a8d305cfc961d4f6231b4407e54d34c8cb54a85b530d896ce4a909f3114857edf69280bb970e07558ea35dcdfb4c183f1326f58785186ea7d518435ec70a4c77c07b7cd106a341fef24c4f4df3fd33f0f8 else 0x2419210d7381d56273be43ed96c84c6d311ac6c9052c8896cdc814e0000450c2110d6bea703ef588b69)))))))

def piCount (j : ℕ) : ℕ :=
  let page := gridPage (j / 32)
  let i := j % 32
  let u := (page >>> 42) % 32
  let v := (page >>> 91) % 32
  page % 2^25 + ((page >>> 25) % 2^17) * i + (page >>> (96 + (u + v) * i)) % 2^u

def phi (j : ℕ) : ℕ :=
  let page := gridPage (j / 32)
  let i := j % 32
  let u := (page >>> 42) % 32
  let v := (page >>> 91) % 32
  (page >>> 47) % 2^26 + ((page >>> 73) % 2^18) * i + (page >>> (96 + (u + v) * i + u)) % 2^v

private def rawEdge (j : Nat) : Nat := if j=0 then 1 else if j<320 then 30*j else 30*((320+j%320)*2^(j/320-1))

def knotIndexPage (i : Nat) : Nat := (if i < 31 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x1f80f807a03c01d80e807203801b80d806a03401980c806203001780b805a02c01580a8052028013809804a024011808804202000f807803a01c00d806803201800b805802a0140098048022010007803801a00c0058028012008003801800a0040018008002000 else (if i < 2 then 0x3f81f80fa07c03d81e80f207803b81d80ea07403981c80e207003781b80da06c03581a80d206803381980ca06403181880c206002f81780ba05c02d81680b205802b81580aa05402981480a2050027813809a04c0258128092048023811808a0440218108082040 else 0x5f82f817a0bc05d82e81720b805b82d816a0b405982c81620b005782b815a0ac05582a81520a8053829814a0a405182881420a004f827813a09c04d826813209804b825812a0940498248122090047823811a08c0458228112088043821810a0840418208102080)) else (if i < 5 then (if i < 4 then 0x7f83f81fa0fc07d83e81f20f807b83d81ea0f407983c81e20f007783b81da0ec07583a81d20e807383981ca0e407183881c20e006f83781ba0dc06d83681b20d806b83581aa0d406983481a20d0067833819a0cc06583281920c8063831818a0c406183081820c0 else 0x9f84f827a13c09d84e827213809b84d826a13409984c826213009784b825a12c09584a8252128093849824a124091848824212008f847823a11c08d846823211808b845822a1140898448222110087843821a10c0858428212108083841820a1040818408202100) else (if i < 6 then 0xbf85f82fa17c0bd85e82f21780bb85d82ea1740b985c82e21700b785b82da16c0b585a82d21680b385982ca1640b185882c21600af85782ba15c0ad85682b21580ab85582aa1540a985482a21500a7853829a14c0a585282921480a3851828a1440a18508282140 else 0xdf86f837a1bc0dd86e83721b80db86d836a1b40d986c83621b00d786b835a1ac0d586a83521a80d3869834a1a40d186883421a00cf867833a19c0cd86683321980cb865832a1940c986483221900c7863831a18c0c586283121880c3861830a1840c18608302180))) else (if i < 11 then (if i < 9 then (if i < 8 then 0xff87f83fa1fc0fd87e83f21f80fb87d83ea1f40f987c83e21f00f787b83da1ec0f587a83d21e80f387983ca1e40f187883c21e00ef87783ba1dc0ed87683b21d80eb87583aa1d40e987483a21d00e7873839a1cc0e587283921c80e3871838a1c40e187083821c0 else 0x11f88f847a23c11d88e847223811b88d846a23411988c846223011788b845a22c11588a8452228113889844a224111888844222010f887843a21c10d886843221810b885842a2141098848422210107883841a20c1058828412208103881840a2041018808402200) else (if i < 10 then 0x13f89f84fa27c13d89e84f227813b89d84ea27413989c84e227013789b84da26c13589a84d226813389984ca26413189884c226012f89784ba25c12d89684b225812b89584aa25412989484a2250127893849a24c1258928492248123891848a2441218908482240 else 0x15f8af857a2bc15d8ae85722b815b8ad856a2b41598ac85622b01578ab855a2ac1558aa85522a81538a9854a2a41518a885422a014f8a7853a29c14d8a6853229814b8a5852a2941498a485222901478a3851a28c1458a285122881438a1850a2841418a08502280)) else (if i < 13 then (if i < 12 then 0x17f8bf85fa2fc17d8be85f22f817b8bd85ea2f41798bc85e22f01778bb85da2ec1758ba85d22e81738b985ca2e41718b885c22e016f8b785ba2dc16d8b685b22d816b8b585aa2d41698b485a22d01678b3859a2cc1658b285922c81638b1858a2c41618b085822c0 else 0x1c48e1470237d1bc8dd46e236d1b48d946c235e1ad8d606ac3531a80d346923461a18d0467e33c19c8cd86663301960ca064832018f8c7863a31c18d8c6863231818b8c5862a3141898c486223101878c3861a30c1858c286123081838c1860a3041818c08602300) else (if i < 14 then 0x21810bc85c42d21610ac854429214109c84c425212108c844421210107483441720a104481c40b20410148043ff1fe0fe47ec3f31f80fb47d43e71f20f847bc3db1ec0f587a83d21e78f307943c71e28f0c7823bd1dc8ed47623ad1d48e9474239d1cc8e5472238d else 0x24112008fc47c23d11e08ec47423911c48e046f23711b48d846a23411988c8463230917c8ba45b22c915c8ac45522a114c8a4451228113c89c44d226112c894449224111c88c445222110c88444122010fc87c43d21e10ec87443921c10dc86c43521a10cc864431)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0x282140ca0450128013f49f44f727a13c89de4ec27513a09cc4e427093789b84d926b93549a64d126793349964c9264131c98c4c5261930497e4bd25d92e496e4b525992c495e4ad25592a494e4a5251928493e49d24d926492e494249124091c48c245122090c484 else 0x2ae956cab25572aa954caa254f2a6952ca925472a2950ca8254029f94f8a7853a29c14dca6c53529a14cca6453129814b8a5a52c29594a8a505272929490a46522290147ca3c51c28d1460a2e51628a9450a24511288143ca1c50d286142ca14509284141ca0c505) else (if i < 18 then 0x2cf1674b3859b2cd1664b305972cb1654b285932c91644b2058f2c71634b1858b2c51624b105872c31614b085832c11604b0057f2bf15f4af857b2bd15e4af05772bb15d4ae85732b915c4ae056f2b715b4ad856b2b515a4ad05672b31594ac85632b11584ac055f else 0x2f19788bc05de2ee1768bb25d82eb9758baa5d42e99748ba25d02e79738b9a5cc2e59728b905c72e31714b885c32e11704b805bf2df16f4b785bb2dd16e4b705b72db16d4b685b32d916c4b605af2d716b4b585ab2d516a4b505a72d31694b485a32d11684b4059f)) else (if i < 21 then (if i < 20 then 0x326192cc94649324191cc8c645322190cc8464132018fcc7a63b31c98dcc6a63331898bcc5a62b314989cc4a623310987cc3c61c30d1860c2c6143091840c1c60c3051820c0c6043011800bfc5fc2fd17e0bec5f52fa17ccbe45f02f797b4bd65e92f4179cbcc5e4 else 0x3461a2cd146893441a1cd0c6853421a0cd0468134019fccfc67d33e19eccf467933c19dccec67533a19ccce467133819bccdc66d33619accd4669334199cccc665332198ccc4661330197ccbc65d32e196ccb465932c195ccac65532a194cca4651328193cc9c64d) else (if i < 22 then 0x3661b2cd946c93641b1cd8c6c53621b0cd846c13601afcd7c6bd35e1aecd746b935c1adcd6c6b535a1accd646b13581abcd5c6ad3561aacd546a93541a9cd4c6a53521a8cd446a13501a7cd3c69d34e1a6cd3469934c1a5cd2c69534a1a4cd246913481a3cd1c68d else 0x38a1c48e2070e3861c2ce147083839c14e087033811c04e006ff37f1bf4df86fb37d1be4df06f737b1bd4de86f33791bc4de06ef3771bb4dd86ea3749ba0dcc6e53721b8cdc46e13701b7cdbc6dd36e1b6cdb46d936c1b5cdac6d536a1b4cda46d13681b3cd9c6cd))) else (if i < 27 then (if i < 25 then (if i < 24 then 0x3c09e00efe77d3bd9de4ef07773bb1dd0ee67723b89dc0ede76d3b59da4ece7653b19d84ebe75d3ad9d64eae7553a99d44e9e74d3a59d24e8e7453a19d04e7e73d39d9ce4e6e7353999cc4e5e72d3961ca8e527283939c98e4a7243919c88e4071e38e1c68e30716 else 0x3e09f00f7e7be3de9ef0f767ba3dc9ee0f6e7b63da9ed0f667b23d89ec0f5e7ae3d69eb0f567aa3d49ea0f4e7a63d29e90f467a23d09e80f3e79e3ce9e70f3679a3cc9e60f2e7963ca9e50f267923c89e40f1e78e3c69e30f1678a3c49e20f0e7863c29e10f06782) else (if i < 26 then 0x400a000ffe7fe3fe9ff0ff67fa3fc9fe0fee7f63fa9fd0fe67f23f89fc0fde7ee3f69fb0fd67ea3f49fa0fce7e63f29f90fc67e23f09f80fbe7de3ee9f70fb67da3ec9f60fae7d63ea9f50fa67d23e89f40f9e7ce3e69f30f967ca3e49f20f8e7c63e29f10f867c2 else 0x42fa1790ba85c42da1690b285842ba1590aa854429a1490a2850427a13909a84c425a129092848423a11508684141fa0f507683941ba0d5066831417a0b5056829414209d04a824411a08904282040f207103481840b20510248104072035016809403a015006802)) else (if i < 29 then (if i < 28 then 0x45422991488a2450227913889a44ca26112e89644aa251126892448a24111e88e446a23111688a444a22110e886442a211106882440a2010fe87e43ea1f10f687a43ca1e10ec87543a21c90e2870437a1b90da86c435a1a90d2868433a1990ca864431a1890c2860 else 0x47a23cd1e48f147823bd1dc8ed47623ad1d48e9474239d1cc8e5472238d1c48e1470237d1bc8dd46e236d1b48d946c235d1ac8d546a234d1a48d1468233d19c8cd466232d1948c9464231d18c8c5462230d1848c146022f91788ba45c22d91688b245822b91588aa) else (if i < 30 then 0x49a24cd26493149824bd25c92d49624ad254929494249d24c925492248d244921490247d23c91d48e246d23491948c245d22c91548a244d224911488243d21c90d486242d214909484241d20c905482240d20490148023fd1fc8fd47e23ed1f48f947c23dd1ec8f5 else 0x4ba25cd2e49714b825bd2dc96d4b625ad2d49694b4259d2cc9654b2258d2c49614b0257d2bc95d4ae256d2b49594ac255d2ac9554aa254d2a49514a8253d29c94d4a6252d2949494a4251d28c9454a2250d2849414a024fd27c93d49e24ed27493949c24dd26c935))))) else (if i < 46 then (if i < 38 then (if i < 34 then (if i < 32 then 0x4e026f93789ba4dca6e136e9b64daa6cd3649b14d826bd35c9ad4d626ad3549a94d4269d34c9a54d1a68533e99e4ce26693309964ca264d3249914c8263d31c98d4c6262d3149894c4261d30c9854c2260d3049814c025fd2fc97d4be25ed2f49794bc25dd2ec975 else (if i < 33 then 0x510287d43ca1d50e286d434a1950c285d42ca1550a284d424a11508283d41ca0d506282d414a09504281d40ca05502280d404a0150027f93f89fa4fc27d93e89f24f827b93d89ea4f427993c89e24f027793b89da4ec27593a89d24e827393989ca4e427193889c2 else 0x530297d4bca5d52e296d4b4a5952c295d4aca5552a294d4a4a51528293d49ca4d526292d494a49524291d48ca45522290d484a4152028fd47ca3d51e28ed474a3951c28dd46ca3551a28cd464a3151828bd45ca2d51628ad454a29514289d44ca25512288d444a21)) else (if i < 36 then (if i < 35 then 0x5502a7d53ca9d54e2a6d534a9954c2a5d52ca9554a2a4d524a915482a3d51ca8d5462a2d514a895442a1d50ca855422a0d504a8154029fd4fca7d53e29ed4f4a7953c29dd4eca7553a29cd4e4a7153829bd4dca6d53629ad4d4a69534299d4cca65532298d4c4a61 else 0x58d2c6162cb145892c4161cb0c5852c2160cb045812c015fcafc57d2be15ecaf45792bc15dcaec5752ba15ccae45712b815bcadc56d2b615acad45692b4159cacc5652b2158cac45612b0157cabc55d2ae156cab45592ac155caac5552aa154caa55522a8d544aa1) else (if i < 37 then 0x5b6adb16d6b6a5b4ada16ceb665b2ad916c6b625b0ad816beb5e5aead716b6b5a5acad616aeb565aaad516a6b525a8ad4169eb4e5a6ad31696b4a5a4ad2168eb465a2ad11686b425a0ad0167cb3c59d2ce166cb345992cc165cb2c5952ca164cb245912c8163cb1c else 0x5d6aeb1756baa5d4aea174eba65d2ae91746ba25d0ae8173eb9e5ceae71736b9a5ccae6172eb965caae51726b925c8ae4171eb8e5c6ae31716b8a5c4ae2170eb865c2ae11706b825c0ae016feb7e5beadf16f6b7a5bcade16eeb765baadd16e6b725b8adc16deb6e))) else (if i < 42 then (if i < 40 then (if i < 39 then 0x600affd7fabfb5fcafdd7eabf35f8afbd7dabeb5f4af9d7cabe35f0af7d7bcbdd5edaf657aebd65eaaf517a6bd25e8af4179ebce5e6af31796bca5e4af2178ebc65e2af11786bc25e0af0177ebbe5deaef1776bba5dcaee176ebb65daaed1766bb25d8aec175ebae else 0x64031fd8fac7b63cb1dd8eac73638b1bd8dac6b634b19d8cac63630b17d8bac5b62cb15d8aac53628b13d89ac4b624b11d88ac43620b0fd87ac3b61cb0dd86ac33618b0bd85ac2b614b09d84ac23610b07d83ac1b60cb05d82ac13608b03d81ac0b604b01d80ac03) else (if i < 41 then 0x66032fd97ccbd65e32ed974cb965c32dd96ccb565a32cd964cb165832bd95ccad65632ad954ca9654329d94cca5652328d944ca1650327d93cc9d64e326d934c9964c325d92cc9564a324d924c91648323d91cc8d646322d914c89644321d90cc85642320d904c81 else 0x68033fd9fccfd67e33ed9f4cf967c33dd9eccf567a33cd9e4cf167833bd9dcced67633ad9d4ce9674339d9ccce5672338d9c4ce1670337d9bccdd66e336d9b4cd966c335d9accd566a334d9a4cd1668333d99cccd666332d994cc9664331d98ccc5662330d984cc1)) else (if i < 44 then (if i < 43 then 0x6c035f9af8d7a6bc35d9ae8d726b835b9ad8d6a6b43599ac8d626b03579ab8d5a6ac3559aa8d526a83539a98d4a6a43519a88d426a034f9a78d3a69c34d9a68d3269834b9a58d2a6943499a48d226903479a38d1a68c3459a28d126883439a18d0a6843419a08d02 else 0x6f0377dbbcddd6ee376dbb4dd96ec375dbacdd56ea374dba4dd16e8373db9cdcd6e6372db94dc96e4371db8cdc56e2370db84dc16e036f9b78dba6dc36d9b68db26d836b9b58daa6d43699b48da26d03679b38d9a6cc3659b28d926c83639b18d8a6c43619b08d82) else (if i < 45 then 0x710387dc3ce1d70e386dc34e1970c385dc2ce1570a384dc24e11708383dc1ce0d706382dc14e09704381dc0ce05702380dc04e0170037fdbfcdfd6fe37edbf4df96fc37ddbecdf56fa37cdbe4df16f837bdbdcded6f637adbd4de96f4379dbccde56f2378dbc4de1 else 0x7463a29d10e867423a09d00e7e73e39e9cf0e7673a39c9ce0e6e73639a9cd0e667323989cc0e5e72e3969cb0e5672a3949ca0e4e7263929c90e467223909c80e3e71e38e9c72e3771ab8cdc64e3171838bdc5ce2d71638adc54e29714389dc4ce25712388dc44e21)))) else (if i < 54 then (if i < 50 then (if i < 48 then (if i < 47 then 0x7833c15e08f037813c05e00efe77e3be9df0ef677a3bc9de0eee7763ba9dd0ee67723b89dc0ede76e3b69db0ed676a3b49da0ece7663b29d90ec67623b09d80ebe75e3ae9d70eb675a3ac9d60eae7563aa9d50ea67523a89d40e9e74e3a69d30e9674a3a49d20e8e else 0x7a33d15e88f437a13d05e80f3f79f3cf5e78f3b79d3ce5e70f3779b3cd5e68f337993cc5e60f2f7973cb5e58f2b7953ca5e50f277933c95e48f237913c85e40f1f78f3c75e38f1b78d3c65e30f1778b3c55e28f137893c45e20f0f7873c35e18f0b7853c25e10f07) else (if i < 49 then 0x7d03e79f38f9a7cc3e59f28f927c83e39f18f8a7c43e19f08f827c03df9ef8f7a7bc3dd9ee8f727b83db9edaf6b7b53da5ed0f677b33d95ec8f637b13d85ec0f5f7af3d75eb8f5b7ad3d65eb0f577ab3d55ea8f537a93d45ea0f4f7a73d35e98f4b7a53d25e90f47 else 0x810407a03901a80c405a029012808403a01900a804401a0090028003ff9ff8ffa7fc3fd9fe8ff27f83fb9fd8fea7f43f99fc8fe27f03f79fb8fda7ec3f59fa8fd27e83f39f98fca7e43f19f88fc27e03ef9f78fba7dc3ed9f68fb27d83eb9f58faa7d43e99f48fa2)) else (if i < 52 then (if i < 51 then 0x838c1c20df06e836c1b20d706a834c1a20cf066832c1920c7062830c1820bf05e82ec1720b705a82cc1620af05682ac1520a7052828c14209f04e826c13209704a824c12208f046822c112087042820c0fe07b03a81c40da06903281840ba05902a814409a049022 else 0x85dc2e616f0b5859c2c615f0ad855c2a614f0a6852c2921470a2850c28213f09e84ec27213709a84cc26212f09684ac252127092848c24211f08e846c23211708a844c22210f086842c212107082840c2020ff07e83ec1f20f707a83cc1e20ef07683ac1d20e7072) else (if i < 53 then 0x89dc4e626f135899c4c625f12d895c4a624f125891c48623f11d88dc46622f115889c44621f10d885c42620f105881c4061ff0fd87dc3e61ef0f5879c3c61df0ed875c3a61cf0e5871c3861bf0dd86dc3661af0d5869c34619f0cd865c32618f0c5861c30617f0bd else 0x8cfc67a33b19c8cdc66a3331988cbc65a32b1948c9c64a3231908c7c63a31b18c8c5c62a3131888c3c61a30b1848c1c60a3031808bf45ee2f11758b9c5c62df16d8b5c5a62cf1658b1c5862bf15d8adc5662af1558a9c54629f14d8a5c52628f1458a1c50627f13d))) else (if i < 58 then (if i < 56 then (if i < 55 then 0x8efc77a3bb1dc8edc76a3b31d88ebc75a3ab1d48e9c74a3a31d08e7c73a39b1cc8e5c72a3931c88e3c71a38b1c48e1c70a3831c08dfc6fa37b1bc8ddc6ea3731b88dbc6da36b1b48d9c6ca3631b08d7c6ba35b1ac8d5c6aa3531a88d3c69a34b1a48d1c68a3431a0 else 0x92ec96e4b325792ac94e4a324f926c92e493247922c90e48323f91ec8ee47323791ac8ce46322f916c8ae453227912c88e44321f90ec86e43321790ac84e42320f906c82e413207902c80e4031ff8fec7ee3f31f78fac7ce3e31ef8f6c7ae3d31e78f2c78e3c31e0) else (if i < 57 then 0x968cb4259f2ce966cb325972ca964cb2258f2c6962cb125872c2960cb0257d2bb95c4ad65652af956caae5532a7952ca8e54329f94eca6e53329794aca4e52328f946ca2e513287942ca0e50327f93ec9ee4f327793ac9ce4e326f936c9ae4d3267932c98e4c325f else 0x988cc4261f30e986cc3261730a984cc2260f306982cc12607302980cc025ff2fe97ecbf25f72fa97ccbe25ef2f697acbd25e72f2978cbc25df2ee976cbb25d72ea974cba25cf2e6972cb925c72e2970cb825bf2de96ecb725b72da96ccb625af2d696acb525a72d2)) else (if i < 60 then (if i < 59 then 0x9c24e0a70137e9be4dea6f13769ba4dca6e136e9b64daa6d13669b24d8a6c135e9ae4d6a6b13569aa4d4a6a134e9a64d2a6913469a24d0a68133e99e4cea67133699a4cca66132e9964caa6513269924c8a64131e98ecc7263731a98ccc6262f31698acc52627312 else 0xa02d012807402a00d0027fd3fb9fc4fd67e53ef9f64faa7d13e69f24f8a7c13de9ee4f6a7b13d69ea4f4a7a13ce9e64f2a7913c69e24f0a7813be9de4eea7713b69da4eca7613ae9d64eaa7513a69d24e8a74139e9ce4e6a7313969ca4e4a72138e9c64e2a711386) else (if i < 61 then 0xa22d112887442a20d10287f43ea1ed0f287743aa1cd0e286f436a1ad0d2867432a18d0c285f42ea16d0b285742aa14d0a284f426a12d092847422a10d08283f41ea0ed07283741aa0cd06282f416a0ad052827412a08d04281f40ea06d03281740aa04d02280f406 else 0x2915488a435212905480a3f51f28f5478a3b51d28e5470a3751b28d5468a3351928c5460a2f51728b745aa2cd1628af456a2ad1528a7452a28d14289f44ea26d13289744aa24d12288f446))))))
def knotIndex (j : Nat) := (knotIndexPage (j/64) >>> (13*(j%64))) % 2^13

def last := 3949
def edge (j : ℕ) := rawEdge (knotIndex (min j last))

def sieveOK (j : Nat) := phi (j+1) == phi j + segment (edge j+1) (edge (j+1)-edge j)
-- Each row stores the first prime followed by six-bit gaps.
private def groupWord (i : ℕ) : ℕ := (if i < 28 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0x11411430450430860c40c30870c308414408a0810870810871410811410329 else (if i < 2 then 0x34430460810830430812451830430c21840c31441412c30c40c3081089042d else 0x50c10c20430870840840c20c61061830810811460c10840c20421c5244055d)) else (if i < 5 then (if i < 4 then 0x32c12012430c61410810831c81061460420c90c30c41411850423010830679 else 0x40812040812040c23091050420c12011850420460c51c50450c408108307c3) else (if i < 6 then 0x80462c30430841493420c41830870c31830830420c70c20c10cb04608308ef else 0x51090831030872010830461470841411430421030810830c40811471820a39))) else (if i < 10 then (if i < 8 then 0x12c40840c608318108d20114a0c21831840870841413810c30871851030b57 else (if i < 9 then 0x11430430811431842c108108420a0c80480450460860430830c304e1810cb9 else 0x40871410871412430871410cb0c31051020c70811880c31030831c50450df3)) else (if i < 12 then (if i < 11 then 0x504314c2410870c20481830460c80c12c30430c20462ca0860430810c20f43 else 0x31813020420c71412430c20c90461832450c414114f1031411410c50451087) else (if i < 13 then 0x11850c718314f1c21810c20423042420c12461831430c10c20482430c411e7 else 0x63020422461051021c33830c30460c22441880450430830c70811431031349)))) else (if i < 21 then (if i < 17 then (if i < 15 then 0x101440830cd0830460812420432c30420c60420c40c30cf0871470c3201149f else (if i < 16 then 0x22832011410c20c10c21831030c51023c30422831440831c50420420c11607 else 0x61430430c524408310204c1461050451061411430c70c20c42422833871733)) else (if i < 19 then (if i < 18 then 0x10c824610908304314108910f14408904b0cc1050c30c10c50c40c30c5189d else 0x40c308304504f0c21081810c320408108a1411412013021c50c11411431a11) else (if i < 20 then 0xc2412011460451cf0c20c41430421c314910b0431833051870861031821b55 else 0x70840831022830891c21810c30860450430840c31441410c22410c92031cf3))) else (if i < 24 then (if i < 22 then 0x40810c61431cb0c120f1811820c41832420420c71860c33023c10861c21e2b else (if i < 23 then 0x31c21810c23c11440c53060c70810870832830811411491840831cc0c31faf else 0x11822822440c30831830c40c210210320318108714120414a0811431062135)) else (if i < 26 then (if i < 25 then 0x31060831c20c90c630414304620108304e0431851020cf0ca081185043227f else 0x51c31830c204b0420450431430c70cb0c10870842450422880460c60c223ef) else (if i < 27 then 0x61810c60c21831060831812430831812c41412060c6043083187482103253d else 0x40c308a1891821030841410cb1020c11850432c13814432441410c80c7269f))))) else (if i < 42 then (if i < 35 then (if i < 31 then (if i < 29 then 0x61021c30c210b10e0481811851c204228204e10b1870c2045105046201281f else (if i < 30 then 0x528c1431032041413831810c80c10c31434051052470c20c604908a08329a1 else 0x71860c51c804b1020c61840c60831023482820450452460422830860452b33)) else (if i < 33 then (if i < 32 then 0x20c40c318308144618120114408a30608a08310e04b1080c30431822822cb3 else 0x34410840cc0c204308c04b0c108d08a0c50450c60430c21c30c52823032e39) else (if i < 34 then 0x30461431030c21032031c21840841460423421c32c61021031411411882fb3 else 0x10c21030921860c11851052431c22441431091830c30890c11460c31083109))) else (if i < 38 then (if i < 36 then 0x330414418504f0830c408408a0c60c20cf1c30c23010812420c3103189327b else (if i < 37 then 0x10830452880c40c80c71472071471851030c314a0831812073810c21c233fd else 0x70c908904504f08f0451030812420421c91412c41442420432c30450463581)) else (if i < 40 then (if i < 39 then 0x71491811431021020c60492c31c20491463c10cb1c52821c308348a0813701 else 0x60831081c21021030c30831030872071821c30810ce04e0420c10c308738b7) else (if i < 41 then 0x40c52430c71861410c51c31440c21842c708f1c60c21050cd0c21050483a03 else 0x904614414720708a0c31440861c61440c21811490450c31050450c10c23b9b)))) else (if i < 49 then (if i < 45 then (if i < 43 then 0xb1c20c30c60430894831030c30870c31850420425821020c60420461463cf7 else (if i < 44 then 0x30461431c93831c22410c33020425411881030c21c204204230d0c52413e63 else 0xc0860c63420c12460830480461823c30c40c914d0c308c0421c30c20cf3ffd)) else (if i < 47 then (if i < 46 then 0x32042c70c510320c0c31020431490c30482830c20c90460c210e1810c641ab else 0x918a1460c10c30c22431860481020420c91051030c22430512442c10864327) else (if i < 48 then 0x12450c11410c61491860452880432c60451080cc0461413c21c504804344a5 else 0x20c60491820490830c318414628314108304b10620114108138c0430834633))) else (if i < 53 then (if i < 51 then (if i < 50 then 0x618318518414c28c0c23c60480421c518a0831020c31c60891021c61884789 else 0x108c0490c80494430430891c324210b0c718e0420463c52920c20c7204493d) else (if i < 52 then 0x314114c0c60c30c10c31431020420421c60830435071441880c41460c64b13 else 0x31411861440cb04b0c41412c31842070830461851050450ca6830c70c34c73)) else (if i < 55 then (if i < 54 then 0x30c40c23452441880462490c21860421c30c20c31891060890c11470814e17 else 0x30810861811471892c11881833c604314618130205104528210308a1414f85) else (if i < 56 then 0x31030891c318b0c13840810811490490861051090811440c81140492015123 else 0x904210552b1))))))

private def decodeGroup (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, gaps => p :: decodeGroup (p + gaps % 64) n (gaps >>> 6)

def primeGroup (i : ℕ) : List ℕ :=
  let word := groupWord i
  decodeGroup (word % 2^15) (if i = 56 then 6 else 40) (word >>> 15)

def bigPrimes : List ℕ := (List.range 57).flatMap primeGroup

def logScale : Nat := 1000000000

def logAnchors : List (Nat × Nat × Nat × Nat) := [
  (1, 1, 0, 0),
  (16, 15, 64538518, 64538524),
  (9, 8, 117783033, 117783038),
  (7, 6, 154150678, 154150682),
  (5, 4, 223143550, 223143553),
  (4, 3, 287682071, 287682074),
  (7, 5, 336472235, 336472238),
  (3, 2, 405465107, 405465109),
  (8, 5, 470003627, 470003631),
  (5, 3, 510825623, 510825625),
  (7, 4, 559615786, 559615790),
  (15, 8, 628608657, 628608662)
]
def pickAnchorAux (a bp2 : Nat) (cur : Nat × Nat × Nat × Nat) :
    List (Nat × Nat × Nat × Nat) → Nat × Nat × Nat × Nat
  | [] => cur
  | x :: xs =>
    if x.1 * bp2 ≤ a * x.2.1 then pickAnchorAux a bp2 x xs
    else pickAnchorAux a bp2 cur xs

def logRatBounds (a b : Nat) : Nat × Nat :=
  let k := (a / b).log2
  let bp2 := b * (1 <<< k)
  let anch := pickAnchorAux a bp2 (1, 1, 0, 0) logAnchors
  let num := anch.1
  let den := anch.2.1
  let alo := anch.2.2.1
  let ahi := anch.2.2.2
  let P := a * den - num * bp2
  let Q := num * bp2
  let dlo := (2 * P * logScale) / (2 * Q + P)
  let dhi := (P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P))
  (k * 693147180 + alo + dlo, k * 693147181 + ahi + dhi)

def logRatLo (a b : Nat) : Nat := (logRatBounds a b).1
def weightPage (i : Nat) : Nat := (if i < 3 then (if i < 1 then 0x168c04773730000167ca10bf80600014d73ffa5a6800014c7f8854a82000130a19c7a0f900012faf29fae5500011437e3292e800011347a3fcfcc000107e889ff837000106f8cf395d20000f9196815a820000f82a5673b4b0000ebee9ab0d510000eb0028af3300000de0041b0f5b0000dd1283fee780000cee68dbd4710000cdf9a2105470000c1d9e6e6cac0000c0edbd7acbd0000b3a8ad9edf40000b2bd697851c0000a5fcaf695ce0000a5125b3a2630000987034ef7d700009786e59902e00008a5aab840700000897288823a700007be472d817100007afda81d8ac00006e85d60d9db00006da07316905000060d1cfe91ae00005fee13ff2ab000052d42fd4f4a000051f26eac3b3000044fa5f3c6d50000441afa008b00000371742d9d380000363ad5f75cb0000297ef78c207000028a6633089400001b72cda30bd00001aa0125a5c300000d9de892eb700000cd5d898617000000000000000000000000000000 else (if i < 2 then 0x100c02ed73b0a001009ff8f68a9a000e8bd7173c03c000e89ed856f3d5000d7815aa8cfcc000d763b06995bb000c8dac29d2f13000c8bdcd0a8bca000babf024c4ddd000baa2b71ee83a000ace3d4a0a3b2000acc83f5d72670009ecb6ae6418f0009eb09e5c4556000911306dc809300090f91294ea6f00083738ecbbeca000835a828949d200077491df14c110007730ea2231a80006f39ba0f46310006f21f1c38606000682599c2e0d1000680e227e796e0006151f36ca93a000613acfa12cbe0005a534935eada0005a3c8218e0bd0004f24ebdc06b40004f0f40ad8ae200046b2f3a084e4000469e05a04df90003f0d4738ee5d0003ef900f120ef00038196101231c0003805b4917e67000327c495fdf680003269130b98370002f0e8d532be70002efb851ea154000284eaa5f21ba000283c9f8eea650001ffffc14d54e0001fef6e9263400001a1015dbe46c0001a007fb646f500018500541e2980001840875344ca else 0x75d0afcc680c20075c97290432130068e6ea7426b3e0068e088c1119a30061ea120dbf6270061e3f504e9be6005aee62ae00857005ae88fee2884a0053f9cb6dd45fd0053f449172f9fa004cfa8a971515d004cf5609521bea004604177671f870045ff4e443a4b5003f04ec5027ff4003f008f28012e9003a3ab52a5de9e003a36974c0976500369f47f82734e00369b4d699b24e00332337258c26700331f5f043eb2e002fa6fdfe95bca002fa34ace60b14002c2540c425dd6002c21b61c327b40028aa7ce7001430028a71dd55816c002529a3656c34e002526747370ed40021afd810d2fe30021acddf597a8d001f8032157e777001f7d51510a810001da854d085890001da5864b8be20001b8578a550d31001b82c6261f9ae001883a0165d3da00188127b1200880016c5e045deafa0016c37c53b9f9f001507369a07009001504e8f07bf3000134ae1f1b806b001348ac8104414001187b79192ab60011859d3b4e93a)) else (if i < 4 then 0x4e5bf7b12f509f04e57d37d4bd3300475f263c53abfc0475b51c9fc8c11040628052bcb1020405f03f25cf5e20396502844c10a003961e9603abf1203268ea43abf04b0326641b5eba39702d81e5e27c65a302d7f8345ef2bd402a030b59990cee02a00cbfe78d58c026848ce08ca0170268273fb40b93402306761668cde202304877fad84c101f890482fdf05c01f8744d3d06e4001c0af321fb076501c0968538c024d0188cc7c845e4ac0188b794d46f5a9016bf19e23fe911016bddde1dbe201015006d1609d201014ff4376dd23b40134224a2b373a7013410f0e567b0701182fa2a1ad32001181fab1d3afec00fca94cecc526100fc9ad489c403200e0bf7bdc2a17400e0b2bc68e52a900c98d7c72af56b00c9822d40878dd00bba8c43d1849800bb9dfd80771ef00ada18a84a7f7800ad97596b80e6a009fb1f26d3aec0009fa86261d27960091b4296038f120091ab4bf7989850083c3b0dea544d0083bb977313e2d else (if i < 5 then 0x3f85640d6adb2693f824175a73464e38895c1c13dcfcd38868fcec75c3c0318cc1d8630473a318a57a73ce799f2bdfe81a97365be2bddce0f1f409d72862213cbaa865a2860266bf05bd9d24e37a0f944ad3c24e1a19bfc24e6f211fe44df7643b8211e394b66607b31da1c0b8b98eaf91da04057ed816a91a23917e1188db61a22417018e86d516b356bf497fef016b23cd687174f314f42c799d4b8a714f3223c018a80113354115464560f133447ed9dcb3dc117632375809ef611754bdc64424ba0fa25727325c7b40fa188142b3b0570de31d72ae55bd30de265feb6e8ae50c241c79d3e28b20c237ff78e5c5ad0af7bde55444e1d0af730c9a53e9a80a1862adb4d01700a17ddfc9d09f2b0938ce78c8fb19a0938530b47e5f74085216fa7ca7ceb0851a6957000ceb0772d8fcd795fbd077274061beb0ac069325162b20ffe0692cd1bb5c71f005c5201fa41ebb705c4d52eb4fd0fd05555eb07552416055517e8540bc27 else 0x63f9f03f8ebc2e163f52be1fce03795e4d0870e6b880b5e48985716bffde55223f05614d420551e3b7d56d9ac64e2557de0a5caf74e2192c783d4f8c47294a1053576464725c9a2ee90e85)))
def weight (j : Nat) := (weightPage (j/24) >>> (120*(j%24))) % 2^120

def lowerW (j : Nat) := weight j % 2^60
def upperW (j : Nat) := weight j >>> 60

def scan (j : Nat) (len : Nat) (lo hi : Nat) : Nat × Nat × Bool :=
  match len with
  | 0 => (lo,hi,true)
  | len+1 =>
    let a := edge j
    let b := edge (j+1)
    let count := piCount (j+1) - piCount j
    let lowerNext := lo + (logRatBounds a 1).1*count
    let upperNext := hi + (logRatBounds b 1).2*count
    if 500000 ≤ b && !(199*logScale*b ≤ 200*lo && 200*upperNext ≤ 201*logScale*a) then
      (lo,hi,false)
    else scan (j+1) len lowerNext upperNext

def weightOK (i : Nat) : Bool :=
  let s := scan (32*i) (min 32 (last-32*i)) (lowerW i) (upperW i)
  s == (lowerW (i+1),upperW (i+1),true)

def Checked (f : Nat → Bool) (a b : Nat) := (List.range' a (b-a)).all f = true
end A165660FinCert

namespace SmallOracleRaw
def number (i : Nat) : Nat := 30*(i/8) + ((1021784272097 : Nat) >>> (5*(i%8)))%32

def packet (i : ℕ) : ℕ := WheelTableA590.packet i

def pop (w : Nat) : Nat :=
  let a := Nat.sub w (Nat.land (Nat.shiftRight w 1) 0x5555555555555555)
  let b := Nat.add (Nat.land a 0x3333333333333333) (Nat.land (Nat.shiftRight a 2) 0x3333333333333333)
  let c := Nat.land (Nat.add b (Nat.shiftRight b 4)) 0x0f0f0f0f0f0f0f0f
  Nat.land (Nat.shiftRight (Nat.mul c 0x0101010101010101) 56) 255

def raw (j : Nat) : Nat :=
  let cell := Nat.shiftRight (packet (Nat.div j 2048)) (Nat.mul 80 (Nat.div (Nat.mod j 2048) 64))
  let count := Nat.land (Nat.shiftRight cell 64) 65535
  let mask := Nat.sub (Nat.shiftLeft 1 (Nat.mod j 64)) 1
  Nat.add count (pop (Nat.land cell mask))

def radical : Nat := 64727760444696869327356262173332069296794997878059775294531545224069262035627514157021036248727312907391583027586384787638010120014791853884159885279757108688900117388240170662109471830215312607019519181001085017860303682461265538530471552259609648478688137893546325349699378594307518434401199342207086253794155107313022934822862053013778470993217559803389936430

def quick (n : Nat) := if n≤29 then ([2,3,5,7,11,13,17,19,23,29] : List Nat).contains n else if n≤863 then n.gcd 8841761993739701954543616000000 == 1 else n.gcd radical == 1
def test (j : Nat) := raw (j+1) == raw j + (if quick (number j) then 1 else 0)
end SmallOracleRaw

namespace A165660FinCert
def tags (first : Nat) (r : Nat) : List Nat → Bool
  | [] => true
  | p::ps => decide (first ≤ p ∧ 800 < p ∧ p ≤ 21220 ∧ WheelTableA590.fast (p-1)=r) && tags first (r+1) ps

end A165660FinCert

namespace FastGroupBench
open A165660FinCert
def sumOne (x : Nat) : List Nat → Nat → Nat
 | [], _ => 0
 | p::rest,k => Nat.add (Nat.sub (WheelTableA590.fast (Nat.div x p)) k) (sumOne x rest k.succ)

def groupSum (x i : ℕ) : ℕ :=
  let ps := primeGroup i
  let first := ps.headD 0
  if x < first * first then 0 else sumOne x ps (139 + 40 * i)

def allS (x : ℕ) : ℕ := ((List.range 57).map (groupSum x)).sum

end FastGroupBench

namespace A165660FinCert
def piFastOK (j : Nat) : Bool :=
  let n := edge j
  if n≤745089 then piCount j == WheelTableA590.fast n else
    piCount j + 1 + FastGroupBench.allS n == phi j + 139
end A165660FinCert

namespace A165660FinCert

abbrev Batch (f : ℕ → Bool) (a b : ℕ) :=
  ∀ i, a ≤ i → i < b → f i = true

def checkRange (f : ℕ → Bool) (e : ℕ → ℕ) (i : ℕ) : Bool :=
  (List.range' (e i) (e (i + 1) - e i)).all f

theorem batchJoin {f : ℕ → Bool} {a m b : ℕ}
    (left : Batch f a m) (right : Batch f m b) : Batch f a b := by
  intro i lo hi
  by_cases h : i < m
  · exact left i lo h
  · exact right i (by omega) hi

private theorem findRange (e : ℕ → ℕ) (n j : ℕ) (lo : e 0 ≤ j) (hi : j < e n) :
    ∃ i < n, e i ≤ j ∧ j < e (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j < e n
    · obtain ⟨i, hin, h₁, h₂⟩ := ih h
      exact ⟨i, by omega, h₁, h₂⟩
    · exact ⟨n, by omega, by omega, hi⟩

theorem coveredByRanges {f : ℕ → Bool} {e : ℕ → ℕ} {n limit : ℕ}
    (start : e 0 = 0) (stop : e n = limit)
    (checks : Batch (checkRange f e) 0 n) : ∀ j < limit, f j = true := by
  intro j hj
  obtain ⟨i, hin, hlo, hhi⟩ := findRange e n j (by omega) (by omega)
  exact List.all_eq_true.mp (checks i (Nat.zero_le i) hin) j
    (List.mem_range'_1.mpr ⟨hlo, by omega⟩)

end A165660FinCert

namespace A165660FinCert

def pairGroupCheck (i : ℕ) : Bool :=
  (primeGroup i).all (fun p ↦ decide (800 < p ∧ p ≤ 21220) && SmallOracleRaw.quick p) &&
  tags ((primeGroup i).headD 0) (139 + 40 * i) (primeGroup i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairGroupChecked (i : ℕ) (hi : i < 57) : pairGroupCheck i = true := by
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigChain : bigPrimes.IsChain (· < ·) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigLength : bigPrimes.length = 2246 := by decide +kernel

end A165660FinCert

namespace A165660FinCert

private def oracleEnds (i : ℕ) : ℕ := (0xc20c30800c10030000bf002f800bd002f000bb002e800b9002e000b7002d800b5002d000b3002c800b1002c000af002b800ad002b000ab002a800a9002a000a70029800a50029000a30028800a100280009f00278009d00270009b00268009900260009700258009500250009300248009100240008f00238008d00230008b00228008900220008700218008500210008300208008100200007f001f8007d001f0007b001e80079001e00077001d80075001d00073001c80071001c0006f001b8006d001b0006b001a80069001a0006700198006500190006300188006100180005f00178005d00170005b00168005900160005700158005500150005300148005100140004f00138004d00130004b00128004900120004700118004500110004300108004100100003f000f8003d000f0003b000e80039000e00037000d80035000d00033000c80031000c0002f000b8002d000b0002b000a80029000a0002700098002500090002300088002100080001f00078001d00070001b00068001900060001700058001500050001300048001100040000f00038000d00030000b0002800090002000070001800050001000030000800010000000 >>> (18 * i)) % 2^18
private abbrev oracleCheck := checkRange SmallOracleRaw.test oracleEnds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch0 : Batch oracleCheck 0 24 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch24 : Batch oracleCheck 24 48 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch48 : Batch oracleCheck 48 72 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch72 : Batch oracleCheck 72 96 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch96 : Batch oracleCheck 96 120 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch120 : Batch oracleCheck 120 144 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch144 : Batch oracleCheck 144 168 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch168 : Batch oracleCheck 168 192 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oracleBatch192 : Batch oracleCheck 192 195 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

theorem oracleClosed : ∀ j < 198704, SmallOracleRaw.test j = true :=
  coveredByRanges (e := oracleEnds) (by decide +kernel) (by decide +kernel)
    (batchJoin (batchJoin (batchJoin oracleBatch0
          oracleBatch24)
        (batchJoin oracleBatch48
          oracleBatch72))
      (batchJoin (batchJoin oracleBatch96
          oracleBatch120)
        (batchJoin oracleBatch144
          (batchJoin oracleBatch168
            oracleBatch192))))

end A165660FinCert

namespace A165660FinCert

private def siftEnds (i : ℕ) : ℕ := (0xf6df6cf6bf6af69f68f67f66f65f64f63f62f61f60f5ff5ef5df5cf5bf5af59f58f57f56f55f54f53f52f51f50f4ff4ef4df4cf4bf4af49f48f47f46f45f44f43f42f41f40f3ff3ef3df3cf3bf3af39f38f37f36f35f34f33f32f31f30f2ff2ef2df2cf2bf2af29f28f27f26f25f24f23f22f21f20f1ff1ef1df1cf1bf1af19f18f17f16f15f14f13f12f11f10f0ff0ef0df0cf0bf0af09f08f07f06f05f04f03f02f01f00effefeefdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0eefeeeeedeeceebeeaee9ee8ee7ee6ee5ee4ee3ee2ee1ee0edfedeeddedcedbedaed9ed8ed7ed6ed5ed4ed3ed2ed1ed0ecfeceecdeccecbecaec9ec8ec7ec6ec5ec4ec3ec2ec1ec0ebfebeebdebcebbebaeb9eb8eb7eb6eb5eb4eb3eb2eb1eb0eafeaeeadeaceabeaaea9ea8ea7ea6ea5ea4ea3ea2ea1ea0e9fe9ee9de9ce9be9ae99e98e97e96e95e94e93e92e91e90e8fe8ee8de8ce8ae87e84e81e7ee7be78e75e72e6fe6ce69e66e63e60e5de5ae57e54e51e4ee4be48e45e42e3fe3ce39e36e33e30e2de2be29e26e23e20e1de1ae17e14e11e0ee0be08e05e02dffdfcdf9df6df3df0deddeade7de4de1ddeddbdd8dd5dd2dcfdccdc9dc6dc3dbfdb9db3dadda7da1d9bd95d8fd89d83d7dd77d71d6bd65d5fd5ad54d4ed48d42d3cd36d30d2ad24d1ed18d12d0cd06d00cfacf3ce6cd9ccccbfcb2ca5c98c8cc7fc72c65c58c4bc3ec31c23c08bedbd2bb7b9cb81b66b43b0cad5a9ea509e297490689882a7bc74e6e06726045965284ba44c3de3703022942261b814a0dc06e000 >>> (12 * i)) % 2^12
private abbrev siftCheck := checkRange sieveOK siftEnds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch0 : Batch siftCheck 0 24 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch24 : Batch siftCheck 24 48 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch48 : Batch siftCheck 48 72 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch72 : Batch siftCheck 72 96 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch96 : Batch siftCheck 96 120 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch120 : Batch siftCheck 120 144 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch144 : Batch siftCheck 144 168 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch168 : Batch siftCheck 168 192 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch192 : Batch siftCheck 192 216 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch216 : Batch siftCheck 216 240 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch240 : Batch siftCheck 240 264 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch264 : Batch siftCheck 264 288 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch288 : Batch siftCheck 288 312 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch312 : Batch siftCheck 312 336 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch336 : Batch siftCheck 336 360 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem siftBatch360 : Batch siftCheck 360 380 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

theorem siftClosed : ∀ j < 3949, sieveOK j = true :=
  coveredByRanges (e := siftEnds) (by decide +kernel) (by decide +kernel)
    (batchJoin (batchJoin (batchJoin (batchJoin siftBatch0
            siftBatch24)
          (batchJoin siftBatch48
            siftBatch72))
        (batchJoin (batchJoin siftBatch96
            siftBatch120)
          (batchJoin siftBatch144
            siftBatch168)))
      (batchJoin (batchJoin (batchJoin siftBatch192
            siftBatch216)
          (batchJoin siftBatch240
            siftBatch264))
        (batchJoin (batchJoin siftBatch288
            siftBatch312)
          (batchJoin siftBatch336
            siftBatch360))))

end A165660FinCert

namespace A165660FinCert

private def pairEnds (i : ℕ) : ℕ := (0xf6ef69f64f5ff5af55f50f4bf46f41f3cf37f32f2cf26f20f1af14f0ef08f02efcef6ef0eeaee4edeed8ed2eccec6ebfeb8eb1eaaea3e9ce95e8ee87e80e78e70e68e60e58e50e48e40e38e30e28e1fe16e0de04dfbdf2de8ddedd4dcadc0db5daad9fd94d89d7ed72d66d5ad4ed42d35d28d1bd0dcffcf0ce1cd2cc2cb2ca2c91c80c6ec5cc49c35c20c0bbf5bdebc7bafb96b7cb60b42b23b02adfabaa93a67a39a079cf98f9488f689080e74a6184e03a8270138000 >>> (12 * i)) % 2^12
private abbrev pairCheck := checkRange piFastOK pairEnds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairBatch0 : Batch pairCheck 0 24 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairBatch24 : Batch pairCheck 24 48 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairBatch48 : Batch pairCheck 48 72 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairBatch72 : Batch pairCheck 72 96 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairBatch96 : Batch pairCheck 96 120 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairBatch120 : Batch pairCheck 120 121 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

theorem pairClosed : ∀ j < 3950, piFastOK j = true :=
  coveredByRanges (e := pairEnds) (by decide +kernel) (by decide +kernel)
    (batchJoin (batchJoin pairBatch0
        (batchJoin pairBatch24
          pairBatch48))
      (batchJoin pairBatch72
        (batchJoin pairBatch96
          pairBatch120)))

end A165660FinCert

namespace A165660FinCert

private def weightEnds (i : ℕ) : ℕ := (0x7cf1c3460b14244070c14203040400 >>> (7 * i)) % 2^7
private abbrev weightCheck := checkRange weightOK weightEnds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem weightBatch0 : Batch weightCheck 0 16 := by
  intro i lo hi
  interval_cases i
  all_goals as_aux_lemma => decide +kernel

theorem weightClosed : ∀ j < 124, weightOK j = true :=
  coveredByRanges (e := weightEnds) (by decide +kernel) (by decide +kernel)
    weightBatch0

end A165660FinCert

namespace FTStrike
open Finset
/-- The first entries of a periodic mask have no gaps in units of its stride. -/
def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat)^step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat)^step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

/-- Offset from the segment start to the first multiple of p. -/
def phase (lo p : Nat) : Nat := p * ((lo+p-1)/p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo+p-1) hp
  have hdiv := Nat.mod_add_div (lo+p-1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo+p-1)/p, ?_⟩
    omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q+j, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Bit zero describes lo. Wider bit positions reserve unused bits for digit sums. -/
def progressionMask (width lo len p : Nat) : Nat :=
  pulses (width*p) (len/p+1) <<< (width * phase lo p)

lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit (Nat.mul_pos hw hp), divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    have hle' : phase lo p ≤ i := Nat.le_of_mul_le_mul_left hle hw
    have he' : width * (i-phase lo p) = width * (p*j) := by
      simpa only [Nat.mul_sub, Nat.mul_assoc] using he
    exact ⟨j, by have := Nat.eq_of_mul_eq_mul_left hw he'; omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len/p+1 := by
      have h : p*j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), j, hj, ?_⟩
    simp [Nat.mul_add, Nat.mul_assoc]

private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2^step : Nat)^len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)
def laneSum (w len : Nat) (f : Nat → Nat) : Nat :=
  ∑ i ∈ range len, f i * 2 ^ (w * i)

private lemma laneSum_lt {w len : Nat} {f : Nat → Nat} (hf : ∀ i < len, f i < 2 ^ w) :
    laneSum w len f < 2 ^ (w * len) := by
  induction len with
  | zero => simp [laneSum]
  | succ len ih =>
    unfold laneSum at ih ⊢
    rw [sum_range_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f len ≤ 2 ^ w - 1 := by have := hf len (by omega); omega
    have h3 : f len * 2 ^ (w * len) ≤ (2 ^ w - 1) * 2 ^ (w * len) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ (w * (len + 1)) = 2 ^ w * 2 ^ (w * len) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have hpos : 0 < 2 ^ w := by positivity
    have h5 : (2 ^ w - 1) * 2 ^ (w * len) + 2 ^ (w * len) = 2 ^ w * 2 ^ (w * len) := by
      have : (2 ^ w - 1) * 2 ^ (w * len) + 2 ^ (w * len) = (2 ^ w - 1 + 1) * 2 ^ (w * len) := by ring
      rw [this, Nat.sub_add_cancel hpos]
    omega

private lemma laneSum_testBit {w len : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hf : ∀ i < len, f i < 2 ^ w) (k : Nat) :
    (laneSum w len f).testBit k = (if k / w < len then (f (k / w)).testBit (k % w) else false) := by
  induction len with
  | zero => simp [laneSum]
  | succ len ih =>
    have hsplit : laneSum w (len + 1) f = (f len <<< (w * len)) ||| laneSum w len f := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (laneSum_lt (fun i hi => hf i (by omega)))]
      unfold laneSum
      rw [sum_range_succ, Nat.shiftLeft_eq, Nat.add_comm]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft, ih (fun i hi => hf i (by omega))]
    by_cases hk : k < w * len
    · have hdiv : k / w < len := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hk)
      have hnot : ¬ (w * len ≤ k) := by omega
      simp [hnot, hdiv, show k / w < len + 1 by omega]
    · by_cases hk2 : k < w * (len + 1)
      · have hdiv : k / w = len := by
          have h1 : len ≤ k / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [Nat.mul_comm]; omega)
          have h2 : k / w < len + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hk2)
          omega
        have hrem : k - w * len = k % w := by
          have := Nat.div_add_mod k w
          rw [hdiv] at this; omega
        have hge : w * len ≤ k := by omega
        have hlt1 : k / w < len + 1 := by omega
        have hnotl : ¬ (k / w < len) := by omega
        simp [hge, hdiv, hrem]
      · have hdiv : ¬ (k / w < len + 1) := by
          intro h
          have := (Nat.div_lt_iff_lt_mul hw).mp h
          rw [Nat.mul_comm] at this; omega
        have hnotl : ¬ (k / w < len) := by omega
        have hbig : w ≤ k - w * len := by rw [Nat.mul_succ] at hk2; omega
        have hzero : (f len).testBit (k - w * len) = false :=
          Nat.testBit_lt_two_pow ((hf len (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hbig))
        simp [hnotl, hdiv, hzero]

private lemma laneMask_testBit {w len : Nat} (hw : 0 < w) (k : Nat) :
    ((2 ^ w - 1) * pulses (2 * w) len).testBit k = decide (k / (2 * w) < len ∧ k % (2 * w) < w) := by
  have heq : (2 ^ w - 1) * pulses (2 * w) len = laneSum (2 * w) len (fun _ => 2 ^ w - 1) := by
    have hbase : 2 ≤ (2 : Nat) ^ (2 * w) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ 2 * w by omega)
    unfold pulses laneSum
    rw [← Nat.geomSum_eq hbase, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.pow_mul]
  rw [heq, laneSum_testBit (by omega) (fun _ _ => by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < 2 ^ w := by positivity
    omega)]
  by_cases h1 : k / (2 * w) < len
  · simp only [h1, ite_true, true_and]
    simp [Nat.testBit_two_pow_sub_one]
  · simp [h1]

private lemma swarStep {w len : Nat} (hw : 0 < w) {f : Nat → Nat}
    (hf : ∀ i < 2 * len, f i < 2 ^ w) :
    let x := laneSum w (2 * len) f
    let m := (2 ^ w - 1) * pulses (2 * w) len
    (x &&& m) + ((x >>> w) &&& m) = laneSum (2 * w) len (fun j => f (2 * j) + f (2 * j + 1)) := by
  intro x m
  have h1 : x &&& m = laneSum (2 * w) len (fun j => f (2 * j)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, laneSum_testBit hw hf, laneMask_testBit hw,
      laneSum_testBit (by omega) (fun j hj => (hf (2 * j) (by omega)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    by_cases hlen : k / (2 * w) < len
    · by_cases hrem : k % (2 * w) < w
      · have hmul2 : 2 * w * (k / (2 * w)) = w * (2 * (k / (2 * w))) := by ring
        have hq : k = w * (2 * (k / (2 * w))) + k % (2 * w) := by
          have := Nat.div_add_mod k (2 * w); omega
        have hd : k / w = 2 * (k / (2 * w)) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrem, add_zero]
        have hr : k % w = k % (2 * w) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        simp [hlen, hrem, hd, hr, show 2 * (k / (2 * w)) < 2 * len by omega]
      · have hbig : (f (2 * (k / (2 * w)))).testBit (k % (2 * w)) = false :=
          Nat.testBit_lt_two_pow ((hf (2 * (k / (2 * w))) (by omega)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlen, hrem, hbig]
    · simp [hlen]
  have h2 : (x >>> w) &&& m = laneSum (2 * w) len (fun j => f (2 * j + 1)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, laneSum_testBit hw hf, laneMask_testBit hw,
      laneSum_testBit (by omega) (fun j hj => (hf (2 * j + 1) (by omega)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    by_cases hlen : k / (2 * w) < len
    · by_cases hrem : k % (2 * w) < w
      · have hmul2 : 2 * w * (k / (2 * w)) = w * (2 * (k / (2 * w))) := by ring
        have hq : w + k = w * (2 * (k / (2 * w)) + 1) + k % (2 * w) := by
          have := Nat.div_add_mod k (2 * w)
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hd : (w + k) / w = 2 * (k / (2 * w)) + 1 := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrem, add_zero]
        have hr : (w + k) % w = k % (2 * w) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        simp [hlen, hrem, hd, hr, show 2 * (k / (2 * w)) + 1 < 2 * len by omega]
      · have hbig : (f (2 * (k / (2 * w)) + 1)).testBit (k % (2 * w)) = false :=
          Nat.testBit_lt_two_pow ((hf (2 * (k / (2 * w)) + 1) (by omega)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlen, hrem, hbig]
    · simp [hlen]
  rw [h1, h2]
  unfold laneSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => by ring

private lemma laneSum_mod_eq (len : Nat) (f : Nat → Nat) :
    laneSum 16 len f ≡ ∑ i ∈ range len, f i [MOD 65535] := by
  have hm : (2 ^ 16 : Nat) ≡ 1 [MOD 65535] := by decide
  induction len with
  | zero => simp [laneSum, Nat.ModEq]
  | succ len ih =>
    unfold laneSum at ih ⊢
    rw [sum_range_succ, sum_range_succ]
    apply ih.add
    rw [Nat.pow_mul]
    simpa using (Nat.ModEq.refl (f len)).mul (hm.pow len)

private lemma laneSum_mod {len : Nat} {f : Nat → Nat}
    (hsum : ∑ i ∈ range len, f i < 65535) :
    laneSum 16 len f % 65535 = ∑ i ∈ range len, f i := by
  have hrel := laneSum_mod_eq len f
  unfold Nat.ModEq at hrel
  exact hrel.trans (Nat.mod_eq_of_lt hsum)

private lemma eq_laneSum_one {len word : Nat} (hword : word < 2 ^ len) :
    word = laneSum 1 len (fun i => (word.testBit i).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [laneSum_testBit (by decide : 0 < 1) (fun i _ => by cases word.testBit i <;> decide)]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hk : k < len
  · simp only [hk, ite_true]
    cases h : word.testBit k <;> decide
  · simp only [hk, ite_false]
    exact Nat.testBit_lt_two_pow (hword.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

/-- SWAR popcount of a `(16 * m)`-bit mask (`16 * m < 65535`). -/
def swarPop (m w : Nat) : Nat :=
  let m1 := pulses 2 (8 * m)
  let m2 := 3 * pulses 4 (4 * m)
  let m4 := 15 * pulses 8 (2 * m)
  let m8 := 255 * pulses 16 m
  let w1 := (w &&& m1) + ((w >>> 1) &&& m1)
  let w2 := (w1 &&& m2) + ((w1 >>> 2) &&& m2)
  let w3 := (w2 &&& m4) + ((w2 >>> 4) &&& m4)
  let w4 := (w3 &&& m8) + ((w3 >>> 8) &&& m8)
  w4 % 65535

theorem swarPop_eq {m w : Nat} (hm : 16 * m < 65535) (hw : w < 2 ^ (16 * m)) :
    swarPop m w = ∑ i ∈ range (16 * m), (w.testBit i).toNat := by
  unfold swarPop
  let f0 : Nat → Nat := fun i => (w.testBit i).toNat
  let f1 : Nat → Nat := fun j => f0 (2 * j) + f0 (2 * j + 1)
  let f2 : Nat → Nat := fun j => f1 (2 * j) + f1 (2 * j + 1)
  let f3 : Nat → Nat := fun j => f2 (2 * j) + f2 (2 * j + 1)
  let f4 : Nat → Nat := fun j => f3 (2 * j) + f3 (2 * j + 1)
  have hf0 : ∀ i < 2 * (8 * m), f0 i < 2 ^ 1 := fun i _ => by
    dsimp [f0]; cases w.testBit i <;> decide
  have hf1 : ∀ i < 2 * (4 * m), f1 i < 2 ^ 2 := fun i hi => by
    dsimp [f1]; have := hf0 (2 * i) (by omega); have := hf0 (2 * i + 1) (by omega); omega
  have hf2 : ∀ i < 2 * (2 * m), f2 i < 2 ^ 4 := fun i hi => by
    dsimp [f2]; have := hf1 (2 * i) (by omega); have := hf1 (2 * i + 1) (by omega); omega
  have hf3 : ∀ i < 2 * m, f3 i < 2 ^ 8 := fun i hi => by
    dsimp [f3]; have := hf2 (2 * i) (by omega); have := hf2 (2 * i + 1) (by omega); omega
  have hw0 : w = laneSum 1 (2 * (8 * m)) f0 := by
    simpa [show 2 * (8 * m) = 16 * m by omega] using eq_laneSum_one hw
  have hs1 := swarStep (w := 1) (len := 8 * m) (by decide) hf0
  have hs2 := swarStep (w := 2) (len := 4 * m) (by decide) hf1
  have hs3 := swarStep (w := 4) (len := 2 * m) (by decide) hf2
  have hs4 := swarStep (w := 8) (len := m) (by decide) hf3
  dsimp only at hs1 hs2 hs3 hs4
  have hsum_pair : ∀ (g : Nat → Nat) (n : Nat),
      ∑ j ∈ range n, (g (2 * j) + g (2 * j + 1)) = ∑ i ∈ range (2 * n), g i := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        sum_range_succ, sum_range_succ, Nat.add_assoc]
  have hsum_eq : ∑ j ∈ range m, f4 j = ∑ i ∈ range (16 * m), f0 i := by
    calc ∑ j ∈ range m, f4 j
        = ∑ j ∈ range (2 * m), f3 j := hsum_pair f3 m
      _ = ∑ j ∈ range (2 * (2 * m)), f2 j := hsum_pair f2 (2 * m)
      _ = ∑ j ∈ range (2 * (4 * m)), f1 j := by
          simpa [show 2 * (2 * m) = 4 * m by omega] using hsum_pair f1 (4 * m)
      _ = ∑ i ∈ range (16 * m), f0 i := by
          simpa [show 2 * (4 * m) = 8 * m by omega, show 2 * (8 * m) = 16 * m by omega]
            using hsum_pair f0 (8 * m)
  have hsum_lt : ∑ j ∈ range m, f4 j < 65535 := by
    rw [hsum_eq]
    have hle : ∑ i ∈ range (16 * m), f0 i ≤ 16 * m := by
      calc _ ≤ ∑ _i ∈ range (16 * m), 1 := sum_le_sum fun i _ => by
            dsimp [f0]; cases w.testBit i <;> decide
        _ = 16 * m := by simp
    omega
  conv_lhs => rw [hw0]
  have hm1 : pulses 2 (8 * m) = (2 ^ 1 - 1) * pulses (2 * 1) (8 * m) := by simp
  have hm2 : 3 * pulses 4 (4 * m) = (2 ^ 2 - 1) * pulses (2 * 2) (4 * m) := by norm_num
  have hm4 : 15 * pulses 8 (2 * m) = (2 ^ 4 - 1) * pulses (2 * 4) (2 * m) := by norm_num
  have hm8 : 255 * pulses 16 m = (2 ^ 8 - 1) * pulses (2 * 8) m := by norm_num
  dsimp only
  rw [hm1, hs1]
  have h2eq : laneSum (2 * 1) (8 * m) f1 = laneSum 2 (2 * (4 * m)) f1 := by
    simp [show 8 * m = 2 * (4 * m) by omega]
  rw [h2eq, hm2, hs2]
  have h4eq : laneSum (2 * 2) (4 * m) f2 = laneSum 4 (2 * (2 * m)) f2 := by
    simp [show 4 * m = 2 * (2 * m) by omega]
  rw [h4eq, hm4, hs3]
  have h8eq : laneSum (2 * 4) (2 * m) f3 = laneSum 8 (2 * m) f3 := by simp
  rw [h8eq, hm8, hs4]
  have h16eq : laneSum (2 * 8) m f4 = laneSum 16 m f4 := by simp
  rw [h16eq, laneSum_mod hsum_lt, hsum_eq]
end FTStrike

namespace A165660FinCert
open Finset

theorem psPos {p : Nat} (hp : p ∈ primes) : 0<p := by
  have : primes.all (fun q => decide (0<q)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp this p hp)

def survives (n : Nat) := primes.all (fun p => decide (¬p ∣ n))
def countLen (b n : Nat) := ∑ i ∈ range n, (survives (b+i)).toNat

theorem bitHits {p : Nat} (hp : 0 < p) (b i : Nat) (hi : i<width) :
    ((pattern p) <<< phase b p).testBit i = true ↔ p∣b+i := by
  have h := FTStrike.progression_bit (width:=1) (by decide) hp b width i hi
  simpa [FTStrike.progressionMask, FTStrike.pulses, pattern, pulses, phase, FTStrike.phase,Nat.pow_mul] using h

theorem bitsFold (ps : List Nat) (hp : ∀ p ∈ ps, 0<p) (b i acc : Nat) (hi : i<width) :
    ((ps.foldl (fun v p => v ||| (pattern p <<< phase b p)) acc).testBit i = true) ↔
      acc.testBit i = true ∨ ∃ p ∈ ps, p∣b+i := by
  induction ps generalizing acc with
  | nil => simp
  | cons p qs ih =>
    rw [List.foldl_cons,ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)),Nat.testBit_or,Bool.or_eq_true,
      bitHits (hp p List.mem_cons_self) b i hi]
    simp [or_assoc]

end A165660FinCert

namespace A165660FinCert
open Finset
theorem sieveBit (b i : Nat) (hi : i < width) : (sieve b).testBit i = survives (b+i) := by
  apply Bool.eq_iff_iff.mpr
  have hf := bitsFold primes (fun _ h => psPos h) b i 0 hi
  simp [sieve, survives,Nat.testBit_xor,Nat.testBit_mod_two_pow,hi,Bool.eq_false_iff,hf]

theorem sieveSmall (b : Nat) : sieve b < 2^width := by
  apply Nat.xor_lt_two_pow
  · have := Nat.two_pow_pos width; omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

end A165660FinCert

namespace A165660FinCert
open Finset
theorem popCorrect {w : Nat} (hw : w < 2^width) :
    pop w = ∑ i ∈ range width, (w.testBit i).toNat := by
  have wid : 16 * 1024 = width := by decide
  have hw' : w < 2^(16 * 1024) := by rwa [wid]
  have h := FTStrike.swarPop_eq (m:=1024) (w:=w) (by decide) hw'
  rw [wid] at h
  have eq (s n : ℕ) : FTStrike.pulses s n = pulses s n := by
    simp only [FTStrike.pulses,pulses,Nat.pow_mul]
  have m1 : FTStrike.pulses 2 (8*1024) = pulses 2 8192 := eq ..
  have m2 : FTStrike.pulses 4 (4*1024) = pulses 4 4096 := eq ..
  have m4 : FTStrike.pulses 8 (2*1024) = pulses 8 2048 := eq ..
  have m8 : FTStrike.pulses 16 1024 = pulses 16 1024 := eq ..
  rw [FTStrike.swarPop,m1,m2,m4,m8] at h
  exact h

end A165660FinCert

namespace A165660FinCert
open Finset
theorem fullCount (b : Nat) : pop (sieve b) = countLen b width := by
  rw [popCorrect (sieveSmall b),countLen]
  exact sum_congr rfl fun i hi => congrArg Bool.toNat (sieveBit b i (mem_range.mp hi))

theorem partCount (b n : Nat) (hn : n ≤ width) : pop (sieve b % 2^n) = countLen b n := by
  have hlt := lt_of_lt_of_le (Nat.mod_lt (sieve b) (Nat.two_pow_pos n)) (Nat.pow_le_pow_right (by decide : 0<2) hn)
  rw [popCorrect hlt,countLen]
  have small : (range width).filter (· < n) = range n := by ext k; simp; omega
  calc
    _ = ∑ i ∈ range width, if i<n then (survives (b+i)).toNat else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases h : i<n <;> simp [Nat.testBit_mod_two_pow,h,sieveBit b i (mem_range.mp hi)]
    _ = _ := by rw [←sum_filter,small]

theorem countSplit (b u v : Nat) : countLen b (u+v) = countLen b u + countLen (b+u) v := by
  simp [countLen,sum_range_add,Nat.add_assoc]

end A165660FinCert

namespace A165660FinCert
open Finset
theorem fullBlocks (b k : Nat) :
    ((List.range k).map (fun j => pop (sieve (b+j*width)))).sum = countLen b (k*width) := by
  induction k with
  | zero => simp [countLen]
  | succ k ih =>
    have A := congrArg (fun n : Nat => n + pop (sieve (b+k*width))) ih
    have B := congrArg (fun n : Nat => countLen b (k*width) + n) (fullCount (b+k*width))
    have C := (A.trans B).trans (countSplit b (k*width) width).symm
    simpa only [List.range_succ, List.map_append, List.sum_append, List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,Nat.succ_mul] using C
end A165660FinCert

namespace A165660FinCert
open Finset
theorem segment_sound (b n : Nat) : segment b n = countLen b n := by
  rw [segment,fullBlocks]
  have de : n/width*width+n%width = n := by simpa only [Nat.mul_comm width (n/width)] using Nat.div_add_mod n width
  split_ifs with h
  · simpa [h] using congrArg (countLen b) de
  · rw [partCount _ _ (Nat.mod_lt n (by decide : 0<width)).le,←countSplit,de]

end A165660FinCert

namespace A165660Meissel
open Finset

/-- Meissel decomposition from Physbuzz and VestigeClub, OMA A247824. -/
lemma meissel {x y z : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card +
      (Nat.primesLE y).card = 1 + (Nat.primesLE x).card +
      ∑ p ∈ (Nat.primesLE z).filter (y < ·), ((Nat.primesLE (x/p)).filter (p ≤ ·)).card := by
  classical
  let R := (Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)
  let T := R.filter (fun n => n ≠ 1 ∧ ¬n.Prime)
  let B := (Nat.primesLE z).filter (y < ·)
  let Q (p : ℕ) := (Nat.primesLE (x/p)).filter (p ≤ ·)
  have memR (n) : n ∈ R ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ Nat.primesLE y, ¬ p ∣ n := by simp [R]
  have memT (n) : n ∈ T ↔ n ∈ R ∧ n ≠ 1 ∧ ¬n.Prime := by simp [T]
  have memB (p) : p ∈ B ↔ (p ≤ z ∧ p.Prime) ∧ y < p := by simp [B, Nat.mem_primesLE]
  have memQ (p q) : q ∈ Q p ↔ (q ≤ x/p ∧ q.Prime) ∧ p ≤ q := by simp [Q, Nat.mem_primesLE]
  have least {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≤ q) : (p*q).minFac = p := by
    have hn : p*q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
    have hm := Nat.minFac_prime hn
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
    rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with a | b
    · exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp a).symm.le
    · exact pq.trans_eq ((Nat.prime_dvd_prime_iff_eq hm hq).mp b).symm
  have pair : (B.sigma Q).card = T.card := by
    apply card_bij (fun a _ => a.1 * a.2)
    · intro ⟨p,q⟩ h
      obtain ⟨hb,hq⟩ := mem_sigma.mp h
      obtain ⟨⟨_,pp⟩,yp⟩ := (memB p).mp hb
      obtain ⟨⟨ub,qp⟩,ord⟩ := (memQ p q).mp hq
      have pos := Nat.mul_pos pp.pos qp.pos
      have bound : p*q ≤ x := by simpa [mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp ub
      apply (memT _).mpr
      refine ⟨(memR _).mpr ⟨⟨pos,bound⟩, ?_⟩, ?_, ?_⟩
      · intro r hr hd
        obtain ⟨ry,rp⟩ := Nat.mem_primesLE.mp hr
        rcases rp.dvd_mul.mp hd with a | b
        · have := (Nat.prime_dvd_prime_iff_eq rp pp).mp a; omega
        · have := (Nat.prime_dvd_prime_iff_eq rp qp).mp b; omega
      · have := pp.two_le; have := qp.two_le; dsimp; nlinarith
      · intro prime
        have := (Nat.prime_dvd_prime_iff_eq pp prime).mp (dvd_mul_right p q)
        have := pp.two_le; have := qp.two_le; dsimp at *; nlinarith
    · intro ⟨p,q⟩ ha ⟨r,s⟩ hb eq
      obtain ⟨ha,hq⟩ := mem_sigma.mp ha
      obtain ⟨hb,hs⟩ := mem_sigma.mp hb
      obtain ⟨⟨_,pp⟩,_⟩ := (memB p).mp ha
      obtain ⟨⟨_,rp⟩,_⟩ := (memB r).mp hb
      obtain ⟨⟨_,qp⟩,a⟩ := (memQ p q).mp hq
      obtain ⟨⟨_,sp⟩,b⟩ := (memQ r s).mp hs
      change p*q=r*s at eq
      have same := (least pp qp a).symm.trans ((congrArg Nat.minFac eq).trans (least rp sp b))
      subst r
      obtain rfl := Nat.eq_of_mul_eq_mul_left pp.pos eq
      rfl
    · intro n hn
      obtain ⟨hr,ne,np⟩ := (memT n).mp hn
      obtain ⟨⟨pos,bound⟩,rough⟩ := (memR n).mp hr
      let p := n.minFac
      let q := n / p
      have pp : p.Prime := Nat.minFac_prime ne
      have product : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have ord : p ≤ q := Nat.minFac_le_div pos np
      have yp : y < p := by
        by_contra! h
        exact rough _ (Nat.mem_primesLE.mpr ⟨h,pp⟩) (Nat.minFac_dvd n)
      have qp : q.Prime := by
        by_contra hq
        have qpos : 0 < q := pp.pos.trans_le ord
        have qq := Nat.minFac_sq_le_self qpos hq
        have qne : q ≠ 1 := by have := pp.two_le; omega
        have rprime := Nat.minFac_prime qne
        have yr : y < q.minFac := by
          by_contra! h
          apply rough _ (Nat.mem_primesLE.mpr ⟨h,rprime⟩)
          rw [← product]
          exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) _
        have b := Nat.mul_le_mul (show y+1 ≤ p by omega)
          (le_trans (Nat.pow_le_pow_left (show y+1 ≤ q.minFac by omega) 2) qq)
        nlinarith only [product,b,bound,cube]
      have pz : p ≤ z := by
        by_contra! h
        have a := Nat.mul_le_mul (show z+1≤p by omega) (show z+1≤q by omega)
        nlinarith only [product,a,sq,bound]
      refine ⟨⟨p,q⟩, mem_sigma.mpr ⟨(memB _).mpr ⟨⟨pz,pp⟩,yp⟩,
        (memQ _ _).mpr ⟨⟨(Nat.le_div_iff_mul_le pp.pos).mpr ?_,qp⟩,ord⟩⟩, product⟩
      simpa [mul_comm,product] using (product.le.trans bound)
  have primepart : R.filter Nat.Prime = (Nat.primesLE x).filter (fun n => ¬ n ≤ y) := by
    ext n
    simp only [mem_filter,memR,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,ub⟩,r⟩,np⟩
      exact ⟨⟨ub,np⟩,fun h => r n ⟨h,np⟩ (dvd_refl n)⟩
    · rintro ⟨⟨ub,np⟩,gt⟩
      refine ⟨⟨⟨np.one_le,ub⟩,fun p hp hd => ?_⟩, np⟩
      exact gt (((Nat.prime_dvd_prime_iff_eq hp.2 np).mp hd) ▸ hp.1)
  have low : (Nat.primesLE x).filter (· ≤ y) = Nat.primesLE y := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hy,h.2⟩,h.1⟩⟩
  have other : R.filter (fun n => ¬n.Prime) = insert 1 T := by
    ext n
    simp only [mem_filter,mem_insert,memT]
    constructor
    · rintro ⟨hr,hp⟩; by_cases h : n=1
      · exact Or.inl h
      · exact Or.inr ⟨hr,h,hp⟩
    · rintro (rfl | ⟨hr,_,hp⟩)
      · exact ⟨(memR _).mpr ⟨⟨le_rfl,hx⟩,fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one⟩,Nat.not_prime_one⟩
      · exact ⟨hr,hp⟩
  have one : 1 ∉ T := fun h => ((memT 1).mp h).2.1 rfl
  have v := card_filter_add_card_filter_not (s:=R) Nat.Prime
  have w := card_filter_add_card_filter_not (s:=Nat.primesLE x) (· ≤ y)
  rw [primepart,other,card_insert_of_notMem one] at v
  rw [low] at w
  rw [card_sigma] at pair
  change R.card + _ = 1 + _ + ∑ p ∈ B, (Q p).card
  omega

/-- Interval subtraction evaluates each row of the semiprime count using only ordinary prime counts. -/
lemma prime_row {p t : ℕ} (pos : 0 < p) (le : p ≤ t) :
    ((Nat.primesLE t).filter (p ≤ ·)).card = Nat.primeCounting t - Nat.primeCounting (p-1) := by
  have eq : (Nat.primesLE t).filter (fun n => ¬p ≤ n) = Nat.primesLE (p-1) := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,pr⟩,lt⟩; exact ⟨by omega,pr⟩
    · rintro ⟨ub,pr⟩; exact ⟨⟨by omega,pr⟩,by omega⟩
  have h := card_filter_add_card_filter_not (s:=Nat.primesLE t) (p ≤ ·)
  rw [eq, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
  omega

def rough (x : ℕ) := ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE 800, ¬p ∣ n)).card

def pairTerm (tab : ℕ → ℕ) (x p : ℕ) := tab (x/p) - tab (p-1)

private lemma row_all {p n : ℕ} (hp : 0 < p) :
    ((Nat.primesLE n).filter (p ≤ ·)).card = Nat.primeCounting n - Nat.primeCounting (p-1) := by
  by_cases h : p ≤ n
  · exact prime_row hp h
  · have no : (Nat.primesLE n).filter (p ≤ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact h ((mem_filter.mp hq).2.trans (Nat.le_of_mem_primesLE (mem_filter.mp hq).1))
    have c := Nat.monotone_primeCounting (by omega : n ≤ p-1)
    rw [no,card_empty,Nat.sub_eq_zero_of_le c]

/-- A fixed cutoff for the entire finite band. Only prime counts below 745090 occur in the correction. -/
theorem primeCount_of_rough (tab : ℕ → ℕ) (htab : ∀ n ≤ 745089, tab n=Nat.primeCounting n)
    {x : ℕ} (hx : 800 ≤ x) (hh : x ≤ 450232320)
    {big : List ℕ} (hn : big.Nodup) (he : big.toFinset = (Nat.primesLE 21220).filter (800 < ·)) :
    Nat.primeCounting x = rough x + tab 800 - 1 - (big.map (pairTerm tab x)).sum := by
  have m := meissel (x:=x) (y:=800) (z:=21220) (by omega) hx (by omega) (by omega)
  have R {p : ℕ} (mem : p ∈ (Nat.primesLE 21220).filter (800 < ·)) :
      ((Nat.primesLE (x/p)).filter (p ≤ ·)).card = pairTerm tab x p := by
    obtain ⟨pm,hp⟩ := mem_filter.mp mem
    have pl := Nat.le_of_mem_primesLE pm
    have div : x/p ≤ 745089 := by
      have h := Nat.div_le_div_left (by omega : 801 ≤ p) (by decide : 0<801) (a:=x)
      have g : x/801 ≤ 450232320/801 := Nat.div_le_div_right hh
      omega
    rw [row_all (by omega),pairTerm,htab _ div,htab _ (by omega)]
  rw [sum_congr rfl (fun p hp => R hp),←he,List.sum_toFinset _ hn,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      ←htab 800 (by decide)] at m
  change rough x + tab 800 = 1+Nat.primeCounting x + (big.map (pairTerm tab x)).sum at m
  omega

end A165660Meissel

namespace A165660FinCert
open A165660Meissel Finset

abbrev FactorListOk := primes.toFinset = Nat.primesLE 800

theorem isRough (hps : FactorListOk) (n : Nat) : survives n=true ↔ ∀ p∈Nat.primesLE 800, ¬p∣n := by
  simp [survives,←hps]

end A165660FinCert

namespace A165660FinCert
open A165660Meissel Finset
theorem rough_range (hps : FactorListOk) (n : Nat) : rough n = countLen 1 n := by
  unfold rough countLen
  rw [Finset.card_filter]
  symm
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi
    simp at hi ⊢; omega
  · intro i hi j hj e; omega
  · intro q hq
    obtain ⟨o,t⟩ := mem_Icc.mp hq
    exact ⟨q-1,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [Nat.add_comm 1 i]
    by_cases h : ∀ p∈Nat.primesLE 800, ¬p∣i+1
    · simp [(isRough hps _).mpr h]
      exact h
    · have b : survives (i+1)=false := Bool.eq_false_iff.mpr (mt (isRough hps _).mp h)
      simp [b,h]

end A165660FinCert

namespace A165660FinCert
open A165660Meissel Finset
theorem rough_delta (hps : FactorListOk) {a b : Nat} (ab : a ≤ b) : rough b = rough a + segment (a+1) (b-a) := by
  rw [rough_range hps b,rough_range hps a,segment_sound]
  have split (u v : Nat) : countLen 1 (u+v) = countLen 1 u + countLen (1+u) v := by
    simp [countLen,Finset.sum_range_add,Nat.add_assoc]
  simpa [Nat.add_sub_of_le ab,Nat.add_comm 1 a] using split a (b-a)

end A165660FinCert

namespace A165660FinCert
open A165660Meissel Finset
theorem rough_correct (hps : FactorListOk) (edges : ∀ j<last, edge j≤edge (j+1)) (cells : ∀ j<last, sieveOK j=true) :
    ∀ j ≤ last, phi j = rough (edge j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [rough_range hps]
    decide +kernel
  | succ k ih =>
    intro hk
    have ok := beq_iff_eq.mp (cells k (by omega))
    change phi (k+1) = phi k + segment (edge k + 1) (edge (k+1)-edge k) at ok
    calc
      _ = phi k + segment (edge k+1) (edge (k+1)-edge k) := ok
      _ = rough (edge k) + segment (edge k+1) (edge (k+1)-edge k) :=
        congrArg (fun v => v + segment (edge k+1) (edge (k+1)-edge k)) (ih (by omega))
      _ = _ := (rough_delta hps (edges k (by omega))).symm
end A165660FinCert

/-! A247824 π table proof @VestigeClub, OMA, based on the 30-wheel. -/
namespace HonestPi

open WheelTableA590 (index)
open SmallOracleRaw (number raw)

theorem shift_index (q r : ℕ) : index (30*q+r) = 8*q+index r := by
  unfold index
  rw [Nat.mul_add_div (by decide : 0<30),Nat.mul_add_mod]
  omega

theorem shift_number (q j : ℕ) : number (8*q+j) = 30*q+number j := by
  unfold number
  rw [Nat.mul_add_div (by decide : 0<8),Nat.mul_add_mod]
  omega

theorem wheel_step (n : ℕ) :
    (index (n+1) = index n ∧ (2 ∣ n+1 ∨ 3 ∣ n+1 ∨ 5 ∣ n+1)) ∨
    (index (n+1) = index n+1 ∧ number (index n) = n+1) := by
  have tab : ∀ r : Fin 30,
      (index (r.1+1) = index r.1 ∧ (2 ∣ r.1+1 ∨ 3 ∣ r.1+1 ∨ 5 ∣ r.1+1)) ∨
      (index (r.1+1) = index r.1+1 ∧ number (index r.1) = r.1+1) := by decide +kernel
  let q := n/30
  let r := n%30
  have split : n = 30*q+r := (Nat.div_add_mod n 30).symm
  have next : n+1 = 30*q+(r+1) := by omega
  rcases tab ⟨r,Nat.mod_lt _ (by decide)⟩ with ⟨eq,hd⟩ | ⟨eq,hn⟩
  · left
    constructor
    · rw [next,split,shift_index,shift_index,eq]
    · rw [next]
      rcases hd with h|h|h
      · exact Or.inl (dvd_add (dvd_mul_of_dvd_left (by decide : 2 ∣ 30) q) h)
      · exact Or.inr (Or.inl (dvd_add (dvd_mul_of_dvd_left (by decide : 3 ∣ 30) q) h))
      · exact Or.inr (Or.inr (dvd_add (dvd_mul_of_dvd_left (by decide : 5 ∣ 30) q) h))
  · change index (r+1) = index r+1 at eq
    change number (index r) = r+1 at hn
    right
    constructor
    · rw [next,split,shift_index,shift_index,eq]
      omega
    · rw [next,split,shift_index,shift_number,hn]

theorem skips_composite {n : ℕ} (large : 5 < n) (d : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n) : ¬ n.Prime := by
  intro h
  rcases d with hd|hd|hd
  all_goals rcases (Nat.dvd_prime h).mp hd with e|e <;> omega

theorem index_bound {n b : ℕ} (h : n ≤ b) : index n < 8*(b/30+2) := by
  have t : ∀ r : Fin 30, ((703383147439395582067753010374709520 : ℕ) >>> (4*r.val))%16 ≤ 8 := by decide +kernel
  have a := t ⟨n%30,Nat.mod_lt _ (by decide)⟩
  change ((703383147439395582067753010374709520 : ℕ) >>> (4*(n%30)))%16 ≤ 8 at a
  have d : n/30 ≤ b/30 := Nat.div_le_div_right h
  unfold index
  omega

def small (n : ℕ) : ℕ := if 5≤n then 3 else if 3≤n then 2 else if 2≤n then 1 else 0

def fast (n : ℕ) : ℕ := raw (index n) + small n

def radical : ℕ := 64727760444696869327356262173332069296794997878059775294531545224069262035627514157021036248727312907391583027586384787638010120014791853884159885279757108688900117388240170662109471830215312607019519181001085017860303682461265538530471552259609648478688137893546325349699378594307518434401199342207086253794155107313022934822862053013778470993217559803389936430

def light (n : ℕ) : Bool :=
  if n≤29 then decide n.Prime else n.gcd 8841761993739701954543616000000 == 1

theorem light_ok {n : ℕ} (hn : n≤863) : light n=true ↔ n.Prime := by
  unfold light
  split_ifs with small
  · simp
  · have fac : Nat.factorial 29 = 8841761993739701954543616000000 := by decide +kernel
    rw [←fac,beq_iff_eq]
    constructor
    · intro cop
      by_contra no
      have prime := Nat.minFac_prime (n:=n) (by omega)
      have sq := Nat.minFac_sq_le_self (n:=n) (by omega) no
      have cut : n.minFac ≤ 29 := by
        by_contra! high
        have ge := Nat.mul_le_mul high high
        rw [pow_two] at sq
        omega
      have d := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) cut)
      rw [cop] at d
      exact prime.not_dvd_one d
    · intro prime
      exact prime.coprime_factorial_of_lt (by omega)

def quick (n : ℕ) : Bool := if n≤863 then light n else n.gcd radical == 1

def smallCheck (p : ℕ) := decide (p≤1) || !(p.gcd radical == 1)
def smallValid (lo count : ℕ) : Prop := (List.range' lo count).all smallCheck = true
theorem joinSmall {lo a b : ℕ} (h : smallValid lo a) (k : smallValid (lo+a) b) :
    smallValid lo (a+b) := by
  unfold smallValid at *
  rw [← List.range'_append_1,List.all_append,h,k]
  rfl

theorem sp0 : smallValid 0 54 := by unfold smallValid; decide +kernel

theorem sp54 : smallValid 54 54 := by unfold smallValid; decide +kernel

theorem sp108 : smallValid 108 54 := by unfold smallValid; decide +kernel

theorem sp162 : smallValid 162 54 := by unfold smallValid; decide +kernel

theorem sp216 : smallValid 216 54 := by unfold smallValid; decide +kernel

theorem sp270 : smallValid 270 54 := by unfold smallValid; decide +kernel

theorem sp324 : smallValid 324 54 := by unfold smallValid; decide +kernel

theorem sp378 : smallValid 378 54 := by unfold smallValid; decide +kernel

theorem sp432 : smallValid 432 54 := by unfold smallValid; decide +kernel

theorem sp486 : smallValid 486 54 := by unfold smallValid; decide +kernel

theorem sp540 : smallValid 540 54 := by unfold smallValid; decide +kernel

theorem sp594 : smallValid 594 54 := by unfold smallValid; decide +kernel

theorem sp648 : smallValid 648 54 := by unfold smallValid; decide +kernel

theorem sp702 : smallValid 702 54 := by unfold smallValid; decide +kernel

theorem sp756 : smallValid 756 54 := by unfold smallValid; decide +kernel

theorem sp810 : smallValid 810 54 := by unfold smallValid; decide +kernel

theorem smallPrimeDvd (p : ℕ) (bound : p≤863) (hp : p.Prime) : p ∣ radical := by
  have all : smallValid 0 864 := (joinSmall (lo:=0) (a:=432) (b:=432) (joinSmall (lo:=0) (a:=216) (b:=216) (joinSmall (lo:=0) (a:=108) (b:=108) (joinSmall (lo:=0) (a:=54) (b:=54) sp0 sp54) (joinSmall (lo:=108) (a:=54) (b:=54) sp108 sp162)) (joinSmall (lo:=216) (a:=108) (b:=108) (joinSmall (lo:=216) (a:=54) (b:=54) sp216 sp270) (joinSmall (lo:=324) (a:=54) (b:=54) sp324 sp378))) (joinSmall (lo:=432) (a:=216) (b:=216) (joinSmall (lo:=432) (a:=108) (b:=108) (joinSmall (lo:=432) (a:=54) (b:=54) sp432 sp486) (joinSmall (lo:=540) (a:=54) (b:=54) sp540 sp594)) (joinSmall (lo:=648) (a:=108) (b:=108) (joinSmall (lo:=648) (a:=54) (b:=54) sp648 sp702) (joinSmall (lo:=756) (a:=54) (b:=54) sp756 sp810))))
  have good : (List.range 864).all smallCheck=true := by rw [List.range_eq_range'];exact all
  have h := List.all_eq_true.mp good p (List.mem_range.mpr (by omega))
  have hn : ¬ p≤1 := by have := hp.two_le; omega
  have ne : p.gcd radical ≠ 1 := by simpa [smallCheck,hn] using h
  have eq : p.gcd radical = p := ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p radical)).resolve_left ne
  simpa only [eq] using Nat.gcd_dvd_right p radical
set_option maxRecDepth 16000 in
theorem quick_ok {n : ℕ} (hn : n ≤ 745089) : quick n=true ↔ n.Prime := by
  unfold quick
  split_ifs with hs
  · exact light_ok hs
  · have hm : radical ∣ Nat.factorial 863 := by decide +kernel
    rw [beq_iff_eq]
    constructor
    · intro eq
      by_contra hnp
      have hpr := Nat.minFac_prime (n:=n) (by omega)
      have hsq := Nat.minFac_sq_le_self (n:=n) (by omega) hnp
      have hfac : n.minFac ≤ 863 := by
        by_contra! hi
        have hb := Nat.mul_le_mul hi hi
        rw [pow_two] at hsq
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (smallPrimeDvd n.minFac hfac hpr)
      rw [eq] at hd
      exact hpr.not_dvd_one hd
    · intro hp
      exact Nat.Coprime.of_dvd_right hm (hp.coprime_factorial_of_lt (by omega))

def step (j : ℕ) : Bool := raw (j+1) == raw j + (if quick (number j) then 1 else 0)

def covered (lo hi : ℕ) : Prop :=
  ∀ j, lo≤j → j<hi → step j=true

end HonestPi

namespace HonestPi
open WheelTableA590 (index)
open SmallOracleRaw (number raw)

lemma rawQuickAgree {n : Nat} : SmallOracleRaw.quick n = quick n := by
  by_cases hn : 29<n
  · unfold SmallOracleRaw.quick quick light
    by_cases h : n≤863 <;> simp [h,not_le_of_gt hn,radical,SmallOracleRaw.radical]
  · interval_cases n <;> decide +kernel

private theorem rawStepAgree (j : Nat) : SmallOracleRaw.test j = step j := by
  unfold step SmallOracleRaw.test
  rw [rawQuickAgree]

theorem allrowsFrom (rawOK : ∀ j,0≤j → j<198704 → SmallOracleRaw.test j=true) : covered 0 198704 := by
  intro j lo hi
  rw [←rawStepAgree j]
  exact rawOK j lo hi
theorem fast_correct_of (allrows : covered 0 198704) (n : ℕ) (bound : n ≤ 745089) : fast n = Nat.primeCounting n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases smallN : n < 6
    · have tests : ∀ i : Fin 7, fast i.val = Nat.primeCounting i.val := by decide +kernel
      exact tests ⟨n+1,by omega⟩
    · have unchanged : small (n+1) = small n := by simp [small,show 5≤n by omega,show 5≤n+1 by omega]
      rw [show Nat.primeCounting (n+1) = Nat.primeCounting n + (if (n+1).Prime then 1 else 0)
          from Nat.count_succ Nat.Prime (n+1),←ih (by omega)]
      rcases wheel_step n with ⟨e,hd⟩ | ⟨e,whose⟩
      · have hp := skips_composite (by omega : 5<n+1) hd
        simp only [fast,e,unchanged,if_neg hp,Nat.add_zero]
      · have ix := index_bound (show n≤745089 by omega)
        have h := beq_iff_eq.mp (allrows (index n) (Nat.zero_le _) ix)
        change raw (index n+1) = raw (index n) + (if quick (number (index n)) then 1 else 0) at h
        rw [whose] at h
        simp only [fast,e,h,unchanged]
        by_cases hp : (n+1).Prime
        · simp [hp,(quick_ok bound).mpr hp,Nat.add_right_comm]
        · simp [hp,mt (quick_ok bound).mp hp]
end HonestPi
section
open WheelTableA590 (raw)

private theorem sameWheelCount (n : ℕ) : WheelTableA590.fast n = HonestPi.fast n := by
  rw [WheelTableA590.fast, WheelTableA590.indexNat_eq, WheelTableA590.rankIndex_eq, raw,
    WheelTableA590.rankIndex_eq]
  rfl

end

namespace A165660FinCert
theorem smallPi_of (rawOK : ∀ j,0≤j → j<198704 → SmallOracleRaw.test j=true) (n : Nat) (h : n≤745089) :
    WheelTableA590.fast n=Nat.primeCounting n := by
  rw [sameWheelCount]
  exact HonestPi.fast_correct_of (HonestPi.allrowsFrom rawOK) n h
end A165660FinCert

namespace A165660FinCert
set_option maxRecDepth 10000 in
theorem purePrimeList : (List.range 801).filter SmallOracleRaw.quick = primes := by decide +kernel
end A165660FinCert

namespace A165660FinCert
theorem factorsOK : FactorListOk := by
  unfold FactorListOk
  ext n
  simp only [←purePrimeList,List.mem_toFinset,List.mem_filter,List.mem_range,Nat.mem_primesLE]
  constructor
  · rintro ⟨h,v⟩
    rw [HonestPi.rawQuickAgree] at v
    exact ⟨by omega,(HonestPi.quick_ok (by omega)).mp v⟩
  · rintro ⟨h,v⟩
    rw [HonestPi.rawQuickAgree]
    exact ⟨by omega,(HonestPi.quick_ok (by omega)).mpr v⟩
end A165660FinCert

namespace A165660FinCert.PairLogic
open A165660Meissel
theorem groupedAux {x f r : Nat} {ps : List Nat} (ok : tags f r ps = true) :
    FastGroupBench.sumOne x ps r = (ps.map (pairTerm WheelTableA590.fast x)).sum := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have v := (of_decide_eq_true a).2.2.2
    simp only [FastGroupBench.sumOne,List.map_cons,List.sum_cons,pairTerm,v,ih b] <;> rfl

theorem groupSmall (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n=Nat.primeCounting n) {x f r : Nat} {ps : List Nat} (ok : tags f r ps = true) (sx : x < f*f) :
    (ps.map (pairTerm WheelTableA590.fast x)).sum=0 := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have ⟨fp,pl,pu,_⟩ := of_decide_eq_true a
    have xp : x<p*p := sx.trans_le (Nat.mul_le_mul fp fp)
    have dp := (Nat.div_lt_iff_lt_mul (by omega : 0<p)).mpr xp
    have mn := Nat.monotone_primeCounting (by omega : x/p ≤ p-1)
    rw [List.map_cons,List.sum_cons,ih b,pairTerm,smallPi (x/p) (by omega),smallPi (p-1) (by omega)]
    omega

theorem groupCorrect (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n=Nat.primeCounting n) (x f r : Nat) (ps : List Nat) (ok : tags f r ps = true) :
    (if x<f*f then 0 else FastGroupBench.sumOne x ps r) = (ps.map (pairTerm WheelTableA590.fast x)).sum := by
  split
  · exact (groupSmall smallPi ok (by assumption)).symm
  · exact groupedAux ok

end A165660FinCert.PairLogic

namespace A165660FinCert
open A165660Meissel

private theorem allPairTags {i : ℕ} (hi : i < 57) :
    tags ((primeGroup i).headD 0) (139 + 40 * i) (primeGroup i) = true :=
  (Bool.and_eq_true_iff.mp (pairGroupChecked i hi)).2

theorem bigNodup : bigPrimes.Nodup :=
  (List.isChain_iff_pairwise.mp bigChain).nodup

/-- The sorted certified primes exhaust the interval by its exact prime count. -/
theorem bigSet (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) :
    bigPrimes.toFinset = (Nat.primesLE 21220).filter (800 < ·) := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have row : p ∈ (List.range 57).flatMap primeGroup := List.mem_toFinset.mp hp
    obtain ⟨i, hi, hpi⟩ := List.mem_flatMap.mp row
    have okay := (Bool.and_eq_true_iff.mp (pairGroupChecked i (List.mem_range.mp hi))).1
    obtain ⟨bounds, test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp okay p hpi)
    obtain ⟨lower, upper⟩ := of_decide_eq_true bounds
    rw [HonestPi.rawQuickAgree] at test
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨upper, (HonestPi.quick_ok (upper.trans (by decide))).mp test⟩, lower⟩
  · have subset : Nat.primesLE 800 ⊆ Nat.primesLE 21220 := by
      intro p hp
      obtain ⟨h, prime⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨h.trans (by decide), prime⟩
    have eq : (Nat.primesLE 21220).filter (800 < ·) = Nat.primesLE 21220 \ Nat.primesLE 800 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨bounded, lower⟩
        exact ⟨bounded, fun h ↦ (not_le_of_gt lower) h.1⟩
      · rintro ⟨bounded, excluded⟩
        exact ⟨bounded, lt_of_not_ge (fun h ↦ excluded ⟨h, bounded.2⟩)⟩
    rw [eq, Finset.card_sdiff_of_subset subset, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting, ← smallPi 21220 (by decide), ← smallPi 800 (by decide),
      List.toFinset_card_of_nodup bigNodup, bigLength]
    decide +kernel

private theorem sumGroups (f w : ℕ → ℕ) (g : ℕ → List ℕ) (groups : List ℕ)
    (check : ∀ i ∈ groups, f i = ((g i).map w).sum) :
    (groups.map f).sum = ((groups.flatMap g).map w).sum := by
  induction groups with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      check i List.mem_cons_self, ih (fun j hj ↦ check j (List.mem_cons_of_mem _ hj))]

theorem pairSum (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n)
    (x : ℕ) : FastGroupBench.allS x = (bigPrimes.map (pairTerm WheelTableA590.fast x)).sum := by
  unfold FastGroupBench.allS bigPrimes
  refine sumGroups (FastGroupBench.groupSum x) (pairTerm WheelTableA590.fast x) primeGroup
    (List.range 57) ?_
  intro i hi
  exact PairLogic.groupCorrect smallPi x ((primeGroup i).headD 0) (139 + 40 * i)
    (primeGroup i) (allPairTags (List.mem_range.mp hi))

end A165660FinCert

namespace A165660FinCert

private theorem rawEdge_step (k : ℕ) : 1≤rawEdge k ∧ rawEdge k≤rawEdge (k+1) := by
  by_cases z : k=0
  · subst k; decide
  by_cases low : k<319
  · simp [rawEdge,z,show k<320 by omega,show k+1<320 by omega]
    omega
  by_cases b : k=319
  · subst k; decide
  have H : 320≤k := by omega
  have K : ¬k<320 := by omega
  have K' : ¬k+1<320 := by omega
  have one : 1≤k/320 := by omega
  have pos : 0 < 2^(k/320-1) := by positivity
  simp only [rawEdge,if_neg z,if_neg K,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,if_false,if_neg K']
  constructor
  · exact Nat.succ_le_of_lt (by positivity)
  · by_cases h : k%320=319
    · have hi : (k+1)/320 = k/320+1 := by omega
      have r : (k+1)%320=0 := by omega
      have e : (2:ℕ)^(k/320) = 2^(k/320-1)*2 := by
        rw [←pow_succ]; congr 1; omega
      rw [h,r,hi,Nat.add_sub_cancel,e]
      nlinarith
    · have hi : (k+1)/320=k/320 := by omega
      have rr : (k+1)%320=k%320+1 := by omega
      rw [hi,rr]; gcongr; omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem knotStepAt : ∀ i : Fin last, knotIndex i ≤ knotIndex (i+1:ℕ) := by
  decide +kernel

private theorem knotStep (i : ℕ) :
    knotIndex (min i last) ≤ knotIndex (min (i+1) last) := by
  by_cases h : i < last
  · rw [Nat.min_eq_left h.le, Nat.min_eq_left (by omega : i+1 ≤ last)]
    exact knotStepAt ⟨i,h⟩
  · rw [Nat.min_eq_right (by omega : last ≤ i), Nat.min_eq_right (by omega : last ≤ i+1)]

theorem edge_step (i : ℕ) : 1 ≤ edge i ∧ edge i ≤ edge (i+1) := by
  have mono : Monotone rawEdge := monotone_nat_of_le_succ fun k ↦ (rawEdge_step k).2
  exact ⟨(rawEdge_step _).1, mono (knotStep i)⟩

theorem edge_ceiling {k : ℕ} (h : k≤last) : edge k≤450232320 := by
  have m : Monotone edge := monotone_nat_of_le_succ fun n => (edge_step n).2
  exact (m h).trans (by decide +kernel)
end A165660FinCert

/-! Integer logarithm enclosures from Colton, OMA A111291. -/
namespace ColtonPiAbel

open Finset Real Chebyshev MeasureTheory

/- ### Part 1: Elementary `log (1 + d)` bounds and 12-anchor computable rational log -/

private lemma log_seven_bounds_aux :
    (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.945910150 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  norm_num at h1
  have hlog7 : Real.log 7 = 3 * Real.log 2 + Real.log (7 / 8) := by
    have hmul : (7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (7 / 8) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  rw [abs_le] at h1
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  constructor <;> linarith

theorem two_mul_div_add_le_log_one_add {d : ℝ} (hd : 0 ≤ d) :
    2 * d / (2 + d) ≤ Real.log (1 + d) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 2 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa using this
    have hd2 : HasDerivAt (fun x => 2 * x / (2 + x)) (4 / (2 + t) ^ 2) t := by
      have ha : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hb : HasDerivAt (fun x => 2 + x) 1 t := by simpa using (hasDerivAt_id t).const_add 2
      have hdiv := ha.div hb h2
      have heq : (2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 = 4 / (2 + t) ^ 2 := by ring
      rwa [heq] at hdiv
    have hsub := hd1.sub hd2
    have heq : 1 / (1 + t) - 4 / (2 + t) ^ 2 = t ^ 2 / ((1 + t) * (2 + t) ^ 2) := by
      field_simp; ring
    rwa [heq] at hsub
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have h0 : f 0 ≤ f d := hmono (Set.mem_Ici.mpr le_rfl) hd hd
  simp only [f, add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h0
  linarith

theorem log_one_add_le_mul_div {d : ℝ} (hd : 0 ≤ d) :
    Real.log (1 + d) ≤ d * (2 + d) / (2 * (1 + d)) := by
  let g : ℝ → ℝ := fun t => t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 2 * (1 + t) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x => x * (2 + x) / (2 * (1 + x)))
        (((1 + t) ^ 2 + 1) / (2 * (1 + t) ^ 2)) t := by
      have ha : HasDerivAt (fun x => x * (2 + x)) (2 + 2 * t) t := by
        have hmul := (hasDerivAt_id t).fun_mul ((hasDerivAt_id t).const_add 2)
        have heq : 1 * (2 + t) + t * 1 = 2 + 2 * t := by ring
        simpa only [id_eq, heq] using hmul
      have hb : HasDerivAt (fun x => 2 * (1 + x)) 2 t := by
        have := ((hasDerivAt_id t).const_add 1).const_mul 2
        simpa using this
      have hdiv := ha.div hb h2
      have heq : ((2 + 2 * t) * (2 * (1 + t)) - t * (2 + t) * 2) / (2 * (1 + t)) ^ 2 =
          ((1 + t) ^ 2 + 1) / (2 * (1 + t) ^ 2) := by
        field_simp; ring
      rwa [heq] at hdiv
    have hd2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa using this
    have hsub := hd1.sub hd2
    have heq : ((1 + t) ^ 2 + 1) / (2 * (1 + t) ^ 2) - 1 / (1 + t) =
        t ^ 2 / (2 * (1 + t) ^ 2) := by
      field_simp; ring
    rwa [heq] at hsub
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have h0 : g 0 ≤ g d := hmono (Set.mem_Ici.mpr le_rfl) hd hd
  simp only [g, zero_mul, zero_div, add_zero, Real.log_one, sub_zero] at h0
  linarith

def logScale : Nat := 1000000000

def logAnchors : List (Nat × Nat × Nat × Nat) := [
  (1, 1, 0, 0),
  (16, 15, 64538518, 64538524),
  (9, 8, 117783033, 117783038),
  (7, 6, 154150678, 154150682),
  (5, 4, 223143550, 223143553),
  (4, 3, 287682071, 287682074),
  (7, 5, 336472235, 336472238),
  (3, 2, 405465107, 405465109),
  (8, 5, 470003627, 470003631),
  (5, 3, 510825623, 510825625),
  (7, 4, 559615786, 559615790),
  (15, 8, 628608657, 628608662)
]

private lemma logAnchors_valid :
    ∀ x ∈ logAnchors, 0 < x.1 ∧ 0 < x.2.1 ∧
      (x.2.2.1 : ℝ) / logScale ≤ Real.log ((x.1 : ℝ) / x.2.1) ∧
      Real.log ((x.1 : ℝ) / x.2.1) ≤ (x.2.2.2 : ℝ) / logScale := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have h5lo := Real.log_five_gt_d9
  have h5hi := Real.log_five_lt_d9
  have h7lo := log_seven_bounds_aux.1
  have h7hi := log_seven_bounds_aux.2
  intro x hx
  simp only [logAnchors, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> push_cast
  · norm_num [logScale]
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((16 : ℝ) / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
            show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((16 : ℝ) / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
            show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((7 : ℝ) / 6) = Real.log 7 - Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((7 : ℝ) / 6) = Real.log 7 - Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((5 : ℝ) / 4) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((5 : ℝ) / 4) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((8 : ℝ) / 5) = 3 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((8 : ℝ) / 5) = 3 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((7 : ℝ) / 4) = Real.log 7 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((7 : ℝ) / 4) = Real.log 7 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((15 : ℝ) / 8) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (15 : ℝ) = 3 * 5 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((15 : ℝ) / 8) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (15 : ℝ) = 3 * 5 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith

private def pickAnchorAux (a bp2 : Nat) (cur : Nat × Nat × Nat × Nat) :
    List (Nat × Nat × Nat × Nat) → Nat × Nat × Nat × Nat
  | [] => cur
  | x :: xs =>
    if x.1 * bp2 ≤ a * x.2.1 then pickAnchorAux a bp2 x xs
    else pickAnchorAux a bp2 cur xs

private lemma pickAnchorAux_spec (a bp2 : Nat) (cur : Nat × Nat × Nat × Nat)
    (L : List (Nat × Nat × Nat × Nat))
    (hcur_mem : cur ∈ logAnchors) (hcur_le : cur.1 * bp2 ≤ a * cur.2.1)
    (hL : ∀ x ∈ L, x ∈ logAnchors) :
    let res := pickAnchorAux a bp2 cur L
    res ∈ logAnchors ∧ res.1 * bp2 ≤ a * res.2.1 := by
  induction L generalizing cur with
  | nil => exact ⟨hcur_mem, hcur_le⟩
  | cons x xs ih =>
    unfold pickAnchorAux
    split
    · next hle =>
      exact ih x (hL x (by simp)) hle (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    · next _ =>
      exact ih cur hcur_mem hcur_le (fun y hy => hL y (List.mem_cons_of_mem _ hy))

/-- Computable scaled `[lo, hi]` bounds for `Real.log (a / b)` (`1 ≤ b ≤ a`), scaled by `10^9`. -/
def logRatBounds (a b : Nat) : Nat × Nat :=
  let k := (a / b).log2
  let bp2 := b * (1 <<< k)
  let anch := pickAnchorAux a bp2 (1, 1, 0, 0) logAnchors
  let num := anch.1
  let den := anch.2.1
  let alo := anch.2.2.1
  let ahi := anch.2.2.2
  let P := a * den - num * bp2
  let Q := num * bp2
  let dlo := (2 * P * logScale) / (2 * Q + P)
  let dhi := (P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P))
  (k * 693147180 + alo + dlo, k * 693147181 + ahi + dhi)

def logRatLo (a b : Nat) : Nat := (logRatBounds a b).1
def logRatHi (a b : Nat) : Nat := (logRatBounds a b).2
def logNatLo (n : Nat) : Nat := logRatLo n 1
def logNatHi (n : Nat) : Nat := logRatHi n 1

theorem logRatBounds_correct {a b : Nat} (hb : 1 ≤ b) (hab : b ≤ a) :
    ((logRatLo a b : ℝ) / logScale) ≤ Real.log ((a : ℝ) / b) ∧
    Real.log ((a : ℝ) / b) ≤ ((logRatHi a b : ℝ) / logScale) := by
  unfold logRatLo logRatHi logRatBounds
  set k := (a / b).log2
  set bp2 := b * (1 <<< k)
  have hq_pos : 0 < a / b := Nat.div_pos hab hb
  have h2k_le : 2 ^ k ≤ a / b := Nat.log2_self_le hq_pos.ne'
  have hbp2_le : bp2 ≤ a := by
    have h1 : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    rw [show bp2 = b * (1 <<< k) from rfl, h1]
    have := (Nat.le_div_iff_mul_le hb).mp h2k_le
    nlinarith
  have hpick := pickAnchorAux_spec a bp2 (1, 1, 0, 0) logAnchors (by simp [logAnchors])
    (by simpa using hbp2_le) (fun x hx => hx)
  set anch := pickAnchorAux a bp2 (1, 1, 0, 0) logAnchors
  obtain ⟨hnum_pos, hden_pos, halo_le, hahi_ge⟩ := logAnchors_valid anch hpick.1
  have hQ_pos : 0 < anch.1 * bp2 := by
    have : 0 < bp2 := by
      have : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
      rw [show bp2 = b * (1 <<< k) from rfl, this]; positivity
    exact Nat.mul_pos hnum_pos this
  set P := a * anch.2.1 - anch.1 * bp2
  set Q := anch.1 * bp2
  have hPQ : a * anch.2.1 = Q + P := by
    have := hpick.2; omega
  have hbp2_real : (bp2 : ℝ) = (b : ℝ) * (2 : ℝ) ^ k := by
    have : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    rw [show bp2 = b * (1 <<< k) from rfl, this]; push_cast; rfl
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hnum_posR : (0 : ℝ) < anch.1 := by exact_mod_cast hnum_pos
  have hden_posR : (0 : ℝ) < anch.2.1 := by exact_mod_cast hden_pos
  have hQ_posR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hP_nnR : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hfac : (a : ℝ) / b = (2 : ℝ) ^ k * ((anch.1 : ℝ) / anch.2.1) * (1 + (P : ℝ) / Q) := by
    have hPQ_R : (a : ℝ) * anch.2.1 = (Q : ℝ) + P := by exact_mod_cast hPQ
    have hQ_R : (Q : ℝ) = (anch.1 : ℝ) * (b : ℝ) * (2 : ℝ) ^ k := by
      calc (Q : ℝ) = (anch.1 : ℝ) * bp2 := by exact_mod_cast (rfl : Q = anch.1 * bp2)
        _ = (anch.1 : ℝ) * ((b : ℝ) * (2 : ℝ) ^ k) := by rw [hbp2_real]
        _ = _ := by ring
    field_simp
    nlinarith
  have hlog_eq : Real.log ((a : ℝ) / b) =
      (k : ℝ) * Real.log 2 + Real.log ((anch.1 : ℝ) / anch.2.1) + Real.log (1 + (P : ℝ) / Q) := by
    rw [hfac, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hd_lo := two_mul_div_add_le_log_one_add (show (0 : ℝ) ≤ (P : ℝ) / Q by positivity)
  have hd_hi := log_one_add_le_mul_div (show (0 : ℝ) ≤ (P : ℝ) / Q by positivity)
  have hlog2_lo : (693147180 : ℝ) / logScale ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num [logScale]; linarith
  have hlog2_hi : Real.log 2 ≤ (693147181 : ℝ) / logScale := by
    have := Real.log_two_lt_d9; norm_num [logScale]; linarith
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  dsimp only
  constructor
  · have hdlo_le : (((2 * P * logScale) / (2 * Q + P) : Nat) : ℝ) / logScale ≤
        2 * ((P : ℝ) / Q) / (2 + (P : ℝ) / Q) := by
      have hden_pos' : 0 < 2 * Q + P := by omega
      have hdiv_le : (((2 * P * logScale) / (2 * Q + P) : Nat) : ℝ) * (2 * Q + P) ≤
          2 * P * logScale := by
        exact_mod_cast Nat.div_mul_le_self (2 * P * logScale) (2 * Q + P)
      have h1 : (((2 * P * logScale) / (2 * Q + P) : Nat) : ℝ) / logScale ≤
          (2 * (P : ℝ)) / (2 * Q + P) := by
        rw [div_le_div_iff₀ hS_pos (by positivity)]
        linarith
      have h2 : (2 * (P : ℝ)) / (2 * Q + P) = 2 * ((P : ℝ) / Q) / (2 + (P : ℝ) / Q) := by
        field_simp
      linarith
    have hk_le : (k : ℝ) * (693147180 : ℝ) / logScale ≤ (k : ℝ) * Real.log 2 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlog2_lo (Nat.cast_nonneg k)
    rw [hlog_eq]
    push_cast
    rw [add_div, add_div]
    linarith
  · have hdhi_ge : ((P : ℝ) / Q) * (2 + (P : ℝ) / Q) / (2 * (1 + (P : ℝ) / Q)) ≤
        (((P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P)) : Nat) : ℝ) /
          logScale := by
      have hden_pos' : 0 < 2 * Q * (Q + P) := by positivity
      have hceil : P * (2 * Q + P) * logScale ≤
          ((P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P))) *
            (2 * Q * (Q + P)) := by
        have hmod := Nat.div_add_mod (P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) (2 * Q * (Q + P))
        have hlt := Nat.mod_lt (P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) hden_pos'
        rw [Nat.mul_comm] at hmod
        omega
      have hceilR : (P : ℝ) * (2 * Q + P) * logScale ≤
          (((P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P)) : Nat) : ℝ) *
            (2 * Q * (Q + P)) := by exact_mod_cast hceil
      have h1 : (P : ℝ) * (2 * Q + P) / (2 * Q * (Q + P)) ≤
          (((P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P)) : Nat) : ℝ) /
            logScale := by
        rw [div_le_div_iff₀ (by positivity) hS_pos]
        linarith
      have h2 : ((P : ℝ) / Q) * (2 + (P : ℝ) / Q) / (2 * (1 + (P : ℝ) / Q)) =
          (P : ℝ) * (2 * Q + P) / (2 * Q * (Q + P)) := by
        field_simp
      linarith
    have hk_ge : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (693147181 : ℝ) / logScale := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlog2_hi (Nat.cast_nonneg k)
    rw [hlog_eq]
    push_cast
    rw [add_div, add_div]
    linarith
end ColtonPiAbel
namespace A165660FinCert
open Real
theorem intLogs {n : Nat} (hn : 1≤n) : ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*log n ∧ (logScale:ℝ)*log n ≤ (logRatBounds n 1).2 := by
  obtain ⟨a,b⟩ := ColtonPiAbel.logRatBounds_correct (a:=n) (b:=1) (by decide) hn
  rw [Nat.cast_one,div_one] at a b
  change ((logRatBounds n 1).1:ℝ)/logScale ≤ log n at a
  change log n ≤ ((logRatBounds n 1).2:ℝ)/logScale at b
  have sp : (0:ℝ)<logScale := by norm_num [logScale]
  exact ⟨by simpa only [mul_comm (log n)] using (div_le_iff₀ sp).mp a,
    by simpa only [mul_comm (log n)] using (le_div_iff₀ sp).mp b⟩
end A165660FinCert

namespace A165660FiniteTheta
open Finset Real Chebyshev

/-- Exact relation between prime counts and Chebyshev differences across one integer bin. -/
theorem theta_increment {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) :
    (Nat.primeCounting b - Nat.primeCounting a : ℝ) * log a ≤ theta b - theta a ∧
    theta b - theta a ≤ (Nat.primeCounting b - Nat.primeCounting a : ℝ)*log b := by
  let P := Nat.primesLE b \ Nat.primesLE a
  have mono : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro q h
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE h).trans hab,Nat.prime_of_mem_primesLE h⟩
  have card : (P.card : ℝ) = Nat.primeCounting b - (Nat.primeCounting a : ℝ) := by
    have c := card_sdiff_add_card_eq_card mono
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at c
    change P.card + Nat.primeCounting a = Nat.primeCounting b at c
    have H : (P.card : ℝ) + (Nat.primeCounting a : ℝ) = Nat.primeCounting b := by exact_mod_cast c
    linarith
  have eq : ∑ q ∈ P, log (q:ℝ) = theta b-theta a := by
    rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log]
    exact sum_sdiff_eq_sub mono
  have B (q : ℕ) (hq : q ∈ P) : a < q ∧ q ≤ b := by
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hq
    exact ⟨lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hb⟩),Nat.le_of_mem_primesLE hb⟩
  rw [←eq,←card]
  constructor
  · calc
      _ = ∑ _q ∈ P, log (a:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun q hq => Real.log_le_log (by exact_mod_cast (by omega : 0<a)) (by exact_mod_cast (B q hq).1.le)
  · calc
      _ ≤ ∑ _q ∈ P, log (b:ℝ) := sum_le_sum fun q hq => Real.log_le_log
        (by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (B q hq).1)) (by exact_mod_cast (B q hq).2)
      _ = _ := by simp

structure Mark where
  n : ℕ
  count : ℕ
  lower : ℕ
  upper : ℕ
  deriving DecidableEq

def Mark.Sound (scale : ℕ) (u : Mark) : Prop := u.count = Nat.primeCounting u.n ∧
  (u.lower : ℝ) ≤ scale * theta u.n ∧ scale * theta u.n ≤ u.upper

/-- Propagate integer lower and upper sums with outward-rounded logarithm weights. -/
theorem mark_step (scale : ℕ) {a b : Mark} {L U : ℕ} (hs : a.Sound scale)
    (ha : 1 ≤ a.n) (hab : a.n ≤ b.n) (hc : b.count = Nat.primeCounting b.n)
    (hL : (L:ℝ) ≤ scale * log a.n) (hU : (scale:ℝ) * log b.n ≤ U)
    (hl : b.lower ≤ a.lower + (b.count-a.count)*L)
    (hu : a.upper + (b.count-a.count)*U ≤ b.upper) : b.Sound scale := by
  obtain ⟨ac,al,au⟩ := hs
  have mono := Nat.monotone_primeCounting hab
  have cnt : a.count ≤ b.count := by simpa [ac,hc] using mono
  have de : ((b.count-a.count:ℕ):ℝ)=Nat.primeCounting b.n - (Nat.primeCounting a.n:ℝ) := by rw [Nat.cast_sub cnt,ac,hc]
  have dl : (0:ℝ) ≤ (b.count-a.count:ℕ) := by positivity
  have ss : (0:ℝ) ≤ scale := Nat.cast_nonneg _
  have ⟨e1,e2⟩ := theta_increment hab ha
  rw [←de] at e1 e2
  have hleft := mul_le_mul_of_nonneg_left e1 ss
  have hright := mul_le_mul_of_nonneg_left e2 ss
  have L0 := mul_le_mul_of_nonneg_left hL dl
  have U0 := mul_le_mul_of_nonneg_left hU dl
  have li : (b.lower : ℝ) ≤ (a.lower:ℝ) + (b.count-a.count:ℕ)*L := by exact_mod_cast hl
  have ui : (a.upper : ℝ) + (b.count-a.count:ℕ)*U ≤ (b.upper:ℝ) := by exact_mod_cast hu
  exact ⟨hc,by linarith,by linarith⟩

/-- A whole real interval follows from its two integer endpoints, including the prime jumps. -/
theorem theta_between {scale : ℕ} (sc : 0 < scale) {a b : Mark} (sa : a.Sound scale) (sb : b.Sound scale)
    (hl : 199*scale*b.n ≤ 200*a.lower) (hh : 200*b.upper ≤ 201*scale*a.n) {x : ℝ}
    (ha : a.n ≤ x) (hb : x ≤ b.n) : (199/200:ℝ)*x ≤ theta x ∧ theta x ≤ (201/200:ℝ)*x := by
  have s : (0:ℝ)< scale := by exact_mod_cast sc
  have l : (199:ℝ)*scale*b.n ≤ 200*a.lower := by exact_mod_cast hl
  have h : (200:ℝ)*b.upper ≤ 201*scale*a.n := by exact_mod_cast hh
  obtain ⟨_,al,_⟩ := sa
  obtain ⟨_,_,bu⟩ := sb
  constructor
  · calc _ ≤ (199/200:ℝ)*b.n := by gcongr
         _ ≤ theta a.n := by apply le_of_mul_le_mul_left (a:= (scale:ℝ)) _ s; linarith
         _ ≤ _ := theta_mono ha
  · calc _ ≤ theta b.n := theta_mono hb
         _ ≤ (201/200:ℝ)*a.n := by apply le_of_mul_le_mul_left (a:= (scale:ℝ)) _ s; linarith
         _ ≤ _ := by gcongr
end A165660FiniteTheta

namespace A165660FinCert
open A165660FiniteTheta Chebyshev Real

private def mark (j lo hi : Nat) : Mark := ⟨edge j,piCount j,lo,hi⟩
private def nxtL (j lo : Nat) := lo+(logRatBounds (edge j) 1).1*(piCount (j+1)-piCount j)
private def nxtU (j hi : Nat) := hi+(logRatBounds (edge (j+1)) 1).2*(piCount (j+1)-piCount j)

/-- Soundness of a block of the integer theta scan, including real interpolation between knots. -/
theorem scan_sound
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (logs : ∀ {n : Nat}, 1≤n → ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*log n ∧
      (logScale:ℝ)*log n ≤ (logRatBounds n 1).2)
    (edges : ∀ k<last, 1≤edge k ∧ edge k≤edge (k+1)) {j len l u v w : Nat}
    (start : (mark j l u).Sound logScale) (hi : j+len≤last)
    (done : scan j len l u = (v,w,true)) :
    (mark (j+len) v w).Sound logScale ∧ ∀ x : ℝ, edge j < x → x ≤ edge (j+len) →
      500000 ≤ x → (199/200:ℝ)*x ≤ theta x ∧ theta x ≤ (201/200:ℝ)*x := by
  induction len generalizing j l u with
  | zero =>
    simp only [scan,Prod.mk.injEq,and_true] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨by simpa using start,fun x hx hy _ => False.elim ((not_le_of_gt hx) (by simpa using hy))⟩
  | succ m ih =>
    have je : j<last := by omega
    obtain ⟨pos,mono⟩ := edges j je
    obtain ⟨lo,_⟩ := logs pos
    obtain ⟨_,up⟩ := logs (pos.trans mono)
    have sm : (mark (j+1) (nxtL j l) (nxtU j u)).Sound logScale :=
      mark_step logScale start pos mono (scores (by omega)) lo up
        (by simp [mark,nxtL,Nat.mul_comm]) (by simp [mark,nxtU,Nat.mul_comm])
    change (if (decide (500000 ≤ edge (j+1)) && !(decide (199*logScale*edge (j+1) ≤ 200*l) &&
        decide (200*nxtU j u ≤ 201*logScale*edge j))) then (l,u,false)
      else scan (j+1) m (nxtL j l) (nxtU j u)) = (v,w,true) at done
    have valid (hhh : 500000 ≤ edge (j+1)) :
        199*logScale*edge (j+1) ≤ 200*l ∧ 200*nxtU j u ≤ 201*logScale*edge j := by
      by_contra bad
      have ha : (decide (199*logScale*edge (j+1) ≤ 200*l) &&
          decide (200*nxtU j u ≤ 201*logScale*edge j)) = false := by simpa using bad
      simp [hhh,ha] at done
    have res : scan (j+1) m (nxtL j l) (nxtU j u) = (v,w,true) := by
      by_cases hhh : 500000 ≤ edge (j+1)
      · obtain ⟨ha,hb⟩ := valid hhh
        simpa [hhh,ha,hb] using done
      · simpa [hhh] using done
    obtain ⟨out,cover⟩ := ih sm (by omega) res
    rw [show j + (m+1) = j+1+m by omega]
    refine ⟨out, ?_⟩
    intro x hx hX hmin
    by_cases hB : x≤edge (j+1)
    · have hh : 500000≤edge (j+1) := by exact_mod_cast hmin.trans hB
      exact theta_between (by decide : 0<logScale) start sm (valid hh).1 (valid hh).2 hx.le hB
    · exact cover x (lt_of_not_ge hB) hX hmin
end A165660FinCert

namespace A165660FinCert
open A165660FiniteTheta Chebyshev

private abbrev J (i : Nat) := min (32*i) last
private def SoundThrough (i : Nat) : Prop :=
  (Mark.mk (edge (J i)) (piCount (J i)) (lowerW i) (upperW i)).Sound logScale ∧
  ∀ x : ℝ, 500000≤x → x≤edge (J i) → (199/200:ℝ)*x≤theta x ∧ theta x≤(201/200:ℝ)*x

/-- The complete certified table-to-theta transfer, including either endpoint of the real range. -/
theorem finite_theta_of_counts
    (weights : ∀ i < 124, weightOK i = true)
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (logs : ∀ {n : Nat}, 1≤n → ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*Real.log n ∧
      (logScale:ℝ)*Real.log n ≤ (logRatBounds n 1).2)
    (edges : ∀ k<last, 1≤edge k ∧ edge k≤edge (k+1)) {x : ℝ}
    (hx : 500000≤x) (hh : x≤450000000) : (199/200:ℝ)*x≤theta x ∧ theta x≤(201/200:ℝ)*x := by
  have H (i : Nat) (ii : i≤124) : SoundThrough i := by
    induction i with
    | zero =>
      have a : edge (J 0)=1 := by decide
      have l : lowerW 0=0 := by decide +kernel
      have u : upperW 0=0 := by decide +kernel
      constructor
      · have tz : theta (edge (J 0):ℝ)=0 := by rw [a]; exact theta_eq_zero_of_le_one (by norm_num)
        have val : (lowerW 0 : ℝ) ≤ (logScale:ℝ)*theta (edge (J 0)) ∧
            (logScale:ℝ)*theta (edge (J 0)) ≤ upperW 0 := by rw [l,u,tz]; norm_num
        exact ⟨scores (Nat.min_le_right ..),val⟩
      · intro t hT h1; rw [a] at h1; norm_num at h1; linarith
    | succ i ih =>
      have bnd : i<124 := by omega
      have hjBound : 32*i≤last := by unfold last; omega
      have j0 : J i=32*i := Nat.min_eq_left hjBound
      have e : 32*i + min 32 (last-32*i) = J (i+1) := by unfold J last; omega
      obtain ⟨st,cov⟩ := ih (by omega)
      rw [j0] at st cov
      have w := beq_iff_eq.mp (weights i bnd)
      change scan (32*i) (min 32 (last-32*i)) (lowerW i) (upperW i) =
        (lowerW (i+1),upperW (i+1),true) at w
      obtain ⟨finish,next⟩ := scan_sound scores logs edges st (e ▸ Nat.min_le_right ..) w
      rw [e] at finish next
      refine ⟨finish,?_⟩
      intro t ht hpn
      by_cases h : t≤edge (32*i)
      · exact cov t ht h
      · exact next t (lt_of_not_ge h) hpn ht
  have hTop : 450000000 ≤ edge (J 124) := by decide +kernel
  exact (H 124 le_rfl).2 x hx (hh.trans (by exact_mod_cast hTop))

end A165660FinCert

namespace A165660FinCert
open A165660Meissel
theorem recoveredCount
    (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) {n : Nat} (ha : 800≤n) (hb : n≤450232320) :
    Nat.primeCounting n = A165660Meissel.rough n + 139 - 1 - FastGroupBench.allS n := by
  have H := primeCount_of_rough WheelTableA590.fast smallPi ha hb bigNodup (bigSet smallPi)
  have z : WheelTableA590.fast 800 = 139 := by decide +kernel
  rwa [z,←pairSum smallPi n] at H
end A165660FinCert

namespace A165660FinCert
open Chebyshev

private theorem undoPairSum {c pairs rough : Nat} (h : c+1+pairs=rough+139) :
    c = rough+139-1-pairs := by omega

/-- Recover the prime count at every sampling point from the fixed partial sieve and the semiprime correction. -/
theorem grid_counts
    (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) (sift : ∀ k<last, sieveOK k=true) (pairs : ∀ k≤last, piFastOK k=true) :
    ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k) := by
  intro k hk
  have p := pairs k hk
  by_cases h : edge k ≤ 745089
  · have g : piCount k=WheelTableA590.fast (edge k) := beq_iff_eq.mp (by simpa only [piFastOK,if_pos h] using p)
    exact g.trans (smallPi _ h)
  · have g : piCount k + 1 + FastGroupBench.allS (edge k) = phi k+139 :=
      beq_iff_eq.mp (by simpa only [piFastOK,if_neg h] using p)
    have r := rough_correct factorsOK (fun j _ => (edge_step j).2) sift k hk
    have H := recoveredCount smallPi (by omega : 800 ≤ edge k) (edge_ceiling hk)
    rw [←r] at H
    exact (undoPairSum g).trans H.symm

end A165660FinCert

namespace A165660FinCert

theorem smallPi (n : ℕ) (hn : n ≤ 745089) : WheelTableA590.fast n = Nat.primeCounting n :=
  smallPi_of (fun i _ hi ↦ oracleClosed i hi) n hn

theorem certified_grid_counts {k : ℕ} (hk : k ≤ last) :
    piCount k = Nat.primeCounting (edge k) :=
  grid_counts smallPi siftClosed (fun i hi ↦ pairClosed i (by unfold last at hi; omega)) hk

theorem finite_theta {x : ℝ} (hx : 500000 ≤ x) (hh : x ≤ 450000000) :
    |Chebyshev.theta x - x| ≤ x / 200 := by
  have ⟨a, b⟩ := finite_theta_of_counts weightClosed (fun h ↦ certified_grid_counts h)
    (fun h ↦ intLogs h) (fun k _ ↦ edge_step k) hx hh
  rw [abs_le]
  constructor <;> linarith

end A165660FinCert

/-!
# Integer certificates for elementary Chebyshev estimates

A packed integer holds a block of the floor functions occurring in a finite combination of
logarithms of factorials. The identities below compute a whole block using geometric sums.
-/

namespace A165660ElementaryPsi

open Finset

/-- A base-`b` polynomial with the specified coefficients. -/
def pack (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * b ^ i

private theorem pack_add_length (b m n : ℕ) (f : ℕ → ℕ) :
    pack b (m + n) f = pack b m f + b ^ m * pack b n (fun i ↦ f (m + i)) := by
  simp only [pack, sum_range_add, pow_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- The numerator identity for the polynomial with coefficients `⌊i / d⌋`. -/
theorem floorPrefix_mul {b d : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (b - 1) * pack b n (fun i ↦ i / d) +
      b ^ d * (∑ j ∈ range (n / d), (b ^ d) ^ j) = n / d * b ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hstep : pack b (n + 1) (fun i ↦ i / d) =
        pack b n (fun i ↦ i / d) + n / d * b ^ n := by simp [pack, sum_range_succ]
    rw [hstep, Nat.mul_add]
    by_cases h : d ∣ n + 1
    · have hdiv := Nat.succ_div_of_dvd h
      have hex : d * (n / d + 1) = n + 1 := by
        rw [← hdiv, Nat.mul_div_cancel' h]
      have hp : b ^ d * (b ^ d) ^ (n / d) = b ^ (n + 1) := by
        rw [← pow_succ', ← pow_mul, hex]
      rw [hdiv, sum_range_succ, Nat.mul_add, hp, pow_succ]
      rw [Nat.succ_mul]
      have hfac : (b - 1) * (n / d * b ^ n) + n / d * b ^ n = n / d * (b ^ n * b) := by
        calc
          _ = ((b - 1) + 1) * (n / d * b ^ n) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hb]; ring
      omega
    · rw [Nat.succ_div_of_not_dvd h, pow_succ]
      have hfac : (b - 1) * (n / d * b ^ n) + n / d * b ^ n = n / d * (b ^ n * b) := by
        calc
          _ = ((b - 1) + 1) * (n / d * b ^ n) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hb]; ring
      omega

/-- The packed coefficients of a translated floor function. -/
theorem floorBlock_decompose {b d : ℕ} (hb : 0 < b) (hd : 0 < d) (lo n : ℕ) :
    pack b n (fun i ↦ (lo + i) / d) =
      lo / d * (∑ j ∈ range n, b ^ j) +
        pack b (lo % d + n) (fun i ↦ i / d) / b ^ (lo % d) := by
  have hzero : pack b (lo % d) (fun i ↦ i / d) = 0 := by
    apply sum_eq_zero
    intro i hi
    change i / d * b ^ i = 0
    rw [Nat.div_eq_of_lt ((mem_range.mp hi).trans (Nat.mod_lt lo hd)), zero_mul]
  rw [pack_add_length, hzero, zero_add, Nat.mul_div_cancel_left _ (by positivity)]
  rw [pack, pack, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hdiv : (lo + i) / d = lo / d + (lo % d + i) / d := by
    conv_lhs => rw [← Nat.div_add_mod lo d]
    rw [add_assoc, Nat.mul_add_div hd]
  rw [hdiv, add_mul]

/-- Geometric sum evaluated by one integer division. -/
def geometric (b n : ℕ) : ℕ := (b ^ n - 1) / (b - 1)

/-- Fast evaluation of a complete initial block of one floor function. -/
def floorPrefix (b d n : ℕ) : ℕ :=
  (n / d * b ^ n - b ^ d * geometric (b ^ d) (n / d)) / (b - 1)

theorem floorPrefix_correct {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (n : ℕ) :
    floorPrefix b d n = pack b n (fun i ↦ i / d) := by
  have hbd : 2 ≤ b ^ d := hb.trans (Nat.le_self_pow hd.ne' b)
  have h := floorPrefix_mul (d := d) (by omega : 1 ≤ b) n
  unfold floorPrefix geometric
  rw [← Nat.geomSum_eq hbd, ← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

/-- Computes the base-`b` polynomial with coefficients `⌊(lo+i)/d⌋`. -/
def floorBlock (b d lo n : ℕ) : ℕ :=
  lo / d * geometric b n + floorPrefix b d (lo % d + n) / b ^ (lo % d)

theorem floorBlock_correct {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (lo n : ℕ) :
    floorBlock b d lo n = pack b n (fun i ↦ (lo + i) / d) := by
  rw [floorBlock, geometric, ← Nat.geomSum_eq hb, floorPrefix_correct hb hd,
    floorBlock_decompose (by omega : 0 < b) hd]

/-- The positions at which a single floor function increases over a translated block. -/
def floorJumps (b d lo n : ℕ) : ℕ :=
  b ^ (d - lo % d) * geometric (b ^ d) ((lo + n) / d - lo / d)

/-- The finite difference identity lets the verifier accumulate all jumps before one division. -/
theorem floorBlock_mul {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (lo n : ℕ) :
    (b - 1) * pack b n (fun i ↦ (lo + i) / d) + lo / d + floorJumps b d lo n =
      (lo + n) / d * b ^ n := by
  have hbd : 2 ≤ b ^ d := hb.trans (Nat.le_self_pow hd.ne' b)
  simp only [floorJumps, geometric, ← Nat.geomSum_eq hbd]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hstep : pack b (n + 1) (fun i ↦ (lo + i) / d) =
        pack b n (fun i ↦ (lo + i) / d) + (lo + n) / d * b ^ n := by
      simp [pack, sum_range_succ]
    have hfac : (b - 1) * ((lo + n) / d * b ^ n) + (lo + n) / d * b ^ n =
        (lo + n) / d * (b ^ n * b) := by
      calc
        _ = ((b - 1) + 1) * ((lo + n) / d * b ^ n) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]; ring
    rw [hstep, mul_add, ← Nat.add_assoc lo n 1]
    by_cases h : d ∣ (lo + n) + 1
    · have hu := Nat.succ_div_of_dvd h
      have hl : lo / d ≤ (lo + n) / d := Nat.div_le_div_right (by omega)
      have hcount : ((lo + n) / d + 1) - lo / d = ((lo + n) / d - lo / d) + 1 := by omega
      have hphase : d - lo % d + d * ((lo + n) / d - lo / d) = n + 1 := by
        have heq : d * ((lo + n) / d + 1) = lo + n + 1 := by
          rw [← hu, Nat.mul_div_cancel' h]
        rw [Nat.mul_add, mul_one] at heq
        rw [Nat.mul_sub]
        have hmul := Nat.mul_le_mul_left d hl
        have hmod := Nat.mod_lt lo hd
        have hquot := Nat.mod_add_div lo d
        omega
      have hp : b ^ (d - lo % d) * (b ^ d) ^ ((lo + n) / d - lo / d) = b ^ (n + 1) := by
        rw [← pow_mul, ← pow_add, hphase]
      rw [hu, hcount, sum_range_succ, mul_add, hp, pow_succ, Nat.succ_mul]
      omega
    · rw [Nat.succ_div_of_not_dvd h, pow_succ]
      omega

/-- Compute the sparse difference polynomial in binary lanes. Most divisors give zero or one jump. -/
def jumpWord (w d lo n : ℕ) : ℕ :=
  let count := (lo + n) / d - lo / d
  if count = 0 then 0 else
    (if count = 1 then 1 else geometric (2 ^ (w * d)) count) <<< (w * (d - lo % d))

theorem jumpWord_correct {w d : ℕ} (hw : 0 < w) (hd : 0 < d) (lo n : ℕ) :
    jumpWord w d lo n = floorJumps (2 ^ w) d lo n := by
  have hb : 2 ≤ (2 : ℕ) ^ (w * d) := Nat.le_self_pow (Nat.mul_pos hw hd).ne' _
  simp only [jumpWord, floorJumps, ← pow_mul, Nat.shiftLeft_eq]
  split_ifs with h0 h1
  · simp [h0, geometric]
  · simp [h1, geometric, Nat.div_self (show 0 < 2 ^ (w*d) - 1 by omega)]
  · exact Nat.mul_comm _ _

/-- Divisor and coefficient pairs for a linear combination of floors. -/
abbrev Kernel := List (ℕ × ℤ)

def value (c : Kernel) (k : ℕ) : ℤ := (c.map (fun t ↦ t.2 * ((k / t.1 : ℕ) : ℤ))).sum

def jumps (c : Kernel) (w lo n : ℕ) : ℤ :=
  (c.map (fun t ↦ t.2 * (jumpWord w t.1 lo n : ℤ))).sum

def signedPack (b n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range n, f i * (b : ℤ) ^ i

private theorem signedPack_cons (c : Kernel) (t : ℕ × ℤ) (b lo n : ℕ) :
    signedPack b n (fun i ↦ value (t :: c) (lo + i)) =
      t.2 * (pack b n (fun i ↦ (lo + i) / t.1) : ℤ) +
      signedPack b n (fun i ↦ value c (lo + i)) := by
  simp only [signedPack, pack, value, List.map_cons, List.sum_cons, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem kernelBlock_mul (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w) (lo n : ℕ) :
    (((2 : ℤ) ^ w) - 1) * signedPack (2 ^ w) n (fun i ↦ value c (lo + i)) +
      value c lo + jumps c w lo n = value c (lo + n) * (2 : ℤ) ^ (w * n) := by
  have hb : 2 ≤ (2 : ℕ) ^ w := Nat.le_self_pow hw.ne' _
  induction c with
  | nil => simp [signedPack, value, jumps]
  | cons t c ih =>
    have hpos : 0 < t.1 := hc t (by simp)
    have hi := ih (fun s hs ↦ hc s (by simp [hs]))
    have hs := floorBlock_mul hb hpos lo n
    have ht : (((2 : ℤ) ^ w) - 1) * (pack (2 ^ w) n (fun i ↦ (lo + i) / t.1) : ℤ) +
        ((lo / t.1 : ℕ) : ℤ) + (jumpWord w t.1 lo n : ℤ) =
        (((lo + n) / t.1 : ℕ) : ℤ) * (2 : ℤ) ^ (w*n) := by
      rw [jumpWord_correct hw hpos, pow_mul]
      have hh := congrArg (fun z : ℕ ↦ (z : ℤ)) hs
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2^w by omega),
        Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hh
    rw [signedPack_cons]
    simp only [value, jumps, List.map_cons, List.sum_cons] at hi ⊢
    linear_combination t.2 * ht + hi

/-- Signed packed polynomial, computed from two endpoints and the locations of jumps. -/
def kernelWord (c : Kernel) (w lo n : ℕ) : ℤ :=
  (value c (lo + n) * (2 : ℤ) ^ (w*n) - value c lo - jumps c w lo n) / ((2 : ℤ) ^ w - 1)

theorem kernelWord_correct (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ}
    (hw : 0 < w) (lo n : ℕ) :
    kernelWord c w lo n = signedPack (2 ^ w) n (fun i ↦ value c (lo + i)) := by
  have h := kernelBlock_mul c hc hw lo n
  have hn : 0 < (2 : ℤ)^w - 1 := by
    have h2 : (2 : ℕ) ≤ 2^w := Nat.le_self_pow hw.ne' _
    have h3 : (2 : ℤ) ≤ 2^w := by exact_mod_cast h2
    omega
  unfold kernelWord
  rw [show value c (lo + n) * (2 : ℤ) ^ (w * n) - value c lo - jumps c w lo n =
        ((2 : ℤ) ^ w - 1) * signedPack (2 ^ w) n (fun i ↦ value c (lo + i)) by omega]
  exact Int.mul_ediv_cancel_left _ hn.ne'

/-- A signed digit chosen symmetrically around zero. -/
def centerDigit (b z : ℤ) : ℤ := (z + b / 2) % b - b / 2

/-- Sum of the absolute values of all (integral) coefficients. -/
def mass (c : Kernel) : ℕ := (c.map (fun t ↦ t.2.natAbs)).sum

theorem value_bounds (c : Kernel) (k : ℕ) :
    -(mass c * k : ℤ) ≤ value c k ∧ value c k ≤ mass c * k := by
  induction c with
  | nil => simp [mass, value]
  | cons t c ih =>
    have ht : -(t.2.natAbs : ℤ) ≤ t.2 ∧ t.2 ≤ t.2.natAbs := by omega
    have hk : (0 : ℤ) ≤ ((k / t.1 : ℕ) : ℤ) := by positivity
    have hle : ((k / t.1 : ℕ) : ℤ) ≤ k := by exact_mod_cast Nat.div_le_self k t.1
    have habs : (0 : ℤ) ≤ t.2.natAbs := by positivity
    have hu := mul_le_mul_of_nonneg_right ht.2 hk
    have hl := mul_le_mul_of_nonneg_right ht.1 hk
    have hm := mul_le_mul_of_nonneg_left hle habs
    simp only [mass, value, List.map_cons, List.sum_cons, Nat.cast_add, add_mul] at ih ⊢
    rw [neg_mul] at hl
    omega

private theorem signedPack_add_length (b m n : ℕ) (f : ℕ → ℤ) :
    signedPack b (m+n) f =
      signedPack b m f + (b:ℤ)^m * signedPack b n (fun i ↦ f (m+i)) := by
  simp only [signedPack, sum_range_add, pow_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem signedPack_bounds {b : ℕ} (hb : 0 < b) (n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ i < n, -((b : ℤ) - 1) ≤ 2 * f i ∧ 2 * f i ≤ (b : ℤ) - 1) :
    -((b:ℤ)^n - 1) ≤ 2 * signedPack b n f ∧ 2 * signedPack b n f ≤ (b:ℤ)^n - 1 := by
  induction n with
  | zero => simp [signedPack]
  | succ n ih =>
    have h := ih (fun i hi ↦ hf i (by omega))
    have hn := hf n (by omega)
    have hp : 0 ≤ (b:ℤ)^n := by positivity
    have h₁ := mul_le_mul_of_nonneg_right hn.1 hp
    have h₂ := mul_le_mul_of_nonneg_right hn.2 hp
    rw [show signedPack b (n+1) f = signedPack b n f + f n * (b:ℤ)^n by
      simp [signedPack, sum_range_succ], pow_succ]
    constructor
    · linarith only [h.1, h₁]
    · linarith only [h.2, h₂]

/-- A geometric word computed by doubling, using a recursion bound to keep kernel reduction cheap. -/
def pulseAux (g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n = 0 then 0 else if n = 1 then 1 else
      let m := n / 2
      let a := pulseAux g fuel m
      a + (a <<< (g*m)) + (if n % 2 = 0 then 0 else 1 <<< (g*(m+m)))

private theorem geom_double (g n : ℕ) : (∑ j ∈ range (n+n), (2 ^ g : ℕ)^j) =
    (∑ j ∈ range n, (2 ^ g : ℕ)^j) + ((∑ j ∈ range n, (2 ^ g : ℕ)^j) <<< (g*n)) := by
  rw [sum_range_add, Nat.shiftLeft_eq, Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add, pow_mul, Nat.mul_comm]

theorem pulseAux_correct (g fuel n : ℕ) (h : n < 2^fuel) :
    pulseAux g fuel n = ∑ j ∈ range n, (2 ^ g : ℕ)^j := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    simp [pulseAux]
  | succ fuel ih =>
    rw [pulseAux]
    split
    · rename_i h0; subst n; simp
    · split
      · rename_i h1; subst n; simp
      · have hm : n / 2 < 2^fuel := by rw [pow_succ] at h; omega
        dsimp only
        rw [ih _ hm, ← geom_double]
        by_cases hp : n % 2 = 0
        · have he : n / 2 + n / 2 = n := by omega
          rw [if_pos hp, add_zero, he]
        · have he : n / 2 + n / 2 + 1 = n := by omega
          rw [if_neg hp, Nat.shiftLeft_eq, one_mul, pow_mul, ← sum_range_succ, he]

/-- Binary pulses at a period and phase, with no division by a large integer. -/
def quickJump (w d lo n : ℕ) : ℕ :=
  let reps := (lo + n) / d - lo / d
  if reps = 0 then 0 else if reps = 1 then 1 <<< (w * (d-lo%d)) else
    pulseAux (w*d) (reps.log2+1) reps <<< (w*(d-lo%d))

theorem quickJump_correct {w d : ℕ} (hw : 0 < w) (hd : 0 < d) (lo n : ℕ) :
    quickJump w d lo n = jumpWord w d lo n := by
  unfold quickJump jumpWord
  dsimp only
  split_ifs with h0 h1 <;> try rfl
  rw [pulseAux_correct _ _ _ Nat.lt_log2_self, geometric,
    ← Nat.geomSum_eq (Nat.le_self_pow (Nat.mul_pos hw hd).ne' 2)]

/-- Evaluates the same signed word with binary geometric blocks. -/
def fastWord (c : Kernel) (w lo n : ℕ) : ℤ :=
  let z := c.foldl (fun a t ↦ a + t.2 * (quickJump w t.1 lo n : ℤ)) 0
  (value c (lo+n) * ((1 <<< (w*n) : ℕ) : ℤ) - value c lo - z) / (((1 <<< w : ℕ) : ℤ)-1)

theorem fastWord_correct (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w)
    (lo n : ℕ) : fastWord c w lo n = signedPack (2^w) n (fun i ↦ value c (lo+i)) := by
  have hj : ∀ a : ℤ, c.foldl (fun z t ↦ z + t.2 * (quickJump w t.1 lo n : ℤ)) a =
      a + jumps c w lo n := by
    induction c with
    | nil => simp [jumps]
    | cons t ts ih =>
      intro a
      simp only [List.foldl_cons, jumps, List.map_cons, List.sum_cons]
      rw [ih (fun p hp ↦ hc p (by simp [hp])), quickJump_correct hw (hc t (by simp))]
      simp only [jumps]
      ring
  rw [← kernelWord_correct c hc hw lo n, fastWord, hj 0]
  simp [kernelWord, Nat.shiftLeft_eq]

private theorem floor_cross_le (a b d : ℕ) (hd : 0 < d) :
    a * (b / d) ≤ b * (a / d + 1) := by
  calc
    _ ≤ (d * (a / d + 1)) * (b / d) :=
      Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ a hd).le
    _ = (d*(b/d))*(a/d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

/-- Integer-ratio comparison cancels the large common linear term of the floor combination. -/
theorem cross_error (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) (k q : ℕ) :
    |(q:ℤ)*value c k - (k:ℤ)*value c q| ≤ mass c * ((q:ℤ)+k) := by
  induction c with
  | nil => simp [mass, value]
  | cons t c ih =>
    have hd := hc t (by simp)
    have h1 : (q:ℤ)*((k/t.1:ℕ):ℤ) ≤ (k:ℤ)*(((q/t.1:ℕ):ℤ)+1) := by
      exact_mod_cast floor_cross_le q k t.1 hd
    have h2 : (k:ℤ)*((q/t.1:ℕ):ℤ) ≤ (q:ℤ)*(((k/t.1:ℕ):ℤ)+1) := by
      exact_mod_cast floor_cross_le k q t.1 hd
    have hx : |(q:ℤ)*((k/t.1:ℕ):ℤ) - (k:ℤ)*((q/t.1:ℕ):ℤ)| ≤ (q:ℤ)+k := by
      rw [abs_le]
      constructor <;> linarith
    have hi := ih (fun s hs ↦ hc s (by simp [hs]))
    simp only [mass, value, List.map_cons, List.sum_cons, Nat.cast_add] at hi ⊢
    exact (calc
      _ = |t.2 * ((q:ℤ)*((k/t.1:ℕ):ℤ) - (k:ℤ)*((q/t.1:ℕ):ℤ)) +
        ((q:ℤ) * (List.map (fun t : ℕ × ℤ ↦ t.2 * ((k/t.1:ℕ):ℤ)) c).sum -
        (k:ℤ) * (List.map (fun t : ℕ × ℤ ↦ t.2 * ((q/t.1:ℕ):ℤ)) c).sum)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, add_mul, Int.natCast_natAbs]
        exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hi)

end A165660ElementaryPsi

/-!
# Elementary Chebyshev–Sylvester bounds

Extracted from the open-math-agents proof of Colton's conjecture, from the beginning
of namespace ColtonChebyshev through psi_upper. Source file
proofs/OeisA111291.colton_conjecture.lean at 44f8b98cfceffcdc6724c7b858cf8144dff3f695.
The factorial identities are used in the A165660 elementary tail bounds.
-/

namespace ColtonChebyshev

open Finset Real Chebyshev ArithmeticFunction

/- ### Part 1: Elementary logarithm bounds (`log 2, log 3, log 5, log 7, log 50`) -/

private lemma log_seven_bounds :
    (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.945910150 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  norm_num at h1
  have hlog7 : Real.log 7 = 3 * Real.log 2 + Real.log (7 / 8) := by
    have hmul : (7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (7 / 8) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  rw [abs_le] at h1
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  constructor <;> linarith

noncomputable def T (x : ℝ) : ℝ := ∑ m ∈ Icc 1 ⌊x⌋₊, Real.log m

private lemma T_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ T n ∧
    T n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  have hT (k : ℕ) : T k = ∑ m ∈ Icc 1 k, Real.log m := by
    simp [T]
  rw [hT]
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    push_cast
    constructor
    · have h1 : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
      have h2 : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left h1 hk_pos.le
        have : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by field_simp; ring
        linarith
      linarith [ih.1]
    · have h1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : ((k : ℝ) + 1) * (Real.log k - Real.log ((k : ℝ) + 1)) ≤ -1 := by
        have hmul := mul_le_mul_of_nonneg_left h1 hk1_pos.le
        have : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      linarith [ih.2]

private lemma T_stirling {x : ℝ} (hx : 1 ≤ x) :
    |T x - (x * Real.log x - x + 1)| ≤ Real.log x := by
  set n : ℕ := ⌊x⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx_pos : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hTn : T x = T n := by simp [T, n]
  obtain ⟨hlo, hhi⟩ := T_nat_bounds hn1
  rw [hTn]
  have hlogN_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogN_le : Real.log n ≤ Real.log x := Real.log_le_log hn_pos hnx
  -- f(n) ≤ f(x) via log(n/x) ≤ n/x - 1
  have hf_le : (n : ℝ) * Real.log n - n + 1 ≤ x * Real.log x - x + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / x by positivity)
    rw [Real.log_div hn_pos.ne' hx_pos.ne'] at h1
    have h2 : x * (Real.log n - Real.log x) ≤ (n : ℝ) - x := by
      have hmul := mul_le_mul_of_nonneg_left h1 hx_pos.le
      have : x * ((n : ℝ) / x - 1) = (n : ℝ) - x := by field_simp
      linarith
    have h3 : (x - n) * Real.log n ≥ 0 := mul_nonneg (by linarith) hlogN_nonneg
    nlinarith
  -- f(x) - f(n) ≤ log x via log(x/n) ≤ x/n - 1
  have hf_diff : (x * Real.log x - x + 1) - ((n : ℝ) * Real.log n - n + 1) ≤ Real.log x := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x / n by positivity)
    rw [Real.log_div hx_pos.ne' hn_pos.ne'] at h1
    have h2 : (n : ℝ) * (Real.log x - Real.log n) ≤ x - n := by
      have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have : (n : ℝ) * (x / n - 1) = x - n := by field_simp
      linarith
    have h3 : (x - n) * Real.log x ≤ 1 * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith) hlogx_nonneg
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/- ### Part 3: The Chebyshev identity `T(x) = ∑_{k=1}^{⌊x⌋} ψ(x/k)` and Abel summation -/

private lemma floor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have hk_posR : (0 : ℝ) < k := by exact_mod_cast hk_pos
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hk_pos]
    have h1 : (⌊x / (k : ℝ)⌋₊ : ℝ) ≤ x / k := Nat.floor_le (by positivity)
    have h2 : ((⌊x / (k : ℝ)⌋₊ * k : ℕ) : ℝ) ≤ x := by
      push_cast
      exact (le_div_iff₀ hk_posR).mp h1
    exact Nat.le_floor h2
  · apply Nat.le_floor
    rw [le_div_iff₀ hk_posR]
    calc ((⌊x⌋₊ / k : ℕ) : ℝ) * k = ((⌊x⌋₊ / k * k : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ k
      _ ≤ x := Nat.floor_le hx

private lemma T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ k ∈ Icc 1 ⌊x⌋₊, ψ (x / k) := by
  set N := ⌊x⌋₊
  have h1 : T x = ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d := by
    unfold T
    refine sum_congr rfl fun m _ => ?_
    exact vonMangoldt_sum.symm
  have h2 : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d =
      ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / k), Λ d := by
    rw [Finset.sum_sigma' (Icc 1 N) (fun m => m.divisors) (fun _ d => Λ d),
        Finset.sum_sigma' (Icc 1 N) (fun k => Icc 1 (N / k)) (fun _ d => Λ d)]
    refine sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hm1, hmN⟩, hdvd, hm0⟩ := hp
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      have hqN : m / d ≤ N := (Nat.div_le_self m d).trans hmN
      have hdq : d ≤ N / (m / d) := by
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : d * (m / d) = m := Nat.mul_div_cancel' hdvd
        omega
      exact ⟨⟨hq_pos, hqN⟩, ⟨hd_pos, hdq⟩⟩
    · rintro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hq, rfl⟩ := heq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      have hm1 : m₁ = d₁ * (m₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
      have hm2 : m₂ = d₁ * (m₂ / d₁) := (Nat.mul_div_cancel' hp₂.2.1).symm
      have hm : m₁ = m₂ := by rw [hm1, hm2, hq]
      subst hm; rfl
    · rintro ⟨k, d⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      obtain ⟨⟨hk1, hkN⟩, ⟨hd1, hdk⟩⟩ := hp
      have hkdN : k * d ≤ N := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hdk
        linarith
      have hkd1 : 1 ≤ k * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
      refine ⟨⟨k * d, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hkd1, hkdN⟩, dvd_mul_left d k, by omega⟩
      · simp [Nat.mul_div_cancel _ (by omega : 0 < d)]
    · rintro ⟨m, d⟩ _
      rfl
  rw [h1, h2]
  refine sum_congr rfl fun k _ => ?_
  rw [psi_eq_sum_Icc, floor_div_natCast_eq hx k]
  have hIcc : Icc 0 (N / k) = insert 0 (Icc 1 (N / k)) := by
    ext n; simp only [mem_Icc, mem_insert]
    have : 0 ≤ N / k := Nat.zero_le _
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp

private lemma T_div_eq_sum_dvd {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    T (x / d) = ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => d ∣ k), ψ (x / k) := by
  rw [T_eq_sum_psi (by positivity), floor_div_natCast_eq hx d]
  refine sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_Icc, mem_filter] at hm ⊢
    have hdm : d * m ≤ ⌊x⌋₊ := by
      have := (Nat.le_div_iff_mul_le hd).mp hm.2
      linarith
    exact ⟨⟨by nlinarith, hdm⟩, dvd_mul_right d m⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, m, rfl⟩ := hk
    have hm1 : 1 ≤ m := by
      by_contra h
      have : m = 0 := by omega
      subst this; omega
    have hmN : m ≤ ⌊x⌋₊ / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    exact ⟨m, mem_Icc.mpr ⟨hm1, hmN⟩, rfl⟩
  · intro m _
    push_cast
    rw [div_div]

private lemma abel_sum_Icc (h a : ℕ → ℝ) (N : ℕ) (h0 : h 0 = 0) (ha : a (N + 1) = 0) :
    ∑ k ∈ Icc 1 N, (h k - h (k - 1)) * a k =
      ∑ k ∈ Icc 1 N, h k * (a k - a (k + 1)) := by
  have aux : ∀ M, ∑ k ∈ Icc 1 M, (h k - h (k - 1)) * a k =
      h M * a (M + 1) + ∑ k ∈ Icc 1 M, h k * (a k - a (k + 1)) := by
    intro M
    induction M with
    | zero => simp [h0]
    | succ M ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1),
          sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [aux N, ha]
  ring

/- ### Part 4: Periodic `D = 2520` linear combinations -/

private def evalH (L : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) 0

private lemma evalH_cons_aux (L : List (ℕ × ℤ)) (k : ℕ) (init : ℤ) :
    L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) init =
      init + L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + x.2 * ((k / x.1 : ℕ) : ℤ)), ih (x.2 * ((k / x.1 : ℕ) : ℤ))]
    ring

private lemma evalH_eq_sum (L : List (ℕ × ℤ)) (k : ℕ) :
    evalH L k = (L.map (fun p => p.2 * ((k / p.1 : ℕ) : ℤ))).sum := by
  unfold evalH
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, zero_add]
    rw [evalH_cons_aux, ih]

private lemma evalH_zero (L : List (ℕ × ℤ)) : evalH L 0 = 0 := by
  rw [evalH_eq_sum]
  induction L with
  | nil => simp
  | cons x xs ih => simp

private lemma evalH_sub_pred (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    {k : ℕ} (hk : 1 ≤ k) :
    evalH L k - evalH L (k - 1) =
      (L.map (fun p => if p.1 ∣ k then p.2 else 0)).sum := by
  rw [evalH_eq_sum, evalH_eq_sum]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hxpos : 0 < x.1 := hpos x (List.mem_cons_self ..)
    have hxs := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
    have hdiv : ((k / x.1 : ℕ) : ℤ) - (((k - 1) / x.1 : ℕ) : ℤ) =
        if x.1 ∣ k then 1 else 0 := by
      split_ifs with hd
      · have hstep : k / x.1 = (k - 1) / x.1 + 1 := by
          obtain ⟨q, rfl⟩ := hd
          cases q with
          | zero => simp at hk
          | succ q' =>
            have h1 : (x.1 * (q' + 1)) / x.1 = q' + 1 := Nat.mul_div_cancel_left (q' + 1) hxpos
            have heq : x.1 * (q' + 1) - 1 = x.1 * q' + (x.1 - 1) := by
              rw [Nat.mul_succ]; omega
            have h2 : (x.1 * (q' + 1) - 1) / x.1 = q' := by
              rw [heq, Nat.mul_add_div hxpos, Nat.div_eq_of_lt (by omega : x.1 - 1 < x.1)]
              omega
            rw [h1, h2]
        omega
      · have hstep : k / x.1 = (k - 1) / x.1 := by
          have hmod : k % x.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
          have hlt : k % x.1 < x.1 := Nat.mod_lt k hxpos
          have h1 : k = x.1 * (k / x.1) + k % x.1 := (Nat.div_add_mod k x.1).symm
          have h2 : k - 1 = x.1 * (k / x.1) + (k % x.1 - 1) := by omega
          rw [h2, Nat.mul_add_div hxpos, Nat.div_eq_of_lt (by omega : k % x.1 - 1 < x.1)]
          omega
        omega
    have hmul : x.2 * ((k / x.1 : ℕ) : ℤ) - x.2 * (((k - 1) / x.1 : ℕ) : ℤ) =
        if x.1 ∣ k then x.2 else 0 := by
      calc x.2 * ((k / x.1 : ℕ) : ℤ) - x.2 * (((k - 1) / x.1 : ℕ) : ℤ)
          = x.2 * (((k / x.1 : ℕ) : ℤ) - (((k - 1) / x.1 : ℕ) : ℤ)) := by ring
        _ = x.2 * (if x.1 ∣ k then 1 else 0) := by rw [hdiv]
        _ = if x.1 ∣ k then x.2 else 0 := by split_ifs <;> ring
    linarith

private lemma evalH_add (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (k : ℕ) :
    evalH L (k + D) = evalH L k + evalH L D := by
  rw [evalH_eq_sum, evalH_eq_sum, evalH_eq_sum]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨hxpos, hxd⟩ := hdvd x (List.mem_cons_self ..)
    have hdiv : (k + D) / x.1 = k / x.1 + D / x.1 := by
      obtain ⟨q, rfl⟩ := hxd
      rw [Nat.add_mul_div_left k q hxpos, Nat.mul_div_cancel_left q hxpos]
    have hxs := ih (fun p hp => hdvd p (List.mem_cons_of_mem _ hp))
    rw [hdiv, hxs]
    push_cast
    ring

private lemma evalH_periodic (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0) (k : ℕ) :
    evalH L (k + D) = evalH L k := by
  rw [evalH_add L D hdvd k, hbal, add_zero]

private lemma evalH_mod (L : List (ℕ × ℤ)) (D : ℕ) (_hD : 0 < D)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0) (k : ℕ) :
    evalH L k = evalH L (k % D) := by
  have h1 : ∀ q, evalH L (k % D + D * q) = evalH L (k % D) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, evalH_periodic L D hdvd hbal, ih]
  have hdiv : k = k % D + D * (k / D) := by
    have := Nat.div_add_mod k D
    omega
  conv_lhs => rw [hdiv]
  exact h1 (k / D)

private lemma list_sum_T_eq_abel (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    {x : ℝ} (hx : 0 ≤ x) :
    (L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum =
      ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH L k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) := by
  have hstep : (L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum =
      ∑ k ∈ Icc 1 ⌊x⌋₊,
        ((L.map (fun p => if p.1 ∣ k then (p.2 : ℝ) else 0)).sum * ψ (x / k)) := by
    induction L with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      have hypos : 0 < y.1 := hpos y (List.mem_cons_self ..)
      have hys := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
      rw [hys, T_div_eq_sum_dvd hx hypos, mul_sum, sum_filter]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
  rw [hstep]
  have hcast_map : ∀ (L' : List (ℕ × ℤ)) (k : ℕ),
      (((L'.map (fun p => if p.1 ∣ k then p.2 else 0)).sum : ℤ) : ℝ) =
      (L'.map (fun p => if p.1 ∣ k then (p.2 : ℝ) else 0)).sum := by
    intro L' k
    induction L' with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      split_ifs <;> simp
  have hcongr : ∀ k ∈ Icc 1 ⌊x⌋₊,
      (L.map (fun p => if p.1 ∣ k then (p.2 : ℝ) else 0)).sum * ψ (x / k) =
      ((evalH L k : ℝ) - (evalH L (k - 1) : ℝ)) * ψ (x / k) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hdiff := evalH_sub_pred L hpos hk1
    have hcast : ((evalH L k : ℝ) - (evalH L (k - 1) : ℝ)) =
        (L.map (fun p => if p.1 ∣ k then (p.2 : ℝ) else 0)).sum := by
      rw [← Int.cast_sub, hdiff, hcast_map]
    rw [hcast]
  rw [sum_congr rfl hcongr]
  have h0 : ((evalH L 0 : ℤ) : ℝ) = 0 := by simp [evalH_zero]
  have ha : ψ (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
    apply psi_eq_zero_of_lt_two
    have hlt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one x
    have hpos1 : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have : x / ((⌊x⌋₊ + 1 : ℕ) : ℝ) < 1 := (div_lt_one hpos1).mpr hlt
    linarith
  exact abel_sum_Icc (fun k => (evalH L k : ℝ)) (fun k => ψ (x / k)) ⌊x⌋₊ h0 ha

/- ### Part 5: Stirling linear-combination estimate -/

private def sumC (L : List (ℕ × ℤ)) : ℤ := (L.map (fun p => p.2)).sum

private def l1C (L : List (ℕ × ℤ)) : ℤ := (L.map (fun p => |p.2|)).sum

private lemma list_mul_bal_aux (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) :
    (D : ℝ) * (L.map (fun p => (p.2 : ℝ) / p.1)).sum =
      ((L.map (fun p => p.2 * ((D / p.1 : ℕ) : ℤ))).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    obtain ⟨hypos, hyd⟩ := hdvd y (List.mem_cons_self ..)
    have hys := ih (fun p hp => hdvd p (List.mem_cons_of_mem _ hp))
    rw [mul_add, hys]
    congr 1
    have hyposR : (0 : ℝ) < y.1 := by exact_mod_cast hypos
    have hdiv : ((D / y.1 : ℕ) : ℝ) * (y.1 : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hyd
    field_simp
    rw [← hdiv]
    ring

private lemma list_sum_T_stirling (L : List (ℕ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0)
    {x : ℝ} (hx : (D : ℝ) ≤ x) :
    |(L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
      ((-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x + (sumC L : ℝ))| ≤
      (l1C L : ℝ) * Real.log x := by
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hD) hx
  have hx_pos : 0 < x := by linarith
  have hbal_real : (L.map (fun p => (p.2 : ℝ) / p.1)).sum = 0 := by
    have hbal_eq := evalH_eq_sum L D
    rw [hbal] at hbal_eq
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hmul := list_mul_bal_aux L D hdvd
    rw [← hbal_eq] at hmul
    simp only [Int.cast_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hD_pos.ne'
  have hmain : (L.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum =
      (-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x + (sumC L : ℝ) := by
    have hexpand : ∀ L' : List (ℕ × ℤ), (∀ p ∈ L', 0 < p.1) →
        (L'.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum =
        (L'.map (fun p => (p.2 : ℝ) / p.1)).sum * (x * Real.log x - x) -
        (L'.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum * x +
        (sumC L' : ℝ) := by
      intro L' hpos'
      induction L' with
      | nil => simp [sumC]
      | cons y ys ih =>
        have hypos : 0 < y.1 := hpos' y (List.mem_cons_self ..)
        have hyposR : (0 : ℝ) < y.1 := by exact_mod_cast hypos
        have hys := ih (fun p hp => hpos' p (List.mem_cons_of_mem _ hp))
        simp only [List.map_cons, List.sum_cons, sumC, Int.cast_add] at hys ⊢
        rw [hys, Real.log_div hx_pos.ne' hyposR.ne']
        ring
    rw [hexpand L (fun p hp => (hdvd p hp).1), hbal_real]
    ring
  rw [← hmain]
  -- Bound difference term-by-term
  have hdiff : ∀ L' : List (ℕ × ℤ), (∀ p ∈ L', 0 < p.1 ∧ p.1 ≤ D) →
      |(L'.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
        (L'.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum| ≤
        (l1C L' : ℝ) * Real.log x := by
    intro L' hbd
    induction L' with
    | nil => simp [l1C]
    | cons y ys ih =>
      obtain ⟨hypos, hyD⟩ := hbd y (List.mem_cons_self ..)
      have hys := ih (fun p hp => hbd p (List.mem_cons_of_mem _ hp))
      have hyposR : (0 : ℝ) < y.1 := by exact_mod_cast hypos
      have hy1 : (1 : ℝ) ≤ y.1 := by exact_mod_cast hypos
      have hxy1 : 1 ≤ x / y.1 := by
        rw [one_le_div hyposR]
        exact le_trans (by exact_mod_cast hyD) hx
      have hst := T_stirling hxy1
      have hlog_le : Real.log (x / y.1) ≤ Real.log x := by
        apply Real.log_le_log (by positivity)
        exact div_le_self hx_pos.le hy1
      simp only [List.map_cons, List.sum_cons, l1C, Int.cast_add, Int.cast_abs]
      have hrew : ((y.2 : ℝ) * T (x / y.1) +
            (ys.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum) -
          ((y.2 : ℝ) * ((x / y.1) * Real.log (x / y.1) - x / y.1 + 1) +
            (ys.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum) =
          (y.2 : ℝ) * (T (x / y.1) - ((x / y.1) * Real.log (x / y.1) - x / y.1 + 1)) +
          ((ys.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
            (ys.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum) := by
        ring
      rw [hrew]
      have hterm : |(y.2 : ℝ) * (T (x / y.1) - ((x / y.1) * Real.log (x / y.1) - x / y.1 + 1))| ≤
          |(y.2 : ℝ)| * Real.log x := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hst.trans hlog_le) (abs_nonneg _)
      calc _ ≤ |(y.2 : ℝ) * (T (x / y.1) - ((x / y.1) * Real.log (x / y.1) - x / y.1 + 1))| +
               |(ys.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
                 (ys.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum| :=
            abs_add_le _ _
        _ ≤ |(y.2 : ℝ)| * Real.log x + (l1C ys : ℝ) * Real.log x := add_le_add hterm hys
        _ = (|(y.2 : ℝ)| + (l1C ys : ℝ)) * Real.log x := by ring
  exact hdiff L (fun p hp => ⟨(hdvd p hp).1, Nat.le_of_dvd hD (hdvd p hp).2⟩)

/- ### Part 6: Concrete `D = 2520` identities for lower and upper `ψ` bounds -/

private def upList : List (ℕ × ℤ) := [
  (1, 7), (2, -7), (3, -7), (5, -7), (6, 7), (7, -7), (10, 7), (12, -7),
  (14, 2), (15, 5), (18, -7), (20, -2), (21, 2), (28, 5), (30, -12), (36, 7),
  (40, -5), (42, -4), (45, -5), (60, 9), (63, -2), (70, -2), (84, 1), (90, 15),
  (105, -7), (120, 1), (126, 6), (140, 7), (168, -4), (180, -11), (210, 12),
  (252, -10), (280, -4), (315, 8), (420, -6), (504, 7), (630, -8), (840, -3),
  (1260, -7), (2520, -8)
]

private lemma upList_dvd : ∀ p ∈ upList, 0 < p.1 ∧ p.1 ∣ 2520 := by decide +kernel
private lemma upList_bal : evalH upList 2520 = 0 := by decide +kernel
private lemma upList_sumC : sumC upList = -34 := by decide +kernel
private lemma upList_l1C : l1C upList = 250 := by decide +kernel

set_option maxHeartbeats 0 in
private lemma upList_h_nonneg : ∀ k : Fin 2520, 0 ≤ evalH upList k.val := by decide +kernel

set_option maxHeartbeats 0 in
private lemma upList_h_ge_7 : ∀ k : Fin 36, 1 ≤ k.val → 7 ≤ evalH upList k.val := by decide +kernel

-- Helper: computable 2,3,5,7-adic valuations for divisors of 2520
private def vp (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % p = 0 then 1 + vp p fuel (n / p) else 0

private def v2 (n : ℕ) : ℕ := vp 2 10 n
private def v3 (n : ℕ) : ℕ := vp 3 10 n
private def v5 (n : ℕ) : ℕ := vp 5 10 n
private def v7 (n : ℕ) : ℕ := vp 7 10 n

private lemma log_eq_2357 {d : ℕ} (h : d = 2 ^ v2 d * 3 ^ v3 d * 5 ^ v5 d * 7 ^ v7 d) :
    Real.log (d : ℝ) = (v2 d : ℝ) * Real.log 2 + (v3 d : ℝ) * Real.log 3 +
      (v5 d : ℝ) * Real.log 5 + (v7 d : ℝ) * Real.log 7 := by
  have hd : (d : ℝ) = (2 : ℝ) ^ v2 d * (3 : ℝ) ^ v3 d * (5 : ℝ) ^ v5 d * (7 : ℝ) ^ v7 d := by
    exact_mod_cast h
  rw [hd, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

private lemma coeff_decomp (L : List (ℕ × ℤ))
    (hfac : ∀ p ∈ L, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1) :
    (-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) =
      (-(L.map (fun p => (p.2 : ℝ) * (v2 p.1 : ℝ) / p.1)).sum) * Real.log 2 +
      (-(L.map (fun p => (p.2 : ℝ) * (v3 p.1 : ℝ) / p.1)).sum) * Real.log 3 +
      (-(L.map (fun p => (p.2 : ℝ) * (v5 p.1 : ℝ) / p.1)).sum) * Real.log 5 +
      (-(L.map (fun p => (p.2 : ℝ) * (v7 p.1 : ℝ) / p.1)).sum) * Real.log 7 := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    have hy := log_eq_2357 (hfac y (List.mem_cons_self ..))
    have hys := ih (fun p hp => hfac p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons] at hys ⊢
    rw [hy]
    have hrew : -((y.2 : ℝ) / y.1 * ((v2 y.1 : ℝ) * Real.log 2 + (v3 y.1 : ℝ) * Real.log 3 +
        (v5 y.1 : ℝ) * Real.log 5 + (v7 y.1 : ℝ) * Real.log 7) +
        (ys.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) =
      -((y.2 : ℝ) * (v2 y.1 : ℝ) / y.1) * Real.log 2 -
      ((y.2 : ℝ) * (v3 y.1 : ℝ) / y.1) * Real.log 3 -
      ((y.2 : ℝ) * (v5 y.1 : ℝ) / y.1) * Real.log 5 -
      ((y.2 : ℝ) * (v7 y.1 : ℝ) / y.1) * Real.log 7 +
      (-(ys.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) := by ring
    rw [hrew, hys]
    ring

private lemma upList_fac :
    ∀ p ∈ upList, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1 := by
  decide +kernel

private lemma sum_rat_mul_aux (L : List (ℕ × ℤ)) (f : ℕ → ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) :
    (2520 : ℝ) * (L.map (fun p => (p.2 : ℝ) * (f p.1 : ℝ) / p.1)).sum =
      ((L.map (fun p => p.2 * (f p.1 : ℤ) * ((2520 / p.1 : ℕ) : ℤ))).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hypos, hyd⟩ := hdvd y (List.mem_cons_self ..)
    have hys := ih (fun p hp => hdvd p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, hys]
    congr 1
    have hyposR : (0 : ℝ) < y.1 := by exact_mod_cast hypos
    have hdiv : ((2520 / y.1 : ℕ) : ℝ) * (y.1 : ℝ) = 2520 := by
      exact_mod_cast Nat.div_mul_cancel hyd
    field_simp
    rw [← hdiv]
    ring

private lemma sum_rat_eq (L : List (ℕ × ℤ)) (f : ℕ → ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) (val : ℤ)
    (hcheck : (L.map (fun p => p.2 * (f p.1 : ℤ) * ((2520 / p.1 : ℕ) : ℤ))).sum = val) :
    (-(L.map (fun p => (p.2 : ℝ) * (f p.1 : ℝ) / p.1)).sum) = -(val : ℝ) / 2520 := by
  have hmul := sum_rat_mul_aux L f hdvd
  rw [hcheck] at hmul
  linarith

private lemma upList_A_le :
    -(upList.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum ≤ (7.18550 : ℝ) := by
  rw [coeff_decomp upList upList_fac]
  rw [sum_rat_eq upList v2 upList_dvd (-7624) (by decide +kernel)]
  rw [sum_rat_eq upList v3 upList_dvd (-5316) (by decide +kernel)]
  rw [sum_rat_eq upList v5 upList_dvd (-2155) (by decide +kernel)]
  rw [sum_rat_eq upList v7 upList_dvd (-1806) (by decide +kernel)]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  have h7 := log_seven_bounds.2
  linarith

/- ### Part 7: Main `ψ` and `θ` bounds -/

private lemma psi_div_diff_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ψ (x / k) - ψ (x / (k + 1 : ℕ)) := by
  apply sub_nonneg.mpr
  apply psi_mono
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact div_le_div_of_nonneg_left hx hk_pos (by exact_mod_cast (show k ≤ k + 1 by omega))

private lemma sum_psi_diff_telescope (x : ℝ) (M : ℕ) :
    ∑ k ∈ Icc 1 M, (ψ (x / k) - ψ (x / (k + 1 : ℕ))) = ψ x - ψ (x / (M + 1 : ℕ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
    ring

private lemma psi_step_upper {x : ℝ} (hx : 2520 ≤ x) :
    ψ x - ψ (x / 36) ≤ 1.02650 * x + 36 * Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hst := list_sum_T_stirling upList 2520 (by decide) upList_dvd upList_bal hx
  rw [abs_le, upList_sumC, upList_l1C] at hst
  have hup_A := upList_A_le
  have hsum_le : (upList.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum ≤
      7.18550 * x + 250 * Real.log x := by
    have h1 : (-(upList.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x ≤ 7.18550 * x :=
      mul_le_mul_of_nonneg_right hup_A hx0
    push_cast at hst
    linarith [hst.2]
  rw [list_sum_T_eq_abel upList (fun p hp => (upList_dvd p hp).1) hx0] at hsum_le
  have hN35 : 35 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsum_ge : 7 * (ψ x - ψ (x / 36)) ≤
      ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH upList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) := by
    have hsub : Icc 1 35 ⊆ Icc 1 ⌊x⌋₊ := Icc_subset_Icc_right hN35
    have hnonneg : ∀ k ∈ Icc 1 ⌊x⌋₊,
        0 ≤ (evalH upList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ))) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hhk : 0 ≤ evalH upList k := by
        rw [evalH_mod upList 2520 (by decide) upList_dvd upList_bal k]
        exact upList_h_nonneg ⟨k % 2520, Nat.mod_lt k (by decide)⟩
      exact mul_nonneg (by exact_mod_cast hhk) (psi_div_diff_nonneg hx0 k hk1)
    calc 7 * (ψ x - ψ (x / 36))
        = 7 * ∑ k ∈ (Icc 1 35 : Finset ℕ), (ψ (x / k) - ψ (x / (k + 1 : ℕ))) := by
          rw [sum_psi_diff_telescope]; norm_num
      _ = ∑ k ∈ (Icc 1 35 : Finset ℕ), (7 : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ))) := by
          rw [mul_sum]
      _ ≤ ∑ k ∈ (Icc 1 35 : Finset ℕ), ((evalH upList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk35⟩ := mem_Icc.mp hk
          have hhk : 7 ≤ evalH upList k := upList_h_ge_7 ⟨k, by omega⟩ hk1
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhk) (psi_div_diff_nonneg hx0 k hk1)
      _ ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH upList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) :=
          sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnonneg k hk
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  linarith

theorem psi_upper {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ 1.05583 * x + 7 * (Real.log x) ^ 2 + 1700 := by
  -- Strong induction on ⌊x⌋₊
  suffices h : ∀ N : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ ≤ N →
      ψ y ≤ 1.05583 * y + 7 * (Real.log y) ^ 2 + 1700 from
    h ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro y hy1 hyN
    by_cases hy2520 : y < 2520
    · -- Base case: 1 ≤ y < 2520 via Chebyshev.psi_le
      have hpsi := Chebyshev.psi_le hy1
      have hlog4 : Real.log 4 < 1.3863 := by
        rw [Real.log_four_eq]
        linarith [Real.log_two_lt_d9]
      have hsqrt : Real.sqrt y ≤ 51 := by
        have : y ≤ 51 ^ 2 := by linarith
        exact (Real.sqrt_le_sqrt this).trans (by norm_num)
      have hlog2520 : Real.log y ≤ 7.84 := by
        have h1 : Real.log y ≤ Real.log 2520 := Real.log_le_log (by linarith) hy2520.le
        have h2 : (2520 : ℝ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 := by norm_num
        have h3 : Real.log 2520 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
          rw [h2, Real.log_mul (by positivity) (by norm_num),
              Real.log_mul (by positivity) (by norm_num),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_pow]
          push_cast; ring
        have := Real.log_two_lt_d9
        have := Real.log_three_lt_d9
        have := Real.log_five_lt_d9
        have := log_seven_bounds.2
        linarith
      have hsqrt_nonneg : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
      have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hterm1 : (Real.log 4 - 1.05583) * y ≤ (1.3863 - 1.05583) * 2520 := by
        nlinarith
      have hterm2 : 2 * Real.sqrt y * Real.log y ≤ 2 * 51 * 7.84 := by
        nlinarith
      have hsq_nonneg : 0 ≤ 7 * (Real.log y) ^ 2 := by positivity
      linarith
    · -- Inductive step: y ≥ 2520
      push Not at hy2520
      have hstep := psi_step_upper hy2520
      have hy36_ge : 1 ≤ y / 36 := by linarith
      have hfloor_lt : ⌊y / 36⌋₊ < N := by
        have h1 : (⌊y / 36⌋₊ : ℝ) ≤ y / 36 := Nat.floor_le (by linarith)
        have h2 : (⌊y⌋₊ : ℝ) > y - 1 := Nat.sub_one_lt_floor y
        have h3 : (⌊y / 36⌋₊ : ℝ) < (⌊y⌋₊ : ℝ) := by linarith
        have h4 : ⌊y / 36⌋₊ < ⌊y⌋₊ := by exact_mod_cast h3
        omega
      have hih := ih ⌊y / 36⌋₊ hfloor_lt (y / 36) hy36_ge le_rfl
      rw [Real.log_div (by linarith) (by norm_num)] at hih
      have hlog36_lo : (3.5835 : ℝ) < Real.log 36 := by
        have h36 : (36 : ℝ) = 2 ^ 2 * 3 ^ 2 := by norm_num
        rw [h36, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hlog36_hi : Real.log 36 < (3.5836 : ℝ) := by
        have h36 : (36 : ℝ) = 2 ^ 2 * 3 ^ 2 := by norm_num
        rw [h36, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
      have hlogy_ge : (7.83 : ℝ) < Real.log y := by
        have h1 : Real.log 2520 ≤ Real.log y := Real.log_le_log (by norm_num) hy2520
        have h2 : (2520 : ℝ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 := by norm_num
        have h3 : Real.log 2520 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
          rw [h2, Real.log_mul (by positivity) (by norm_num),
              Real.log_mul (by positivity) (by norm_num),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_pow]
          push_cast; ring
        have := Real.log_two_gt_d9
        have := Real.log_three_gt_d9
        have := Real.log_five_gt_d9
        have := log_seven_bounds.1
        linarith
      -- 7 * (log y - log 36)^2 + 36 * log y ≤ 7 * (log y)^2
      have hlog_ineq : 7 * (Real.log y - Real.log 36) ^ 2 + 36 * Real.log y ≤
          7 * (Real.log y) ^ 2 := by
        nlinarith
      linarith

end ColtonChebyshev

/-!
# A global elementary bound for the second Chebyshev function

The finite check certifies integer common multiples and bounds their logarithms
by their binary lengths. Above 8192, a factorial estimate from ColtonChebyshev bounds the remaining range.
-/

namespace A165660PsiCap

open Finset Real Chebyshev
open ColtonChebyshev (psi_step_upper)

private def dividesBlock (v a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (v % (a + 1) = 0) && dividesBlock v (a + 1) k

private theorem dividesBlock_sound {v a k m : ℕ} (hc : dividesBlock v a k = true)
    (hm : a < m) (hk : m ≤ a + k) : m ∣ v := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hc
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with he | hgt
    · subst m
      exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true hf)
    · exact ih ht hgt (by omega)

/-- Each pair specifies the endpoint and the factor by which to extend the common multiple. -/
private def rows : List (ℕ × ℕ) := [
  (1,0x1),
  (3,0x6),
  (6,0xa),
  (8,0xe),
  (10,0x3),
  (12,0xb),
  (16,0x1a),
  (18,0x11),
  (22,0x13),
  (26,0x73),
  (30,0x57),
  (36,0x3e),
  (42,0x5ed),
  (46,0x2b),
  (52,0x149),
  (60,0xc37),
  (70,0x1fee),
  (78,0x143f),
  (88,0x4cd7),
  (100,0x21b9),
  (108,0x10fc21),
  (120,0x301d),
  (136,0x1becb6),
  (150,0x2b4b9f),
  (166,0x3af6b1),
  (180,0x401d6ad),
  (196,0x65cf4b),
  (222,0x7e37d9),
  (242,0x8d7e660d9787),
  (268,0x611392e),
  (292,0x18d3fd40ec2d),
  (316,0x209e77c61),
  (352,0x1b434618f9a7),
  (388,0xa9faae71d9b7c3),
  (430,0xfdf89247b39a7),
  (466,0x562b9fd78c6087d881),
  (508,0x2fb272597f54fd),
  (568,0x20186f7d176e3fd742),
  (618,0x116d36834ab25b719f8d2edd),
  (676,0x52777b78017fa5886c842f),
  (742,0x6f9463d74a1363b4d30eb1),
  (822,0x32edb424b243fa780a573740ac1),
  (906,0x36311d0ff62a8923d3eb472871b95b3),
  (996,0x2db3443fabc985e77d6805cbaaf63e2177),
  (1092,0xa5dbf7f391eff5bbdd1abd1f9f92df1515fa8e),
  (1212,0x1521de19bf1884f8e5e62ed329e0aa002615b41),
  (1320,0x2dd304b44591a467952cb8bc0727c692fa33b7bf2fe3d8b),
  (1452,0x2aa5bb36feff76d103f84f6124337156961011d5ab),
  (1596,0xa5999d456893a9c684973c89a27bae43e8faa319a94ec9288ba21),
  (1746,0x40dc3219321ab583b47022b27c098a6a9b0925656e0b7178d8fe20e88f),
  (1930,0xf05a900e02d9bf4c359cbe69c3dde532acf76ea1734c8857f2c4b9f6dbd27),
  (2128,0x5f47f078e740243abca01b2d0d7f27621b159fa93902dad175fac602960f111d92e1641a),
  (2340,0x8f60f4471e6808d738a590df2c66b158de6246e7045be234167c68dd50029490737673a10c4715),
  (2590,0x168cb3777ffe94428c51125c473dbc6b526251cd2f9cef9de60e504bbd921e7bf1500ae69a7dfff0885dcf),
  (2832,0x296137c34b2de4ac73998dd51510caaa5c94b200e3f9e2b4ce6b5ab078d4c98311b7055efee424d898f748b615f300abc6d),
  (3118,0x180357d75ea3ac9c6b00130e87d076d5312555e6a61603797caa92760ca02ef5c1fce9affa5682ab9b3fd77865eea735),
  (3456,0x387553410fad8c0767371a166e2b7f86d06ad1ddfe12be1a155f732be440acc958ebf1e08513c671ba189639f12e9495edd25f06b0edad79ac9),
  (3792,0xdab268ac6fa8c6bc5b2db39abb06d9b8e8b9ac66413c8d7e08e472739c5e183567923e009a0df65445d7c7f146395b857820a3fb1c91c2975dd5f5e196d4b949e0d51),
  (4156,0x7cb44200b129f49c53c97d6752a00baabff037bcf67e952d1c9f8acd2e60f5f3b8a74ffe41c4d8802e06470872c62bc17f99236ea243f94251d273fc93706aa306fdd1a),
  (4566,0x4d4ecc0c73a644bd6a4f361448d19fec70546410be8dbbae2c8360eaefc32c2002101c24878be5cd24d3fafb94bed309fc4258cbad1d44bcd0de76d38688720842972068b727d7c5),
  (5010,0x11a6af3e45d87652f0e890d9bbc59ed68832865dbda799d16f71ebc666f0286f02fda79ce06ef7b8041152112d8cf6803c8b6dbf0495a4a3232c2b2a36c59d17db4cd310fb2e4f60bf275b5ae9002c9145cd),
  (5506,0x18ed4b6f74730b0479a3f083e7ef9ee8093024bbaac00d7f9950576c07f0a246639432e3582152ef1120da6318dadcfcb7110fd7341447a24d5ac5b94936c462a25196b05166698bc7f9b0bcabdcc9a31bd50a8d757ad35ab),
  (6066,0x9153f52255bea8a73f55147d062687c3306f94827bd72935ef13c07e530398c303c4fede569b00f3a186b0440c45d04010ea97f3a6206f4b8a892a556c51d65048b59e1abe19bb348614931c908163cea49c46e6e3e635d22ce067fd4b9e05fd68e07),
  (6672,0xb54e72718ffd78d000e6bfb7286bb982d7c2daa040c456607214ed8cd8a4d7ce01813c46b3acb386b505da804d08d022c07c94345bf5f7c4710840f58c5e57fd1cf1b35fe647b6f31ef56743f97046df67329a40af8ae5793c47fe5798c92413f146c88872ef99622ff1f6d3134d),
  (7332,0x14b10dbb0600f12729a362a4168e053281d6670a15799bc54cfb374b18e8cff304620fd3e0ad155c5580fea2686f08b58948c68d8ed843a797379acd1e5eba2881b1dd02dbc3840dae9dc43e6c1e175e303311593ecb8218330eaaaa0f2ecba5b1a30339019407f11d0abbfd4d74061381055845a7e10bf798d),
  (8080,0x9526e0b0f0393d2399dbd6754d1c6d28a27bfbe78465b01b1d70bed7bc9f4bef5b179af732f279ab356c04869e89fce0297e734969ad561908efe94ddb441c39551afdceed66a2856cbd68ce282952912c81ccf2f2ed35c915e69ccbe2026d6631d6ba86f3b4ddde51ce82812e74073dd9a1223b9b569fe0332cd07361b2ec72b6f7),
  (8192,0x730a3aa35e2f6540a84563d51bf2f1692545658dde1a1a)]

private def valid (a u : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (8192 ≤ a)
  | (b, f) :: rest =>
    let v := u * f
    decide (a < b ∧ 0 < v ∧ 694 * (v.log2 + 1) ≤ 1100 * (a + 1)) &&
      dividesBlock v a (b - a) && valid b v rest

private theorem valid_sound {rs : List (ℕ × ℕ)} {a u m : ℕ} (hc : valid a u rs = true)
    (prev : ∀ k, 1 ≤ k → k ≤ a → k ∣ u) (hm : a < m) (hmax : m ≤ 8192) :
    ∃ v : ℕ, 0 < v ∧ Nat.lcmUpto m ∣ v ∧ 694 * (v.log2 + 1) ≤ 1100 * m := by
  induction rs generalizing a u with
  | nil =>
    have ha : 8192 ≤ a := of_decide_eq_true hc
    omega
  | cons row rs ih =>
    obtain ⟨b,f⟩ := row
    obtain ⟨hboth, hrest⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hdata, hblock⟩ := Bool.and_eq_true_iff.mp hboth
    obtain ⟨hab, hv, hbits⟩ := of_decide_eq_true hdata
    have hall (k : ℕ) (hk : 1 ≤ k) (hkb : k ≤ b) : k ∣ u * f := by
      rcases le_or_gt k a with h | h
      · exact (prev k hk h).trans (dvd_mul_right u f)
      · exact dividesBlock_sound hblock h (by omega)
    rcases le_or_gt m b with h | h
    · refine ⟨_, hv, ?_, by omega⟩
      unfold Nat.lcmUpto
      exact Finset.lcm_dvd fun k hk ↦ hall k (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans h)
    · exact ih hrest hall h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checked : valid 0 1 rows = true := by decide +kernel

private theorem finite_cap {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 8192) :
    psi x ≤ 11 / 10 * x := by
  let n := ⌊x⌋₊
  have hn : n ≤ 8192 := Nat.floor_le_of_le hx'
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx
  rw [psi_eq_psi_coe_floor x]
  change psi (n : ℝ) ≤ _
  rcases Nat.eq_zero_or_pos n with hz | h
  · rw [hz, Nat.cast_zero, psi_zero]
    positivity
  obtain ⟨v,hv,hd,hbits⟩ := valid_sound checked (by omega) h hn
  have hle := Nat.le_of_dvd hv hd
  have hpow : (Nat.lcmUpto n : ℝ) ≤ (2 : ℝ) ^ (v.log2 + 1) := by
    exact_mod_cast hle.trans (Nat.lt_log2_self (n := v)).le
  have hlog := log_le_log (show (0 : ℝ) < Nat.lcmUpto n by exact_mod_cast Nat.lcmUpto_pos n) hpow
  rw [log_pow] at hlog
  have hcoeff := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 694 / 1000 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) (v.log2 + 1))
  have hreal : (694 : ℝ) * ((v.log2 + 1 : ℕ) : ℝ) ≤ 1100 * n := by exact_mod_cast hbits
  rw [psi_eq_log_lcmUpto]
  linarith only [hlog.trans hcoeff, hreal, hnx]

/-- An upper bound for ψ valid at every nonnegative real argument. -/
theorem psi_le_eleven_tenths {x : ℝ} (hx : 0 ≤ x) : psi x ≤ 11 / 10 * x := by
  rcases le_or_gt x 65536 with h | h
  · rcases le_or_gt x 8192 with hs | hs
    · exact finite_cap hx hs
    have hx0 : 0 < x := by linarith
    have hsub := finite_cap (show 0 ≤ x / 36 by positivity)
      (show x / 36 ≤ 8192 by linarith)
    have hstep := psi_step_upper (show (2520 : ℝ) ≤ x by linarith)
    have hlog := log_le_sub_one_of_pos (show 0 < x / 8192 by positivity)
    rw [log_div hx0.ne' (by norm_num), show (8192 : ℝ) = 2 ^ 13 by norm_num, log_pow] at hlog
    norm_num at hlog
    linarith [log_two_lt_d9]
  have hx0 : 0 < x := by linarith
  let z := sqrt x / 256
  have hs := sq_sqrt hx
  have hs0 := sqrt_nonneg x
  have hz : 1 ≤ z := by
    dsimp [z]
    have h256 : (256 : ℝ) ≤ sqrt x := by nlinarith
    linarith
  have hz0 : 0 < z := by linarith
  have he : log z = log x / 2 - 8 * log 2 := by
    dsimp [z]
    rw [log_div (sqrt_pos.2 hx0).ne' (by norm_num), log_sqrt hx]
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, log_pow]
    norm_num
  have hzlog := log_le_sub_one_of_pos hz0
  rw [he] at hzlog
  have hlog : log x ≤ 12 * z := by linarith [log_two_lt_d9]
  have hsq := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ x)) hlog 2
  have heq : (12 * z) ^ 2 = 144 / 65536 * x := by dsimp [z]; nlinarith
  rw [heq] at hsq
  linarith [ColtonChebyshev.psi_upper (show 1 ≤ x by linarith)]

end A165660PsiCap

namespace A165660Envelope
open Finset Real Chebyshev
open ColtonChebyshev (psi_div_diff_nonneg sum_psi_diff_telescope)

abbrev Steps := List (ℕ × ℕ)

def level (s : Steps) (k : ℕ) : ℕ :=
  (s.map (fun a ↦ if a.1 ≤ k then a.2 else 0)).sum

def cost (s : Steps) : ℚ := (s.map (fun a ↦ (a.2 : ℚ) / a.1)).sum

private theorem telescope_from (x : ℝ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    ∑ k ∈ Icc 1 m, (if l≤k then psi (x/k) - psi (x/(k+1:ℕ)) else 0) =
      (if l ≤ m then psi (x/l) - psi (x/(m+1:ℕ)) else 0) := by
  induction m with
  | zero => simp [show ¬l≤0 by omega]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1), ih]
    by_cases h : l ≤ m
    · simp [h,show l ≤ m+1 by omega]
    · by_cases he : l=m+1
      · subst l; simp
      · simp [h,show ¬l ≤ m+1 by omega]

theorem weighted_level (s : Steps) (hs : ∀ a ∈ s, 1≤a.1) {x : ℝ} (hx : 0≤x)
    (C : ℝ) (hc : ∀ y : ℝ, 0≤y → psi y ≤ C*y) (m : ℕ) :
    ∑ k ∈ Icc 1 m, ((level s k : ℝ) * (psi (x/k)-psi (x/(k+1:ℕ)))) ≤
      C*x*(cost s : ℝ) := by
  induction s with
  | nil => simp [level,cost]
  | cons a s ih =>
    have h1 := hs a (by simp)
    have hi := ih (fun b hb ↦ hs b (by simp [hb]))
    have hu : (∑ k ∈ Icc 1 m, (if a.1≤k then psi (x/k)-psi (x/(k+1:ℕ)) else 0)) ≤
        C*x/a.1 := by
      rw [telescope_from x h1]
      have H := hc (x/a.1) (by positivity)
      rw [← mul_div_assoc] at H
      split_ifs <;> linarith [psi_nonneg (x/a.1), psi_nonneg (x/(m+1:ℕ))]
    have he : ∀ k : ℕ, (level (a::s) k : ℝ) * (psi (x/k)-psi (x/(k+1:ℕ))) =
      (a.2 : ℝ) * (if a.1≤k then psi (x/k)-psi (x/(k+1:ℕ)) else 0) +
        (level s k : ℝ) * (psi (x/k)-psi (x/(k+1:ℕ))) := by
      intro k
      simp only [level, List.map_cons, List.sum_cons, Nat.cast_add]
      split_ifs <;> simp [add_mul]
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum]
    calc
      _ ≤ (a.2:ℝ)*(C*x/a.1) + C*x*(cost s : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) hi
      _ = _ := by simp [cost, mul_add]; ring

end A165660Envelope

namespace A165660LogBounds
open Finset Real

def scale : ℕ := 10^16

def term (a b j : ℕ) : ℕ := (2 * scale * a^(2*j+1)) / (b^(2*j+1)*(2*j+1))

def sum16 (a b : ℕ) : ℕ := ∑ j ∈ range 16, term a b j

private theorem divCast_bounds (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1 := by
  have hr : (0:ℝ)<b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hr).mpr
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hr).mpr
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem sum16_bounds {a b : ℕ} (hb : 0 < b) (hab : 3*a ≤ b) :
    (sum16 a b : ℝ) ≤ scale * log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ∧
    (scale:ℝ) * log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ≤ sum16 a b + 21 := by
  let x := (a:ℝ)/b
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxb : x ≤ 1/3 := by
    dsimp [x]
    apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
    have h : 3*(a:ℝ) ≤ b := by exact_mod_cast hab
    linarith only [h]
  have ht (j : ℕ) :
      (term a b j : ℝ) ≤ 2*scale * (x^(2*j+1)/(2*(j:ℝ)+1)) ∧
      2*scale * (x^(2*j+1)/(2*(j:ℝ)+1)) ≤ term a b j + 1 := by
    have h := divCast_bounds (2*scale*a^(2*j+1)) (b^(2*j+1)*(2*j+1)) (by positivity)
    unfold term
    convert h using 2 <;> push_cast <;> dsimp [x] <;> rw [div_pow, div_div, ← mul_div_assoc]
  have hs1 := sum_le_sum (s := range 16) (fun i _ ↦ (ht i).1)
  have hs2 := sum_le_sum (s := range 16) (fun i _ ↦ (ht i).2)
  rw [← mul_sum] at hs1 hs2
  rw [sum_add_distrib] at hs2
  have hcast : (sum16 a b : ℝ) = ∑ j ∈ range 16, (term a b j : ℝ) := by
    simp [sum16]
  rw [← hcast] at hs1 hs2
  norm_num only [sum_const_zero, sum_const, card_range, Nat.cast_ofNat, nsmul_eq_mul,
    mul_one] at hs2
  have hsmall : x<1 := hxb.trans_lt (by norm_num)
  have hl := Real.sum_range_le_log_div hx hsmall 16
  have hu := Real.log_div_le_sum_range_add hx hsmall 16
  have he : x^(2*16+1)/(1-x^2) ≤ 5/(2*(scale:ℝ)) := by
    have h33 := pow_le_pow_left₀ hx hxb 33
    have h2 := pow_le_pow_left₀ hx hxb 2
    apply (div_le_iff₀ (by nlinarith only [h2] : 0<1-x^2)).mpr
    norm_num [scale] at h33 h2 ⊢
    linarith only [h33, h2]
  have hm : (0:ℝ) < scale := by norm_num [scale]
  have htw : (0:ℝ) ≤ 2*scale := (mul_pos (by norm_num) hm).le
  have hlo := mul_le_mul_of_nonneg_left hl htw
  have hhi := mul_le_mul_of_nonneg_left hu htw
  have he2 : (x^(2*16+1)/(1-x^2))*(2*(scale:ℝ)) ≤ 5 :=
    (le_div_iff₀ (mul_pos (by norm_num) hm)).mp he
  constructor
  · calc
      _ ≤ _ := hs1
      _ ≤ _ := hlo
      _ = _ := by dsimp [x]; ring
  · calc
      (scale:ℝ)*log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) =
          2*scale*(1/2*log ((1+x)/(1-x))) := by dsimp [x]; ring
      _ ≤ _ := hhi
      _ = _ := mul_add _ _ _
      _ ≤ ((sum16 a b:ℝ)+16)+5 := add_le_add hs2 (by rwa [mul_comm])
      _ = _ := by ring
def logLow (n : ℕ) : ℕ :=
  n.log2 * sum16 1 3 + sum16 (n-2^n.log2) (n+2^n.log2)

def logHigh (n : ℕ) : ℕ := logLow n + 21*(n.log2+1)

theorem log_bounds {n : ℕ} (hn : 0 < n) :
    (logLow n : ℝ) ≤ scale * log n ∧ (scale : ℝ) * log n ≤ logHigh n := by
  let k := n.log2
  let p := 2^k
  have hp : 0 < p := by dsimp [p]; positivity
  have hpn : p ≤ n := Nat.log2_self_le hn.ne'
  have hn2 : n < p+p := by simpa [p,k,pow_succ,two_mul,mul_two] using Nat.lt_log2_self (n:=n)
  have hmain := sum16_bounds (a := n-p) (b := n+p) (by omega) (by omega)
  have htwo := sum16_bounds (a := 1) (b := 3) (by decide) (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, show (1+1/(3:ℝ))/(1-1/3) = 2 by norm_num] at htwo
  have hag : (1 + ((n-p:ℕ):ℝ) / (n+p:ℕ)) / (1 - ((n-p:ℕ):ℝ)/(n+p:ℕ)) = (n:ℝ)/p := by
    rw [Nat.cast_sub hpn, Nat.cast_add]
    have hh : (0:ℝ)<p := by exact_mod_cast hp
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    field_simp [hh.ne']
    ring
  rw [hag, Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast hp.ne')] at hmain
  have hpow : Real.log (p:ℝ) = k * log 2 := by simp [p, Real.log_pow]
  rw [hpow] at hmain
  have ht1 := mul_le_mul_of_nonneg_left htwo.1 (Nat.cast_nonneg (α:=ℝ) k)
  have ht2 := mul_le_mul_of_nonneg_left htwo.2 (Nat.cast_nonneg (α:=ℝ) k)
  change (k * sum16 1 3 + sum16 (n-p) (n+p) : ℕ) ≤ (scale:ℝ) * log n ∧
      (scale:ℝ) * log n ≤ (k * sum16 1 3 + sum16 (n-p) (n+p) + 21 * (k+1) : ℕ)
  push_cast
  constructor
  · linarith only [ht1,hmain.1]
  · linarith only [ht2,hmain.2]

end A165660LogBounds

namespace A165660ElementaryPsi
open Finset Real Chebyshev
open ColtonChebyshev (T T_stirling list_sum_T_eq_abel evalH_eq_sum sum_psi_diff_telescope)

noncomputable def reciprocal (c : Kernel) : ℝ :=
  (c.map (fun t ↦ (t.2:ℝ)/t.1)).sum

noncomputable def logMoment (c : Kernel) : ℝ :=
  (c.map (fun t ↦ (t.2:ℝ)/t.1 * Real.log t.1)).sum

noncomputable def factorialKernel (c : Kernel) (x : ℝ) : ℝ :=
  (c.map (fun t ↦ (t.2:ℝ) * T (x/t.1))).sum

private theorem point_stirling {d : ℕ} {x : ℝ} (hd : 0<d) (hx : d≤x) :
    |T (x/d) - ((x*log x-x)/d - x * (log d/d))| ≤ 1 + log x := by
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1≤d by omega)
  have hd0 : (0:ℝ)<d := by positivity
  have hx0 : 0<x := lt_of_lt_of_le hd0 hx
  have hy : 1≤x/d := (one_le_div₀ hd0).mpr hx
  have hT := T_stirling hy
  have hlog : log (x/d) ≤ log x := by
    rw [Real.log_div hx0.ne' hd0.ne']; linarith [Real.log_nonneg hd1]
  have he : (x/d)*log (x/d)-x/d = (x*log x-x)/d-x*(log d/d) := by
    rw [Real.log_div hx0.ne' hd0.ne']; ring
  rw [he, abs_le] at hT
  rw [abs_le]
  constructor <;> linarith

theorem kernel_stirling (c : Kernel) (x : ℝ) (hc : ∀ t∈c, 0<t.1 ∧ (t.1:ℝ)≤x) :
    |factorialKernel c x - ((x*log x-x)*reciprocal c - x*logMoment c)| ≤
      mass c * (1+log x) := by
  induction c with
  | nil => simp [factorialKernel, reciprocal, logMoment, mass]
  | cons t c ih =>
    have ht := hc t (by simp)
    have hi := ih (fun p hp ↦ hc p (by simp [hp]))
    have h1 := mul_le_mul_of_nonneg_left (point_stirling ht.1 ht.2) (abs_nonneg (t.2:ℝ))
    have he : factorialKernel (t::c) x - ((x*log x-x)*reciprocal (t::c)-x*logMoment (t::c)) =
        (t.2:ℝ)*(T (x/t.1)-((x*log x-x)/t.1-x*(log t.1/t.1))) +
         (factorialKernel c x-((x*log x-x)*reciprocal c-x*logMoment c)) := by
      simp only [factorialKernel, reciprocal, logMoment, List.map_cons, List.sum_cons]; ring
    rw [he]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ |(t.2:ℝ)| *(1+log x)+(mass c : ℝ)*(1+log x) := by
        rw [abs_mul]; exact add_le_add h1 hi
      _ = _ := by simp [mass, add_mul]

theorem abel_kernel (c : Kernel) (hc : ∀ t∈c, 0<t.1) {x : ℝ} (hx : 0≤x) :
    factorialKernel c x = ∑ k∈Icc 1 ⌊x⌋₊, (value c k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) := by
  simpa only [factorialKernel, value, evalH_eq_sum] using list_sum_T_eq_abel c hc hx

theorem total_mass {x : ℝ} (_hx : 0≤x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (psi (x/k)-psi (x/(k+1:ℕ))) = psi x := by
  have hz : psi (x/(⌊x⌋₊+1:ℕ)) = 0 := by
    apply psi_eq_zero_of_le_one
    apply (div_le_one₀ (by positivity)).mpr
    simpa using (Nat.lt_floor_add_one x).le
  rw [sum_psi_diff_telescope, hz, sub_zero]

def totalCoeff (c : Kernel) : ℤ := (c.map Prod.snd).sum

private theorem frac_center (k : ℕ) {d : ℕ} (hd : 0<d) :
    |((k/d:ℕ):ℝ)-(k:ℝ)/d+1/2| ≤ 1/2 := by
  have hr : (0:ℝ)<d := by exact_mod_cast hd
  have h1 : ((k/d:ℕ):ℝ) ≤ (k:ℝ)/d := (le_div_iff₀ hr).mpr (by
    exact_mod_cast Nat.div_mul_le_self k d)
  have h2 : (k:ℝ)/d ≤ ((k/d:ℕ):ℝ)+1 := (div_le_iff₀ hr).mpr (by
    rw [mul_comm]; exact_mod_cast (Nat.lt_mul_div_succ k hd).le)
  rw [abs_le]; constructor <;> linarith

private theorem centered_bound (c : Kernel) (hc : ∀ t ∈ c, 0<t.1) (k : ℕ) :
    |(value c k:ℝ) - k*reciprocal c + (totalCoeff c:ℝ)/2| ≤ mass c/2 := by
  induction c with
  | nil => simp [value,reciprocal,totalCoeff,mass]
  | cons t c ih =>
    have hi := ih (fun p hp ↦ hc p (by simp [hp]))
    have hp := frac_center k (hc t (by simp))
    have hh : (value (t::c) k:ℝ) - k*reciprocal (t::c)+(totalCoeff (t::c):ℝ)/2 =
      (t.2:ℝ)*(((k/t.1:ℕ):ℝ)-(k:ℝ)/t.1+1/2) +
      ((value c k:ℝ)-k*reciprocal c + (totalCoeff c:ℝ)/2) := by
      simp only [value,reciprocal,totalCoeff,List.map_cons,List.sum_cons,Int.cast_add,
        Int.cast_mul,Int.cast_natCast]
      ring
    rw [hh]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ |(t.2:ℝ)| * (1/2) + (mass c:ℝ)/2 := by
        rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) hi
      _ = _ := by simp [mass,add_div]; ring

private theorem log_cost {x : ℝ} (hx : 450000000 ≤ x) :
    1 + log x ≤ 22*x/450000000 := by
  have hc : log (450000000:ℝ) ≤ 21 := by
    have h := Real.log_le_log (by norm_num : 0 < (450000000:ℝ))
      (by norm_num : (450000000:ℝ) ≤ 2^29)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_lt_d9]
  have hx0 : 0<x := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x/450000000)
  rw [Real.log_div hx0.ne' (by norm_num)] at h
  linarith

open A165660LogBounds

private def lowerS (c : Kernel) : ℤ :=
  (c.map (fun t ↦ (t.2 * 10000000000000000) / (t.1:ℤ))).sum

private def signedBounds (c : Kernel) (lower upper : ℕ → ℤ) : ℤ × ℤ :=
  ((c.map (fun t ↦ t.2 * (if 0 ≤ t.2 then lower t.1 else upper t.1) / (t.1:ℤ))).sum,
   (c.map (fun t ↦ t.2 * (if 0 ≤ t.2 then upper t.1 else lower t.1) / (t.1:ℤ) + 1)).sum)

private theorem zdiv_bounds (a : ℤ) {d : ℕ} (hd : 0<d) :
    ((a/(d:ℤ):ℤ):ℝ) ≤ (a:ℝ)/d ∧ (a:ℝ)/d ≤ ((a/(d:ℤ):ℤ):ℝ)+1 := by
  have hr : (0:ℝ)<d := by exact_mod_cast hd
  have hz : (0:ℤ)<d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hr).mpr
    exact_mod_cast Int.ediv_mul_le a hz.ne'
  · apply (div_le_iff₀ hr).mpr
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a hz).le

private theorem s_bounds (c : Kernel) (hc : ∀ t∈c, 0<t.1) :
    (lowerS c : ℝ) ≤ (10000000000000000:ℝ)*reciprocal c ∧
       (10000000000000000:ℝ)*reciprocal c ≤ lowerS c + (c.length:ℝ) := by
  induction c with
  | nil => simp [lowerS, reciprocal]
  | cons t c ih =>
    have h := zdiv_bounds (t.2*10000000000000000) (hc t (by simp))
    have hi := ih (fun p hp ↦ hc p (by simp [hp]))
    simp only [lowerS,reciprocal,List.map_cons,List.sum_cons,Int.cast_add,
      List.length_cons,Nat.cast_add,Nat.cast_one] at hi ⊢
    push_cast at h
    rw [show (t.2:ℝ)*10000000000000000 / t.1 = 10000000000000000*((t.2:ℝ)/t.1) by ring] at h
    rw [mul_add]
    exact ⟨add_le_add h.1 hi.1, by linarith only [h.2,hi.2]⟩

private theorem signedBounds_correct (c : Kernel) (hc : ∀ t∈c, 0<t.1)
    (l u : ℕ → ℤ) (v : ℕ → ℝ) (hv : ∀ t∈c, (l t.1 : ℝ) ≤ v t.1 ∧ v t.1 ≤ u t.1) :
    ((signedBounds c l u).1:ℝ) ≤ (c.map (fun t ↦ (t.2:ℝ)*v t.1/t.1)).sum ∧
      (c.map (fun t ↦ (t.2:ℝ)*v t.1/t.1)).sum ≤ ((signedBounds c l u).2:ℝ) := by
  induction c with
  | nil => simp [signedBounds]
  | cons t c ih =>
    have hd := hc t (by simp)
    have hr : (0:ℝ)<t.1 := by exact_mod_cast hd
    have ht := hv t (by simp)
    have hi := ih (fun p hp ↦ hc p (by simp [hp])) (fun p hp ↦ hv p (by simp [hp]))
    simp only [signedBounds, List.map_cons, List.sum_cons,Int.cast_add,Int.cast_one] at hi ⊢
    by_cases hsgn : 0≤t.2
    · simp only [if_pos hsgn]
      have hz : (0:ℝ) ≤ t.2 := by exact_mod_cast hsgn
      have hl := (zdiv_bounds (t.2*l t.1) hd).1
      have hu := (zdiv_bounds (t.2*u t.1) hd).2
      push_cast at hl hu
      exact ⟨add_le_add (hl.trans ((div_le_div_iff_of_pos_right hr).mpr
          (mul_le_mul_of_nonneg_left ht.1 hz))) hi.1,
        add_le_add (((div_le_div_iff_of_pos_right hr).mpr
          (mul_le_mul_of_nonneg_left ht.2 hz)).trans hu) hi.2⟩
    · simp only [if_neg hsgn]
      have hz : (t.2:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hsgn)
      have hl := (zdiv_bounds (t.2*u t.1) hd).1
      have hu := (zdiv_bounds (t.2*l t.1) hd).2
      push_cast at hl hu
      exact ⟨add_le_add (hl.trans ((div_le_div_iff_of_pos_right hr).mpr
          (mul_le_mul_of_nonpos_left ht.2 hz))) hi.1,
        add_le_add (((div_le_div_iff_of_pos_right hr).mpr
          (mul_le_mul_of_nonpos_left ht.1 hz)).trans hu) hi.2⟩

end A165660ElementaryPsi

namespace A165660ElementaryPsi
open Finset FTStrike
open FTStrike (laneSum_testBit)

private theorem pulseCast (n : ℕ) :
    (pulses 12 n : ℤ) = ∑ i ∈ range n, (4096 : ℤ) ^ i := by
  unfold pulses
  norm_num only [show (2 : ℕ) ^ 12 = 4096 by decide]
  rw [← Nat.geomSum_eq (by decide : 2 ≤ (4096 : ℕ))]
  norm_cast

private def digitMask (n : ℕ) : ℕ := 2048 * pulses 12 n

private theorem digitMask_bit {n i : ℕ} (hi : i < n) :
    (digitMask n).testBit (12 * i + 11) = true := by
  have eq : digitMask n = pulses 12 n <<< 11 := by
    unfold digitMask
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [eq, Nat.testBit_shiftLeft, Bool.and_eq_true]
  refine ⟨by simp, (pulses_bit (by decide) n _).mpr ⟨i, hi, by omega⟩⟩

private theorem packLanes (n : ℕ) (g : ℕ → ℤ) (hg : ∀ j < n, 0 ≤ g j) :
    (signedPack 4096 n g).toNat = laneSum 12 n (fun j ↦ (g j).toNat) := by
  have h : (laneSum 12 n (fun j ↦ (g j).toNat) : ℤ) = signedPack 4096 n g := by
    unfold laneSum signedPack
    push_cast
    apply sum_congr rfl
    intro j hj
    rw [Int.toNat_of_nonneg (hg j (mem_range.mp hj)), pow_mul]
    norm_num
  simpa only [Int.toNat_natCast] using congrArg Int.toNat h.symm

private theorem digitLower {n : ℕ} {g : ℕ → ℤ}
    (hg : ∀ i < n, 0 ≤ g i ∧ g i < 4096)
    (h : (signedPack 4096 n g).toNat &&& digitMask n = digitMask n) {i : ℕ} (hi : i < n) :
    2048 ≤ g i := by
  rw [packLanes n g (fun j hj ↦ (hg j hj).1)] at h
  have hw : ∀ j < n, (g j).toNat < 2 ^ (12 : ℕ) := by
    intro j hj
    have lt : ((g j).toNat : ℤ) < (4096 : ℤ) := by
      rw [Int.toNat_of_nonneg (hg j hj).1]
      exact (hg j hj).2
    exact_mod_cast lt
  have eq := congrArg (fun word : ℕ ↦ word.testBit (12 * i + 11)) h
  rw [Nat.testBit_land, digitMask_bit hi, Bool.and_true,
    laneSum_testBit (by decide) hw, show (12*i+11)/12 = i by omega,
    show (12*i+11)%12 = 11 by omega, if_pos hi, Nat.testBit_eq_decide_div_mod_eq] at eq
  have hn := of_decide_eq_true eq
  change (g i).toNat / 2048 % 2 = 1 at hn
  have hw' : 2048 ≤ (g i).toNat := by omega
  have cast : (2048 : ℤ) ≤ ((g i).toNat : ℤ) := by exact_mod_cast hw'
  rwa [Int.toNat_of_nonneg (hg i hi).1] at cast

private theorem affPack (n : ℕ) (f : ℕ → ℤ) (a b : ℤ) :
    signedPack 4096 n (fun i ↦ a + b * f i) =
      a * (pulses 12 n : ℤ) + b * signedPack 4096 n f := by
  unfold signedPack
  rw [pulseCast, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def bitBand (lower upper : ℤ) (n : ℕ) (word : ℤ) : Bool :=
  let s := (pulses 12 n : ℤ)
  let mask := digitMask n
  let a := (word + (2048-lower)*s).toNat
  let b := ((2048+upper)*s - word).toNat
  (a &&& mask == mask) && (b &&& mask == mask)

theorem bitBand_sound (lower upper : ℤ) (n : ℕ) (f : ℕ → ℤ)
    (hl : -64 ≤ lower ∧ lower ≤ 63) (hu : -64 ≤ upper ∧ upper ≤ 63)
    (hf : ∀ i < n, -1000 ≤ f i ∧ f i ≤ 1000)
    (checked : bitBand lower upper n (signedPack 4096 n f) = true) (i : ℕ) (hi : i < n) :
    lower ≤ f i ∧ f i ≤ upper := by
  unfold bitBand at checked
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp checked
  have hL : signedPack 4096 n (fun j ↦ 2048 - lower + f j) =
      signedPack 4096 n f + (2048-lower)*(pulses 12 n : ℤ) := by
    simpa only [one_mul, add_comm] using affPack n f (2048 - lower) 1
  have hR : signedPack 4096 n (fun j ↦ 2048 + upper - f j) =
      (2048+upper)*(pulses 12 n : ℤ) - signedPack 4096 n f := by
    simpa only [neg_one_mul, sub_eq_add_neg] using affPack n f (2048 + upper) (-1)
  have lo := digitLower
    (g := fun j ↦ 2048 - lower + f j)
    (fun j hj ↦ by have := hf j hj; omega)
    (by rw [hL]; exact beq_iff_eq.mp left) hi
  have up := digitLower
    (g := fun j ↦ 2048 + upper - f j)
    (fun j hj ↦ by have := hf j hj; omega)
    (by rw [hR]; exact beq_iff_eq.mp right) hi
  omega

end A165660ElementaryPsi

/-! Compact elementary Chebyshev kernel for the large-argument estimate. -/
namespace A165660Compact
open Finset Real Chebyshev
open ColtonChebyshev (T)
open A165660ElementaryPsi (Kernel value mass reciprocal logMoment factorialKernel kernel_stirling abel_kernel total_mass totalCoeff)
open A165660ElementaryPsi (point_stirling centered_bound frac_center s_bounds lowerS signedBounds signedBounds_correct)
abbrev D : ℕ := 919
abbrev U : ℕ := 400000
def coeffs : Kernel :=
  ((List.range 919).filterMap (fun d ↦ if (0x26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442:ℕ).testBit d then some (d,(1:ℤ))
    else if (0x88cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac:ℕ).testBit d then some (d,(-1:ℤ)) else none)) ++ [(D,-3)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem coeffs_pos : ∀ t ∈ coeffs, 0<t.1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem coeffs_le_D : ∀ t ∈ coeffs, t.1 ≤ D := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem coeffs_mass : mass coeffs = 562 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem coeffs_sum : totalCoeff coeffs = -2 := by decide +kernel
noncomputable def correction : ℝ := -(D:ℝ)*reciprocal coeffs
noncomputable def slope : ℝ := reciprocal coeffs*log D-logMoment coeffs
noncomputable def floorReal (k : ℕ) : ℝ := value coeffs k+correction*((k/D:ℕ):ℝ)
noncomputable def trueKernel (x : ℝ) : ℝ := factorialKernel coeffs x+correction * T (x/D)
theorem trueKernel_stirling {x : ℝ} (hx : (D:ℝ)≤x) :
    |trueKernel x - x*slope| ≤ ((mass coeffs:ℝ)+|correction|)*(1+log x) := by
  have hk := kernel_stirling coeffs x (fun t ht ↦
    ⟨coeffs_pos t ht,(show (t.1:ℝ) ≤ D by exact_mod_cast coeffs_le_D t ht).trans hx⟩)
  have hs := point_stirling (d:=D) (by decide) hx
  have he : trueKernel x - x*slope =
    (factorialKernel coeffs x - ((x*log x-x)*reciprocal coeffs-x*logMoment coeffs)) +
    correction*(T (x/D)-((x*log x-x)/D-x*(log D/D))) := by
    unfold trueKernel slope correction D
    norm_num
    ring
  rw [he,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add hk (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

theorem trueKernel_abel {x : ℝ} (hx : 0≤x) :
    trueKernel x = ∑ k∈Icc 1 ⌊x⌋₊, floorReal k*(psi (x/k)-psi (x/(k+1:ℕ))) := by
  have hs := abel_kernel [(D,1)] (by simp [D]) hx
  simp only [factorialKernel, value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, one_mul, add_zero, Int.cast_natCast] at hs
  rw [trueKernel, abel_kernel coeffs coeffs_pos hx, hs, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp [floorReal]
  ring

open A165660LogBounds
private def lowDiff (d : ℕ) : ℤ := (logLow D : ℤ) - logHigh d
private def highDiff (d : ℕ) : ℤ := (logHigh D : ℤ) - logLow d

private theorem diff_bound {d : ℕ} (hd : 0<d) :
    (lowDiff d : ℝ) ≤ scale*(log D-log d) ∧ scale*(log D-log d) ≤ highDiff d := by
  have ha := log_bounds hd
  have hb := log_bounds (n:=D) (by decide)
  simp only [lowDiff,highDiff,Int.cast_sub,Int.cast_natCast]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

private theorem slope_expand (c : Kernel) :
    (c.map (fun t ↦ (t.2:ℝ)*((scale:ℝ)*(log D-log t.1))/t.1)).sum =
      scale*(reciprocal c*log D - logMoment c) := by
  induction c with
  | nil => simp [reciprocal,logMoment]
  | cons t c ih =>
    simp only [reciprocal,logMoment,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem log2_scaled : sum16 1 3 = 6931471805599446 := by decide +kernel
private theorem logD_scaled : logLow D = 68232861223556799 := by decide +kernel
private theorem logD_scaled_hi : logHigh D = 68232861223557009 := by decide +kernel

private def litLow (d : ℕ) : ℕ :=
  d.log2 * 6931471805599446 + sum16 (d-2^d.log2) (d+2^d.log2)

private def fastDiffLo (d : ℕ) : ℤ :=
  (68232861223556799 : ℤ) - ((litLow d + 21*(d.log2+1) : ℕ) : ℤ)
private def fastDiffHi (d : ℕ) : ℤ := 68232861223557009 - (litLow d : ℤ)

private theorem litLow_correct (d : ℕ) : logLow d = litLow d := by
  unfold logLow litLow
  rw [log2_scaled]

private theorem diffLo_eq : lowDiff = fastDiffLo := by
  funext d
  unfold lowDiff fastDiffLo
  rw [logD_scaled, logHigh, litLow_correct]
  rfl

private theorem diffHi_eq : highDiff = fastDiffHi := by
  funext d
  unfold highDiff fastDiffHi
  rw [logD_scaled_hi, litLow_correct]
  rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem kernel_slope_sum : lowerS coeffs = -2840896594 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem kernel_len : coeffs.length = 560 := by decide +kernel

theorem correction_bounds : 0 ≤ correction ∧ correction ≤ (1/3000:ℝ) := by
  have h := s_bounds coeffs coeffs_pos
  rw [kernel_slope_sum,kernel_len] at h
  unfold correction D
  norm_num at h ⊢
  constructor <;> linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem log_certificate : signedBounds coeffs fastDiffLo fastDiffHi =
    (9999761970906975,9999761970909131) := by decide +kernel
theorem slope_bounds : (0.999975:ℝ) ≤ slope ∧ slope ≤ 0.999978 := by
  have h := signedBounds_correct coeffs coeffs_pos lowDiff highDiff
    (fun d ↦ (A165660LogBounds.scale:ℝ)*(log D-log d)) (fun t ht ↦ diff_bound (coeffs_pos t ht))
  rw [slope_expand, diffLo_eq,diffHi_eq,log_certificate] at h
  change (0.999975:ℝ) ≤ reciprocal coeffs * log D - logMoment coeffs ∧
    reciprocal coeffs * log D-logMoment coeffs ≤ 0.999978
  norm_num [A165660LogBounds.scale] at h
  constructor <;> linarith
theorem all_floor_bound (hcor : |correction| ≤ 1) (k : ℕ) :
    |floorReal k-1| ≤ 285 := by
  have h := centered_bound coeffs coeffs_pos k
  rw [coeffs_mass, coeffs_sum] at h
  have h2 := frac_center k (d:=D) (by decide)
  have ht := mul_le_mul hcor h2 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  rw [← abs_mul, abs_le] at ht
  rw [abs_le] at h hcor ⊢
  have hh : floorReal k - 1 =
      ((value coeffs k:ℝ) - k*reciprocal coeffs-2/2) +
      correction*(((k/D:ℕ):ℝ)-(k:ℝ)/D+1/2) - (-2+correction)/2 - 1 := by
    unfold floorReal correction D
    norm_num
    ring
  rw [hh]
  norm_num at h
  constructor <;> linarith only [ht.1,ht.2,h.1,h.2,hcor.1,hcor.2]

end A165660Compact

namespace A165660Compact
open Finset Real Chebyshev
open A165660ElementaryPsi (Kernel value)

def tiers : List (ℕ × ℕ) := [
  (1000,1100), (2000,680), (5000,360), (10000,220), (20000,160), (50000,100), (100000,72),
  (200000,64), (500000,50)]
def tier (d : ℕ) : ℕ × ℕ :=
  if 500000*d ≤ 450000000 then (500000,50) else
  if 200000*d ≤ 450000000 then (200000,64) else
  if 100000*d ≤ 450000000 then (100000,72) else
  if 50000*d ≤ 450000000 then (50000,100) else
  if 20000*d ≤ 450000000 then (20000,160) else
  if 10000*d ≤ 450000000 then (10000,220) else
  if 5000*d ≤ 450000000 then (5000,360) else
  if 2000*d ≤ 450000000 then (2000,680) else
  (1000,1100)

abbrev blockCount : ℕ := 1895
def boundary (i : ℕ) : ℕ := ((0xc3503869e70d3b61a75c34a38677f0ce7e1992c32a98654f0ca8617b5c2f698546f088de0d1bc1a2f82a6f035c602b8bfd717eae2fd5adf74fbe69f7bd3ef6a45e948bca9178522eea45d948baa917551eeaa2dd371b9ee372dc6e3b8dc371b7ee36edc6dbb8db770b6edf6dc76d98edaf1db563b69c76d384da707b4e0769bced378da6e5b4dc7698ced318da630b4c4b6987ed30bda555b42ab67556ccaad9555b22ab63556c4aad8555b02ab5f556bcaad7555ae2ab5b556b4aad6555ac2ab57556acaad5555aa5ab53b56a56ad46d5a85ab4fb569f67d3ba3a6f474ce8e97d1d2ba3a4f4748e8e8fd1d1ba3a2f4744e8e87d1d0ba3a0f4740e8e7fd1cfba39ef473ce8e77d1ceba39cf4738e8e6fd1cdba39af4734e8e67d1ccba398f4730e8e5fd1cbba396f472ce8e57d1caba394f4728e8e4fd1c9ba392f4724e8e47d1c8ba390f4720e8e3fd1c7ba38ef471ce8e37d1c6ba38cf4718e8e2fd1c5ba38af4714e8e27d1c4ba388f4710e8e1fd1c3ba386f470ce8e17d1c2ba384f4708e8e0fd1c1ba382f4704e8e07d1c0ba380f4700e8dffd1bffa17fcd2ff979fdd83f7b07e760fbec1f5d83e7b07c760f7ec1edd83d7b07a760f3ec1e5d83c7b078760efec1ddd83b7b076760ebec1d5d83a7b074760e7ec1cdd8397b072f5ee5eb9cbd23979b72ad0e45a1c6b43896870ad0e1565c0acb7d596f2b2dd565b8acb6d596d2b2d9565b0acb5d596b2b2d5565a8acb4d59692b2d1565a0acb3d59672b2cd56598acb2d59652b2c956590acb1d59632b2c556588acb0d59612b2c1565822fb005f5f8bebe17d7a2faf05f5d8beba17d722fae05f5b8beb71756e2a2dc515b89eb71356e112d8225a844b408966112cc215982ab304d66092cbfe597fab2f6565ebacbd5597a6b2c9d6393ac32757e4eafc955f90abcb157162ad2c55858aacb155162a92c55058a9cb153162a52c54858a8cb151162a12c54058a7cb14f1629d2c53858a6cb14d162992c53058a60ab4c1549828d304ea60994c13098255303325fb14bc94975e92cbd2557a4a2f4935e924bd2457a482f48f5e91cbd2357a462f48b5e914bd2257a442f4875e90cbd2157a422f4845d908ba2117341f6a83e5d07c5a0f5f41eba83955052aa0655404aa7f954fd2a9f6553e4aa7c94cf8189ec313d062790c4f0189dc313b062750c4e8189cc3139062710c4e0189c02d37a146e428da851b507369fe6ce14d7c29ab85357026add4d5b39ab6334fae68f5ccfeb99c453364465c88c99118f223164462c84c513186263044c5f898bd13176262e44c5b898b51316a242cd5a58ab4af5695aad2ad5a54ab4a75694aad2955252a8ca39b9433727e6e4ecdc9b9b9333725e6e4bcd896d512d8e2531c4963892c69258724b024936c926d124d52497c492e091cc91f992373246cec8b9d9133b21e7642cec839d906a52054a3fa947f500fe011f4023dac879590eeb21d56439ac873568e6ab1cd50399b473348e6621cc9c38fdc70e90e17d1bafa365f46abe8d17d1a2d6345a468af8d15d1a2a43453c68a28d12a1a24a3445867eb0cfd319f9a33f18663b8c877190e6321c4638a8c31517e2a2ec545b8a8b47d160fa2c1f0583d8ad0815a0a2b3dc56798acf2157522ae9c55ce8ab9c157362ae5c55ca8ab91157202a53c52a78a54214a72284e4509c09deb13bd4277944eac0995813092251244a228932f1265a24ca84994893271264a24c884989092e7125ca24b90496e092d7125ac246ec48dd08fb911f70239c4473408e6711ade225bc44b58871b10e2e219484328885ad10b52216a042d2885a310b3e2152442a4083ed105da20b744166081df101c41f3883e6d87cd60f9aa1f34c3e6787ccd0f9961f3043e6007cbc0f9721f2c43d3807a6d0f4d61dd983a3d8745d0e8b21c9c4393506ff90de9a1bd2436fa86df10dbda1b79836f206de20dbc01b75036e786c380d0701a09c3411866a50cd4019a7431c20637f0c6be18d4431a7863200c58a18b103161862bd0c4261784c2ee985dcc0bb8e1770c2ee085dbf0bb7a176dc2e8e85d1a0b9e81737c2df105be10b4e815a542b47855fb0abf0157cc2af9055e70abcc154b42a95855290a7a614d5c29aa852790a4ea148ac29150507709dbc136ec264f04c99098fe131e8256884acd092f4125cc24b90496e092901251c246e848c70912611854230a0460d08bb010f7821e4043c70877c10ef421da843a50874810e8821d00438a0870e10a6c21498428a0850c106f020dc83fc707f8c0fc5c1f8a83f1307e240fbd41f7983eef07ddc0fbac1f6e83edb07dae0fb481eb783d6d07aca0f4641e8b83d0a07a100f1e01e3b83c5f078720f0c41e1083c20078020efdc1df303bd7077a40ef0c1ddd03ad40759c0eb341d6483ac8074940e8bc1d17039d8073ac0e7281cde038e80710a0e1041c1f83835070660e0c41c180382d06fda0dfac1bf4837dc06ae20d5bc1ab583563069220cac8194f03257064aa0c940191d832370645a0c8a4190f831f8060ce0c140180582ffb05f420baac175282ea405d460b810170182e0105bfe0b68816d082d9d05b360b61416c182d8105afe0b56c167a82cf3059e40b16c162d02c59058b00b12c161e82c3a058720b0c015f382be3057320ae3415c582b89056460aaa4155382a540541c0a8301505829f5053e80a2d8145a828b404fde09f2413e08275004e9a0989c1302025ff04be2097c012f6025bb04b6a0969412aa8255304aa20954012a78252c04a02093f0126f824dd049b6093341259024960492209204123f8247e048fa091e4122f0242f0485808ef811cf8239a0473208e2411c282375046e208dbc11b7022df045b208b54116a022d00454a08a90111f0222d04456088a411128222104426088481108822100441608824110302203043f6087d410f9021f1043e00879410f2021df043ba0874810df8213d042780840c1070820de041ba08370106d820d6041a20833c1066820c6041220824010470208d0411408204103e8204d0406c080d0100e0201b03fe607fc40ff801f9b03f2e07ddc0fba81f7403e9207d100f9f81f3303e6007cbc0f9681f2c03e2a07c500f8181e8703d0a07a100f3f81e5a03cb20795c0f2a01e5003c5e077e40efb01df503bd2076dc0ed601dab03b4e076940ecf81d9b03b320765c0ec801d8903afc075f40ebe01d7b03ad2075940eae81d5b03a84075040e9f81d3503a68074cc0e8f81d1a03a2e0744c0e8801d04039fe073c80e7881cf0039de073b00e7581cdf039bc073740e6d81cd9039a80734c0e6681cc303982072f00e5c01ca2039420727c0e4e81c7b038f2071e00e3b81c74038de071b40e3301c5803890071180e2281c3e03866070bc0dec81bd70377e06e100dbd81b76036ea06d640daa81b540368e06cf00d9d81b380366e06cbc0d9701b240364606c200d4301a7d034f8069ec0d3b81a75034ce067ec0cf4019e70337a066e40cdc019b70331e0662c0cc28196f032dc0658c0caf8195d032b8065200ca38194303282064fc0c9c819280324e064940c91819210323e064780c8c01915031fa063f00c6f818db031ae063200c5d018b903170062dc0c5a818b4031660628c0c4d8189203102061f40c388186f030d6061a00c3381858030ac061540c2a0184d03076060e40c1b8183503066060c40c17817f502f2e05e540bca0178702f0605e040bb88176f02ed205d980bb28176402ec205d7c0bac8175702ea605cf80b9e8173b02e7005cd40b958172a02e5005bb40b76016eb02dce05b440b67816a502d3c05a4c0b488168f02d1605a280b438167102c3a0586c0b0a0161302c240583c0b04815f102bd6057a80af4815e402b46056740ace0158802afe055f80ab58156502ac6055340aa50154902a82054f40a9c0153702a6c054bc0a958151102996053280a64814c80298a052cc0a57814a70294c0528c0a470148302902051a00a328145d028b0050e80a1a814160282a0504c0a088140b02812050200a0181401027fa04fec09fb013f3027e404f7c09ee813930272404e4409c5813870270204dfc09bd01378026da04d9c09af813430268404c380986813090260c04bd8097a812ef025ca04b78096e812d9025a404b440957012ad0254e049f8093e8127a02482048ac0914012230243e0486c090b8120b0241004818090281202023ca0478408ee811db023b00473c08e5011c902390046cc08d7811ab023500469c08c181181022f0045bc08ac81143022820447c088e8111b022300443c0878810e1021be0433c0867010bb0216c042d40854010a50214604284084f8109302122041ec083d01079020f0041bc08308105d020b604120082381043020560406c080d00ffd01fd403fa407f400fe501f8203efc07dd80fb501f6603e9407d180fa201f4203e6007cb80f9301f2203e3c07c580f8a01eee03dc407b780f6d01eba03d6c07ad00f5301e9203d2007a380f4301e7a03cec078c00f1201e2203c18076780eca01d9203b0c075c80e9301d1e03a14074180e8201cf60398c073080e5f01cbc03970071e00e3901c580387006ff80dfe01bfa0379406f200de301bc20376c06e980dcf01b9c0373406e380dbf01b6e0367806ce80d9c01b240362c06c200d8101ae8035cc06b680d6701ac80358c06b100d5d01ab60355c06ab00d5301aa20351406a200d3901a5a034b0068600d0701a0603404067e00cfb019ee033d8067500ccd01966032bc065600ca90193e03258064600c8a018da03170062d80c5a018a80314c062780c4d0188e030dc061b00c240184603050060980bef017ce02f7005d980bb20176202eac05d380ba10173802e0c05b880b69016ca02d7805ad80b570168c02c94059200b230160a02b9c057200adb0158e02b14056200ac30158202afc055a80aab0153e02a74054e00a9b0153202a5c054580a890150a02a04053f80a7d014f8029ec053b80a75014e8029bc053580a69014ce02974052e00a5b014a80291c052180a3f0144e02874050e00a150142202834050600a0b014120281c050200a0301402027fc04fe809fb013f2027dc04eb809d3013a20273404e6009cb0138a0270404df809bb01372026dc04d9809b10135e0269c04d2809a40133e0267004ca80994013080260c04be8097b012da025ac04aa80954012a60253c04a68094b0129202514049e0093501268024ac0494809270124a0248c04908091c012320244c0480808fd011de02374045e008bb01172022dc0453808a5011320225c04478088d0110a02204043d80877010ea021d0043580861010be02174042e0085b010b20215c042a00853010a202104041e0082b010520209c0412808210102a020500409808110101e020300402808030100201fb403f0807df00fba01f5003e9807d100f9e01f3403e0807b100f5801eac03d4807a700f4a01e6403cb8079300f1201e1c03c18078100efe01df003bd8076500ec201d7c03ae8075c00eae01d5403aa0075100e9e01d3403a20073d00e7801cec039a0073300e6201cbc03970072d00e5601c78038e8071b00e3201c5803878070b00e0401c04037f006fd00dd401b980372806e300dc401b84036a806cf00d9c01b340360806bf00d6c01ad40359006b100d5e01aa803530069f00d3a01a6c034c8069500d0e01a1803428067f00cfc019dc03398067100cdc019a803348066700cca01978032a8064f00c9c0193403248064700c8c0191403208063f00c7c018f4031d8062f00c5c018b403150061100c1e0183403058060700c0c0181402f9005ee00bd20176c02eb805d500ba60174802e8805cf00b8e0171802dd005b900b6e016b402d5805a700b4c0168c02d10059b00b340166402ca8059300b240163c02c58058a00afa015ec02bc8057100ada015ac02b48056700acc0158802ab8054d00a960151c02a28054300a8401504029f8053500a64014c402950052300a420147c028f0051d00a220143c028700501009fa013bc0276804e9009ce013980272804c70098a0130c025b804b500966012c80257804ae009560129402508049e009340121402410047d008f2011d8023a80473008e4011c402378046d008c401158022a80452008a20113c0227004490088a0110c02210043f0087c010f4021d004390085c010a80214804270084a0105c02088040f0081401024020380406007fe00ff801fe803fb007ee00fd401f8803ea007b400f2c01e4803c70078c00efc01da803b30075c00eb401d4803a70074c00e9401cf0039b0073400e6401cb80001:ℕ) >>> (19*i)) % 524288

def hintBits : ℕ := 0x20ba82da0b582d20b386ce2338ace3338ece43392ce53394ce53396ce6339ace6b39ace6b39aca6b19ac66b19cc67319cc67319cc67319cc67b1a2c6931a4c6931a4c6931a4c6931a4c6930a4be92ea4ba92ea4ba92ea4b692ca4ae92aa4ae92ca4b692ea6baa2eaabaa2ea6ba92ea4ba92ea4ba92ea4ba92ea4ba92ea4ba92ea4ba92ea4ba92ea4ba92ea4ba92ea4ba92ea2ba8aea2ba8aea2ba8aea2c28b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b1a2c68b0a2be92fa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2ba8ada2b28ada2ba8aea2ba8aea2ba8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa2be8afa4be92fa4be92fa4be92fa4be92fa4be92fa4be9afa8beb2faabea2fa6be9afa6be9afa6be9aea6b69aca6ae9aca6b69aea6be9b0a6c69b3a6ce9b3a6ce933a2ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce8b3a6cea33aacea33a6ce933a2ce833a0ca7b29eca7b29eca7b29eca7b29eca7b29eca7b29eca7b29eca7b29eca7b29eca7b29eca7b19ec27af9ec2930a6c28b0a0c27309cc27309cc27309cc27309cc27319cca7329cca7329cca7329cca7329cca7329cca7329cca7b2a0ca832a0ca8b2a4ca8b2a2ca8b2a2c68b0a2c68b2a2ce8b3a2ce8339ece7b39ece7b39ece7b49ed67b59ed67b59ed67b59ed67b59ed67359ad66b59ad66b59ad66b59ad66b59ad26b39ad26b49ad26b49ad26b49ad27349ed27b39ece7b39eca7b19eca7b3a0ce8b3a0ce7b39ace6b39ace6b49ad26b49ad26b49ad26b59ad66b59cd66b59ad66b69ada6b69ada6b69ad66b49ace6b29ac66b29ace6b49ad67b59ed67b59ed67b59ed27b39eca7b19ec27af9ec27b19eca7b39ed2834a2d28349ed27b49ed67b69ede7b79ede7b79ede837a0de836a0d68349ed27349ad263496d25b396ca5b196ca5b396d25b596da5b796de5b896e65b998e65b996e25b696de5b798de63798da6359ad6735a0d68b5a4d69b5a8d69b5a4d68b5a0d67b59cd663598d263596d653594da53794e253896e263898de6369ada63698d663498ce63298c663298ce63496d25b596da5b794de53794da53594d253394c653294ce53494d653694de53894e65b998e65b994e653894de53694d653496d25b396d66359ad67359ed68359ed67359ad663598d663498d66369ada7369eda7369ada63696da53692da4b792e24b992ea4ba92e64b892de4b692d64b492d64b692de53796de6379ade6b89ae66ba98ea5ba96e65b896de5b696d65b694da4b690da43790e243992e653996e663998e26b89ade7379ade63796de5b896e663996e653992e64398ee63ba8eee3bc90f24bc94f253b94ea53994e253794da53594d253394d253594da53796de53792de43790e243990ea43b92ee53b96ee63b9aee73b9aee63b94ee4bb90ee3bb8cee33a8ce63388cde3388ce633a8eea43a92ea53a96ea63a96ea53a92ea43a8eea33a8aea23a88e623888de23888e623a88ee23c8af233c8ef243c92f23bc8eee3ba8ee63b88ede3b68ede3b88ee63ba8eee3ba8ee63ba8eee33b8cea3398cea33b8cf23bc90f24bc90f23bc8cf233b8cf23bc90f243d92f643d8ef633d8cf233b8cea3398ce23378cda3378ce23398cea33b8cf23bc90f24bc94f25bc94f24bc90f23bc8cf22bc88f223b88ea23988e223988ea23b8aee33b8cf23bc90f24bc94f243c90ee43c90f63bd8cf62bd8af22bb8aea2bb8af22bd8afa2bf8cfe3bf90fe4bf94fe5bf94fe4bf90fe3bf8cfe2bf88fe1bf84fe13e84f613c84ee13a84e613884de13884e613a84ee13c84f613e86fa23e8afa33e8efa43e90fe4409106442910e4c3950e5c3990e5c3950e4c3910e3c38d0e2c3890e14285060c1810203f7efdfbe7ef5fbc7eedfba7ee5fb87eddfb87ee5fba80ea03b80f203d80fa03f81020c185061c189062c18d063c191064c195064c191063c18d063408cfe2bf88fe1bf86fa1bd86f21bb86ea1b986e21b986ea1bb86f21bd86fa23e8afa33e8cfe3408d06342910a4c2950a5c2950a4c2910a3c28d0a2c2890a1c2850a141830604080fe03e80f5fbd7cf5ebd78f1e3b78e9e3978e1e3778d9e3578d1e3378c9e3178c1e2f78b9e2f78c1e3178c9e3378d1e3578d9e3778e1e3978e9e3b78f1ebd7cf9fbf80fe0bf84fe1bf88fe33f8d023418d0a3438f0e443930e543970e6439b0e7439f0e7439b0e643970e543930e4c293064c095024c091023c08d022c089021c085020c082fe0be82f60bc82ee0ba80ea03980e203780da03780e203980ea03b80f20bc84f21bc88f223d88fa23f8902242890e2c38d0e3c38f123c58f1a3c791224c895225c899226c8a1228c8a5228c8a1227c89d226c899225c895224c891223c78d1a2c58b122c3890e24289061c185060c1830204080fe03e7ef9f3e7af5ebc7aedeba7ae5eb87addeb67addeb878e1e3778d9e3778e1e3978e9e3b78f1ebc7af5f3e7ef9fbf80fe040830614187062418b063418f06441930654193064418f063418d0233f8cfa33d8cf233d8cfa33f8d023418f063418b062c08afe2be8af62bc8af62be8afe2c08b063418f064418f063418b06241890223f86fe13f82fe03f7efdf3e7cf5f3b7ce9f397ce1f377ce1f397ce9f3b7cf1f3d7ef603d82f613d86f623d88fa23f8902241890a2c28d0a3c2910a4c2950a5c2990a6c29d0a6c2990a5c2950a4c2910a3c28d0a242870a14285060c183020bf82fa03e80f5fbd7ef1fbb7ee9fb97ee9fbb80ee0bb84ee1bb88ee2bb8cee2bb88ee23c88f623e86fa13e82fa0bd82f20bb82ea0b982e20b982ea0bb82f20bd82fa0bf83020c185061c1870a2428b0a3428f0a4428f0a3428b0a242870a1c187021bf87021c189062c18d063c191064409106442930a4428f0a3428b0a242870a142850614083020bf82fa0bd82f20bb82f20bd82fa0bf84fe1bf88fe1bf86fa1bd84f613c84ee13c84f61bd88f61bd84f60bd82f20bb82ea0b982ea0bb82f20bd82fa0bf830214087022408b02240870214083020bf82fa0bd82f20bd82fa13e86fa13e84fe1408702240870214084fe13e84f613e84fe1408506142870e2438d0e3c3910e4c393124448f123448b12244890e242870a142850614084fe13e82fa0bd80f5fbd7cf5f3c7cedf3a7ce5f3a7cedf3c7cf5f3e7efe040830614187062418b063418f063418d0a2c2890a1c2850a14183060c082fe0be82f60bc84f213b84f213d84fa1be84fa0be80fa03d80f203b80ea03980ea03b80f203d82f613d84fa13f86fe23f88fa23f8902241890a24389122c48d123c48f1644593164458f163458d123438f0e3438b0e2c28b062c08b0634193064418f063418b06241870614183060407efdf3e7cf5ebd78f1e3b76edd3a72e5c3870ddbb76ed9bb56ed1bb36ec9bb16ec9bb36ed1bb56ed9c3672d9d3674ddd3874e5d3a76ede3c7af1f3c7ef203c82f213c86f213c82f203c7ef1fbd7ef9fbf81020c08502141850a1c2870e2448b122c58d1a3c68f1e447931e4c895225c89922649992a64b9b2e74b9b2e64b972e54a93264c89122447911a4458f163458b16244890e242890624088fe24089062c1890624087021bf86fa1bd86fa23e86fa1bf87021c1870a242890e2448b163458f1644593164458f163458b16244870e1c287061c0850213f82fe03f7efdfbe7ef5f3d7af5e3c78ede3a78e5e3878e5e3a76e9d3a72e5cb870e1bb76ed9bb56ed1bb56ed9bb770ddcb774dddb776e1db976e9dbb78ede3c7af5f3e7efa03e82fa03e7ef9f3e7cf5ebd78f1dbb76e9db976e1db976e9dbb78ede3c7af5f3e7efe1418706241890a24389122c48d123458f1644593164458f163c68f1e448932254897225489322448911e446911e448932654997266499b2664999226479922649992a6ca992a5ca97265c897265ca972e64b9b2e74b9f2e74b9b2e64b972e54a95264c991223c78f1a3468d163448d0e3428b0a242870a1c185060c183020bf82fa0bd82fa0bf830214083020407efdf3e7af5e3c78ede3a78edebb7cedebb78eddbb74e9cb972e1cb770ddbb76ed9b366cd5b346ccdb326ccdb346cd5bb56ed9bb770e1cb874e1db874e1d3774e1d3974e9dbb78f1ebd7cf5fbd7ef9fbf80fe0bf84fe1bf84fe0bf80fe03e80f603e7ef9fbd7efa03e80fe040830214083020bf83020c1850a1c3890e2448b123448f123448b122c38b123448d163468f1e448932654a972a64a9b2a6cb9d2e6cb992e5cb972a5c995264c99122447911a4459112445911a3c68d1a3458d123438d123c48d122c489121c3870a142830604080fdfbf7ef9fbd7cf5f3c7af1ebb7ae9ebb7af1f3c7af1e3c78ede3a78e5e3a78ede3c7af5f3e7efe0c1
def lowerHint (i : ℕ) : ℤ := (((hintBits >>> (14*i)) % 128 : ℕ):ℤ)-64
def upperHint (i : ℕ) : ℤ := (((hintBits >>> (14*i+7)) % 128 : ℕ):ℤ)-64

def hiVal (i : ℕ) : ℤ := if i < blockCount then upperHint i-1 else 0
def loVal (i : ℕ) : ℤ := if i < blockCount then 1-lowerHint i else 0

private def stepAt (f : ℕ → ℤ) (i : ℕ) := f i - if i=0 then 0 else f (i-1)

private def stamp (f : ℕ → ℤ) (i : ℕ) : Option (ℕ × ℤ) :=
  let w := stepAt f i
  if w = 0 then none else some (boundary i,w)

def stamps (f : ℕ → ℤ) (n : ℕ) : Kernel := (List.range n).filterMap (stamp f)

def upS : Kernel := stamps hiVal (blockCount + 1)
def downS : Kernel := stamps loVal (blockCount + 1)

def extra : A165660Envelope.Steps := [
  (919,2), (1838,2), (3676,4), (7352,8), (14704,16), (29408,32), (58816,64),
  (117632,128), (235264,256), (400001,855000)]

def signedLevel (L : Kernel) (k : ℕ) : ℤ :=
  (L.map (fun t ↦ if t.1≤k then t.2 else 0)).sum

def rate (d : ℕ) (c : ℤ) : ℤ :=
  if 0 ≤ c then 10000+((min 1000 (tier d).2):ℤ) else 10000-((tier d).2:ℤ)

def priceTerm (t : ℕ × ℤ) : ℤ := -(((-t.2) * rate t.1 t.2 * 10000000) / (t.1:ℤ))

def price (L : Kernel) : ℤ := (L.map priceTerm).sum

abbrev GoodIndices (L : Kernel) := ∀ t ∈ L, 2 ≤ t.1 ∧ t.1 ≤ U+1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem up_good : GoodIndices upS := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem down_good : GoodIndices downS := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem up_zero : (upS.map Prod.snd).sum = 0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem down_zero : (downS.map Prod.snd).sum = 0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem up_price : price upS ≤ 384000000 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem down_price : price downS ≤ 389000000 := by decide +kernel
theorem extra_cost : A165660Envelope.cost extra / 3000 < 717/1000000 := by decide +kernel

/-- The independently checked coarse prime-distribution marks at and below the induction threshold. -/
def FiniteSupport : Prop := ∀ t ∈ tiers, ∀ y : ℝ, (t.1:ℝ) ≤ y → y ≤ 450000000 →
  (10000-(t.2:ℝ))*y ≤ 10000*psi y ∧ 10000*psi y ≤ (10000+(t.2:ℝ))*y

/-- The two signed functions dominate the actual integer remainder of the finite Möbius sum. -/
def SmallWindows : Prop := ∀ k : ℕ, 1≤k → k≤U →
   -signedLevel downS k ≤ value coeffs k - 1 ∧ value coeffs k - 1 ≤ signedLevel upS k

theorem tier_mem (d : ℕ) : tier d ∈ tiers := by
  unfold tier; split_ifs <;> decide
theorem tier_lower (d : ℕ) : 50 ≤ (tier d).2 := by
  unfold tier; split_ifs <;> decide
theorem tier_size {d : ℕ} (hd : d≤U+1) : (tier d).1*d ≤ 450000000 := by
  change d ≤ 400001 at hd
  unfold tier
  split_ifs <;> omega

end A165660Compact

namespace A165660Compact
open Finset Real Chebyshev
open A165660ElementaryPsi (Kernel value)
open A165660Envelope (telescope_from)
open A165660ElementaryPsi (zdiv_bounds)
def Placewise (x : ℝ) : Prop := ∀ d : ℕ, 2 ≤ d → d ≤ U+1 →
  (10000-((tier d).2:ℝ))*(x/d) ≤ 10000*psi (x/d) ∧
  10000*psi (x/d) ≤ (10000+(min 1000 (tier d).2:ℕ))*(x/d)

theorem signed_moment (L : Kernel) (hg : GoodIndices L) {x : ℝ} (hx : 450000000 ≤ x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (signedLevel L k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) =
      (L.map (fun t ↦ (t.2:ℝ)*psi (x/t.1))).sum := by
  induction L with
  | nil => simp [signedLevel]
  | cons t L ih =>
    have hd := hg t (by simp)
    have hL := ih (fun p hp ↦ hg p (by simp [hp]))
    have hdf : t.1 ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h := hd.2
      change t.1 ≤ 400001 at h
      have hc : (t.1:ℝ) ≤ 400001 := by exact_mod_cast h
      linarith
    have hz : psi (x/(⌊x⌋₊+1:ℕ)) = 0 := by
      apply psi_eq_zero_of_le_one
      apply (div_le_one₀ (by positivity)).mpr
      simpa using (Nat.lt_floor_add_one x).le
    have hsum := telescope_from x (show 1≤t.1 by omega) ⌊x⌋₊
    rw [if_pos hdf,hz,sub_zero] at hsum
    have hstep (k : ℕ) : (signedLevel (t::L) k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) =
        (t.2:ℝ)*(if t.1≤k then psi (x/k)-psi (x/(k+1:ℕ)) else 0) +
        (signedLevel L k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) := by
      simp only [signedLevel,List.map_cons,List.sum_cons,Int.cast_add]
      split_ifs <;> simp [add_mul]
    simp_rw [hstep]
    rw [sum_add_distrib, ← mul_sum, hsum,hL]
    rfl

private theorem local_price (t : ℕ × ℤ) {x : ℝ} (hx : 0≤x) (hq : Placewise x)
    (hd : 2≤t.1 ∧ t.1≤U+1) :
    (t.2:ℝ)*psi (x/t.1) ≤ (priceTerm t:ℝ)*x/100000000000 := by
  have ha := hq t.1 hd.1 hd.2
  have ht : (0:ℝ)<t.1 := by exact_mod_cast (show 0<t.1 by omega)
  have he : (t.2:ℝ)*psi (x/t.1) ≤
      ((t.2:ℝ)*(rate t.1 t.2:ℝ)/10000)*(x/t.1) := by
    by_cases hsg : 0≤t.2
    · have hsg' : (0:ℝ)≤t.2 := by exact_mod_cast hsg
      have hh := mul_le_mul_of_nonneg_left ha.2 hsg'
      simp [rate,hsg] at hh ⊢
      linarith only [hh]
    · have hsg' : (t.2:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hsg)
      have hh := mul_le_mul_of_nonpos_left ha.1 hsg'
      simp only [rate,if_neg hsg,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
      linarith only [hh]
  have hfloor := (zdiv_bounds ((-t.2)*rate t.1 t.2*10000000)
    (show 0<t.1 by omega)).1
  have hq' : (t.2:ℝ)*(rate t.1 t.2:ℝ)*10000000/t.1 ≤ (priceTerm t:ℝ) := by
    unfold priceTerm
    simp only [Int.cast_neg,Int.cast_mul,Int.cast_ofNat] at hfloor ⊢
    simpa only [neg_mul,neg_div,neg_neg] using neg_le_neg hfloor
  calc
    _ ≤ _ := he
    _ = ((t.2:ℝ)*(rate t.1 t.2:ℝ)*10000000/t.1)*x/100000000000 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hx) (by norm_num)

theorem charged (L : Kernel) (hg : GoodIndices L) {x : ℝ} (hx : 450000000≤x)
    (hq : Placewise x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (signedLevel L k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) ≤
      (price L:ℝ)*x/100000000000 := by
  rw [signed_moment L hg hx]
  induction L with
  | nil => simp [price]
  | cons t L ih =>
    have hs := local_price t (by linarith : 0≤x) hq (hg t (by simp))
    have hh := ih (fun p hp ↦ hg p (by simp [hp]))
    simp only [price,List.map_cons,List.sum_cons,Int.cast_add] at hh ⊢
    exact (add_le_add hs hh).trans_eq (by ring)

private theorem level_zero_after (L : Kernel) (hg : GoodIndices L)
    (h0 : (L.map Prod.snd).sum=0) {k : ℕ} (hk : U<k) : signedLevel L k = 0 := by
  suffices h : (L.map (fun t ↦ if t.1≤k then t.2 else 0)) = L.map Prod.snd by
    rw [signedLevel,h,h0]
  apply List.map_congr_left
  intro t ht
  have h := hg t ht
  simp [show t.1≤k by omega]

private theorem extra_finite (k : ℕ) (hk : k≤U) : k/D ≤ A165660Envelope.level extra k := by
  change k≤400000 at hk
  by_cases h919 : k<919
  · simp [A165660Envelope.level,extra,D, show ¬919≤k by omega, show ¬1838≤k by omega, show ¬3676≤k by omega, show ¬7352≤k by omega, show ¬14704≤k by omega, show ¬29408≤k by omega, show ¬58816≤k by omega, show ¬117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  by_cases h1838 : k<1838
  · simp [A165660Envelope.level,extra,D, show 919≤k by omega, show ¬1838≤k by omega, show ¬3676≤k by omega, show ¬7352≤k by omega, show ¬14704≤k by omega, show ¬29408≤k by omega, show ¬58816≤k by omega, show ¬117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  by_cases h3676 : k<3676
  · simp [A165660Envelope.level,extra,D, show 919≤k by omega, show 1838≤k by omega, show ¬3676≤k by omega, show ¬7352≤k by omega, show ¬14704≤k by omega, show ¬29408≤k by omega, show ¬58816≤k by omega, show ¬117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  by_cases h7352 : k<7352
  · simp [A165660Envelope.level,extra,D, show 919≤k by omega, show 1838≤k by omega, show 3676≤k by omega, show ¬7352≤k by omega, show ¬14704≤k by omega, show ¬29408≤k by omega, show ¬58816≤k by omega, show ¬117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  by_cases h14704 : k<14704
  · simp [A165660Envelope.level,extra,D, show 919≤k by omega, show 1838≤k by omega, show 3676≤k by omega, show 7352≤k by omega, show ¬14704≤k by omega, show ¬29408≤k by omega, show ¬58816≤k by omega, show ¬117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  by_cases h29408 : k<29408
  · simp [A165660Envelope.level,extra,D, show 919≤k by omega, show 1838≤k by omega, show 3676≤k by omega, show 7352≤k by omega, show 14704≤k by omega, show ¬29408≤k by omega, show ¬58816≤k by omega, show ¬117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  by_cases h58816 : k<58816
  · simp [A165660Envelope.level,extra,D, show 919≤k by omega, show 1838≤k by omega, show 3676≤k by omega, show 7352≤k by omega, show 14704≤k by omega, show 29408≤k by omega, show ¬58816≤k by omega, show ¬117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  by_cases h117632 : k<117632
  · simp [A165660Envelope.level,extra,D, show 919≤k by omega, show 1838≤k by omega, show 3676≤k by omega, show 7352≤k by omega, show 14704≤k by omega, show 29408≤k by omega, show 58816≤k by omega, show ¬117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  by_cases h235264 : k<235264
  · simp [A165660Envelope.level,extra,D, show 919≤k by omega, show 1838≤k by omega, show 3676≤k by omega, show 7352≤k by omega, show 14704≤k by omega, show 29408≤k by omega, show 58816≤k by omega, show 117632≤k by omega, show ¬235264≤k by omega, show ¬400001≤k by omega]; omega
  simp [A165660Envelope.level,extra,D, show 919≤k by omega, show 1838≤k by omega, show 3676≤k by omega, show 7352≤k by omega, show 14704≤k by omega, show 29408≤k by omega, show 58816≤k by omega, show 117632≤k by omega, show 235264≤k by omega, show ¬400001≤k by omega]; omega

private theorem extra_large (k : ℕ) (hk : U<k) : 855000 ≤ A165660Envelope.level extra k := by
  change 400000<k at hk
  simp [A165660Envelope.level,extra, show 919≤k by omega, show 1838≤k by omega, show 3676≤k by omega, show 7352≤k by omega, show 14704≤k by omega, show 29408≤k by omega, show 58816≤k by omega, show 117632≤k by omega, show 235264≤k by omega, show 400001≤k by omega]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem point_bounds (hw : SmallWindows) {k : ℕ} (hk : 1≤k) :
    -((signedLevel downS k:ℝ)+(A165660Envelope.level extra k:ℝ)/3000) ≤ floorReal k-1 ∧
    floorReal k-1 ≤ (signedLevel upS k:ℝ)+(A165660Envelope.level extra k:ℝ)/3000 := by
  by_cases hu : k≤U
  · have h := hw k hk hu
    have h₁ : -(signedLevel downS k:ℝ) ≤ (value coeffs k:ℝ)-1 := by exact_mod_cast h.1
    have h₂ : (value coeffs k:ℝ)-1 ≤ (signedLevel upS k:ℝ) := by exact_mod_cast h.2
    have hCorr := correction_bounds
    have hlev : ((k/D:ℕ):ℝ) ≤ (A165660Envelope.level extra k:ℝ) := by exact_mod_cast extra_finite k hu
    have hpos : (0:ℝ)≤((k/D:ℕ):ℝ) := by positivity
    have epos : (0:ℝ)≤A165660Envelope.level extra k := by positivity
    have cpos := mul_nonneg hCorr.1 hpos
    have cbnd := mul_le_mul_of_nonneg_right hCorr.2 hpos
    unfold floorReal
    constructor <;> linarith
  · have hmax := all_floor_bound (abs_le.mpr ⟨by linarith [correction_bounds.1],
      by linarith [correction_bounds.2]⟩) k
    rw [abs_le] at hmax
    rw [level_zero_after upS up_good up_zero (by omega : U<k),
      level_zero_after downS down_good down_zero (by omega : U<k)]
    have e : (855000:ℝ) ≤ A165660Envelope.level extra k := by exact_mod_cast extra_large k (by omega)
    norm_num
    constructor <;> linarith

end A165660Compact

namespace A165660Compact
open Finset Real
open A165660ElementaryPsi (Kernel value mass cross_error fastWord fastWord_correct bitBand bitBand_sound)

theorem boundary_first : boundary 0=1 := by decide +kernel
theorem boundary_last : boundary blockCount=U+1 := by decide +kernel

private theorem at_scale : value coeffs 100000000 = -22 := by decide +kernel

theorem small_digits {k : ℕ} (hk : k≤U) : -(1000:ℤ) ≤ value coeffs k ∧ value coeffs k ≤ 1000 := by
  have h := cross_error coeffs coeffs_pos k 100000000
  rw [at_scale,coeffs_mass,abs_le] at h
  change k≤400000 at hk
  norm_num at h
  omega

theorem stamp_up : stamps hiVal (blockCount+1) = upS := rfl
theorem stamp_down : stamps loVal (blockCount+1) = downS := rfl

private theorem stamp_succ (f : ℕ → ℤ) (n k : ℕ) :
    signedLevel (stamps f (n+1)) k =
      signedLevel (stamps f n) k + if boundary n ≤ k then stepAt f n else 0 := by
  by_cases h0 : stepAt f n = 0
  · simp [stamps,List.range_succ,signedLevel,stamp,h0 ]
  · by_cases h1 : boundary n ≤ k
    · simp [stamps,List.range_succ,signedLevel,stamp,h0,h1 ]
    · simp [stamps,List.range_succ,signedLevel,stamp,h0,h1 ]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem boundaries_ordered : ∀ i : Fin blockCount, boundary i < boundary (i+1:ℕ) := by
  decide +kernel

private theorem boundary_mono (a b : ℕ) (h : a≤b) (hB : b≤blockCount) :
    boundary a ≤ boundary b := by
  induction b with
  | zero =>
    have ha : a=0 := by omega
    simp [ha]
  | succ b ih =>
    by_cases hab : a=b+1
    · simp [hab]
    · have hstep := boundaries_ordered ⟨b,by omega⟩
      exact (ih (by omega) (by omega)).trans (le_of_lt hstep)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem stamp_level (f : ℕ → ℤ) {i k : ℕ} (hi : i<blockCount)
    (ha : boundary i≤k) (hb : k<boundary (i+1)) :
    signedLevel (stamps f (blockCount+1)) k = f i := by
  have iff0 (j : ℕ) (hj : j≤blockCount) : boundary j ≤ k ↔ j≤ i := by
    constructor
    · intro hu
      by_contra! h
      have := boundary_mono (i+1) j (by omega) hj
      omega
    · intro h
      exact (boundary_mono j i h hi.le).trans ha
  have hs (n : ℕ) : signedLevel (stamps f n) k =
      ∑ j ∈ range n, if boundary j ≤ k then stepAt f j else 0 := by
    induction n with
    | zero => simp [stamps,signedLevel]
    | succ n ih => rw [stamp_succ,ih,sum_range_succ]
  have ht (m : ℕ) : ∑ j ∈ range (m+1), stepAt f j = f m := by
    induction m with
    | zero => simp [stepAt]
    | succ m ih =>
      rw [sum_range_succ,ih,show stepAt f (m+1)=f (m+1)-f m by simp [stepAt]]
      omega
  rw [hs]
  calc
    _ = ∑ j ∈ range (blockCount+1), if j ≤ i then stepAt f j else 0 := by
      apply sum_congr rfl; intro j hj
      have hiff := iff0 j (by have := mem_range.mp hj; omega)
      by_cases hji : j ≤ i
      · rw [if_pos hji, if_pos (hiff.mpr hji)]
      · rw [if_neg hji, if_neg (fun h ↦ hji (hiff.mp h))]
    _ = ∑ j ∈ range (i+1), stepAt f j := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_range]
      omega
    _ = _ := ht i

def testBlock (i : ℕ) : Bool :=
  let a := boundary i
  let n := boundary (i+1)-a
  bitBand (lowerHint i) (upperHint i) n (fastWord coeffs 12 a n)

theorem testBlock_sound {i k : ℕ} (hi : i<blockCount) (ha : boundary i ≤ k)
    (hb : k<boundary (i+1)) (hr : testBlock i = true) :
    -signedLevel downS k ≤ value coeffs k-1 ∧ value coeffs k-1 ≤ signedLevel upS k := by
  have hstop : boundary (i+1) ≤ U+1 := (boundary_mono (i+1) blockCount (by omega) (le_refl _)).trans_eq boundary_last
  unfold testBlock at hr
  dsimp only at hr
  rw [fastWord_correct coeffs coeffs_pos (by decide : 0<12)] at hr
  have hl : -64 ≤ lowerHint i ∧ lowerHint i ≤ 63 := by
    unfold lowerHint
    have hb := Nat.mod_lt (hintBits >>> (14*i)) (by decide : 0 < 128)
    omega
  have hu : -64 ≤ upperHint i ∧ upperHint i ≤ 63 := by
    unfold upperHint
    have hb := Nat.mod_lt (hintBits >>> (14*i+7)) (by decide : 0 < 128)
    omega
  have hh := bitBand_sound _ _ _ _ hl hu
    (fun j hj ↦ small_digits (k := boundary i+j) (by omega)) hr
    (k-boundary i) (by omega)
  rw [Nat.add_sub_of_le ha] at hh
  rw [← stamp_up, ← stamp_down, stamp_level _ hi ha hb, stamp_level _ hi ha hb]
  simp only [loVal, hiVal, if_pos hi]
  omega

private theorem find_boundary (n k : ℕ) (hl : boundary 0≤k) (hh : k<boundary n) :
    ∃ i<n, boundary i≤k ∧ k<boundary (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hc : k<boundary n
    · obtain ⟨i,hi,hb⟩ := ih hc
      exact ⟨i,by omega,hb⟩
    · exact ⟨n,by omega,by omega,hh⟩

theorem windows_from_tests (h : ∀ i<blockCount, testBlock i=true) :
    SmallWindows := by
  intro k hk hu
  obtain ⟨i,hi,hlo,hhi⟩ := find_boundary blockCount k (by rwa [boundary_first])
    (by rw [boundary_last];omega)
  exact testBlock_sound hi hlo hhi (h i hi)

end A165660Compact

namespace A165660Compact
open Finset Real Chebyshev
open A165660ElementaryPsi (Kernel value mass total_mass)
open ColtonChebyshev (psi_div_diff_nonneg)
open A165660ElementaryPsi (log_cost)

private theorem difference {x : ℝ} (hx : 0≤x) :
    trueKernel x-psi x = ∑ k∈Icc 1 ⌊x⌋₊, (floorReal k-1)*(psi (x/k)-psi (x/(k+1:ℕ))) := by
  rw [trueKernel_abel hx, ← total_mass hx, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

private theorem extra_charge {x : ℝ} (hx : 0≤x) :
    ∑ k∈Icc 1 ⌊x⌋₊, ((A165660Envelope.level extra k:ℝ)/3000)*
      (psi (x/k)-psi (x/(k+1:ℕ))) ≤ (11/10)*x*(717/1000000) := by
  have H := A165660Envelope.weighted_level extra (by decide) hx (11/10)
    (fun y hy ↦ A165660PsiCap.psi_le_eleven_tenths hy) ⌊x⌋₊
  have ec : ((A165660Envelope.cost extra:ℚ):ℝ)/3000 ≤ 717/1000000 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr extra_cost.le
  have hc := mul_le_mul_of_nonneg_left ec (show (0:ℝ)≤(11/10)*x by positivity)
  calc
    _ = (∑ k∈Icc 1 ⌊x⌋₊, (A165660Envelope.level extra k:ℝ)*
        (psi (x/k)-psi (x/(k+1:ℕ))))/3000 := by
      rw [sum_div]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤3000)).trans (by linarith only [hc])

theorem psi_step (hw : SmallWindows) {x : ℝ} (hx : 450000000≤x) (hq : Placewise x) :
    0.99510*x ≤ psi x ∧ psi x ≤ 1.00485*x := by
  have hx0 : 0≤x := by linarith
  have hD : (D:ℝ)≤x := by norm_num [D];linarith
  have branch (L : Kernel) (hd : GoodIndices L) (s : ℝ)
      (h : ∀ k∈Icc 1 ⌊x⌋₊, s*(floorReal k-1) ≤
        (signedLevel L k:ℝ)+(A165660Envelope.level extra k:ℝ)/3000) :
      s*(trueKernel x-psi x) ≤ (price L:ℝ)*x/100000000000 + (11/10)*x*(717/1000000) := by
    rw [difference hx0,mul_sum]
    calc
      _ ≤ ∑ k∈Icc 1 ⌊x⌋₊, (((signedLevel L k:ℝ)+(A165660Envelope.level extra k:ℝ)/3000)*
          (psi (x/k)-psi (x/(k+1:ℕ)))) := by
        apply sum_le_sum;intro k hk
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h k hk) (psi_div_diff_nonneg hx0 k (mem_Icc.mp hk).1)
      _ ≤ _ := by
        simp_rw [add_mul]
        rw [sum_add_distrib]
        exact add_le_add (charged L hd hx hq) (extra_charge hx0)
  have hu := branch upS up_good 1 (fun k hk ↦ by simpa using (point_bounds hw (mem_Icc.mp hk).1).2)
  have hl := branch downS down_good (-1) (fun k hk ↦ by
    have h := (point_bounds hw (mem_Icc.mp hk).1).1; linarith only [h])
  have hpu : (price upS:ℝ) ≤ 384000000 := by exact_mod_cast up_price
  have hpl : (price downS:ℝ) ≤ 389000000 := by exact_mod_cast down_price
  have Ux := mul_le_mul_of_nonneg_right hpu hx0
  have Lx := mul_le_mul_of_nonneg_right hpl hx0
  have hs := trueKernel_stirling hD
  rw [coeffs_mass] at hs
  have hm : (562:ℝ)+|correction|≤563 := by rw [abs_of_nonneg correction_bounds.1];linarith [correction_bounds.2]
  have hln : 0≤1+log x := by linarith [Real.log_nonneg (show 1≤x by linarith)]
  have he := hs.trans (mul_le_mul hm (log_cost hx) hln (by positivity : (0:ℝ)≤563))
  rw [abs_le] at he
  have sl := mul_le_mul_of_nonneg_left slope_bounds.1 hx0
  have su := mul_le_mul_of_nonneg_left slope_bounds.2 hx0
  constructor <;> linarith only [hu,hl,Ux,Lx,he.1,he.2,sl,su,hx0]

theorem compact_psi (hw : SmallWindows) (hf : FiniteSupport) {x : ℝ} (hx : 450000000≤x) :
    0.99510*x ≤ psi x ∧ psi x ≤ 1.00485*x := by
  suffices H : ∀ n : ℕ, ∀ z : ℝ, ⌊z⌋₊=n → 450000000≤z →
      0.99510*z ≤ psi z ∧ psi z ≤ 1.00485*z from H _ x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hzn hz
    apply psi_step hw hz
    intro d hd hmax
    have hd2 : (2:ℝ)≤d := by exact_mod_cast hd
    have hd0 : (0:ℝ)<d := by linarith
    let y := z/d
    have hy : 0≤y := by dsimp [y];positivity
    have hT : ((tier d).1:ℝ)≤y := by
      apply (le_div_iff₀ hd0).mpr
      have hh : ((tier d).1:ℝ)*d≤450000000 := by exact_mod_cast tier_size hmax
      linarith
    have eb : (50:ℝ)≤(tier d).2 := by exact_mod_cast tier_lower d
    have r :
        (10000-((tier d).2:ℝ))*y≤10000*psi y ∧
        10000*psi y≤(10000+((tier d).2:ℝ))*y := by
      by_cases hsmall : y≤450000000
      · exact hf (tier d) (tier_mem d) y hT hsmall
      · have hflo : ⌊y⌋₊<n := by
          rw [← hzn]
          apply Nat.lt_of_succ_le
          apply Nat.le_floor
          push_cast
          have hhalf : y≤z/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hd2
          linarith [Nat.floor_le hy]
        have q := ih _ hflo y rfl (le_of_not_ge hsmall)
        have ep := mul_le_mul_of_nonneg_right eb hy
        constructor <;> linarith only [q.1,q.2,hy,ep]
    refine ⟨r.1,?_⟩
    by_cases he : (tier d).2≤1000
    · simpa only [Nat.min_eq_right he] using r.2
    · rw [Nat.min_eq_left (by omega : 1000 ≤ (tier d).2)]
      have cap := A165660PsiCap.psi_le_eleven_tenths hy
      change 10000*psi y ≤ (10000+(1000:ℝ))*y
      linarith only [cap]

theorem compact_theta (hw : SmallWindows) (hf : FiniteSupport) {x:ℝ} (hx : 450000000≤x) :
    (199/200:ℝ)*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (201/200:ℝ)*x := by
  have hx0 : 0≤x := by linarith
  have hp := compact_psi hw hf hx
  constructor
  · have hg := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    simp only [← one_div] at hg
    have h5 := A165660PsiCap.psi_le_eleven_tenths (Real.rpow_nonneg hx0 ((1:ℝ)/5))
    have h3 := A165660PsiCap.psi_le_eleven_tenths (Real.rpow_nonneg hx0 ((1:ℝ)/3))
    have h2 := A165660PsiCap.psi_le_eleven_tenths (Real.rpow_nonneg hx0 ((1:ℝ)/2))
    have h53 : x^((1:ℝ)/5) ≤ x^((1:ℝ)/3) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hs : x^((1:ℝ)/2) ≤ x/20000 := by
      rw [← Real.sqrt_eq_rpow]
      have hsq := Real.sq_sqrt hx0
      have hmin : 20000 ≤ Real.sqrt x := by
        by_contra! h
        have hh := pow_lt_pow_left₀ h (Real.sqrt_nonneg x) (by decide : (2:ℕ)≠0)
        norm_num at hh
        linarith
      have hh := mul_le_mul_of_nonneg_right hmin (Real.sqrt_nonneg x)
      nlinarith only [hh, hsq]
    have hc : x^((1:ℝ)/3) ≤ x/250000 := by
      let r := x^((1:ℝ)/3)
      have hr : 0≤r := Real.rpow_nonneg hx0 _
      have hr3 : r^3 = x := by
        rw [show r=x^((1:ℝ)/3) by rfl, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
        norm_num
      have hrmin : 500≤r := by
        by_contra! h
        have hh := pow_lt_pow_left₀ h hr (by decide : (3:ℕ)≠0)
        norm_num at hh
        linarith
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤500) hrmin 2
      have hh' := mul_le_mul_of_nonneg_right hh hr
      change r≤x/250000
      nlinarith only [hr3,hh']
    linarith only [hg,h2,h3,h5,h53,hs,hc,hp.1,hx0]
  · exact (Chebyshev.theta_le_psi x).trans (hp.2.trans (by linarith))

end A165660Compact

/-! Evaluate one packed factorial kernel for several consecutive windows. -/

namespace A165660Compact

open A165660ElementaryPsi (centerDigit fastWord fastWord_correct signedPack bitBand value)
open A165660ElementaryPsi (signedPack_add_length signedPack_bounds)

private theorem split_word (m n : ℕ) (hm : m ≤ n) (f : ℕ → ℤ)
    (hf : ∀ j < m, -(4095 : ℤ) ≤ 2 * f j ∧ 2 * f j ≤ 4095) :
    let base := (4096 : ℤ) ^ m
    let word := signedPack 4096 n f
    centerDigit base word = signedPack 4096 m f ∧
      (word - centerDigit base word) / base = signedPack 4096 (n - m) (fun j ↦ f (m + j)) := by
  dsimp only
  let base := (4096 : ℤ) ^ m
  let head := signedPack 4096 m f
  let tail := signedPack 4096 (n - m) (fun j ↦ f (m + j))
  have hbase : 0 < base := by dsimp [base]; positivity
  have hword : signedPack 4096 n f = head + base * tail := by
    simpa only [head, base, tail, Nat.add_sub_of_le hm, Nat.cast_ofNat] using
      signedPack_add_length 4096 m (n - m) f
  have hhead : -(base - 1) ≤ 2 * head ∧ 2 * head ≤ base - 1 :=
    signedPack_bounds (by decide : 0 < (4096 : ℕ)) m f hf
  rw [hword]
  change centerDigit base (head + base * tail) = head ∧
    (head + base * tail - centerDigit base (head + base * tail)) / base = tail
  have hc : centerDigit base (head + base * tail) = head := by
    unfold centerDigit
    rw [show head + base * tail + base / 2 = (head + base / 2) + base * tail by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  refine ⟨hc, ?_⟩
  rw [hc, show head + base * tail - head = base * tail by ring,
    Int.mul_ediv_cancel_left _ hbase.ne']

private def windowWidth (i : ℕ) : ℕ := boundary (i + 1) - boundary i

private def scanWord (i : ℕ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, word =>
    let m := windowWidth i
    let base := (4096 : ℤ) ^ m
    let head := centerDigit base word
    bitBand (lowerHint i) (upperHint i) m head &&
      scanWord (i + 1) n ((word - head) / base)

def testChunk (i n : ℕ) : Bool :=
  scanWord i n (fastWord coeffs 12 (boundary i) (boundary (i + n) - boundary i))

set_option maxHeartbeats 1000000 in
private theorem chunk_step {i n : ℕ} (hi : i + (n + 1) ≤ blockCount)
    (h : testChunk i (n + 1) = true) : testBlock i = true ∧ testChunk (i + 1) n = true := by
  have ha := boundary_mono i (i + 1) (by omega) (by omega)
  have hb := boundary_mono (i + 1) (i + (n + 1)) (by omega) hi
  have htop := (boundary_mono _ _ hi le_rfl).trans_eq boundary_last
  let a := boundary i
  let b := boundary (i + 1)
  let c := boundary (i + (n + 1))
  let m := windowWidth i
  let base := (4096 : ℤ) ^ m
  let f (j : ℕ) := value coeffs (a + j)
  have hm : m = b - a := rfl
  have hs : a + m = b := by omega
  have ht : c - a - m = c - b := by omega
  have massBound (j : ℕ) (hj : j < m) : -(4095 : ℤ) ≤ 2 * f j ∧ 2 * f j ≤ 4095 := by
    have hk : a + j ≤ U := by omega
    have bounds := small_digits hk
    dsimp [f]
    omega
  obtain ⟨hhead, htail⟩ := split_word m (c - a) (by omega) f massBound
  change centerDigit base (signedPack 4096 (c - a) f) = signedPack 4096 m f at hhead
  change (signedPack 4096 (c - a) f - centerDigit base (signedPack 4096 (c - a) f)) /
    base = signedPack 4096 (c - a - m) (fun j ↦ f (m + j)) at htail
  have step : (fun j ↦ f (m + j)) = fun j ↦ value coeffs (b + j) := by
    funext j
    dsimp [f]
    rw [← Nat.add_assoc, hs]
  rw [ht, step] at htail
  have pack_eq (lo len : ℕ) : fastWord coeffs 12 lo len =
      signedPack 4096 len (fun j ↦ value coeffs (lo + j)) :=
    fastWord_correct coeffs coeffs_pos (by decide) lo len
  change (bitBand (lowerHint i) (upperHint i) m
      (centerDigit base (fastWord coeffs 12 a (c - a))) &&
    scanWord (i + 1) n ((fastWord coeffs 12 a (c - a) -
      centerDigit base (fastWord coeffs 12 a (c - a))) / base)) = true at h
  rw [pack_eq a (c - a)] at h
  change (bitBand (lowerHint i) (upperHint i) m
      (centerDigit base (signedPack 4096 (c - a) f)) &&
    scanWord (i + 1) n ((signedPack 4096 (c - a) f -
      centerDigit base (signedPack 4096 (c - a) f)) / base)) = true at h
  rw [htail, hhead, Bool.and_eq_true] at h
  constructor
  · unfold testBlock
    change bitBand (lowerHint i) (upperHint i) m
      (fastWord coeffs 12 a m) = true
    rw [pack_eq]
    exact h.1
  · unfold testChunk
    rw [show i + 1 + n = i + (n + 1) by omega, pack_eq]
    exact h.2

theorem testChunk_sound {i n j : ℕ} (hi : i + n ≤ blockCount)
    (h : testChunk i n = true) (ha : i ≤ j) (hb : j < i + n) : testBlock j = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨head, tail⟩ := chunk_step hi h
    by_cases hji : j = i
    · simpa only [hji] using head
    · exact ih (by omega) tail (by omega) (by omega)

end A165660Compact

/-! The finite prime-count table supplies the coarse bands used by the compact induction. -/
namespace A165660Compact
open Finset Real Chebyshev
open A165660FinCert (edge piCount logRatBounds logScale last lowerW upperW edge_step intLogs)
open A165660FiniteTheta (Mark mark_step)
open A165660FinCert (mark nxtL nxtU)

theorem psi_le_theta_two_sqrt {x:ℝ} (hx : 1000≤x) : psi x ≤ theta x+2*sqrt x := by
  have hx0 : 0≤x := by linarith
  let r := x^((1:ℝ)/6)
  have hr := Real.rpow_nonneg hx0 ((1:ℝ)/6)
  change 0≤r at hr
  have h6 : r^6=x := by
    rw [show r=x^((1:ℝ)/6) by rfl,← Real.rpow_natCast,← Real.rpow_mul hx0]; norm_num
  have h3 : r^3=x^((1:ℝ)/2) := by
    rw [show r=x^((1:ℝ)/6) by rfl,← Real.rpow_natCast,← Real.rpow_mul hx0]; norm_num
  have h2 : r^2=x^((1:ℝ)/3) := by
    rw [show r=x^((1:ℝ)/6) by rfl,← Real.rpow_natCast,← Real.rpow_mul hx0]; norm_num
  have hmin : 3≤r := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hr (by decide : (6:ℕ)≠0)
    norm_num at hh; linarith
  have hc : 3*x^((1:ℝ)/3) ≤ x^((1:ℝ)/2) := by
    rw [← h2,← h3]
    nlinarith only [mul_le_mul_of_nonneg_right hmin (sq_nonneg r)]
  have hf : x^((1:ℝ)/5) ≤ x^((1:ℝ)/3) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hgap := psi_sub_theta_le_psi_add_psi_add_psi x
  simp only [← one_div] at hgap
  have a := A165660PsiCap.psi_le_eleven_tenths (Real.rpow_nonneg hx0 ((1:ℝ)/2))
  have b := A165660PsiCap.psi_le_eleven_tenths (Real.rpow_nonneg hx0 ((1:ℝ)/3))
  have c := A165660PsiCap.psi_le_eleven_tenths (Real.rpow_nonneg hx0 ((1:ℝ)/5))
  rw [Real.sqrt_eq_rpow]
  linarith only [a,b,c,hgap,hc,hf,Real.rpow_nonneg hx0 ((1:ℝ)/2)]

def tierOK (a b l u : ℕ) : Bool := tiers.all (fun t ↦ decide (b<t.1 ∨
  (10000-t.2)*b*logScale ≤ 10000*l ∧
  10000*(u+2*(b.sqrt+1)*logScale) ≤ (10000+t.2)*a*logScale))

theorem tiers_meta : ∀ t∈tiers, 1000≤t.1 ∧ t.2≤10000 := by decide +kernel

private theorem bin_band {a b : Mark} (sa : a.Sound logScale) (sb : b.Sound logScale)
    (hOK : tierOK a.n b.n a.lower b.upper = true) {t : ℕ×ℕ} (ht : t∈tiers)
    {y:ℝ} (hT : t.1≤y) (ha : a.n≤y) (hb : y≤b.n) :
    (10000-(t.2:ℝ))*y ≤ 10000*psi y ∧ 10000*psi y ≤ (10000+(t.2:ℝ))*y := by
  have hSc : (0:ℝ)<logScale := by norm_num [logScale]
  have hm := tiers_meta t ht
  have hy : 1000≤y := (show (1000:ℝ)≤t.1 by exact_mod_cast hm.1).trans hT
  have he : (t.2:ℝ)≤10000 := by exact_mod_cast hm.2
  have hAB : t.1≤b.n := by exact_mod_cast hT.trans hb
  have hTk := of_decide_eq_true ((List.all_eq_true.mp hOK) t ht)
  obtain ⟨hl,hu⟩ := hTk.resolve_left (by omega)
  have hlR : ((10000-t.2:ℕ):ℝ)*b.n*logScale ≤ 10000*a.lower := by exact_mod_cast hl
  rw [Nat.cast_sub hm.2] at hlR
  norm_num only [Nat.cast_ofNat] at hlR
  have huR : (10000:ℝ)*(b.upper+2*((b.n.sqrt:ℝ)+1)*logScale) ≤
      (10000+(t.2:ℝ))*a.n*logScale := by exact_mod_cast hu
  have gl : (a.lower:ℝ) ≤ logScale*psi y := sa.2.1.trans
    (mul_le_mul_of_nonneg_left ((theta_mono ha).trans (theta_le_psi y)) hSc.le)
  have hu1 := (psi_le_theta_two_sqrt hy).trans
    (add_le_add (theta_mono hb) (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hb).trans Real.real_sqrt_le_nat_sqrt_succ) (by norm_num)))
  have gu : logScale*psi y ≤ (b.upper:ℝ)+2*((b.n.sqrt:ℝ)+1)*logScale := by
    have hh := mul_le_mul_of_nonneg_left hu1 hSc.le
    linarith only [hh,sb.2.2]
  constructor
  · refine (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he)).trans ?_
    apply (le_of_mul_le_mul_right (a := (logScale:ℝ)) ?_ hSc)
    linarith only [hlR,gl]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : 0≤10000+(t.2:ℝ)))
    apply (le_of_mul_le_mul_right (a := (logScale:ℝ)) ?_ hSc)
    linarith only [huR,gu]

def supportScan (j : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0, l, u => (l,u,true)
  | n+1,l,u => if tierOK (edge j) (edge (j+1)) l (nxtU j u) then
      supportScan (j+1) n (nxtL j l) (nxtU j u) else (l,u,false)

private theorem scan_sound
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    {j n l u v w : ℕ} (initial : (mark j l u).Sound logScale) (hEnd : j+n≤last)
    (hDone : supportScan j n l u = (v,w,true)) :
    (mark (j+n) v w).Sound logScale ∧ ∀ t∈tiers, ∀ y:ℝ, t.1≤y →
      edge j<y → y≤edge (j+n) → (10000-(t.2:ℝ))*y≤10000*psi y ∧
        10000*psi y≤(10000+(t.2:ℝ))*y := by
  induction n generalizing j l u with
  | zero =>
    simp only [supportScan,Prod.mk.injEq,and_true] at hDone
    obtain ⟨rfl,rfl⟩ := hDone
    exact ⟨by simpa using initial,fun t ht y hT hy hy' ↦ False.elim
      ((not_le_of_gt hy) (by simpa using hy'))⟩
  | succ n ih =>
    obtain ⟨hp,hm⟩ := edge_step j
    have hl := (intLogs hp).1
    have hu := (intLogs (hp.trans hm)).2
    have nxt : (mark (j+1) (nxtL j l) (nxtU j u)).Sound logScale :=
      mark_step logScale initial hp hm (scores (by omega)) hl hu
        (by simp [mark,nxtL,Nat.mul_comm]) (by simp [mark,nxtU,Nat.mul_comm])
    simp only [supportScan] at hDone
    split at hDone
    · rename_i hv
      obtain ⟨fin,cover⟩ := ih nxt (by omega) hDone
      rw [show j+(n+1)=j+1+n by omega]
      refine ⟨fin,?_⟩
      intro t ht y hT hL hR
      by_cases hb : y≤edge (j+1)
      · exact bin_band initial nxt hv ht hT hL.le hb
      · exact cover t ht y hT (lt_of_not_ge hb) hR
    · simp at hDone

def supportOK (i : ℕ) : Bool :=
  supportScan (32*i) (min 32 (last-32*i)) (lowerW i) (upperW i) ==
    (lowerW (i+1),upperW (i+1),true)

private abbrev J (i : ℕ) := min (32*i) last

theorem support_from_grid (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (checks : ∀ i<124, supportOK i=true) : FiniteSupport := by
  let P (i : ℕ) : Prop :=
    (mark (J i) (lowerW i) (upperW i)).Sound logScale ∧
    ∀ t∈tiers, ∀ y : ℝ, t.1≤y → y≤edge (J i) →
      (10000-(t.2:ℝ))*y≤10000*psi y ∧ 10000*psi y≤(10000+(t.2:ℝ))*y
  have H (i : ℕ) (hh : i≤124) : P i := by
    induction i with
    | zero =>
      have a : edge (J 0)=1 := by decide
      have l : lowerW 0=0 := by decide +kernel
      have u : upperW 0=0 := by decide +kernel
      constructor
      · have hz : theta (edge (J 0):ℝ)=0 := by rw [a]; exact theta_eq_zero_of_le_one (by norm_num)
        refine ⟨scores (Nat.min_le_right ..),?_⟩
        rw [l,u]
        simp only [mark,Nat.cast_zero,hz,mul_zero,le_refl,and_self]
      · intro t ht y hT hmax
        have hmin : (1000:ℝ)≤t.1 := by exact_mod_cast (tiers_meta t ht).1
        rw [a] at hmax
        norm_num at hmax; linarith
    | succ i ih =>
      have hi : i<124 := by omega
      have hJ : J i=32*i := Nat.min_eq_left (by unfold last; omega)
      have e : 32*i + min 32 (last-32*i) = J (i+1) := by unfold J last;omega
      obtain ⟨st,cov⟩ := ih (by omega)
      rw [hJ] at st cov
      have q := beq_iff_eq.mp (checks i hi)
      obtain ⟨fin,next⟩ := scan_sound scores st (e ▸ Nat.min_le_right ..) q
      rw [e] at fin next
      refine ⟨fin,?_⟩
      intro t ht y hT hMax
      by_cases h : y≤edge (32*i)
      · exact cov t ht y hT h
      · exact next t ht y hT (lt_of_not_ge h) hMax
  intro t ht y hT hy
  have he : 450000000 ≤ edge (J 124) := by decide +kernel
  exact (H 124 le_rfl).2 t ht y hT (hy.trans (by exact_mod_cast he))

end A165660Compact

/-! Closed integer checks for the compact large-argument Chebyshev bound. -/

namespace A165660Compact
open A165660FinCert (Checked edge last piCount)

private theorem checkedAt {f : ℕ → Bool} {a b i : ℕ} (h : Checked f a b)
    (ha : a ≤ i) (hb : i < b) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i - a, by omega, by omega⟩)

private theorem checkedJoin {f : ℕ → Bool} {a m b : ℕ} (left : Checked f a m)
    (right : Checked f m b) : Checked f a b := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi
  simp only [Nat.one_mul]
  by_cases h : a + j < m
  · exact checkedAt left (by omega) h
  · exact checkedAt right (by omega) (by omega)

private def checkWindowGroup (i : ℕ) : Bool :=
  testChunk (32 * i) (min 32 (blockCount - 32 * i))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_0 : Checked checkWindowGroup 0 2 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_2 : Checked checkWindowGroup 2 4 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_4 : Checked checkWindowGroup 4 6 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_6 : Checked checkWindowGroup 6 8 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_8 : Checked checkWindowGroup 8 10 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_10 : Checked checkWindowGroup 10 12 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_12 : Checked checkWindowGroup 12 14 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_14 : Checked checkWindowGroup 14 16 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_16 : Checked checkWindowGroup 16 18 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_18 : Checked checkWindowGroup 18 20 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_20 : Checked checkWindowGroup 20 22 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_22 : Checked checkWindowGroup 22 24 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_24 : Checked checkWindowGroup 24 26 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_26 : Checked checkWindowGroup 26 28 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_28 : Checked checkWindowGroup 28 30 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_30 : Checked checkWindowGroup 30 32 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_32 : Checked checkWindowGroup 32 34 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_34 : Checked checkWindowGroup 34 36 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_36 : Checked checkWindowGroup 36 38 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_38 : Checked checkWindowGroup 38 40 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_40 : Checked checkWindowGroup 40 42 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_42 : Checked checkWindowGroup 42 44 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_44 : Checked checkWindowGroup 44 46 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_46 : Checked checkWindowGroup 46 48 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_48 : Checked checkWindowGroup 48 50 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_50 : Checked checkWindowGroup 50 52 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_52 : Checked checkWindowGroup 52 54 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_54 : Checked checkWindowGroup 54 56 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_56 : Checked checkWindowGroup 56 58 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Window_58 : Checked checkWindowGroup 58 60 := by
  unfold Checked
  decide +kernel

private theorem allWindowChecks : Checked checkWindowGroup 0 60 :=
  (checkedJoin (checkedJoin (checkedJoin (checkedJoin Window_0 (checkedJoin Window_2 Window_4)) (checkedJoin (checkedJoin Window_6 Window_8) (checkedJoin Window_10 Window_12))) (checkedJoin (checkedJoin (checkedJoin Window_14 Window_16) (checkedJoin Window_18 Window_20)) (checkedJoin (checkedJoin Window_22 Window_24) (checkedJoin Window_26 Window_28)))) (checkedJoin (checkedJoin (checkedJoin Window_30 (checkedJoin Window_32 Window_34)) (checkedJoin (checkedJoin Window_36 Window_38) (checkedJoin Window_40 Window_42))) (checkedJoin (checkedJoin (checkedJoin Window_44 Window_46) (checkedJoin Window_48 Window_50)) (checkedJoin (checkedJoin Window_52 Window_54) (checkedJoin Window_56 Window_58)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_0 : Checked supportOK 0 8 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_8 : Checked supportOK 8 16 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_16 : Checked supportOK 16 24 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_24 : Checked supportOK 24 32 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_32 : Checked supportOK 32 40 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_40 : Checked supportOK 40 48 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_48 : Checked supportOK 48 56 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_56 : Checked supportOK 56 64 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_64 : Checked supportOK 64 72 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_72 : Checked supportOK 72 80 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_80 : Checked supportOK 80 88 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_88 : Checked supportOK 88 96 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_96 : Checked supportOK 96 104 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_104 : Checked supportOK 104 112 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_112 : Checked supportOK 112 120 := by
  unfold Checked
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem Support_120 : Checked supportOK 120 124 := by
  unfold Checked
  decide +kernel

private theorem allSupportChecks : Checked supportOK 0 124 :=
  (checkedJoin (checkedJoin (checkedJoin (checkedJoin Support_0 Support_8) (checkedJoin Support_16 Support_24)) (checkedJoin (checkedJoin Support_32 Support_40) (checkedJoin Support_48 Support_56))) (checkedJoin (checkedJoin (checkedJoin Support_64 Support_72) (checkedJoin Support_80 Support_88)) (checkedJoin (checkedJoin Support_96 Support_104) (checkedJoin Support_112 Support_120))))

theorem small_windows_certified : SmallWindows := by
  apply windows_from_tests
  intro k hk
  change k < 1895 at hk
  have checked := checkedAt allWindowChecks (Nat.zero_le (k / 32)) (by omega : k / 32 < 60)
  exact testChunk_sound (by change 32 * (k / 32) + min 32 (1895 - 32 * (k / 32)) ≤ 1895; omega)
    checked (by omega) (by change k < 32 * (k / 32) + min 32 (1895 - 32 * (k / 32)); omega)

theorem support_checks_certified : ∀ i < 124, supportOK i = true :=
  fun i hi ↦ checkedAt allSupportChecks (Nat.zero_le i) hi

theorem finite_support_of_grid
    (counts : ∀ {k : ℕ}, k ≤ last → piCount k = Nat.primeCounting (edge k)) : FiniteSupport :=
  support_from_grid counts support_checks_certified

theorem theta_large_of_grid
    (counts : ∀ {k : ℕ}, k ≤ last → piCount k = Nat.primeCounting (edge k)) :
    ∀ x : ℝ, 450000000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200 := by
  intro x hx
  obtain ⟨lower, upper⟩ := compact_theta small_windows_certified (finite_support_of_grid counts) hx
  rw [abs_le]
  constructor <;> linarith only [lower, upper]

end A165660Compact

namespace A165660Compact

/-- The half-percent theta estimate beyond the cutoff in the A165660 reduction. -/
theorem theta_large : ∀ x : ℝ, 450000000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200 :=
  theta_large_of_grid (fun h ↦ A165660FinCert.certified_grid_counts h)

end A165660Compact

theorem OMA.solution : type_of% @OMA.S_oeis_a165660.main := by
  exact OMA.R_oeis_a165660_R2.main A165660.finite_prime_windows
    (fun _ hx hh ↦ A165660FinCert.finite_theta hx hh) A165660Compact.theta_large
