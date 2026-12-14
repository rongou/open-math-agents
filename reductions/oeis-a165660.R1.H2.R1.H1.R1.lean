import OMAReductions.R_oeis_a165660_R1_H2_R1

-- Reduction oeis-a165660.R1.H2.R1.H1.R1 of step oeis-a165660.R1.H2.R1.H1
-- Credit: @Eloitor

namespace OMA.R_oeis_a165660_R1_H2_R1_H1_R1

open Chebyshev Real MeasureTheory

/- Lower side of Dusart, arXiv:1002.0442, Theorem 5.2, k = 2.
The proof has three ranges.

* On [3594641, 6000000], small_range proves the result unconditionally.
  The kernel checks the integer certificates in batch0 through batch3611.
* From 6000000 to 10^19, middle converts the square root error in H1.
* Above 10^19, large_range uses H2, H3 and H4. Reflection and discrete
  partial summation bound the zero contribution to the integral of psi.
  A backward difference and the prime power bound then give the result. -/

/-- The portion of Büthe, arXiv:1511.02032, Theorem 2 (1.6), needed here. -/
def H1 : Prop :=
  ∀ x : ℝ, 6000000 ≤ x → x ≤ 10^19 → x - theta x ≤ 1.95 * √x

/- Integrated explicit formula, in absolute value. A finite truncation
suffices since the zero series for the first integral is absolutely
convergent. The linear allowance covers the elementary terms and the
truncation error. Use the completed function for the symmetry of its
zeros and count analytic multiplicities. Replacing the denominator
|z(z+1)| by the smaller |z(1-z)| only enlarges the bound in the strip. -/
def H2 : Prop :=
  ∀ y : ℝ, 10^18 ≤ y → ∃ S : Finset ℂ,
    (∀ z ∈ S, completedRiemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
    |(∫ t in (0 : ℝ)..y, psi t) - y^2 / 2| ≤ 4 * y +
      ∑ z ∈ S, (analyticOrderNatAt completedRiemannZeta z : ℝ) / ‖z * (1 - z)‖ *
        exp ((1 + z.re) * log y)

/- Off the critical line on its right, use the verification height
of Platt and Trudgian (arXiv:2004.09765) and the classical zero-free
region of Mossinghoff, Trudgian and Yang (doi:10.1007/s40993-023-00498-y).
The latter gives 5.558691, rounded up here. -/
def H3 : Prop :=
  ∀ z : ℂ, completedRiemannZeta z = 0 → 1/2 < z.re → z.re < 1 →
    3000000000000 ≤ |z.im| ∧ 1 ≤ (1 - z.re) * (5.56 * log |z.im|)

/- Reciprocal sums with multiplicity over both signs of the ordinate.
Compare Brent, Platt and Trudgian (arXiv:2009.13791), Lemma 1 and
Corollary 1, applied to the inverse squares of positive ordinates.
Here |z(1-z)| ≥ |Im z|². -/
def H4 : Prop :=
  ∀ S : Finset ℂ, (∀ z ∈ S, completedRiemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) →
    (∑ z ∈ S, (analyticOrderNatAt completedRiemannZeta z : ℝ) / ‖z * (1 - z)‖) ≤ 0.1 ∧
    ∀ T : ℝ, 3000000000000 ≤ T → (∀ z ∈ S, T ≤ |z.im|) →
      (∑ z ∈ S, (analyticOrderNatAt completedRiemannZeta z : ℝ) / ‖z * (1 - z)‖) ≤ 0.36 * log T / T

/- A discrete form of partial summation for the fourth log moment.
Peel off the smallest log height m. The reciprocal tail at m pays
for moving the base from L to m, with an explicit decreasing reserve. -/
lemma reserve {L m : ℝ} (hL : 28 ≤ L) (hm : L ≤ m) :
    (m^4 - L^4) * (0.18 * m / exp m) + 0.9 * m^4 / exp m ≤
      0.9 * L^4 / exp L := by
  have hp : 0 < L := by linarith
  have hmp : 0 < m := by linarith
  have hd : 0 ≤ m - L := sub_nonneg.mpr hm
  have hb : m^4 - L^4 ≤ 4 * m^3 * (m - L) := by
    have h := mul_nonneg (sq_nonneg (m - L)) (show 0 ≤ 3*m^2 + 2*m*L + L^2 by positivity)
    linarith only [h]
  have hg : m^4 ≤ L^4 * exp ((m - L) / 5) := by
    have h : m ≤ L * exp ((m - L) / 20) := by
      have hh := mul_le_mul_of_nonneg_left (add_one_le_exp ((m-L)/20)) hp.le
      linarith [mul_nonneg hd (show 0 ≤ L - 20 by linarith)]
    apply (pow_le_pow_left₀ hmp.le h 4).trans
    rw [mul_pow, ← exp_nat_mul]
    push_cast
    exact le_of_eq (by ring_nf)
  have hc : 1 + 0.8 * (m - L) ≤ exp (0.8 * (m - L)) := by
    linarith [add_one_le_exp (0.8 * (m - L))]
  have hh := mul_le_mul hg hc (by positivity) (by positivity)
  rw [mul_assoc, ← exp_add, show (m-L)/5 + 0.8*(m-L) = m-L by ring, exp_sub] at hh
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (exp_pos _)]
  rw [show (0.9 * L^4 / exp L) * exp m = 0.9 * (L^4 * (exp m / exp L)) by ring]
  linarith only [mul_le_mul_of_nonneg_right hb hmp.le, hh]

lemma log_moment (w t : ℂ → ℝ) (S : Finset ℂ)
    (L : ℝ) (hL : 28 ≤ L) (hs : ∀ z ∈ S, L ≤ t z)
    (ht : ∀ U : Finset ℂ, U ⊆ S → ∀ u : ℝ, L ≤ u → (∀ z ∈ U, u ≤ t z) →
      ∑ z ∈ U, w z ≤ 0.18 * u / exp u) :
    ∑ z ∈ S, w z * (t z ^ 4 - L ^ 4) ≤ 0.9 * L ^ 4 / exp L := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S; rw [Finset.sum_empty]; positivity
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S t h
    have hm := hs a ha
    have hsub := Finset.erase_subset a S
    have hr := ih (S.erase a) (Finset.erase_ssubset ha) (t a) (hL.trans hm)
      (fun z hz => hmin z (hsub hz))
      (fun U hu u hm' => ht U (hu.trans hsub) u (hm.trans hm'))
    have hr' : ∑ z ∈ S, w z * (t z ^ 4 - t a ^ 4) ≤ 0.9 * t a ^ 4 / exp (t a) := by
      rw [← Finset.sum_erase_add _ _ ha, sub_self, mul_zero, add_zero]
      exact hr
    have hdiff : 0 ≤ t a^4 - L^4 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hm _)
    calc
      _ = (t a^4 - L^4) * ∑ z ∈ S, w z + ∑ z ∈ S, w z * (t z ^ 4 - t a ^ 4) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intros; ring
      _ ≤ _ := le_trans
        (add_le_add (mul_le_mul_of_nonneg_left (ht S (by rfl) (t a) hm hmin) hdiff) hr')
        (reserve hL hm)

/-- Reflection preserves the multiplicity, even when zeros are multiple. -/
lemma reflected_order (z : ℂ) :
    analyticOrderNatAt completedRiemannZeta (1 - z) =
      analyticOrderNatAt completedRiemannZeta z := by
  let g : ℂ → ℂ := fun s => 1 - s
  have ha : AnalyticAt ℂ g z := by dsimp [g]; fun_prop
  have hd : deriv g z ≠ 0 := by simp [g]
  have he : completedRiemannZeta ∘ g = completedRiemannZeta :=
    funext completedRiemannZeta_one_sub
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := completedRiemannZeta) ha hd
  rw [he] at h
  exact congrArg ENat.toNat h.symm

/-- Pair the selected right-hand zeros with their disjoint reflections.
This halves the constant in the reciprocal sum for the two-sided tail. -/
lemma half_tail (hr : H4) (S : Finset ℂ)
    (hs : ∀ z ∈ S, completedRiemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1)
    (T : ℝ) (ht : 3000000000000 ≤ T) (hu : ∀ z ∈ S, 1/2 < z.re ∧ T ≤ |z.im|) :
    (∑ z ∈ S, (analyticOrderNatAt completedRiemannZeta z : ℝ) / ‖z * (1 - z)‖) ≤
      0.18 * log T / T := by
  let g : ℂ → ℂ := fun s => 1 - s
  have hi : Function.Injective g := fun _ _ h => sub_right_inj.mp h
  have hd : Disjoint S (S.image g) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp h
    have h' := (hu (g s) hz).1
    simp only [g, Complex.sub_re, Complex.one_re] at h'
    linarith [(hu s hs').1]
  have hm : ∀ z ∈ S ∪ S.image g, completedRiemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hs z h
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h0, hp, hl⟩ := hs s hs'
    simp only [g, completedRiemannZeta_one_sub, Complex.sub_re, Complex.one_re]
    exact ⟨h0, by linarith, by linarith⟩
  have hu' : ∀ z ∈ S ∪ S.image g, T ≤ |z.im| := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (hu z h).2
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp h
    simpa [g] using (hu s hs').2
  have h := (hr _ hm).2 T ht hu'
  rw [Finset.sum_union hd, Finset.sum_image hi.injOn] at h
  have hw (z : ℂ) : (analyticOrderNatAt completedRiemannZeta (g z) : ℝ) / ‖g z * (1 - g z)‖ =
      (analyticOrderNatAt completedRiemannZeta z : ℝ) / ‖z * (1 - z)‖ := by
    simp only [g, reflected_order, sub_sub_cancel, mul_comm (1 - z)]
  simp_rw [hw] at h
  rw [mul_div_assoc (0.36 : ℝ)] at h
  rw [mul_div_assoc (0.18 : ℝ)]
  linarith only [h]

lemma verification_height :
    28 ≤ log 3000000000000 ∧ log 3000000000000 ≤ 29 := by
  constructor
  · rw [le_log_iff_exp_le (by norm_num),
      show (28 : ℝ) = (28 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 28).trans (by norm_num)
  · rw [log_le_iff_le_exp (by norm_num),
      show (29 : ℝ) = (29 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 29)

lemma moment_bound (w t : ℂ → ℝ) (S : Finset ℂ)
    (hs : ∀ z ∈ S, log 3000000000000 ≤ t z)
    (ht : ∀ U : Finset ℂ, U ⊆ S → ∀ u : ℝ, log 3000000000000 ≤ u →
      (∀ z ∈ U, u ≤ t z) → ∑ z ∈ U, w z ≤ 0.18 * u / exp u) :
    ∑ z ∈ S, w z * t z ^ 4 ≤ 0.0000015 := by
  obtain ⟨hl, hu⟩ := verification_height
  have hr := log_moment w t S _ hl hs ht
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, exp_log (by norm_num :
    (0 : ℝ) < 3000000000000)] at hr
  have h := ht S (by rfl) _ le_rfl hs
  rw [exp_log (by norm_num)] at h
  have hp : 0 < log 3000000000000 := by linarith
  have h4 := pow_le_pow_left₀ hp.le hu 4
  have hm := mul_le_mul h h4 (by positivity) (by positivity)
  linarith only [hm, hr, h4, hu]

lemma weighted (hf : H3) (hr : H4) (S : Finset ℂ)
    (hS : ∀ z ∈ S, completedRiemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) :
    (∑ z ∈ S, (analyticOrderNatAt completedRiemannZeta z : ℝ) / ‖z * (1 - z)‖ *
      (if z.re ≤ 1/2 then 0.002 else 5 / (1 - z.re)^4)) ≤ 0.008 := by
  let w := fun z : ℂ => (analyticOrderNatAt completedRiemannZeta z : ℝ) / ‖z * (1 - z)‖
  let t := fun z : ℂ => log |z.im|
  let A := S.filter fun z => z.re ≤ 1/2
  let B := S.filter fun z => ¬z.re ≤ 1/2
  have ha : ∑ z ∈ A, w z ≤ 0.1 :=
    (hr A (fun z hz => hS z (Finset.mem_filter.mp hz).1)).1
  have hb (z : ℂ) (hz : z ∈ B) :
      3000000000000 ≤ |z.im| ∧ 1 ≤ (1 - z.re) * (5.56 * t z) := by
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hz
    exact hf z (hS z h).1 (lt_of_not_ge h') (hS z h).2.2
  have hs : ∀ z ∈ B, log 3000000000000 ≤ t z :=
    fun z hz => log_le_log (by norm_num) (hb z hz).1
  have hm : ∑ z ∈ B, w z * t z ^ 4 ≤ 0.0000015 := by
    apply moment_bound w t B hs
    intro U hu u hlu htu
    have hu' : 3000000000000 ≤ exp u := (log_le_iff_le_exp (by norm_num)).mp hlu
    have h := half_tail hr U (fun z hz => hS z (Finset.mem_filter.mp (hu hz)).1) (exp u) hu'
    rw [log_exp] at h
    apply h
    intro z hz
    exact ⟨lt_of_not_ge (Finset.mem_filter.mp (hu hz)).2,
      (le_log_iff_exp_le (by linarith [(hb z (hu hz)).1])).mp (htu z hz)⟩
  have he : ∑ z ∈ S, w z * (if z.re ≤ 1/2 then 0.002 else 5 / (1 - z.re)^4) ≤
      (∑ z ∈ A, w z) * 0.002 + (∑ z ∈ B, w z * t z ^ 4) * (5 * 5.56^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun z => z.re ≤ 1/2),
      Finset.sum_mul, Finset.sum_mul]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro z hz
      rw [if_pos (Finset.mem_filter.mp hz).2]
    · apply Finset.sum_le_sum
      intro z hz
      rw [if_neg (Finset.mem_filter.mp hz).2, mul_assoc]
      have hp := (hS z (Finset.mem_filter.mp hz).1).2.2
      apply mul_le_mul_of_nonneg_left _ (by dsimp [w]; positivity)
      rw [div_le_iff₀ (pow_pos (sub_pos.mpr hp) 4)]
      have h := pow_le_pow_left₀ (by norm_num) (hb z hz).2 4
      linarith only [h]
  change ∑ z ∈ S, w z * (if z.re ≤ 1/2 then 0.002 else 5 / (1 - z.re)^4) ≤ 0.008
  linarith only [ha, hm, he]

/- The small range needs high precision just to the left of the prime 3594649.
The certificate uses only integers. The bit length of the primorial gives
a lower bound on theta, even if we drop its entire fractional binary log.
The affine allowance is 3155 + 0.00068 * (x - 3594641). -/
/- Each checkpoint (a,k,m) certifies 2^k * m ≤ primorial a. To extend
this bound we need only a subset of the primes in (a,b]. Verify
primality by testing coprimality with a common multiple of every
possible least factor of a composite. -/
lemma primes_extend (a b : ℕ) (hab : a ≤ b) (l : List ℕ) (hd : l.Nodup)
    (hl : ∀ p ∈ l, a < p ∧ p ≤ b ∧ p.Prime) :
    primorial a * l.prod ≤ primorial b := by
  let A := (Finset.range (a + 1)).filter Nat.Prime
  let B := (Finset.range (b + 1)).filter Nat.Prime
  have hd' : Disjoint A l.toFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hpl
    have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have := (hl p (List.mem_toFinset.mp hpl)).1
    omega
  have hs : A ∪ l.toFinset ⊆ B := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((Finset.mem_range.mp (Finset.mem_filter.mp h).1).trans_le (by omega)),
        (Finset.mem_filter.mp h).2⟩
    · have h' := hl p (List.mem_toFinset.mp h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h'.2.2⟩
  have h : ∏ p ∈ A ∪ l.toFinset, p ≤ ∏ p ∈ B, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le hs
    · intros; omega
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
  rw [Finset.prod_union hd', List.prod_toFinset (fun p => p) hd, show l.map (fun p => p) = l from List.map_id l] at h
  exact h

-- Adapted from PrimeIntervalCertificate.prime_of_test.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/OeisA195441.conjecture.R3.H3.R1.H1.lean#L16-L28 (via LTS Wiki)
lemma wheel_prime {w p : ℕ}
    (hw : (List.range 2451).all (fun d => d == 0 || w % d == 0) = true)
    (hp : 2 ≤ p) (hu : p ≤ 2450^2) (hg : Nat.gcd p w = 1) : p.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hm : p.minFac < 2451 := by nlinarith only [hs, hu]
  have hm' := Nat.minFac_prime (by omega : p ≠ 1)
  have he := List.all_eq_true.mp hw _ (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true, beq_iff_eq] at he
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p)
    (Nat.dvd_of_mod_eq_zero (he.resolve_left hm'.ne_zero))
  rw [hg] at hd
  exact hm'.not_dvd_one hd

/- The exponent difference in each transition keeps the integers small.
Check the affine inequality at the right endpoint of each interval
using the lower bound for the primorial at the left endpoint.
Before 3594641 only the primorial estimate needs to be propagated. -/
set_option maxHeartbeats 1000000 in
lemma advance {w : ℕ} (hw : (List.range 2451).all (fun d => d == 0 || w % d == 0) = true)
    (a b : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ))
    (ok : ((a :: l).zip (l ++ [b])).all (fun row =>
      let u := row.1
      let v := row.2
      decide (u.1 ≤ v.1 ∧ v.1 ≤ 2450^2 ∧ u.2.1 ≤ v.2.1 ∧ 2^32 ≤ u.2.2 ∧
        (v.1 ≤ 3594641 ∨ 99932000 * v.1 + 68000 * 3594641 ≤
          69314718 * (u.2.1 + 32) + 315500000000) ∧
        2^(v.2.1 - u.2.1) * v.2.2 ≤ u.2.2 *
          ((List.range' (u.1 + 2) ((v.1 - u.1) / 2) 2).filter
            (fun p => Nat.gcd p w == 1)).prod)) = true)
    (h : 2^a.2.1 * a.2.2 ≤ primorial a.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < a.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000) :
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  have step (u v : ℕ × ℕ × ℕ)
      (hc : u.1 ≤ v.1 ∧ v.1 ≤ 2450^2 ∧ u.2.1 ≤ v.2.1 ∧ 2^32 ≤ u.2.2 ∧
        (v.1 ≤ 3594641 ∨ 99932000 * v.1 + 68000 * 3594641 ≤
          69314718 * (u.2.1 + 32) + 315500000000) ∧
        2^(v.2.1 - u.2.1) * v.2.2 ≤ u.2.2 *
          ((List.range' (u.1 + 2) ((v.1 - u.1) / 2) 2).filter
            (fun p => Nat.gcd p w == 1)).prod)
      (ih : 2^u.2.1 * u.2.2 ≤ primorial u.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < u.1 →
        99932000 * (n + 1) + 68000 * 3594641 ≤
          69314718 * Nat.log 2 (primorial n) + 315500000000) :
      2^v.2.1 * v.2.2 ≤ primorial v.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < v.1 →
        99932000 * (n + 1) + 68000 * 3594641 ≤
          69314718 * Nat.log 2 (primorial n) + 315500000000 := by
    obtain ⟨hl, hu, hk, hm, hc', hp⟩ := hc
    constructor
    · let ps := (List.range' (u.1 + 2) ((v.1 - u.1) / 2) 2).filter
        (fun p => Nat.gcd p w == 1)
      have hd : ps.Nodup := (List.nodup_range' 2 (by decide)).filter _
      have hpr : ∀ p ∈ ps, u.1 < p ∧ p ≤ v.1 ∧ p.Prime := by
        intro p hmem
        obtain ⟨hr, hg⟩ := List.mem_filter.mp hmem
        obtain ⟨i, hi, he⟩ := List.mem_range'.mp hr
        exact ⟨by omega, by omega, wheel_prime hw (by omega) (by omega) (beq_iff_eq.mp hg)⟩
      calc
        _ = 2^u.2.1 * (2^(v.2.1 - u.2.1) * v.2.2) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
        _ ≤ 2^u.2.1 * (u.2.2 * ps.prod) := Nat.mul_le_mul_left _ hp
        _ ≤ primorial u.1 * ps.prod := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih.1
        _ ≤ _ := primes_extend _ _ hl ps hd hpr
    · intro n hn hn'
      rcases lt_or_ge n u.1 with hnu | hnu
      · exact ih.2 n hn hnu
      have hb : u.2.1 + 32 ≤ Nat.log 2 (primorial n) := by
        apply Nat.le_log_of_pow_le (by decide)
        rw [pow_add]
        exact (Nat.mul_le_mul_left _ hm).trans (ih.1.trans (primorial_mono hnu))
      omega
  induction l generalizing a with
  | nil =>
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.all_cons,
      List.all_nil, Bool.and_true, decide_eq_true_eq] at ok
    exact step a b ok h
  | cons c l ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at ok
    exact ih c ok.2 (step a c ok.1 h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma wheel_ok : (List.range 2451).all (fun d => d == 0 || 2866253512243263827875217877568489222844602620603838601659962803727773102409515383177829922233212866079204947429482365325872640391897843907102849895201849672097161958335805276157530629289618857593971275713185434942530903102746100221232490975618856721769765731202728369433294387144051583584104120847997069364113087365015322641423693385693528826902294841056161642891049316376105101664362120706635842666290287193251036108567655888780882469874669920579641630398861537113075520448226670227378163249012950625127434088002549598779922941874955217327689337789836077411353719468107044202631146577266360349361568279226737933362181574758747091821811280096872114197732999864774995505364345750954147287026607916248568953663441579477216813549514213353162391094844916065507916204464633498855389851975922611156723363217279391692146902544105334709072934722131297532058999302245338726806597729779810123542450628393583920997065118868733574469602744179494703521691272299254824321594282086965735285775862092236630802009407095174823063580908305933093692791312941284946031773291907435074059520000 % d == 0) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch0 :
    let b : ℕ × ℕ × ℕ := (2451,3433,7837794060)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  dsimp only
  let l : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
  have hl : 614889782588491410 ≤ primorial 51 := by
    have hd : l.Nodup := by decide +kernel
    have hc : l.all (fun p => decide (0 < p ∧ p ≤ 51 ∧ p.Prime)) = true := by decide +kernel
    have hh := primes_extend 0 51 (by decide) l hd
      (fun p hp => of_decide_eq_true (List.all_eq_true.mp hc p hp))
    rw [primorial_zero, one_mul] at hh
    exact le_trans (by decide +kernel) hh
  let w : ℕ := 3099044504245996706400
  have hw : (List.range 51).all (fun d => d == 0 || w % d == 0) = true := by decide +kernel
  let ps := (List.range' 53 1200 2).filter (fun p => Nat.gcd p w == 1)
  have hd : ps.Nodup := (List.nodup_range' 2 (by decide)).filter _
  have hpr : ∀ p ∈ ps, 51 < p ∧ p ≤ 2451 ∧ p.Prime := by
    intro p hp
    obtain ⟨hr, hg⟩ := List.mem_filter.mp hp
    obtain ⟨i, hi, he⟩ := List.mem_range'.mp hr
    refine ⟨by omega, by omega, ?_⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hm : p.minFac < 51 := by
      by_contra! h
      have hbad : 51^2 ≤ p := (Nat.pow_le_pow_left h 2).trans hs
      omega
    have hm' := Nat.minFac_prime (by omega : p ≠ 1)
    have h := List.all_eq_true.mp hw _ (List.mem_range.mpr hm)
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hd' := Nat.dvd_gcd (Nat.minFac_dvd p)
      (Nat.dvd_of_mod_eq_zero (h.resolve_left hm'.ne_zero))
    rw [beq_iff_eq.mp hg] at hd'
    exact hm'.not_dvd_one hd'
  constructor
  · have hc : 2^3433 * 7837794060 ≤ 614889782588491410 * ps.prod := by decide +kernel
    exact hc.trans ((Nat.mul_le_mul_right _ hl).trans (primes_extend _ _ (by decide) ps hd hpr))
  · intro n hn hu
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch12 :
    let b : ℕ × ℕ × ℕ := (27027,38715,6300152959)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2451,3433,7837794060) (27027,38715,6300152959)
    [(4499,6333,5835442968), (6547,9252,4664315508), (8595,12136,5853859430),
     (10643,15164,7632315950), (12691,18096,7841022012), (14739,20982,6550846722),
     (16787,23965,7639111817), (18835,26888,5556493147), (20883,29772,5487033085),
     (22931,32799,8403064890), (24979,35752,7374151294)]
    (by decide +kernel) batch0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch24 :
    let b : ℕ × ℕ × ℕ := (51603,74029,7597572014)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (27027,38715,6300152959) (51603,74029,7597572014)
    [(29075,41641,5483901635), (31123,44482,7972333158), (33171,47507,5436896792),
     (35219,50489,5225376947), (37267,53427,6227924212), (39315,56350,6841262173),
     (41363,59257,6865587297), (43411,62316,5453666928), (45459,65203,6103826749),
     (47507,68040,7734777444), (49555,71076,5631932338)]
    (by decide +kernel) batch12

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch36 :
    let b : ℕ × ℕ × ℕ := (76179,109412,7544538525)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (51603,74029,7597572014) (76179,109412,7544538525)
    [(53651,76962,6697575484), (55699,79874,5211655857), (57747,82985,4932396343),
     (59795,86058,7279556294), (61843,88840,4367167094), (63891,91820,8529194220),
     (65939,94682,7242149905), (67987,97696,7455151168), (70035,100365,4941856664),
     (72083,103524,4512304810), (74131,106383,8211902455)]
    (by decide +kernel) batch24

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch48 :
    let b : ℕ × ℕ × ℕ := (100755,144813,7272688838)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (76179,109412,7544538525) (100755,144813,7272688838)
    [(78227,112367,7983012898), (80275,115297,5428471474), (82323,118363,7631968959),
     (84371,121191,7468439624), (86419,124173,5336270907), (88467,126947,6296648575),
     (90515,130056,6191449033), (92563,132973,8090086905), (94611,136045,5898345916),
     (96659,139006,8537241533), (98707,141824,7584008192)]
    (by decide +kernel) batch36

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch60 :
    let b : ℕ × ℕ × ℕ := (125331,180210,5797891715)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (100755,144813,7272688838) (125331,180210,5797891715)
    [(102803,147891,5093692597), (104851,150774,5068940338), (106899,153712,4692723567),
     (108947,156571,5162755859), (110995,159535,5814677701), (113043,162420,6047660345),
     (115091,165293,4803450736), (117139,168288,4350354177), (119187,171236,7674208946),
     (121235,174206,8145456412), (123283,177198,4508887742)]
    (by decide +kernel) batch48

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch72 :
    let b : ℕ × ℕ × ℕ := (149907,215661,4419662801)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (125331,180210,5797891715) (149907,215661,4419662801)
    [(127379,183074,5922363033), (129427,186112,4755140091), (131475,189000,8080313360),
     (133523,192029,6955434429), (135571,194892,4520778978), (137619,198013,8139482025),
     (139667,200917,6938957501), (141715,203996,4654238543), (143763,206804,5214412111),
     (145811,209684,5888966379), (147859,212688,4794853077)]
    (by decide +kernel) batch60

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch84 :
    let b : ℕ × ℕ × ℕ := (174483,250877,7153641248)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (149907,215661,4419662801) (174483,250877,7153641248)
    [(151955,218774,8112572976), (154003,221668,5521776947), (156051,224633,8573365627),
     (158099,227516,6562710101), (160147,230436,8240253309), (162195,233291,4642354408),
     (164243,236304,4850350462), (166291,239042,8576288033), (168339,241975,5928253822),
     (170387,244945,7397942507), (172435,247936,5680644363)]
    (by decide +kernel) batch72

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch96 :
    let b : ℕ × ℕ × ℕ := (199059,286545,5493658886)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (174483,250877,7153641248) (199059,286545,5493658886)
    [(176531,253839,5839753638), (178579,256699,5179802362), (180627,259910,7824210026),
     (182675,262741,5121551187), (184723,265696,6365582509), (186771,268812,4662106138),
     (188819,271650,4774388240), (190867,274666,4457011009), (192915,277649,6395770348),
     (194963,280530,5070360225), (197011,283448,6323951926)]
    (by decide +kernel) batch84

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch108 :
    let b : ℕ × ℕ × ℕ := (223635,321922,8124425636)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (199059,286545,5493658886) (223635,321922,8124425636)
    [(201107,289310,4842366006), (203155,292218,5104249653), (205203,295128,7230629841),
     (207251,298094,6403023191), (209299,301204,4692279973), (211347,304386,8067013687),
     (213395,307200,6669949925), (215443,310069,6817741774), (217491,312958,6924280396),
     (219539,315867,6765082269), (221587,318920,7312531802)]
    (by decide +kernel) batch96

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch120 :
    let b : ℕ × ℕ × ℕ := (248211,357350,5275936701)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (223635,321922,8124425636) (248211,357350,5275936701)
    [(225683,324873,8551893045), (227731,327880,6648097102), (229779,330960,7114888382),
     (231827,333918,5009297399), (233875,336574,7092197151), (235923,339536,5682138701),
     (237971,342232,5602582004), (240019,345305,5731369976), (242067,348362,7194454544),
     (244115,351189,6200058180), (246163,354233,4384749976)]
    (by decide +kernel) batch108

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch132 :
    let b : ℕ × ℕ × ℕ := (272787,392846,4549555812)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (248211,357350,5275936701) (272787,392846,4549555812)
    [(250259,360326,4877183690), (252307,363268,4973256119), (254355,366140,5411176151),
     (256403,369175,8382098302), (258451,372015,7835200498), (260499,374893,6009090622),
     (262547,377754,8287341868), (264595,380654,4925744356), (266643,383645,5366574090),
     (268691,386728,5627675550), (270739,389903,6487235070)]
    (by decide +kernel) batch120

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch144 :
    let b : ℕ × ℕ × ℕ := (297363,427727,6350991600)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (272787,392846,4549555812) (297363,427727,6350991600)
    [(274835,395591,6667886090), (276883,398718,5484696212), (278931,401648,4405257419),
     (280979,404561,5560955035), (283027,407584,8441651897), (285075,410537,7984009553),
     (287123,413293,4459867248), (289171,416176,7432547485), (291219,419225,5837313118),
     (293267,422076,4525195998), (295315,424910,4752634033)]
    (by decide +kernel) batch132

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch156 :
    let b : ℕ × ℕ × ℕ := (321939,463606,4412504001)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (297363,427727,6350991600) (321939,463606,4412504001)
    [(299411,430582,7926316056), (301459,433603,6299792497), (303507,436571,5066278038),
     (305555,439759,4554933461), (307603,442729,8088322117), (309651,445611,4796147407),
     (311699,448384,5712178522), (313747,451451,4914932596), (315795,454391,6890672121),
     (317843,457516,5809383792), (319891,460606,4941406811)]
    (by decide +kernel) batch144

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch168 :
    let b : ℕ × ℕ × ℕ := (346515,499186,6945672112)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (321939,463606,4412504001) (346515,499186,6945672112)
    [(323987,466479,5177169858), (326035,469646,8144211130), (328083,472669,6609475909),
     (330131,475565,6067525889), (332179,478572,7425005663), (334227,481434,7343930512),
     (336275,484426,6612658487), (338323,487511,7204782327), (340371,490175,7180184696),
     (342419,493263,7293631928), (344467,496206,4726242499)]
    (by decide +kernel) batch156

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch180 :
    let b : ℕ × ℕ × ℕ := (371091,534208,6186423012)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (346515,499186,6945672112) (371091,534208,6186423012)
    [(348563,502187,4351333897), (350611,505004,6293629621), (352659,508173,5769204799),
     (354707,511196,5344406254), (356755,513999,5027195993), (358803,516987,8226745872),
     (360851,519664,4750437103), (362899,522581,6585010081), (364947,525666,6694409464),
     (366995,528716,4502706376), (369043,531600,5619939439)]
    (by decide +kernel) batch168

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch192 :
    let b : ℕ × ℕ × ℕ := (395667,569951,5198216894)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (371091,534208,6186423012) (395667,569951,5198216894)
    [(373139,537132,5575539551), (375187,540205,6544853297), (377235,543206,4380733138),
     (379283,546078,4406229337), (381331,548969,7282733805), (383379,551844,4808403808),
     (385427,554923,7632724209), (387475,557819,4797554744), (389523,560604,5297412259),
     (391571,563743,5960703706), (393619,567014,4390156529)]
    (by decide +kernel) batch180

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch204 :
    let b : ℕ × ℕ × ℕ := (420243,604953,7006481439)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (395667,569951,5198216894) (420243,604953,7006481439)
    [(397715,572722,5395530033), (399763,575847,8483735404), (401811,578490,8235270763),
     (403859,581376,8565928372), (405907,584301,5935746597), (407955,587115,5239047748),
     (410003,590209,7541355671), (412051,593230,8293214778), (414099,595936,4499747538),
     (416147,599052,7450952650), (418195,602021,5605118324)]
    (by decide +kernel) batch192

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch216 :
    let b : ℕ × ℕ × ℕ := (444819,641031,8097237111)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (420243,604953,7006481439) (444819,641031,8097237111)
    [(422291,607943,4913735828), (424339,611027,5249067813), (426387,613794,6645599720),
     (428435,616731,5493256274), (430483,619650,5854527317), (432531,622944,8571882342),
     (434579,625997,5344561567), (436627,629088,4912994619), (438675,631842,7988132579),
     (440723,634823,6338862191), (442771,637749,4340945493)]
    (by decide +kernel) batch204

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch228 :
    let b : ℕ × ℕ × ℕ := (469395,675778,7444700856)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (444819,641031,8097237111) (469395,675778,7444700856)
    [(446867,643696,6946071682), (448915,646456,5231392382), (450963,649742,6966177663),
     (453011,652410,5213723750), (455059,655247,8263517160), (457107,658274,6383561159),
     (459155,661132,8564488130), (461203,663917,4780340326), (463251,666626,8461931605),
     (465299,669940,4696849470), (467347,672557,6675955220)]
    (by decide +kernel) batch216

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch240 :
    let b : ℕ × ℕ × ℕ := (493971,711400,5040153900)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (469395,675778,7444700856) (493971,711400,5040153900)
    [(471443,678831,5898221179), (473491,681790,7854574238), (475539,684883,5190428259),
     (477587,687844,6614521565), (479635,690901,5390330973), (481683,693845,7370198846),
     (483731,696828,8239995422), (485779,699435,5316760624), (487827,702458,4934708090),
     (489875,705538,7170396092), (491923,708563,6304544902)]
    (by decide +kernel) batch228

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch252 :
    let b : ℕ × ℕ × ℕ := (518547,747100,7626849736)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (493971,711400,5040153900) (518547,747100,7626849736)
    [(496019,714653,8453474804), (498067,717492,5857658356), (500115,720502,4802522310),
     (502163,723474,8119590365), (504211,726259,5049764149), (506259,729214,7969555238),
     (508307,732190,5718062709), (510355,735166,7864203359), (512403,737897,6864777928),
     (514451,741027,6895524592), (516499,743911,8505771563)]
    (by decide +kernel) batch240

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch264 :
    let b : ℕ × ℕ × ℕ := (543123,782397,5678712070)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (518547,747100,7626849736) (543123,782397,5678712070)
    [(520595,750024,7584366635), (522643,753082,6645700734), (524691,755913,5527875550),
     (526739,759144,4411494759), (528787,761919,5737247116), (530835,764999,7832077754),
     (532883,767910,4444201685), (534931,770763,8501185030), (536979,773790,4496380319),
     (539027,776626,6605267758), (541075,779425,7992419689)]
    (by decide +kernel) batch252

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch276 :
    let b : ℕ × ℕ × ℕ := (567699,817452,7279217697)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (543123,782397,5678712070) (567699,817452,7279217697)
    [(545171,785369,7217998635), (547219,788057,4508968841), (549267,791202,6998703440),
     (551315,794177,6526470254), (553363,797057,8323103869), (555411,800053,6458955309),
     (557459,802916,6003174272), (559507,805722,7875523499), (561555,808892,7737171346),
     (563603,811777,5033792082), (565651,814777,4446675154)]
    (by decide +kernel) batch264

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch288 :
    let b : ℕ × ℕ × ℕ := (592275,853158,6583478472)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (567699,817452,7279217697) (592275,853158,6583478472)
    [(569747,820415,8312671208), (571795,823513,7405528443), (573843,826555,4541977019),
     (575891,829463,5200184933), (577939,832544,6033137717), (579987,835530,7636269415),
     (582035,838517,8410670210), (584083,841467,6449369199), (586131,844475,5954515824),
     (588179,847752,5782581770), (590227,850474,5451674847)]
    (by decide +kernel) batch276

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch300 :
    let b : ℕ × ℕ × ℕ := (616851,889111,4723987371)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (592275,853158,6583478472) (616851,889111,4723987371)
    [(594323,856284,6876490932), (596371,859373,4920519523), (598419,862213,4492878419),
     (600467,865207,5016875096), (602515,868202,4786983143), (604563,871101,7590800499),
     (606611,874059,7686791088), (608659,877057,4423399456), (610707,880016,6313654455),
     (612755,882996,4417885151), (614803,885995,6095384169)]
    (by decide +kernel) batch288

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch312 :
    let b : ℕ × ℕ × ℕ := (641427,923745,6832992017)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (616851,889111,4723987371) (641427,923745,6832992017)
    [(618899,892035,4726450816), (620947,894998,5567779162), (622995,897808,5514573606),
     (625043,900811,6313283265), (627091,903603,6865519105), (629139,906338,6937584919),
     (631187,909151,5803277807), (633235,912215,5499735926), (635283,915202,8207704163),
     (637331,918249,4479693298), (639379,920871,6847920655)]
    (by decide +kernel) batch300

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch324 :
    let b : ℕ × ℕ × ℕ := (666003,959368,6439997000)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (641427,923745,6832992017) (666003,959368,6439997000)
    [(643475,926543,4872745918), (645523,929650,4706297649), (647571,932642,4304126612),
     (649619,935673,4897637277), (651667,938454,4401532207), (653715,941505,8388682535),
     (655763,944616,6401400722), (657811,947360,7215915736), (659859,950298,7715575837),
     (661907,953314,8207709951), (663955,956215,6995232732)]
    (by decide +kernel) batch312

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch336 :
    let b : ℕ × ℕ × ℕ := (690579,994799,4991040640)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (666003,959368,6439997000) (690579,994799,4991040640)
    [(668051,962309,5639454173), (670099,965076,7093158714), (672147,968115,6777901327),
     (674195,971077,7645451876), (676243,974040,6892323611), (678291,976713,6728798889),
     (680339,980026,6298000195), (682387,983049,6200732844), (684435,985879,5568798119),
     (686483,988864,8171919974), (688531,991889,8165051918)]
    (by decide +kernel) batch324

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch348 :
    let b : ℕ × ℕ × ℕ := (715155,1030362,5681161092)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (690579,994799,4991040640) (715155,1030362,5681161092)
    [(692627,997767,5570839231), (694675,1000774,8495864105), (696723,1003686,4939548195),
     (698771,1006598,4408613698), (700819,1009413,5838879780), (702867,1012481,8233243668),
     (704915,1015570,6212831877), (706963,1018562,6666622877), (709011,1021555,5569213906),
     (711059,1024684,7660108779), (713107,1027542,7296290933)]
    (by decide +kernel) batch336

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch360 :
    let b : ℕ × ℕ × ℕ := (739731,1065997,4571051667)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (715155,1030362,5681161092) (739731,1065997,4571051667)
    [(717203,1033396,6474736555), (719251,1036100,7093318335), (721299,1039214,4473635057),
     (723347,1042191,7482304846), (725395,1045248,4354104846), (727443,1048168,6491502532),
     (729491,1051050,7606223005), (731539,1053992,4539523783), (733587,1056972,8074199811),
     (735635,1060032,5350418853), (737683,1062955,8106264654)]
    (by decide +kernel) batch348

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch372 :
    let b : ℕ × ℕ × ℕ := (764307,1100997,7225796597)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (739731,1065997,4571051667) (764307,1100997,7225796597)
    [(741779,1068765,7971589824), (743827,1071593,7260136516), (745875,1074227,4757596025),
     (747923,1077173,5080033238), (749971,1080139,5868719585), (752019,1083164,7608622573),
     (754067,1086073,6785439951), (756115,1089061,4801657996), (758163,1091795,5624342665),
     (760211,1094920,7699565324), (762259,1098027,5575718608)]
    (by decide +kernel) batch360

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch384 :
    let b : ℕ × ℕ × ℕ := (788883,1136648,5098641718)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (764307,1100997,7225796597) (788883,1136648,5098641718)
    [(766355,1104085,8476601715), (768403,1107116,4829385336), (770451,1110049,4890804560),
     (772499,1113041,5844217609), (774547,1115936,6014624236), (776595,1118773,5645692729),
     (778643,1121767,5717726703), (780691,1124624,8517085204), (782739,1127776,7264436466),
     (784787,1130713,7348270460), (786835,1133612,4836121775)]
    (by decide +kernel) batch372

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch396 :
    let b : ℕ × ℕ × ℕ := (813459,1172204,4572427889)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (788883,1136648,5098641718) (813459,1172204,4572427889)
    [(790931,1139606,6244735839), (792979,1142663,5563322128), (795027,1145603,4901513128),
     (797075,1148798,5713627222), (799123,1151562,7941124566), (801171,1154700,5998019097),
     (803219,1157367,8163493855), (805267,1160487,4546099230), (807315,1163351,7111560789),
     (809363,1166177,6862201005), (811411,1169239,6860922979)]
    (by decide +kernel) batch384

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch408 :
    let b : ℕ × ℕ × ℕ := (838035,1207642,5331143664)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (813459,1172204,4572427889) (838035,1207642,5331143664)
    [(815507,1175070,7898127556), (817555,1178016,7225633916), (819603,1180923,7933843911),
     (821651,1183949,5737431599), (823699,1187073,7271934070), (825747,1190257,6680039526),
     (827795,1193127,6382600519), (829843,1195998,4382670199), (831891,1199104,8561325627),
     (833939,1202133,7673211887), (835987,1204907,6123524501)]
    (by decide +kernel) batch396

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch420 :
    let b : ℕ × ℕ × ℕ := (862611,1243216,5689702251)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (838035,1207642,5331143664) (862611,1243216,5689702251)
    [(840083,1210633,5771816633), (842131,1213506,8519501946), (844179,1216558,5006723696),
     (846227,1219373,7096024823), (848275,1222366,8406847689), (850323,1225400,4739568654),
     (852371,1228295,8334373018), (854419,1231152,7892219936), (856467,1234049,7058517175),
     (858515,1237085,4338519315), (860563,1239963,4762640021)]
    (by decide +kernel) batch408

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch432 :
    let b : ℕ × ℕ × ℕ := (887187,1278785,6654567993)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (862611,1243216,5689702251) (887187,1278785,6654567993)
    [(864659,1246056,4642220850), (866707,1249014,6636524845), (868755,1252092,4349808395),
     (870803,1255169,8208722906), (872851,1258051,4471460454), (874899,1260873,5974040218),
     (876947,1263992,5945088502), (878995,1266875,4534134564), (881043,1270014,7924726426),
     (883091,1272819,5887798716), (885139,1275723,5160602625)]
    (by decide +kernel) batch420

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch444 :
    let b : ℕ × ℕ × ℕ := (911763,1314347,8466860533)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (887187,1278785,6654567993) (911763,1314347,8466860533)
    [(889235,1281749,7036240414), (891283,1284516,6744299282), (893331,1287620,4564616829),
     (895379,1290625,4950223249), (897427,1293472,6626299683), (899475,1296399,6594832590),
     (901523,1299346,8061053410), (903571,1302096,7695506146), (905619,1305005,6177101172),
     (907667,1308211,6228371681), (909715,1311437,7842790912)]
    (by decide +kernel) batch432

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch456 :
    let b : ℕ × ℕ × ℕ := (936339,1349603,6559540979)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (911763,1314347,8466860533) (936339,1349603,6559540979)
    [(913811,1317040,7234126272), (915859,1319852,7512913524), (917907,1322942,6546327059),
     (919955,1325894,5066340695), (922003,1328786,8068708821), (924051,1331937,6791857666),
     (926099,1335049,5209535300), (928147,1337824,5688337239), (930195,1340897,5558215768),
     (932243,1343732,7986711262), (934291,1346668,4372280687)]
    (by decide +kernel) batch444

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch468 :
    let b : ℕ × ℕ × ℕ := (960915,1384350,5532591261)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (936339,1349603,6559540979) (960915,1384350,5532591261)
    [(938387,1352619,4394982899), (940435,1355376,8566452203), (942483,1358492,6453039371),
     (944531,1361469,7163238177), (946579,1364268,6990247846), (948627,1367107,7565190831),
     (950675,1370026,7544551561), (952723,1373005,7626507991), (954771,1375885,8578410120),
     (956819,1378607,6844217032), (958867,1381548,5467776668)]
    (by decide +kernel) batch456

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch480 :
    let b : ℕ × ℕ × ℕ := (985491,1419698,6080039850)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (960915,1384350,5532591261) (985491,1419698,6080039850)
    [(962963,1387629,7614777806), (965011,1390611,6631390659), (967059,1393514,5487336676),
     (969107,1396397,6740623105), (971155,1399520,4439267786), (973203,1402563,5460514543),
     (975251,1405487,7279580772), (977299,1408293,5003464641), (979347,1411258,5373537446),
     (981395,1413925,5415592806), (983443,1416851,6133411374)]
    (by decide +kernel) batch468

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch492 :
    let b : ℕ × ℕ × ℕ := (1010067,1455529,8332965459)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (985491,1419698,6080039850) (1010067,1455529,8332965459)
    [(987539,1422725,4661132642), (989587,1425433,6319723326), (991635,1428481,4304228580),
     (993683,1431309,7323816208), (995731,1434338,4958876932), (997779,1437387,4383574269),
     (999827,1440256,8135767775), (1001875,1443326,6392308943), (1003923,1446476,5746289823),
     (1005971,1449247,8017589195), (1008019,1452478,5841112475)]
    (by decide +kernel) batch480

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch504 :
    let b : ℕ × ℕ × ℕ := (1034643,1491044,7749624223)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1010067,1455529,8332965459) (1034643,1491044,7749624223)
    [(1012115,1458402,5659980712), (1014163,1461454,7490334940), (1016211,1464467,7267500163),
     (1018259,1467261,6632797892), (1020307,1470335,5424786266), (1022355,1473389,6158356663),
     (1024403,1476264,5908178423), (1026451,1479379,5815698142), (1028499,1482295,4793053241),
     (1030547,1485231,5185917589), (1032595,1487908,4640107964)]
    (by decide +kernel) batch492

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch516 :
    let b : ℕ × ℕ × ℕ := (1059219,1526000,7664137785)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1034643,1491044,7749624223) (1059219,1526000,7664137785)
    [(1036691,1494022,4902161294), (1038739,1496940,4311925089), (1040787,1499598,5641919707),
     (1042835,1502676,8276204837), (1044883,1505755,8329327740), (1046931,1508495,5844083352),
     (1048979,1511475,5315805287), (1051027,1514415,6452692656), (1053075,1517216,5131917818),
     (1055123,1520057,5398267957), (1057171,1523018,7815042054)]
    (by decide +kernel) batch504

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch528 :
    let b : ℕ × ℕ × ℕ := (1083795,1561416,4910475988)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1059219,1526000,7664137785) (1083795,1561416,4910475988)
    [(1061267,1528763,4389497274), (1063315,1531545,6675472692), (1065363,1534689,4325441441),
     (1067411,1537492,5729224319), (1069459,1540516,6072749881), (1071507,1543661,4862888974),
     (1073555,1546425,6889851044), (1075603,1549531,4831013174), (1077651,1552336,6014853525),
     (1079699,1555342,6566752306), (1081747,1558529,6208412944)]
    (by decide +kernel) batch516

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch540 :
    let b : ℕ × ℕ × ℕ := (1108371,1597150,4878066243)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1083795,1561416,4910475988) (1108371,1597150,4878066243)
    [(1085843,1564263,4762343920), (1087891,1567210,7240180053), (1089939,1569918,4577918959),
     (1091987,1573067,4510825812), (1094035,1576256,6493996801), (1096083,1579326,4819917774),
     (1098131,1582215,6360949170), (1100179,1585165,6382898878), (1102227,1588015,6551077916),
     (1104275,1591006,6191629927), (1106323,1594178,6227048078)]
    (by decide +kernel) batch528

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch552 :
    let b : ℕ × ℕ × ℕ := (1132947,1632679,6458296418)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1108371,1597150,4878066243) (1132947,1632679,6458296418)
    [(1110419,1600162,5576972832), (1112467,1603315,6334747865), (1114515,1606248,4941719749),
     (1116563,1609221,5716957729), (1118611,1612174,8182124922), (1120659,1614968,4554031955),
     (1122707,1617902,5168131087), (1124755,1620736,5498490951), (1126803,1623611,4334880701),
     (1128851,1626747,5737103674), (1130899,1629642,8179429378)]
    (by decide +kernel) batch540

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch564 :
    let b : ℕ × ℕ × ℕ := (1157523,1668002,8021983546)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1132947,1632679,6458296418) (1157523,1668002,8021983546)
    [(1134995,1635736,7238047495), (1137043,1638774,4935281754), (1139091,1641550,6124501776),
     (1141139,1644508,5181642808), (1143187,1647385,8083994015), (1145235,1650243,7486167735),
     (1147283,1653182,6406428413), (1149331,1655900,5188602553), (1151379,1659061,5136100965),
     (1153427,1662001,4751579869), (1155475,1664820,6390235649)]
    (by decide +kernel) batch552

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch576 :
    let b : ℕ × ℕ × ℕ := (1182099,1704206,5434743441)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1157523,1668002,8021983546) (1182099,1704206,5434743441)
    [(1159571,1671024,5995052539), (1161619,1674066,6525097111), (1163667,1677371,4431835584),
     (1165715,1680192,5109168288), (1167763,1683235,6105465587), (1169811,1686238,7696378903),
     (1171859,1689101,5809234454), (1173907,1691863,6387224604), (1175955,1694928,6161969785),
     (1178003,1697913,4886133934), (1180051,1701140,5114734608)]
    (by decide +kernel) batch564

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch588 :
    let b : ℕ × ℕ × ℕ := (1206675,1739373,4661815640)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1182099,1704206,5434743441) (1206675,1739373,4661815640)
    [(1184147,1707292,8551704853), (1186195,1710359,7750445817), (1188243,1713285,7710364268),
     (1190291,1716232,5519571706), (1192339,1719280,4833884653), (1194387,1722227,5735552841),
     (1196435,1725074,4523760593), (1198483,1728102,7527918651), (1200531,1730929,8458096892),
     (1202579,1733838,5190166037), (1204627,1736645,8164331224)]
    (by decide +kernel) batch576

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch600 :
    let b : ℕ × ℕ × ℕ := (1231251,1774712,7032571596)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1206675,1739373,4661815640) (1231251,1774712,7032571596)
    [(1208723,1742100,6628148572), (1210771,1744969,8090801841), (1212819,1748162,7939219762),
     (1214867,1751315,7600283257), (1216915,1754206,5537579281), (1218963,1757258,8440530683),
     (1221011,1760150,4967537667), (1223059,1763041,7449509285), (1225107,1765913,6084437652),
     (1227155,1768947,5486622364), (1229203,1771799,6164965865)]
    (by decide +kernel) batch588

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch612 :
    let b : ℕ × ℕ × ℕ := (1255827,1809920,7223448051)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1231251,1774712,7032571596) (1255827,1809920,7223448051)
    [(1233299,1777565,6225899984), (1235347,1780337,7339366636), (1237395,1783130,6421276890),
     (1239443,1786146,5478951022), (1241491,1789162,5980892496), (1243539,1791915,7357635739),
     (1245587,1794831,5514051987), (1247635,1798071,5253272329), (1249683,1801190,4577411076),
     (1251731,1803964,8159455188), (1253779,1806699,6374108439)]
    (by decide +kernel) batch600

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch624 :
    let b : ℕ × ℕ × ℕ := (1280403,1845562,6718816862)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1255827,1809920,7223448051) (1280403,1845562,6718816862)
    [(1257875,1812858,6756661358), (1259923,1815999,6173232180), (1261971,1818897,6386241304),
     (1264019,1821917,6374283726), (1266067,1824937,8147155225), (1268115,1827978,7898708120),
     (1270163,1830939,4565114219), (1272211,1834082,4726682269), (1274259,1837002,5933693992),
     (1276307,1839760,7909584523), (1278355,1842539,7926019467)]
    (by decide +kernel) batch612

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch636 :
    let b : ℕ × ℕ × ℕ := (1304979,1880928,6028383019)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1280403,1845562,6718816862) (1304979,1880928,6028383019)
    [(1282451,1848545,4872624218), (1284499,1851406,5261305433), (1286547,1854450,5587052930),
     (1288595,1857596,5249977994), (1290643,1860661,5517621812), (1292691,1863381,6868888586),
     (1294739,1866244,5717579123), (1296787,1869168,5628151897), (1298835,1872011,5866514086),
     (1300883,1874976,6966679909), (1302931,1877921,8354261599)]
    (by decide +kernel) batch624

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch648 :
    let b : ℕ × ℕ × ℕ := (1329555,1916280,7473905808)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1304979,1880928,6028383019) (1329555,1916280,7473905808)
    [(1307027,1883854,4604565350), (1309075,1886698,7264634166), (1311123,1889807,8058377042),
     (1313171,1892734,6022030128), (1315219,1895458,4723595608), (1317267,1898466,6881248251),
     (1319315,1901475,6291686239), (1321363,1904301,7319046054), (1323411,1907697,6805135826),
     (1325459,1910504,4803695046), (1327507,1913473,6881805306)]
    (by decide +kernel) batch636

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch660 :
    let b : ℕ × ℕ × ℕ := (1354131,1951455,6184258994)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1329555,1916280,7473905808) (1354131,1951455,6184258994)
    [(1331603,1919189,8260777882), (1333651,1922099,5662221786), (1335699,1924927,7346047408),
     (1337747,1927980,5344878749), (1339795,1930951,7382770920), (1341843,1933964,5180337495),
     (1343891,1937058,6119899357), (1345939,1939908,7386632212), (1347987,1942718,6688643632),
     (1350035,1945426,8445306292), (1352083,1948461,5879164334)]
    (by decide +kernel) batch648

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch672 :
    let b : ℕ × ℕ × ℕ := (1378707,1987103,6901036529)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1354131,1951455,6184258994) (1378707,1987103,6901036529)
    [(1356179,1954551,7379970065), (1358227,1957322,5662727775), (1360275,1960317,5794231037),
     (1362323,1963231,5193272344), (1364371,1966369,6510712857), (1366419,1968998,7124180632),
     (1368467,1972219,5107723367), (1370515,1975113,8305856566), (1372563,1977988,6367328023),
     (1374611,1980843,4608034537), (1376659,1983922,5083696581)]
    (by decide +kernel) batch660

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch684 :
    let b : ℕ × ℕ × ℕ := (1403283,2022694,6927038234)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1378707,1987103,6901036529) (1403283,2022694,6927038234)
    [(1380755,1990142,6877118331), (1382803,1993059,6497826297), (1384851,1995732,4391577012),
     (1386899,1998935,4925538417), (1388947,2001730,6563423489), (1390995,2004791,6558321106),
     (1393043,2007526,5602311485), (1395091,2010608,5769017480), (1397139,2013854,4601699704),
     (1399187,2016957,4911672085), (1401235,2020040,4868019786)]
    (by decide +kernel) batch672

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch696 :
    let b : ℕ × ℕ × ℕ := (1427859,2057778,4828570678)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1403283,2022694,6927038234) (1427859,2057778,4828570678)
    [(1405331,2025696,6672395075), (1407379,2028494,6806497065), (1409427,2031456,5580695372),
     (1411475,2034418,5656710656), (1413523,2037605,5863295318), (1415571,2040098,4737428412),
     (1417619,2042938,5952019827), (1419667,2045676,8042628271), (1421715,2048681,5339223927),
     (1423763,2051645,4789558399), (1425811,2054588,7750288835)]
    (by decide +kernel) batch684

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch708 :
    let b : ℕ × ℕ × ℕ := (1452435,2093497,5377773267)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1427859,2057778,4828570678) (1452435,2093497,5377773267)
    [(1429907,2060763,5519671383), (1431955,2063748,7778300523), (1434003,2066755,4582525896),
     (1436051,2069884,5447291983), (1438099,2072932,4585553001), (1440147,2075775,6413744730),
     (1442195,2078762,6340688517), (1444243,2081586,4791149759), (1446291,2084716,8516424137),
     (1448339,2087643,5959100427), (1450387,2090549,7421334887)]
    (by decide +kernel) batch696

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch720 :
    let b : ℕ × ℕ × ℕ := (1477011,2128828,7807968032)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1452435,2093497,5377773267) (1477011,2128828,7807968032)
    [(1454483,2096465,6640321013), (1456531,2099659,5747086285), (1458579,2102484,8511559495),
     (1460627,2105290,5497174324), (1462675,2108526,4491244525), (1464723,2111393,5773782698),
     (1466771,2114588,7504560927), (1468819,2117292,7760644231), (1470867,2120017,6739778883),
     (1472915,2123070,6266910255), (1474963,2126000,7401207281)]
    (by decide +kernel) batch708

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch732 :
    let b : ℕ × ℕ × ℕ := (1501587,2164714,5991161687)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1477011,2128828,7807968032) (1501587,2164714,5991161687)
    [(1479059,2132005,6616229121), (1481107,2135080,4960870061), (1483155,2138032,4612515648),
     (1485203,2141004,7351718814), (1487251,2143916,5078263768), (1489299,2146910,4332266552),
     (1491347,2149863,4423447180), (1493395,2152980,5802303038), (1495443,2156036,6460708866),
     (1497491,2158969,8374906019), (1499539,2161739,6078567097)]
    (by decide +kernel) batch720

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch744 :
    let b : ℕ × ℕ × ℕ := (1526163,2200477,4780932243)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1501587,2164714,5991161687) (1526163,2200477,4780932243)
    [(1503635,2167689,7170952505), (1505683,2170993,6612350979), (1507731,2173969,5861819350),
     (1509779,2176945,6356293551), (1511827,2180024,6492230029), (1513875,2183042,5433071633),
     (1515923,2185772,8191506454), (1517971,2188852,7694773108), (1520019,2191727,6973426935),
     (1522067,2194582,5267636237), (1524115,2197478,5087285306)]
    (by decide +kernel) batch732

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch756 :
    let b : ℕ × ℕ × ℕ := (1550739,2235438,4631075702)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1526163,2200477,4780932243) (1550739,2235438,4631075702)
    [(1528211,2203270,8193785988), (1530259,2206229,5379350046), (1532307,2208920,7981037215),
     (1534355,2211777,4622770946), (1536403,2214777,5814069192), (1538451,2217798,6491717543),
     (1540499,2220676,4792987044), (1542547,2223697,7900671523), (1544595,2226370,5683768052),
     (1546643,2229331,4331684408), (1548691,2232394,6979677524)]
    (by decide +kernel) batch744

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch768 :
    let b : ℕ × ℕ × ℕ := (1575315,2270808,4573477398)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1550739,2235438,4631075702) (1575315,2270808,4573477398)
    [(1552787,2238255,6432894546), (1554835,2241135,4322510457), (1556883,2244343,7560606752),
     (1558931,2247388,5495431700), (1560979,2250309,7114755139), (1563027,2252861,4343729326),
     (1565075,2256029,7725023240), (1567123,2259116,6773713754), (1569171,2261792,4722060585),
     (1571219,2264817,7303752986), (1573267,2267884,7687395738)]
    (by decide +kernel) batch756

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch780 :
    let b : ℕ × ℕ × ℕ := (1599891,2305537,4310548450)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1575315,2270808,4573477398) (1599891,2305537,4310548450)
    [(1577363,2273772,7403887160), (1579411,2276552,5819534225), (1581459,2279538,5150427377),
     (1583507,2282318,5747769925), (1585555,2285345,8455911844), (1587603,2287961,7779803999),
     (1589651,2291113,6317849997), (1591699,2293894,7030972542), (1593747,2296696,7121265205),
     (1595795,2299828,6868518214), (1597843,2302754,7702521568)]
    (by decide +kernel) batch768

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch792 :
    let b : ℕ × ℕ × ℕ := (1624467,2341169,4751488355)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1599891,2305537,4310548450) (1624467,2341169,4751488355)
    [(1601939,2308649,4911499943), (1603987,2311905,8247224670), (1606035,2314853,7264493656),
     (1608083,2317863,6941309315), (1610131,2320647,4609068776), (1612179,2323657,6365875978),
     (1614227,2326214,6637010630), (1616275,2329349,5535615089), (1618323,2332298,7307280348),
     (1620371,2335248,5756237616), (1622419,2338177,7014143067)]
    (by decide +kernel) batch780

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch804 :
    let b : ℕ × ℕ × ℕ := (1649043,2376446,6968615290)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1624467,2341169,4751488355) (1649043,2376446,6968615290)
    [(1626515,2344325,8130871458), (1628563,2347400,5784466320), (1630611,2350330,7235435397),
     (1632659,2353261,5426725628), (1634707,2356460,6035222036), (1636755,2359556,7064262481),
     (1638803,2362054,6313899035), (1640851,2364903,6444273317), (1642899,2367732,5003143976),
     (1644947,2370746,8191334978), (1646995,2373823,7797266450)]
    (by decide +kernel) batch792

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch816 :
    let b : ℕ × ℕ × ℕ := (1673619,2412153,7348365707)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1649043,2376446,6968615290) (1673619,2412153,7348365707)
    [(1651091,2379606,7325035051), (1653139,2382581,5018127360), (1655187,2385638,6333046534),
     (1657235,2388861,5812763277), (1659283,2391526,7185909126), (1661331,2394316,5112221083),
     (1663379,2397374,6725255889), (1665427,2399999,5298472885), (1667475,2403244,5052729744),
     (1669523,2406510,4639016678), (1671571,2409404,4844688102)]
    (by decide +kernel) batch804

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch828 :
    let b : ℕ × ℕ × ℕ := (1698195,2447752,7081122069)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1673619,2412153,7348365707) (1698195,2447752,7081122069)
    [(1675667,2415296,5818951170), (1677715,2418232,6490156712), (1679763,2421458,6116517964),
     (1681811,2424374,6029516093), (1683859,2427083,7943542019), (1685907,2430062,5766742417),
     (1687955,2432999,7639959322), (1690003,2435730,6538766742), (1692051,2438771,8347968395),
     (1694099,2441668,7111738898), (1696147,2444607,4681169219)]
    (by decide +kernel) batch816

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch840 :
    let b : ℕ × ℕ × ℕ := (1722771,2483097,7042529658)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1698195,2447752,7081122069) (1722771,2483097,7042529658)
    [(1700243,2450836,6043805539), (1702291,2453941,5007893327), (1704339,2456652,8051375314),
     (1706387,2459592,6236441031), (1708435,2462573,7607286490), (1710483,2465638,4874087986),
     (1712531,2468537,4736553836), (1714579,2471291,5612492196), (1716627,2474397,8199486286),
     (1718675,2477214,7325212668), (1720723,2480197,6285627905)]
    (by decide +kernel) batch828

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch852 :
    let b : ℕ × ℕ × ℕ := (1747347,2518333,4408528993)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1722771,2483097,7042529658) (1747347,2518333,4408528993)
    [(1724819,2485873,7598950573), (1726867,2488774,5937714257), (1728915,2491758,5009367667),
     (1730963,2494721,6108246966), (1733011,2497602,4766744779), (1735059,2500483,4359221122),
     (1737107,2503467,7350057957), (1739155,2506266,4976473797), (1741203,2509396,6319504688),
     (1743251,2512195,5847595025), (1745299,2515056,7282438729)]
    (by decide +kernel) batch840

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch864 :
    let b : ℕ × ℕ × ℕ := (1771923,2553249,7441955575)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1747347,2518333,4408528993) (1771923,2553249,7441955575)
    [(1749395,2521485,4809078860), (1751443,2524450,7896712276), (1753491,2527499,7462749524),
     (1755539,2530403,7279193792), (1757587,2533266,5968687171), (1759635,2536087,8184831301),
     (1761683,2538598,5666955328), (1763731,2541461,7539965655), (1765779,2544387,6981822448),
     (1767827,2547438,5464470642), (1769875,2550385,5925695290)]
    (by decide +kernel) batch852

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch876 :
    let b : ℕ × ℕ × ℕ := (1796499,2589072,6179563174)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1771923,2553249,7441955575) (1796499,2589072,6179563174)
    [(1773971,2556363,5896390222), (1776019,2559352,7516578782), (1778067,2562238,6479317596),
     (1780115,2565352,8565056820), (1782163,2568301,6196877702), (1784211,2571291,7634431206),
     (1786259,2574178,6211350856), (1788307,2577190,4542344401), (1790355,2579952,6619804898),
     (1792403,2583130,7686470725), (1794451,2586018,5933847599)]
    (by decide +kernel) batch864

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch888 :
    let b : ℕ × ℕ × ℕ := (1821075,2624534,5489133960)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1796499,2589072,6179563174) (1821075,2624534,5489133960)
    [(1798547,2591981,5641289648), (1800595,2595119,4451835888), (1802643,2597882,8022740556),
     (1804691,2600834,4337876896), (1806739,2603972,5759055174), (1808787,2606903,4986354590),
     (1810835,2610062,8005774208), (1812883,2612952,6408107201), (1814931,2615884,4502818010),
     (1816979,2618774,4910857263), (1819027,2621498,4928233593)]
    (by decide +kernel) batch876

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch900 :
    let b : ℕ × ℕ × ℕ := (1845651,2660133,5666736076)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1821075,2624534,5489133960) (1845651,2660133,5666736076)
    [(1823123,2627404,5544703214), (1825171,2630628,4874558300), (1827219,2633706,6707468759),
     (1829267,2636702,4718146204), (1831315,2639760,5185313524), (1833363,2642693,7506423597),
     (1835411,2645752,5715557597), (1837459,2648332,6819645479), (1839507,2651079,6509371202),
     (1841555,2653930,7486032460), (1843603,2657115,5063620342)]
    (by decide +kernel) batch888

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch912 :
    let b : ℕ × ℕ × ℕ := (1870227,2696119,6005773442)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1845651,2660133,5666736076) (1870227,2696119,6005773442)
    [(1847699,2663110,4810099434), (1849747,2666087,4779558710), (1851795,2668960,5221883339),
     (1853843,2671979,5544149095), (1855891,2675165,5186366611), (1857939,2678101,6164924065),
     (1859987,2681100,5963341113), (1862035,2684120,6003155188), (1864083,2687078,5076223790),
     (1866131,2690265,5530871724), (1868179,2693306,8002574807)]
    (by decide +kernel) batch900

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch924 :
    let b : ℕ × ℕ × ℕ := (1894803,2731721,5917836860)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1870227,2696119,6005773442) (1894803,2731721,5917836860)
    [(1872275,2699057,5280240810), (1874323,2701849,5953052802), (1876371,2704996,4674972475),
     (1878419,2707976,5242081849), (1880467,2710748,5128093461), (1882515,2713978,8510129309),
     (1884563,2716730,6214178360), (1886611,2719753,5239913434), (1888659,2722651,4853987908),
     (1890707,2725841,4880990240), (1892755,2728822,8138974670)]
    (by decide +kernel) batch912

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch936 :
    let b : ℕ × ℕ × ℕ := (1919379,2767188,6408477943)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1894803,2731721,5917836860) (1919379,2767188,6408477943)
    [(1896851,2734682,7410662371), (1898899,2737686,4436091719), (1900947,2740480,8336904027),
     (1902995,2743255,4994735977), (1905043,2746175,7010363281), (1907091,2748992,4607261226),
     (1909139,2752184,5112628620), (1911187,2755251,5858772386), (1913235,2758214,6233198660),
     (1915283,2761198,7037004932), (1917331,2764308,5381639971)]
    (by decide +kernel) batch924

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch948 :
    let b : ℕ × ℕ × ℕ := (1943955,2802916,7094049028)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1919379,2767188,6408477943) (1943955,2802916,7094049028)
    [(1921427,2770089,8149308970), (1923475,2773033,5056759446), (1925523,2775872,5596999252),
     (1927571,2779171,4426149845), (1929619,2782240,5197240437), (1931667,2785163,6361384557),
     (1933715,2787920,4321064446), (1935763,2790864,6547005182), (1937811,2793725,7919917981),
     (1939859,2796858,8014632670), (1941907,2799825,4396291834)]
    (by decide +kernel) batch936

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch960 :
    let b : ℕ × ℕ × ℕ := (1968531,2837986,5069646577)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1943955,2802916,7094049028) (1968531,2837986,5069646577)
    [(1946003,2805966,7808484597), (1948051,2808975,5792421110), (1950099,2811733,6006893042),
     (1952147,2814596,4995473193), (1954195,2817563,6731396130), (1956243,2820656,6869916370),
     (1958291,2823352,7616723327), (1960339,2826404,6110235947), (1962387,2829393,6980361907),
     (1964435,2832278,6406225768), (1966483,2835100,8272861910)]
    (by decide +kernel) batch948

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch972 :
    let b : ℕ × ℕ × ℕ := (1993107,2873023,6042233113)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1968531,2837986,5069646577) (1993107,2873023,6042233113)
    [(1970579,2840767,4921866874), (1972627,2843506,6209633258), (1974675,2846266,8399927425),
     (1976723,2849111,5156537408), (1978771,2852164,8086751175), (1980819,2855302,5878707827),
     (1982867,2858314,7018947971), (1984915,2861369,4336587326), (1986963,2864088,7462143625),
     (1989011,2867185,5589060961), (1991059,2870031,4595342129)]
    (by decide +kernel) batch960

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch984 :
    let b : ℕ × ℕ × ℕ := (2017683,2909220,7624700077)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (1993107,2873023,6042233113) (2017683,2909220,7624700077)
    [(1995155,2876037,4375193795), (1997203,2879239,4737094920), (1999251,2882315,7977813747),
     (2001299,2885099,7561994428), (2003347,2888114,4938781287), (2005395,2891128,7497239038),
     (2007443,2894101,7188670549), (2009491,2897284,5144104281), (2011539,2900173,7791926162),
     (2013587,2903084,6529980702), (2015635,2906351,6354882573)]
    (by decide +kernel) batch972

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch996 :
    let b : ℕ × ℕ × ℕ := (2042259,2944673,5274252757)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2017683,2909220,7624700077) (2042259,2944673,5274252757)
    [(2019731,2912069,5457019303), (2021779,2915253,4964316556), (2023827,2918123,4518427908),
     (2025875,2920951,5073730507), (2027923,2923989,4658883692), (2029971,2926985,5276581527),
     (2032019,2929709,5221979434), (2034067,2933145,8198765210), (2036115,2935996,4407760516),
     (2038163,2938888,5123342443), (2040211,2941885,5987113140)]
    (by decide +kernel) batch984

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1008 :
    let b : ℕ × ℕ × ℕ := (2066835,2980113,5492817840)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2042259,2944673,5274252757) (2066835,2980113,5492817840)
    [(2044307,2947775,7156936570), (2046355,2950584,8036490039), (2048403,2953436,4895839335),
     (2050451,2956287,6864812667), (2052499,2959076,5850328979), (2054547,2962033,4820466223),
     (2056595,2964927,4849610295), (2058643,2968073,4460043075), (2060691,2971177,4943958094),
     (2062739,2973966,8217770333), (2064787,2977197,5558279471)]
    (by decide +kernel) batch996

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1020 :
    let b : ℕ × ℕ × ℕ := (2091411,3015162,6413042616)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2066835,2980113,5492817840) (2091411,3015162,6413042616)
    [(2068883,2982987,6408064034), (2070931,2986071,7506550107), (2072979,2988925,5807839956),
     (2075027,2991737,5249768344), (2077075,2994528,5466912669), (2079123,2997487,6057986446),
     (2081171,3000488,7538822598), (2083219,3003364,5672512474), (2085267,3006282,4814340529),
     (2087315,3009263,4615715430), (2089363,3012391,4920982612)]
    (by decide +kernel) batch1008

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1032 :
    let b : ℕ × ℕ × ℕ := (2115987,3050723,4907896027)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2091411,3015162,6413042616) (2115987,3050723,4907896027)
    [(2093459,3018354,4556634348), (2095507,3021041,7759053367), (2097555,3023918,7461584813),
     (2099603,3026837,8201671355), (2101651,3029925,5233178728), (2103699,3032823,7508930761),
     (2105747,3035890,6337418638), (2107795,3038894,6078262981), (2109843,3041877,6669200515),
     (2111891,3044839,8353211292), (2113939,3047655,5708008062)]
    (by decide +kernel) batch1020

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1044 :
    let b : ℕ × ℕ × ℕ := (2140563,3086122,8557477462)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2115987,3050723,4907896027) (2140563,3086122,8557477462)
    [(2118035,3053791,4863078873), (2120083,3056544,4737670372), (2122131,3059465,5736650020),
     (2124179,3062386,7950080073), (2126227,3065371,6582916476), (2128275,3068335,6133427966),
     (2130323,3071404,7040790941), (2132371,3074369,4308759736), (2134419,3077249,5627728240),
     (2136467,3080277,4793303772), (2138515,3083221,4317030563)]
    (by decide +kernel) batch1032

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1056 :
    let b : ℕ × ℕ × ℕ := (2165139,3122055,6318697546)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2140563,3086122,8557477462) (2165139,3122055,6318697546)
    [(2142611,3089214,5846462910), (2144659,3092243,4310736419), (2146707,3095250,7076153546),
     (2148755,3098153,5937419050), (2150803,3100888,4651377827), (2152851,3103980,6397967890),
     (2154899,3106862,7738144294), (2156947,3109976,7217984412), (2158995,3113343,5471721136),
     (2161043,3116205,4742517142), (2163091,3119172,5461974466)]
    (by decide +kernel) batch1044

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1068 :
    let b : ℕ × ℕ × ℕ := (2189715,3157300,5431375818)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2165139,3122055,6318697546) (2189715,3157300,5431375818)
    [(2167187,3124770,6435264688), (2169235,3127843,6541061709), (2171283,3130664,5045285433),
     (2173331,3133800,7494205522), (2175379,3136558,6662007113), (2177427,3139611,5631105729),
     (2179475,3142601,4846591068), (2181523,3145549,4430689608), (2183571,3148286,6209317546),
     (2185619,3151276,8008095851), (2187667,3154141,4585492867)]
    (by decide +kernel) batch1056

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1080 :
    let b : ℕ × ℕ × ℕ := (2214291,3192403,6519071364)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2189715,3157300,5431375818) (2214291,3192403,6519071364)
    [(2191763,3160249,4781943161), (2193811,3163345,6591826715), (2195859,3166084,4786407553),
     (2197907,3169075,6841488533), (2199955,3171561,7168308599), (2202003,3174553,6676710091),
     (2204051,3177630,4337559072), (2206099,3180432,6694718380), (2208147,3183699,4506643620),
     (2210195,3186754,8374208730), (2212243,3189747,7526868595)]
    (by decide +kernel) batch1068

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1092 :
    let b : ℕ × ℕ × ℕ := (2238867,3227807,7359488098)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2214291,3192403,6519071364) (2238867,3227807,7359488098)
    [(2216339,3195312,6158709729), (2218387,3198158,5569101072), (2220435,3200983,5406765923),
     (2222483,3203745,4998870542), (2224531,3206718,4655380226), (2226579,3209838,7505712746),
     (2228627,3213022,8313985408), (2230675,3215996,5736771933), (2232723,3218695,8012353033),
     (2234771,3221901,7153295053), (2236819,3224960,4692400460)]
    (by decide +kernel) batch1080

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1104 :
    let b : ℕ × ℕ × ℕ := (2263443,3263259,6613662121)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2238867,3227807,7359488098) (2263443,3263259,6613662121)
    [(2240915,3230718,7957611895), (2242963,3233524,6973810161), (2245011,3236478,5550496247),
     (2247059,3239411,4666714668), (2249107,3242533,8349347992), (2251155,3245150,6308055664),
     (2253203,3248041,6749142629), (2255251,3251122,7817352051), (2257299,3254267,6434455887),
     (2259347,3257412,6055807866), (2261395,3260452,4497015466)]
    (by decide +kernel) batch1092

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1116 :
    let b : ℕ × ℕ × ℕ := (2288019,3298843,4344508855)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2263443,3263259,6613662121) (2288019,3298843,4344508855)
    [(2265491,3266278,5884925458), (2267539,3269381,8146723829), (2269587,3272422,5087131232),
     (2271635,3275652,7407385619), (2273683,3278799,4486985619), (2275731,3281882,4878324656),
     (2277779,3284564,5077037146), (2279827,3287521,4342085430), (2281875,3290351,5107958745),
     (2283923,3292970,5802186459), (2285971,3295906,6676053552)]
    (by decide +kernel) batch1104

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1128 :
    let b : ℕ × ℕ × ℕ := (2312595,3334283,6779946431)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2288019,3298843,4344508855) (2312595,3334283,6779946431)
    [(2290067,3301864,4546868462), (2292115,3304758,6350857019), (2294163,3307801,4683271960),
     (2296211,3310632,6382730961), (2298259,3313654,5584668818), (2300307,3316718,6661106474),
     (2302355,3319804,4944517368), (2304403,3322699,7205656097), (2306451,3325426,5552064269),
     (2308499,3328406,7554721126), (2310547,3331514,5172377227)]
    (by decide +kernel) batch1116

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1140 :
    let b : ℕ × ℕ × ℕ := (2337171,3369327,4996610873)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2312595,3334283,6779946431) (2337171,3369327,4996610873)
    [(2314643,3337074,5525065975), (2316691,3340118,8312466661), (2318739,3342867,7041594006),
     (2320787,3345743,6092452336), (2322835,3348640,6598191423), (2324883,3351495,6548402359),
     (2326931,3354414,5020285455), (2328979,3357586,7569611266), (2331027,3360273,4636207608),
     (2333075,3363107,6677523771), (2335123,3366259,6702485645)]
    (by decide +kernel) batch1128

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1152 :
    let b : ℕ × ℕ × ℕ := (2361747,3404268,7877835898)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2337171,3369327,4996610873) (2361747,3404268,7877835898)
    [(2339219,3372056,5930536648), (2341267,3374997,5903387667), (2343315,3378107,8025185043),
     (2345363,3380943,5834043186), (2347411,3383631,4353277370), (2349459,3386657,5529475273),
     (2351507,3389493,5707393872), (2353555,3392308,5888328589), (2355603,3395504,6862432177),
     (2357651,3398235,5628651794), (2359699,3401431,8528065406)]
    (by decide +kernel) batch1140

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1164 :
    let b : ℕ × ℕ × ℕ := (2386323,3439891,7176854152)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2361747,3404268,7877835898) (2386323,3439891,7176854152)
    [(2363795,3407317,6733232914), (2365843,3410472,5930733953), (2367891,3413394,6300800878),
     (2369939,3416401,6134866359), (2371987,3419218,4474471319), (2374035,3422204,4915150730),
     (2376083,3424893,8566182383), (2378131,3427859,5283127048), (2380179,3430718,7839679858),
     (2382227,3433981,4563554969), (2384275,3436862,4848668388)]
    (by decide +kernel) batch1152

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1176 :
    let b : ℕ × ℕ × ℕ := (2410899,3475136,7662516931)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2386323,3439891,7176854152) (2410899,3475136,7662516931)
    [(2388371,3443006,5031640895), (2390419,3446099,7032377528), (2392467,3449023,7772957572),
     (2394515,3451821,4383201429), (2396563,3454512,5695064272), (2398611,3457988,4567951303),
     (2400659,3460785,7218390873), (2402707,3463562,5575455567), (2404755,3466508,7140489715),
     (2406803,3469497,6781988293), (2408851,3472253,6350862675)]
    (by decide +kernel) batch1164

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1188 :
    let b : ℕ × ℕ × ℕ := (2435475,3510639,7097130374)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2410899,3475136,7662516931) (2435475,3510639,7097130374)
    [(2412947,3478062,6867150229), (2414995,3481221,8131511845), (2417043,3484169,5313885752),
     (2419091,3487286,6094791121), (2421139,3490149,5688470924), (2423187,3493245,7235781679),
     (2425235,3495918,4593328266), (2427283,3498993,6464704297), (2429331,3501963,4939587888),
     (2431379,3504763,5234034193), (2433427,3507563,6180457028)]
    (by decide +kernel) batch1176

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1200 :
    let b : ℕ × ℕ × ℕ := (2460051,3546252,4519334640)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2435475,3510639,7097130374) (2460051,3546252,4519334640)
    [(2437523,3513440,5229666038), (2439571,3516262,5018730469), (2441619,3519423,7630352708),
     (2443667,3522118,7329190797), (2445715,3525344,5646008437), (2447763,3528209,5753626197),
     (2449811,3531180,7127725133), (2451859,3534194,6779187297), (2453907,3537421,4345980492),
     (2455955,3540223,4339987577), (2458003,3543067,6632185282)]
    (by decide +kernel) batch1188

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1212 :
    let b : ℕ × ℕ × ℕ := (2484627,3581145,4650388571)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2460051,3546252,4519334640) (2484627,3581145,4650388571)
    [(2462099,3549309,5344916780), (2464147,3552175,6736436853), (2466195,3555169,6220408609),
     (2468243,3558036,4885007644), (2470291,3560881,7300871651), (2472339,3563854,8150272148),
     (2474387,3566615,7825811639), (2476435,3569610,6503052082), (2478483,3572499,5277934388),
     (2480531,3575409,5668466337), (2482579,3578340,8051439390)]
    (by decide +kernel) batch1200

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1224 :
    let b : ℕ × ℕ × ℕ := (2509203,3616805,5631081186)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2484627,3581145,4650388571) (2509203,3616805,5631081186)
    [(2486675,3584353,4731379996), (2488723,3587540,4591625809), (2490771,3590429,7330065972),
     (2492819,3593107,4649442729), (2494867,3596145,7799952502), (2496915,3599014,7297309913),
     (2498963,3601968,7644991884), (2501011,3604965,6390235780), (2503059,3607983,7158866586),
     (2505107,3611002,4504051238), (2507155,3614063,4542248620)]
    (by decide +kernel) batch1212

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1236 :
    let b : ℕ × ℕ × ℕ := (2533779,3652617,4566681684)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2509203,3616805,5631081186) (2533779,3652617,4566681684)
    [(2511251,3619802,8382661234), (2513299,3622864,6010643751), (2515347,3625904,8094031275),
     (2517395,3628584,4408949588), (2519443,3631454,6933738832), (2521491,3634346,7295842495),
     (2523539,3637472,8203977630), (2525587,3640790,6871157835), (2527635,3643725,7316573776),
     (2529683,3646639,7269832926), (2531731,3649830,5756988851)]
    (by decide +kernel) batch1224

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1248 :
    let b : ℕ × ℕ × ℕ := (2558355,3687665,4383229391)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2533779,3652617,4566681684) (2558355,3687665,4383229391)
    [(2535827,3655531,6284040209), (2537875,3658275,8419816914), (2539923,3661318,5671444443),
     (2541971,3664212,4498992987), (2544019,3666999,6069242928), (2546067,3670063,7023932733),
     (2548115,3672745,4418686851), (2550163,3675894,7032446372), (2552211,3678725,5360389514),
     (2554259,3681768,8102094993), (2556307,3684876,6205501850)]
    (by decide +kernel) batch1236

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1260 :
    let b : ℕ × ℕ × ℕ := (2582931,3723757,8215309866)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2558355,3687665,4383229391) (2582931,3723757,8215309866)
    [(2560403,3690687,7690586362), (2562451,3693689,6169552773), (2564499,3696670,4527248105),
     (2566547,3699416,6481850495), (2568595,3702567,7518873825), (2570643,3705399,7456158501),
     (2572691,3708530,4462385415), (2574739,3711447,6209038177), (2576787,3714599,5774476760),
     (2578835,3717708,7977614558), (2580883,3720669,5824757228)]
    (by decide +kernel) batch1248

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1272 :
    let b : ℕ × ℕ × ℕ := (2607507,3758829,7665036862)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2582931,3723757,8215309866) (2607507,3758829,7665036862)
    [(2584979,3726867,8019038025), (2587027,3729743,7044594360), (2589075,3732619,6866431588),
     (2591123,3735581,4318151733), (2593171,3738414,6821141340), (2595219,3741546,7367446515),
     (2597267,3744508,6467488171), (2599315,3747449,5108223347), (2601363,3750262,4945451826),
     (2603411,3753139,5075030393), (2605459,3756101,6904010856)]
    (by decide +kernel) batch1260

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1284 :
    let b : ℕ × ℕ × ℕ := (2632083,3794499,8194402657)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2607507,3758829,7665036862) (2632083,3794499,8194402657)
    [(2609555,3761877,7774976133), (2611603,3764670,5098280457), (2613651,3767590,6887798025),
     (2615699,3770809,7105330929), (2617747,3774007,6625772493), (2619795,3776587,5659258462),
     (2621843,3779444,6017160806), (2623891,3782514,8333156717), (2625939,3785500,5256021570),
     (2627987,3788336,6135550321), (2630035,3791236,7836637781)]
    (by decide +kernel) batch1272

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1296 :
    let b : ℕ × ℕ × ℕ := (2656659,3830256,6504600158)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2632083,3794499,8194402657) (2656659,3830256,6504600158)
    [(2634131,3797635,4913475245), (2636179,3800408,4366715475), (2638227,3803159,6813955824),
     (2640275,3806082,4628077196), (2642323,3809218,4391934062), (2644371,3812183,5869486749),
     (2646419,3815277,4392594910), (2648467,3818306,7329023963), (2650515,3821208,6700314627),
     (2652563,3824324,4439724116), (2654611,3827140,7838869376)]
    (by decide +kernel) batch1284

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1308 :
    let b : ℕ × ℕ × ℕ := (2681235,3865416,5885991448)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2656659,3830256,6504600158) (2681235,3865416,5885991448)
    [(2658707,3833436,6140761202), (2660755,3836339,4737782934), (2662803,3839135,4934342610),
     (2664851,3842166,4945977628), (2666899,3845176,4320868437), (2668947,3848015,4932446044),
     (2670995,3850534,5313116938), (2673043,3853331,4560115829), (2675091,3856469,6621127570),
     (2677139,3859522,8114113928), (2679187,3862213,5555877243)]
    (by decide +kernel) batch1296

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1320 :
    let b : ℕ × ℕ × ℕ := (2705811,3901132,4719330786)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2681235,3865416,5885991448) (2705811,3901132,4719330786)
    [(2683283,3868278,4377543226), (2685331,3871331,8318288980), (2687379,3874279,5112795812),
     (2689427,3877290,7357155501), (2691475,3880409,5107637350), (2693523,3883357,4310856301),
     (2695571,3886283,6268142839), (2697619,3889274,5374870562), (2699667,3892372,4518371026),
     (2701715,3895341,7446712097), (2703763,3898076,6706861834)]
    (by decide +kernel) batch1308

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1332 :
    let b : ℕ × ℕ × ℕ := (2730387,3936399,5398724281)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2705811,3901132,4719330786) (2730387,3936399,5398724281)
    [(2707859,3904230,6159206711), (2709907,3907307,6962367050), (2711955,3910043,4614117713),
     (2714003,3913120,6461503690), (2716051,3916112,7191714913), (2718099,3919083,6862900166),
     (2720147,3922311,5102216508), (2722195,3925004,6494694519), (2724243,3928104,5100064191),
     (2726291,3930776,6055742810), (2728339,3933491,6672733845)]
    (by decide +kernel) batch1320

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1344 :
    let b : ℕ × ℕ × ℕ := (2754963,3971388,6690151354)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2730387,3936399,5398724281) (2754963,3971388,6690151354)
    [(2732435,3939499,6534963845), (2734483,3942450,5520323874), (2736531,3945080,6159415305),
     (2738579,3947924,6771099316), (2740627,3951025,6343398070), (2742675,3954105,5068511916),
     (2744723,3957142,5255244866), (2746771,3959837,5205741465), (2748819,3962874,6650441035),
     (2750867,3965676,7706323808), (2752915,3968714,6101980984)]
    (by decide +kernel) batch1332

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1356 :
    let b : ℕ × ℕ × ℕ := (2779539,4006955,5519501380)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2754963,3971388,6690151354) (2779539,4006955,5519501380)
    [(2757011,3974448,4302067233), (2759059,3977293,6352700871), (2761107,3980374,6637679253),
     (2763155,3983541,5799437618), (2765203,3986366,4361229114), (2767251,3989490,5464272445),
     (2769299,3992507,7620844213), (2771347,3995311,5844199908), (2773395,3998350,6635277749),
     (2775443,4001261,6242566535), (2777491,4004086,8452744783)]
    (by decide +kernel) batch1344

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1368 :
    let b : ℕ × ℕ × ℕ := (2804115,4042607,7099983125)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2779539,4006955,5519501380) (2804115,4042607,7099983125)
    [(2781587,4009930,8165529837), (2783635,4012799,6511251134), (2785683,4015968,4735366565),
     (2787731,4019029,7430537746), (2789779,4021641,8349423308), (2791827,4024468,5588102155),
     (2793875,4027466,5067646825), (2795923,4030421,5745842795), (2797971,4033184,4329189181),
     (2800019,4036546,5672122545), (2802067,4039394,8206370041)]
    (by decide +kernel) batch1356

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1380 :
    let b : ℕ × ℕ × ℕ := (2828691,4078409,5758147668)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2804115,4042607,7099983125) (2828691,4078409,5758147668)
    [(2806163,4045563,6660359472), (2808211,4048326,8012613006), (2810259,4051732,8335083434),
     (2812307,4054860,6907922871), (2814355,4057988,6360230011), (2816403,4060838,4534158740),
     (2818451,4063859,4724099097), (2820499,4066901,7328463135), (2822547,4070008,7667621918),
     (2824595,4073051,7300295710), (2826643,4075837,6884658144)]
    (by decide +kernel) batch1368

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1392 :
    let b : ℕ × ℕ × ℕ := (2853267,4114575,4596401390)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2828691,4078409,5758147668) (2853267,4114575,4596401390)
    [(2830739,4081538,6185779133), (2832787,4084517,7222342765), (2834835,4088032,8455171358),
     (2836883,4090926,7241375053), (2838931,4094120,7354576475), (2840979,4096821,7973058740),
     (2843027,4099930,5967063650), (2845075,4102696,4823802520), (2847123,4105526,5369221627),
     (2849171,4108721,4662530822), (2851219,4111658,7268458055)]
    (by decide +kernel) batch1380

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1404 :
    let b : ℕ × ℕ × ℕ := (2877843,4149474,7687502400)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2853267,4114575,4596401390) (2877843,4149474,7687502400)
    [(2855315,4117684,6434718655), (2857363,4120258,4514353922), (2859411,4123196,5199604276),
     (2861459,4126113,4863724979), (2863507,4129008,7325328353), (2865555,4132011,7228196277),
     (2867603,4135186,5990980026), (2869651,4137889,5740787054), (2871699,4140699,7242518213),
     (2873747,4143917,7766437870), (2875795,4146599,7122275952)]
    (by decide +kernel) batch1392

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1416 :
    let b : ℕ × ℕ × ℕ := (2902419,4184652,4963423057)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2877843,4149474,7687502400) (2902419,4184652,4963423057)
    [(2879891,4152285,7061161865), (2881939,4155268,5637970600), (2883987,4158122,5873640800),
     (2886035,4161191,5106104544), (2888083,4164217,5194130579), (2890131,4167221,8489651060),
     (2892179,4170033,6797225710), (2894227,4172866,8245790086), (2896275,4175807,6875776997),
     (2898323,4178598,5257678860), (2900371,4181753,8517389940)]
    (by decide +kernel) batch1404

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1428 :
    let b : ℕ × ℕ × ℕ := (2926995,4220300,6461057887)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2902419,4184652,4963423057) (2926995,4220300,6461057887)
    [(2904467,4187593,6105855348), (2906515,4190599,5493144870), (2908563,4193519,5903521891),
     (2910611,4196611,5977681601), (2912659,4199445,8383887882), (2914707,4202345,4325154877),
     (2916755,4205244,4914150259), (2918803,4208272,5571682827), (2920851,4211386,6534007074),
     (2922899,4214436,6294059110), (2924947,4217271,7702556396)]
    (by decide +kernel) batch1416

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1440 :
    let b : ℕ × ℕ × ℕ := (2951571,4255303,4314911997)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2926995,4220300,6461057887) (2951571,4255303,4314911997)
    [(2929043,4222942,7548829379), (2931091,4226100,7179829013), (2933139,4228936,6361526772),
     (2935187,4231729,6320581591), (2937235,4234844,8345318704), (2939283,4238153,7936733639),
     (2941331,4240796,7756071729), (2943379,4243439,8253949436), (2945427,4246469,8405847670),
     (2947475,4249263,7165270927), (2949523,4252380,4347445627)]
    (by decide +kernel) batch1428

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1452 :
    let b : ℕ × ℕ × ℕ := (2976147,4290604,5894971045)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2951571,4255303,4314911997) (2976147,4290604,5894971045)
    [(2953619,4258290,6536337325), (2955667,4261149,5599491361), (2957715,4263771,7677383957),
     (2959763,4266673,7864975514), (2961811,4269748,4357278121), (2963859,4272843,7522811280),
     (2965907,4276025,7192802999), (2967955,4278885,5353655566), (2970003,4281938,6223617663),
     (2972051,4284755,5525304421), (2974099,4287658,5429529111)]
    (by decide +kernel) batch1440

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1464 :
    let b : ℕ × ℕ × ℕ := (3000723,4326205,4448928945)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (2976147,4290604,5894971045) (3000723,4326205,4448928945)
    [(2978195,4293486,4915100015), (2980243,4296540,4667341163), (2982291,4299680,4984194386),
     (2984339,4302648,5613755639), (2986387,4305702,7124533864), (2988435,4308542,4628521078),
     (2990483,4311209,6180687201), (2992531,4314264,5252865942), (2994579,4317254,6760324391),
     (2996627,4320266,6847516545), (2998675,4323429,5822677755)]
    (by decide +kernel) batch1452

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1476 :
    let b : ℕ × ℕ × ℕ := (3025299,4361523,7528065857)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3000723,4326205,4448928945) (3025299,4361523,7528065857)
    [(3002771,4329282,4398416495), (3004819,4332337,6676553084), (3006867,4335221,5021284649),
     (3008915,4338234,4507906474), (3010963,4341053,5519290426), (3013011,4344303,5011645049),
     (3015059,4347208,7820459266), (3017107,4349899,5647901962), (3019155,4352719,4918069865),
     (3021203,4355840,6062371983), (3023251,4358509,7832563636)]
    (by decide +kernel) batch1464

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1488 :
    let b : ℕ × ℕ × ℕ := (3049875,4396538,7760305592)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3025299,4361523,7528065857) (3049875,4396538,7760305592)
    [(3027347,4364559,5742834835), (3029395,4367509,4422913462), (3031443,4370329,6583649255),
     (3033491,4373279,6111725470), (3035539,4376143,5666838787), (3037587,4378878,5001224608),
     (3039635,4381893,4641261399), (3041683,4384822,4305156349), (3043731,4388009,5947424522),
     (3045779,4390874,4321693633), (3047827,4393954,4512173632)]
    (by decide +kernel) batch1476

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1500 :
    let b : ℕ × ℕ × ℕ := (3074451,4431982,5260758506)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3049875,4396538,7760305592) (3074451,4431982,5260758506)
    [(3051923,4399425,5353236504), (3053971,4402570,5737615392), (3056019,4405284,7489854130),
     (3058067,4408214,7199059101), (3060115,4411101,7116771613), (3062163,4414355,4669000043),
     (3064211,4416962,5136272721), (3066259,4419741,8003990898), (3068307,4422758,6954921113),
     (3070355,4425797,4847904643), (3072403,4428921,8524023389)]
    (by decide +kernel) batch1488

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1512 :
    let b : ℕ × ℕ × ℕ := (3099027,4467918,7469945270)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3074451,4431982,5260758506) (3099027,4467918,7469945270)
    [(3076499,4435215,4756373457), (3078547,4438124,7728314407), (3080595,4441099,5434512100),
     (3082643,4444073,8358878483), (3084691,4446984,4447682879), (3086739,4449958,8234147416),
     (3088787,4453149,6261967695), (3090835,4456210,8194796103), (3092883,4459250,7996332828),
     (3094931,4462140,4503359661), (3096979,4465115,6597760700)]
    (by decide +kernel) batch1500

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1524 :
    let b : ℕ × ℕ × ℕ := (3123603,4503464,7178236512)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3099027,4467918,7469945270) (3123603,4503464,7178236512)
    [(3101075,4470355,6126429390), (3103123,4473611,7495221475), (3105171,4476544,7212269423),
     (3107219,4479520,8310127892), (3109267,4482540,5764922444), (3111315,4485646,5306178794),
     (3113363,4488342,6078875587), (3115411,4491383,8258706916), (3117459,4494382,5568590420),
     (3119507,4497661,5583189095), (3121555,4500616,8189244864)]
    (by decide +kernel) batch1512

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1536 :
    let b : ℕ × ℕ × ℕ := (3148179,4538554,6143000240)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3123603,4503464,7178236512) (3148179,4538554,6143000240)
    [(3125651,4506247,8266266423), (3127699,4509247,4405154588), (3129747,4512224,6885158349),
     (3131795,4515461,5640573077), (3133843,4518201,8204398943), (3135891,4521158,5620715901),
     (3137939,4523963,8052324444), (3139987,4527006,8313154216), (3142035,4529726,5609807944),
     (3144083,4532618,6523492140), (3146131,4535618,7861831818)]
    (by decide +kernel) batch1524

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1548 :
    let b : ℕ × ℕ × ℕ := (3172755,4574591,4579424221)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3148179,4538554,6143000240) (3172755,4574591,4579424221)
    [(3150227,4541511,7869350487), (3152275,4544728,5715074578), (3154323,4547858,7164595485),
     (3156371,4550751,7046497737), (3158419,4553731,4836674784), (3160467,4556559,6630263234),
     (3162515,4559085,8061231255), (3164563,4562238,6078129397), (3166611,4565607,4842116162),
     (3168659,4568349,7129010682), (3170707,4571286,7349216102)]
    (by decide +kernel) batch1536

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1560 :
    let b : ℕ × ℕ × ℕ := (3197331,4610171,4686521699)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3172755,4574591,4579424221) (3197331,4610171,4686521699)
    [(3174803,4577463,6485940741), (3176851,4580293,4368193444), (3178899,4583252,4848385690),
     (3180947,4586017,4448100203), (3182995,4589106,4496712897), (3185043,4592130,5673597068),
     (3187091,4595176,5968074635), (3189139,4598136,5152741572), (3191187,4601096,4831391806),
     (3193235,4604121,4368019316), (3195283,4607146,4320474859)]
    (by decide +kernel) batch1548

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1572 :
    let b : ℕ × ℕ × ℕ := (3221907,4646331,4979011767)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3197331,4610171,4686521699) (3221907,4646331,4979011767)
    [(3199379,4613261,4936242648), (3201427,4616416,5056645847), (3203475,4619549,7438579948),
     (3205523,4622337,6956671267), (3207571,4625449,8087226294), (3209619,4628475,7506457454),
     (3211667,4631545,4461289546), (3213715,4634225,5483521200), (3215763,4637381,5388256708),
     (3217811,4640472,6433468269), (3219859,4643282,8196832135)]
    (by decide +kernel) batch1560

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1584 :
    let b : ℕ × ℕ × ℕ := (3246483,4681925,7903779786)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3221907,4646331,4979011767) (3246483,4681925,7903779786)
    [(3223955,4649314,7306079281), (3226003,4652255,4944348225), (3228051,4655260,6660897355),
     (3230099,4658179,6953773019), (3232147,4661077,5136720530), (3234195,4664169,6345525254),
     (3236243,4667197,4683147738), (3238291,4670441,4523913292), (3240339,4673382,5590825070),
     (3242387,4676150,7415871971), (3244435,4678984,4931897583)]
    (by decide +kernel) batch1572

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1596 :
    let b : ℕ × ℕ × ℕ := (3271059,4717473,6918753692)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3246483,4681925,7903779786) (3271059,4717473,6918753692)
    [(3248531,4684954,4949732451), (3250579,4687723,4530567770), (3252627,4690794,8137749648),
     (3254675,4693542,5638631597), (3256723,4696549,6481453990), (3258771,4699621,7626932372),
     (3260819,4702650,8136771701), (3262867,4705507,4404538305), (3264915,4708406,6279405672),
     (3266963,4711544,4972075999), (3269011,4714595,5859977476)]
    (by decide +kernel) batch1584

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1608 :
    let b : ℕ × ℕ × ℕ := (3295635,4752822,7397764212)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3271059,4717473,6918753692) (3295635,4752822,7397764212)
    [(3273107,4720287,4673667514), (3275155,4723187,5082310103), (3277203,4726433,7377962031),
     (3279251,4729550,6437338829), (3281299,4732321,4926817099), (3283347,4735135,4997731818),
     (3285395,4738057,6446934662), (3287443,4740980,4530479112), (3289491,4743989,5228148406),
     (3291539,4747106,7814225895), (3293587,4749964,7282733538)]
    (by decide +kernel) batch1596

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1620 :
    let b : ℕ × ℕ × ℕ := (3320211,4788016,5054757112)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3295635,4752822,7397764212) (3320211,4788016,5054757112)
    [(3297683,4755875,7474226561), (3299731,4758625,7413808354), (3301779,4761267,6605204048),
     (3303827,4764212,7155571261), (3305875,4767201,5242006322), (3307923,4770254,8174945962),
     (3309971,4773373,6851453825), (3312019,4776427,6388888981), (3314067,4779373,5278401392),
     (3316115,4782232,6066175296), (3318163,4785178,5909877703)]
    (by decide +kernel) batch1608

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1632 :
    let b : ℕ × ℕ × ℕ := (3344787,4823552,4469823891)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3320211,4788016,5054757112) (3344787,4823552,4469823891)
    [(3322259,4791005,7337817016), (3324307,4793865,5841219239), (3326355,4797050,4953962990),
     (3328403,4799910,4639781230), (3330451,4802921,7477174730), (3332499,4805760,5186772378),
     (3334547,4808533,7765031760), (3336595,4811350,7954510957), (3338643,4814384,7190179288),
     (3340691,4817397,4446548229), (3342739,4820821,5113553305)]
    (by decide +kernel) batch1620

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1644 :
    let b : ℕ × ℕ × ℕ := (3369363,4858411,6687213774)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3344787,4823552,4469823891) (3369363,4858411,6687213774)
    [(3346835,4826304,6725489398), (3348883,4829295,7325942505), (3350931,4832352,4420998181),
     (3352979,4834953,5027124497), (3355027,4837944,7038025774), (3357075,4840741,4991440498),
     (3359123,4843407,7273762685), (3361171,4846269,6222843901), (3363219,4848979,6762452383),
     (3365267,4852080,4807058826), (3367315,4855332,6367467944)]
    (by decide +kernel) batch1632

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1656 :
    let b : ℕ × ℕ × ℕ := (3393939,4893916,8435169979)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3369363,4858411,6687213774) (3393939,4893916,8435169979)
    [(3371411,4861512,6149719622), (3373459,4864309,8171719205), (3375507,4867237,6385691640),
     (3377555,4870273,7321687802), (3379603,4873375,4757445856), (3381651,4876173,4330017562),
     (3383699,4879166,4920677683), (3385747,4882116,4669786516), (3387795,4885283,4533635039),
     (3389843,4888189,7750997123), (3391891,4891140,4694082871)]
    (by decide +kernel) batch1644

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1668 :
    let b : ℕ × ℕ × ℕ := (3418515,4929960,4959130556)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3393939,4893916,8435169979) (3418515,4929960,4959130556)
    [(3395987,4896975,8378783446), (3398035,4900143,6315984943), (3400083,4902833,8286357862),
     (3402131,4905893,5310172297), (3404179,4909169,7330422530), (3406227,4912077,5979985165),
     (3408275,4914789,8587915153), (3410323,4917914,8280460227), (3412371,4921170,5048076387),
     (3414419,4924317,4726424401), (3416467,4926964,8500780356)]
    (by decide +kernel) batch1656

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1680 :
    let b : ℕ × ℕ × ℕ := (3443091,4965825,5607171073)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3418515,4929960,4959130556) (3443091,4965825,5607171073)
    [(3420563,4932847,4368387303), (3422611,4935820,7372662085), (3424659,4938686,4665758624),
     (3426707,4941833,7348617784), (3428755,4944742,7258320758), (3430803,4947478,4850509629),
     (3432851,4950582,7381847818), (3434899,4953622,5572038790), (3436947,4956748,8272186854),
     (3438995,4959810,6045992809), (3441043,4962807,4360523419)]
    (by decide +kernel) batch1668

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1692 :
    let b : ℕ × ℕ × ℕ := (3467667,5000664,7628786302)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3443091,4965825,5607171073) (3467667,5000664,7628786302)
    [(3445139,4969017,6478180797), (3447187,4971710,5836400191), (3449235,4974707,5852198498),
     (3451283,4977921,7218739012), (3453331,4980506,5384915918), (3455379,4983590,6358987948),
     (3457427,4986566,5374796099), (3459475,4989368,5763428503), (3461523,4992083,7200827372),
     (3463571,4994907,7412185192), (3465619,4997688,6039832876)]
    (by decide +kernel) batch1680

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1704 :
    let b : ℕ × ℕ × ℕ := (3492243,5035194,7445595888)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3467667,5000664,7628786302) (3492243,5035194,7445595888)
    [(3469715,5003793,5534167414), (3471763,5006552,6840687245), (3473811,5009638,4304607690),
     (3475859,5012310,6546663992), (3477907,5015113,6961531133), (3479955,5017960,5495306604),
     (3482003,5020872,5350009732), (3484051,5023654,4309259110), (3486099,5026348,7822392873),
     (3488147,5029261,4817595516), (3490195,5032086,6714823466)]
    (by decide +kernel) batch1692

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1716 :
    let b : ℕ × ℕ × ℕ := (3516819,5070414,7974539261)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3492243,5035194,7445595888) (3516819,5070414,7974539261)
    [(3494291,5038216,4660598815), (3496339,5041085,5664277697), (3498387,5043867,7694038425),
     (3500435,5046867,7364906380), (3502483,5049520,4300385252), (3504531,5052846,5212813043),
     (3506579,5055803,4553240059), (3508627,5058455,6592164711), (3510675,5061434,5649518426),
     (3512723,5064565,6050979429), (3514771,5067522,7247619513)]
    (by decide +kernel) batch1704

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1728 :
    let b : ℕ × ℕ × ℕ := (3541395,5104868,5199972407)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3516819,5070414,7974539261) (3541395,5104868,5199972407)
    [(3518867,5073133,4855833414), (3520915,5076221,5160130545), (3522963,5078983,5113163493),
     (3525011,5081854,4574154241), (3527059,5084464,4425975203), (3529107,5087443,7768419501),
     (3531155,5090336,7371856730), (3533203,5093403,7622893024), (3535251,5096449,5085462173),
     (3537299,5099429,6125263582), (3539347,5102040,4501091553)]
    (by decide +kernel) batch1716

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1740 :
    let b : ℕ × ℕ × ℕ := (3565971,5140490,7884773697)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3541395,5104868,5199972407) (3565971,5140490,7884773697)
    [(3543443,5107783,6594144253), (3545491,5110916,6735970635), (3547539,5113853,8461108168),
     (3549587,5116726,4721601789), (3551635,5119533,4700348701), (3553683,5122470,7436804725),
     (3555731,5125408,6368473426), (3557779,5128498,7419992819), (3559827,5131589,4703188359),
     (3561875,5134374,7990131306), (3563923,5137356,6742182335)]
    (by decide +kernel) batch1728

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1752 :
    let b : ℕ × ℕ × ℕ := (3590547,5175803,4886415420)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3565971,5140490,7884773697) (3590547,5175803,4886415420)
    [(3568019,5143538,4797216970), (3570067,5146498,6021627424), (3572115,5149480,6945930597),
     (3574163,5152201,7427819797), (3576211,5155118,8108410472), (3578259,5158101,5924671735),
     (3580307,5160779,5389337572), (3582355,5163783,7857865047), (3584403,5166919,4832045543),
     (3586451,5169684,5800330040), (3588499,5172950,6561527590)]
    (by decide +kernel) batch1740

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1764 :
    let b : ℕ × ℕ × ℕ := (3594935,5181900,6774276901)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3590547,5175803,4886415420) (3594935,5181900,6774276901)
    [(3592595,5178372,7337283781), (3594641,5181399,7352255715), (3594649,5181421,6301111853),
     (3594663,5181443,5400254875), (3594679,5181465,4628217313), (3594695,5181486,7933127448),
     (3594709,5181530,5827072328), (3594739,5181617,6287854847), (3594799,5181704,6785493316),
     (3594859,5181748,4984445856), (3594891,5181813,6276525114)]
    (by decide +kernel) batch1752

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1776 :
    let b : ℕ × ℕ × ℕ := (3596083,5183577,6263171805)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3594935,5181900,6774276901) (3596083,5183577,6263171805)
    [(3594995,5181987,7311888695), (3595057,5182074,7892815613), (3595117,5182249,4598957569),
     (3595237,5182445,4594608252), (3595373,5182619,5356934796), (3595495,5182815,5355499021),
     (3595631,5182945,8502192086), (3595721,5183120,4960336106), (3595843,5183229,4594095446),
     (3595917,5183359,7296726961), (3596007,5183468,6759846192)]
    (by decide +kernel) batch1764

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1788 :
    let b : ℕ × ℕ × ℕ := (3597443,5185755,5558358839)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3596083,5183577,6263171805) (3597443,5185755,5558358839)
    [(3596159,5183686,5803667970), (3596235,5183838,7907423128), (3596341,5183991,5387926917),
     (3596447,5184209,4629782607), (3596597,5184361,6312381337), (3596703,5184557,6329984182),
     (3596839,5184710,4317170306), (3596945,5184862,5890180547), (3597051,5185014,8038274538),
     (3597155,5185167,5485812473), (3597261,5185428,6950245496)]
    (by decide +kernel) batch1776

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1800 :
    let b : ℕ × ℕ × ℕ := (3600253,5189762,7099327298)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3597443,5185755,5558358839) (3600253,5189762,7099327298)
    [(3597669,5186125,6545678383), (3597927,5186430,6114040795), (3598137,5186778,8411789987),
     (3598379,5187083,7871426079), (3598591,5187410,6324322071), (3598817,5187737,5086277724),
     (3599045,5188107,6029203811), (3599301,5188521,5268561241), (3599589,5188869,7294773872),
     (3599829,5189131,4659535591), (3600011,5189479,6465057086)]
    (by decide +kernel) batch1788

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1812 :
    let b : ℕ × ℕ × ℕ := (3603773,5194881,4615150094)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3600253,5189762,7099327298) (3603773,5194881,4615150094)
    [(3600449,5190002,5294377240), (3600615,5190416,4659608099), (3600903,5190895,5196009917),
     (3601235,5191396,4983378123), (3601583,5191940,7063849724), (3601959,5192419,7925830485),
     (3602291,5192855,6041082524), (3602595,5193312,7924652338), (3602911,5193770,5207197736),
     (3603229,5194162,5406263718), (3603501,5194554,5621907215)]
    (by decide +kernel) batch1800

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1824 :
    let b : ℕ × ℕ × ℕ := (3607445,5200500,7540928871)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3603773,5194881,4615150094) (3607445,5200500,7540928871)
    [(3603999,5195186,4414094824), (3604211,5195599,7917904438), (3604497,5195948,5602035283),
     (3604739,5196340,5861791550), (3605011,5196776,4536473618), (3605315,5197342,5672967564),
     (3605707,5197778,4406758737), (3606009,5198322,6441619842), (3606387,5198801,7425243126),
     (3606719,5199280,8577586258), (3607051,5199847,5429648444)]
    (by decide +kernel) batch1812

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1836 :
    let b : ℕ × ℕ × ℕ := (3615135,5212177,4530353831)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3607445,5200500,7540928871) (3615135,5212177,4530353831)
    [(3607897,5201241,5752271220), (3608411,5202003,7583619301), (3608939,5202809,7443153130),
     (3609499,5203681,4680739347), (3610103,5204639,6498745947), (3610767,5205641,6737743115),
     (3611463,5206643,7050105991), (3612159,5207515,4561595455), (3612763,5208582,6198724499),
     (3613503,5209671,7322062997), (3614259,5210935,5311526704)]
    (by decide +kernel) batch1824

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1848 :
    let b : ℕ × ℕ × ℕ := (3625805,5227820,6920641231)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3615135,5212177,4530353831) (3625805,5227820,6920641231)
    [(3615997,5213331,7095602658), (3616797,5214464,6519479692), (3617583,5215706,5782479672),
     (3618445,5217100,7383526512), (3619411,5218277,5238464629), (3620227,5219410,5056831553),
     (3621013,5220564,8530828451), (3621813,5221806,8086597866), (3622675,5223244,8302516185),
     (3623673,5224661,5012925238), (3624655,5226317,4945770458)]
    (by decide +kernel) batch1836

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1860 :
    let b : ℕ × ℕ × ℕ := (3639257,5247063,5911151468)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3625805,5227820,6920641231) (3639257,5247063,5911151468)
    [(3626847,5229476,7144443126), (3627995,5231045,6747531292), (3629083,5232658,4874493103),
     (3630203,5234314,5390885317), (3631351,5236014,4577221498), (3632531,5237692,4606391642),
     (3633695,5239479,4629892318), (3634933,5241178,8484067605), (3636113,5242748,4703410377),
     (3637201,5244251,8183051314), (3638243,5245712,4832766115)]
    (by decide +kernel) batch1848

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1872 :
    let b : ℕ × ℕ × ℕ := (3650249,5262561,5580982953)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3639257,5247063,5911151468) (3650249,5262561,5580982953)
    [(3640195,5248501,8337288745), (3641191,5249918,6896042898), (3642175,5251400,7592061804),
     (3643203,5252774,4310876938), (3644155,5254190,7521825543), (3645137,5255476,7756360211),
     (3646029,5256806,6133791603), (3646953,5258157,8560128626), (3647889,5259400,6102838032),
     (3648751,5260512,5093807358), (3649523,5261558,6527734601)]
    (by decide +kernel) batch1860

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1884 :
    let b : ℕ × ℕ × ℕ := (3655495,5269602,8474494215)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3650249,5262561,5580982953) (3655495,5269602,8474494215)
    [(3650943,5263585,8378836498), (3651655,5264327,4810951549), (3652169,5264937,6376156524),
     (3652591,5265547,8481730146), (3653015,5266180,4928047326), (3653453,5266790,6596159406),
     (3653877,5267335,6701666011), (3654255,5267771,6802861087), (3654557,5268251,5251701330),
     (3654891,5268709,4661607897), (3655209,5269123,5458435729)]
    (by decide +kernel) batch1872

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1896 :
    let b : ℕ × ℕ × ℕ := (3661485,5278280,5977404500)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3655495,5269602,8474494215) (3661485,5278280,5977404500)
    [(3655827,5270213,5779566569), (3656251,5270823,7905124287), (3656675,5271586,8302420857),
     (3657203,5272350,4379947572), (3657733,5273178,6157628756), (3658307,5274007,4353300496),
     (3658883,5274900,8221474838), (3659503,5275751,5137358382), (3660093,5276492,6383997691),
     (3660607,5277190,5235840601), (3661091,5277757,4875090704)]
    (by decide +kernel) batch1884

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1908 :
    let b : ℕ × ℕ × ℕ := (3666763,5286108,5998136521)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3661485,5278280,5977404500) (3666763,5286108,5998136521)
    [(3661847,5278803,7345817278), (3662209,5279348,7902546936), (3662587,5279806,7331386600),
     (3662905,5280373,6920155368), (3663299,5281093,5075411536), (3663797,5281812,7475559978),
     (3664297,5282423,5435542775), (3664721,5283077,6054812625), (3665175,5283797,4516062175),
     (3665673,5284582,4514413216), (3666217,5285367,4537248358)]
    (by decide +kernel) batch1896

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1920 :
    let b : ℕ × ℕ × ℕ := (3672615,5294678,7134732901)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3666763,5286108,5998136521) (3672615,5294678,7134732901)
    [(3667277,5286871,6967549514), (3667805,5287460,5950105810), (3668215,5288049,5098404240),
     (3668623,5288616,5010085611), (3669017,5289335,7741648581), (3669515,5290055,6002775024),
     (3670015,5290818,7158226697), (3670543,5291451,4775780689), (3670983,5292192,6569858898),
     (3671497,5293021,5328659308), (3672071,5293806,5672514056)]
    (by decide +kernel) batch1908

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1932 :
    let b : ℕ × ℕ × ℕ := (3681769,5308353,6973903641)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3672615,5294678,7134732901) (3681769,5308353,6973903641)
    [(3673221,5295703,7131676609), (3673931,5296597,7961117311), (3674551,5297404,7600828474),
     (3675111,5298277,4910073678), (3675717,5299149,6387338332), (3676321,5300218,5103119629),
     (3677063,5301308,7212979402), (3677819,5302530,4677385262), (3678667,5303882,5584145009),
     (3679605,5305474,6403153860), (3680709,5307001,5548842145)]
    (by decide +kernel) batch1920

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1944 :
    let b : ℕ × ℕ × ℕ := (3691709,5322685,5935103134)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3681769,5308353,6973903641) (3691709,5322685,5935103134)
    [(3682705,5309575,4865714808), (3683553,5310818,6039842416), (3684415,5311996,5610713995),
     (3685233,5313152,6001340158), (3686035,5314286,7392782824), (3686821,5315464,7115528576),
     (3687639,5316599,4480595939), (3688425,5317755,5021288953), (3689227,5318976,7740828147),
     (3690075,5320089,5736188887), (3690847,5321332,7981167210)]
    (by decide +kernel) batch1932

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1956 :
    let b : ℕ × ℕ × ℕ := (3703739,5340249,4678417240)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3691709,5322685,5935103134) (3703739,5340249,4678417240)
    [(3692647,5323994,5783116234), (3693555,5325107,4495669643), (3694327,5326306,8507081183),
     (3695159,5327637,7611717099), (3696081,5329055,8330496922), (3697065,5330714,4621603402),
     (3698215,5332219,6337335378), (3699259,5333812,5364029259), (3700365,5335383,5248446626),
     (3701455,5336997,8178669518), (3702573,5338678,4477536302)]
    (by decide +kernel) batch1944

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1968 :
    let b : ℕ × ℕ × ℕ := (3716031,5357838,5753949867)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3703739,5340249,4678417240) (3716031,5357838,5753949867)
    [(3704829,5341929,5368082282), (3705995,5343565,8081221135), (3707129,5344962,6062937017),
     (3708099,5346446,5658267491), (3709129,5348126,7109307457), (3710293,5349414,5202307645),
     (3711187,5350570,8070882371), (3711989,5351880,5383534511), (3712897,5353386,4858035815),
     (3713941,5354892,4465026934), (3714987,5356397,8368958847)]
    (by decide +kernel) batch1956

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1980 :
    let b : ℕ × ℕ × ℕ := (3729823,5378509,6407539676)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3716031,5357838,5753949867) (3729823,5378509,6407539676)
    [(3717029,5359235,5128257420), (3717999,5360763,4505331171), (3719059,5362312,7157909153),
     (3720133,5363927,8094393879), (3721253,5365586,7360154934), (3722403,5367267,6077104060),
     (3723569,5368795,5918611991), (3724629,5370476,5122240373), (3725795,5372200,7154600814),
     (3726991,5374252,6959689567), (3728415,5376282,7875228748)]
    (by decide +kernel) batch1968

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch1992 :
    let b : ℕ × ℕ × ℕ := (3747571,5403553,5052165312)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3729823,5378509,6407539676) (3747571,5403553,5052165312)
    [(3731367,5380779,8577876030), (3732943,5383115,8444707879), (3734563,5385277,5517832264),
     (3736061,5387504,5315753103), (3737607,5389796,7538893234), (3739197,5392067,6269256741),
     (3740771,5394098,4807514021), (3742181,5396150,6831695863), (3743603,5398203,5030755782),
     (3745027,5400037,5968924115), (3746299,5401871,7302135091)]
    (by decide +kernel) batch1980

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2004 :
    let b : ℕ × ℕ × ℕ := (3764191,5427272,4679249621)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3747571,5403553,5052165312) (3764191,5427272,4679249621)
    [(3748739,5405387,6535737855), (3750011,5407353,4429705952), (3751375,5409405,7928007593),
     (3752797,5411589,7531438776), (3754313,5413904,7650112470), (3755919,5416067,4401949844),
     (3757419,5418316,6786173636), (3758979,5420522,6801282647), (3760509,5422641,5503654833),
     (3761979,5424345,4590186643), (3763161,5425830,5823659353)]
    (by decide +kernel) batch1992

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2016 :
    let b : ℕ × ℕ × ℕ := (3775737,5443787,7404411740)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3764191,5427272,4679249621) (3775737,5443787,7404411740)
    [(3765191,5428648,5291183830), (3766145,5430155,6371030387), (3767191,5431662,7820843014),
     (3768235,5433148,5441638097), (3769267,5434590,4778597319), (3770267,5436097,6204202772),
     (3771311,5437473,7774572876), (3772267,5438740,8426163742), (3773145,5439855,4859747106),
     (3773919,5441100,6009635120), (3774781,5442476,7996337829)]
    (by decide +kernel) batch2004

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2028 :
    let b : ℕ × ℕ × ℕ := (3787255,5460590,7694103312)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3775737,5443787,7404411740) (3787255,5460590,7694103312)
    [(3776645,5445033,4765047420), (3777509,5446453,5379853635), (3778495,5447873,6168325912),
     (3779479,5449402,8549504574), (3780541,5450845,4574962213), (3781541,5452177,8367911399),
     (3782465,5453620,4636643936), (3783465,5454865,6605142944), (3784329,5456198,6327218539),
     (3785255,5457597,4514729891), (3786225,5459083,4348972686)]
    (by decide +kernel) batch2016

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2040 :
    let b : ℕ × ℕ × ℕ := (3797457,5474840,4557749670)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3787255,5460590,7694103312) (3797457,5474840,4557749670)
    [(3788301,5462076,7684023348), (3789331,5463453,6501563087), (3790287,5464655,6289961601),
     (3791119,5465923,4554683652), (3791999,5467190,6679757078), (3792879,5468545,6640628445),
     (3793819,5469835,4526140872), (3794713,5470818,6364579783), (3795395,5471758,5517932069),
     (3796047,5472741,7895352381), (3796729,5473790,8446549921)]
    (by decide +kernel) batch2028

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2052 :
    let b : ℕ × ℕ × ℕ := (3808281,5490731,5307597908)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3797457,5474840,4557749670) (3808281,5490731,5307597908)
    [(3798185,5476064,4487992428), (3799033,5477353,6642348245), (3799927,5478708,7403736311),
     (3800867,5479998,5631791107), (3801763,5481331,7139836111), (3802687,5482577,6797836127),
     (3803551,5483736,4852978399), (3804355,5485069,6418742711), (3805279,5486621,6496401205),
     (3806357,5488129,8138676401), (3807401,5489397,7542042039)]
    (by decide +kernel) batch2040

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2064 :
    let b : ℕ × ℕ × ℕ := (3820701,5509096,5233057583)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3808281,5490731,5307597908) (3820701,5509096,5233057583)
    [(3809207,5491824,5477400296), (3809965,5493048,6416763751), (3810813,5494644,5948002102),
     (3811921,5496043,6647678372), (3812891,5497486,6247827996), (3813893,5498842,4369370033),
     (3814833,5500416,4809203552), (3815925,5502121,6112721074), (3817107,5503673,7687059960),
     (3818183,5505488,6383846163), (3819443,5507303,5438586702)]
    (by decide +kernel) batch2052

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2076 :
    let b : ℕ × ℕ × ℕ := (3836719,5532079,8271837788)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3820701,5509096,5233057583) (3836719,5532079,8271837788)
    [(3821945,5511020,5913432756), (3823279,5513163,5442450579), (3824767,5515175,4523178521),
     (3826161,5517186,7776391558), (3827557,5518826,8217787007), (3828695,5520729,5946619395),
     (3830013,5522785,4687524616), (3831441,5524818,8345739635), (3832851,5526765,5522691854),
     (3834201,5528624,5407262663), (3835491,5530395,7812298589)]
    (by decide +kernel) batch2064

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2088 :
    let b : ℕ × ℕ × ℕ := (3852877,5555594,8357068101)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3836719,5532079,8271837788) (3852877,5555594,8357068101)
    [(3837887,5533917,4814974467), (3839161,5535645,4484929747), (3840359,5537547,8461193391),
     (3841679,5539516,6310816531), (3843045,5541638,5256026303), (3844517,5543519,5920284226),
     (3845821,5545488,4856405783), (3847187,5547522,6337964440), (3848599,5549600,7214746079),
     (3850039,5551766,6025327432), (3851541,5553691,6693588449)]
    (by decide +kernel) batch2076

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2100 :
    let b : ℕ × ℕ × ℕ := (3868873,5578569,5947306263)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3852877,5555594,8357068101) (3868873,5578569,5947306263)
    [(3854197,5557607,7046973527), (3855593,5559511,4679571737), (3856913,5561436,5895403991),
     (3858249,5563318,4518685214), (3859555,5565440,5709604278), (3861027,5567387,7254704224),
     (3862377,5569422,6845869693), (3863789,5571326,5466961796), (3865109,5573251,8295894261),
     (3866445,5575002,6225456718), (3867659,5576753,4801159603)]
    (by decide +kernel) batch2088

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2112 :
    let b : ℕ × ℕ × ℕ := (3882111,5597391,5699063022)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3868873,5578569,5947306263) (3882111,5597391,5699063022)
    [(3870133,5580210,7210228501), (3871271,5581873,8260348839), (3872425,5583449,6666361788),
     (3873517,5585025,5499589896), (3874611,5586644,7892672982), (3875733,5588286,5343338654),
     (3876873,5589774,6418989042), (3877905,5591372,5312636175), (3879013,5592794,8387863982),
     (3879999,5594305,4931280337), (3881047,5595837,5458664544)]
    (by decide +kernel) batch2100

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2124 :
    let b : ℕ × ℕ × ℕ := (3896063,5618100,5405589145)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3882111,5597391,5699063022) (3896063,5618100,5405589145)
    [(3883189,5598989,5208226297), (3884297,5600609,4491983767), (3885421,5602053,7317555027),
     (3886421,5603607,8282051499), (3887499,5605162,4772039718), (3888579,5606782,4465083388),
     (3889701,5608336,5357645236), (3890779,5610087,6662958100), (3891995,5611838,8492022639),
     (3893209,5613743,6579698749), (3894531,5615954,7405947527)]
    (by decide +kernel) batch2112

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2136 :
    let b : ℕ × ℕ × ℕ := (3911297,5640084,5660149157)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3896063,5618100,5405589145) (3911297,5640084,5660149157)
    [(3897553,5620114,6358738387), (3898949,5622106,8330418349), (3900331,5624033,7013688347),
     (3901667,5625916,7042857694), (3902973,5627646,6027164081), (3904173,5629354,5689432679),
     (3905359,5630952,7867294858), (3906467,5632419,8516805316), (3907485,5634128,4299147895),
     (3908669,5636011,5043804684), (3909975,5637916,5671094635)]
    (by decide +kernel) batch2124

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2148 :
    let b : ℕ × ℕ × ℕ := (3926625,5661920,7382503579)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3911297,5640084,5660149157) (3926625,5661920,7382503579)
    [(3912801,5641945,7770247620), (3914091,5643654,4460509311), (3915277,5645471,7440777581),
     (3916537,5647399,4519745375), (3917875,5649107,5597424982), (3919059,5650750,4361257974),
     (3920199,5652655,6158933312), (3921521,5654429,6699185776), (3922751,5656269,6124901213),
     (3924027,5658043,7026778316), (3925257,5660015,4541748992)]
    (by decide +kernel) batch2136

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2160 :
    let b : ℕ × ℕ × ℕ := (3944085,5687487,6011815597)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3926625,5661920,7382503579) (3944085,5687487,6011815597)
    [(3927947,5663936,4449403162), (3929345,5666060,7982689638), (3930819,5668426,7256888189),
     (3932459,5670573,6572945952), (3933949,5672654,7495725803), (3935393,5674648,5721454774),
     (3936775,5676510,6602994480), (3938067,5678635,7350573044), (3939541,5680695,5113676838),
     (3940969,5683017,6967646496), (3942579,5685186,7640099618)]
    (by decide +kernel) batch2148

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2172 :
    let b : ℕ × ℕ × ℕ := (3963069,5714486,5577188832)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3944085,5687487,6011815597) (3963069,5714486,5577188832)
    [(3945681,5689744,5564669104), (3947245,5692045,4761281654), (3948841,5694499,5560873702),
     (3950545,5697063,5033156233), (3952323,5699605,5095131320), (3954085,5701840,6225341072),
     (3955635,5704053,8419307985), (3957171,5706311,5265493693), (3958737,5708459,4582141393),
     (3960227,5710519,5212075430), (3961655,5712557,6504120273)]
    (by decide +kernel) batch2160

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2184 :
    let b : ℕ × ℕ × ℕ := (3977773,5735881,4927308887)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3963069,5714486,5577188832) (3977773,5735881,4927308887)
    [(3964407,5716327,6185077898), (3965685,5718146,7446709620), (3966947,5719768,7625360213),
     (3968071,5721412,7546478930), (3969211,5722991,4504149320), (3970307,5724744,7065651662),
     (3971523,5726454,6327666134), (3972709,5728098,6827995945), (3973849,5729896,5158975456),
     (3975097,5731803,6107125120), (3976419,5733754,6684558656)]
    (by decide +kernel) batch2172

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2196 :
    let b : ℕ × ℕ × ℕ := (3992037,5755548,8101335924)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3977773,5735881,4927308887) (3992037,5755548,8101335924)
    [(3979247,5738029,7126661728), (3980737,5740068,6957851592), (3982151,5742129,6668292089),
     (3983581,5743949,5831880565), (3984843,5745593,7909360916), (3985983,5747041,4343352607),
     (3986989,5748663,6472568265), (3988113,5750154,6657703552), (3989147,5751601,7714686762),
     (3990151,5753071,4324894062), (3991171,5754320,8112117036)]
    (by decide +kernel) batch2184

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2208 :
    let b : ℕ × ℕ × ℕ := (4002153,5770198,6098642815)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (3992037,5755548,8101335924) (4002153,5770198,6098642815)
    [(3992889,5756974,5250465743), (3993877,5758421,6578046614), (3994881,5759825,4622229122),
     (3995855,5761250,6289193106), (3996843,5762456,7040954159), (3997681,5763509,5593534609),
     (3998411,5764540,4706681723), (3999125,5765614,7256216162), (3999871,5766733,5136236833),
     (4000647,5767720,4874860152), (4001331,5768904,6100255357)]
    (by decide +kernel) batch2196

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2220 :
    let b : ℕ × ℕ × ℕ := (4011905,5784280,4999280129)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4002153,5770198,6098642815) (4011905,5784280,4999280129)
    [(4003051,5771536,5626533630), (4003979,5772698,7636152988), (4004785,5773839,5489969764),
     (4005575,5774782,6038797454), (4006229,5775637,8049099452), (4006823,5776712,6823231899),
     (4007569,5777919,4437309425), (4008405,5779235,4647498852), (4009319,5780463,5908550449),
     (4010171,5781626,4353412865), (4010977,5782964,4531028958)]
    (by decide +kernel) batch2208

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2232 :
    let b : ℕ × ℕ × ℕ := (4022237,5799132,4484902031)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4011905,5784280,4999280129) (4022237,5799132,4484902031)
    [(4012817,5785552,6105790446), (4013701,5786715,4713946951), (4014507,5787921,6741960624),
     (4015343,5789237,7838571957), (4016257,5790619,8101217103), (4017215,5791848,5748722227),
     (4018067,5793098,7913352012), (4018935,5794371,5282872822), (4019817,5795621,7456521130),
     (4020685,5796718,7168714523), (4021445,5797859,6398766637)]
    (by decide +kernel) batch2220

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2244 :
    let b : ℕ × ℕ × ℕ := (4033757,5815939,5465470086)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4022237,5799132,4484902031) (4033757,5815939,5465470086)
    [(4023119,5800448,5852130864), (4024033,5801852,6551227939), (4025007,5803190,8425834648),
     (4025935,5804573,5066879311), (4026893,5806021,5467225940), (4027897,5807513,5532163867),
     (4028933,5808851,7552618043), (4029861,5810234,4829331030), (4030821,5811638,6020674389),
     (4031793,5813064,7323203115), (4032783,5814469,4707615040)]
    (by decide +kernel) batch2232

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2256 :
    let b : ℕ × ℕ × ℕ := (4049771,5839883,4329119055)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4033757,5815939,5465470086) (4049771,5839883,4329119055)
    [(4034777,5817431,6206717177), (4035813,5819077,5473447731), (4036953,5820810,8442420133),
     (4038155,5822544,6667259169), (4039359,5824497,7380196435), (4040713,5826450,8414820479),
     (4042067,5828535,7907043800), (4043515,5830620,7681158056), (4044961,5832859,5984594523),
     (4046513,5835273,7265807571), (4048187,5837556,5692587851)]
    (by decide +kernel) batch2244

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2268 :
    let b : ℕ × ℕ × ℕ := (4067387,5864886,8360098504)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4049771,5839883,4329119055) (4067387,5864886,8360098504)
    [(4051385,5842253,6410852541), (4053029,5844536,5700540649), (4054613,5846665,6689440162),
     (4056089,5848729,4509904055), (4057521,5850594,8492977880), (4058815,5852746,5348498692),
     (4060307,5854809,7941320099), (4061739,5856873,6104945709), (4063169,5858937,4852572601),
     (4064601,5860978,8226980175), (4066017,5862954,7917336256)]
    (by decide +kernel) batch2256

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2280 :
    let b : ℕ × ℕ × ℕ := (4084705,5889985,7305656372)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4067387,5864886,8360098504) (4084705,5889985,7305656372)
    [(4068727,5866862,8545494666), (4070099,5868773,4920714238), (4071423,5870705,5669633578),
     (4072763,5872571,7347375459), (4074059,5874745,6498655616), (4075567,5876941,5776134851),
     (4077089,5879027,6147770637), (4078537,5881267,5557528102), (4080089,5883573,4797045703),
     (4081689,5885900,8393658682), (4083303,5887921,5592442284)]
    (by decide +kernel) batch2268

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2292 :
    let b : ℕ × ℕ × ℕ := (4103963,5917793,6701388767)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4084705,5889985,7305656372) (4103963,5917793,6701388767)
    [(4086137,5892160,4329759155), (4087645,5894422,4787364078), (4089215,5896838,4600870517),
     (4090891,5899100,5514663672), (4092459,5901362,6881388276), (4094029,5903778,7532313687),
     (4095703,5906195,4306852337), (4097381,5908655,4913696970), (4099087,5911225,5234823365),
     (4100869,5913553,7520042645), (4102485,5915684,6894070449)]
    (by decide +kernel) batch2280

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2304 :
    let b : ℕ × ℕ × ℕ := (4122569,5944291,6532340490)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4103963,5917793,6701388767) (4122569,5944291,6532340490)
    [(4105425,5919946,6459557968), (4106919,5922407,4792500262), (4108625,5924714,4297778236),
     (4110225,5927262,6418644876), (4111993,5929745,5336192844), (4113715,5932052,5440743587),
     (4115315,5934293,6137660491), (4116869,5936578,6931583854), (4118455,5938644,4890674580),
     (4119887,5940533,8271048755), (4121197,5942511,6702838385)]
    (by decide +kernel) batch2292

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2316 :
    let b : ℕ × ℕ × ℕ := (4136563,5963851,6451618219)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4122569,5944291,6532340490) (4136563,5963851,6451618219)
    [(4123805,5946005,6883454992), (4124993,5947873,6599484156), (4126289,5949653,6932308363),
     (4127523,5951477,7224440391), (4128789,5953389,7250375736), (4130115,5955169,8203533197),
     (4131349,5956840,5135051540), (4132509,5958444,6881565884), (4133621,5959961,4990754112),
     (4134673,5961367,7926497482), (4135649,5962686,6759992478)]
    (by decide +kernel) batch2304

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2328 :
    let b : ℕ × ℕ × ℕ := (4147313,5979304,7576713215)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4136563,5963851,6451618219) (4147313,5979304,7576713215)
    [(4137371,5965104,5884843812), (4138241,5966247,5813639296), (4139033,5967522,5358039064),
     (4139919,5968841,4867349397), (4140833,5970072,4717904938), (4141687,5971391,4395414695),
     (4142601,5972665,8502738220), (4143485,5974006,8034414148), (4144415,5975523,6981950339),
     (4145467,5976842,6864033586), (4146383,5978183,6765073419)]
    (by decide +kernel) batch2316

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2340 :
    let b : ℕ × ℕ × ℕ := (4159177,5996761,6167128512)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4147313,5979304,7576713215) (4159177,5996761,6167128512)
    [(4148091,5980557,8018117821), (4148959,5981920,8126514254), (4149905,5983261,8434979151),
     (4150835,5984778,8152650300), (4151887,5986251,8178917417), (4152909,5987659,4300945376),
     (4153885,5989088,4548902434), (4154877,5990451,5030721543), (4155823,5992034,5139717906),
     (4156921,5993661,5248618787), (4158049,5995288,5469643556)]
    (by decide +kernel) batch2328

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2352 :
    let b : ℕ × ℕ × ℕ := (4174795,6019653,6723243497)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4159177,5996761,6167128512) (4174795,6019653,6723243497)
    [(4160199,5998344,6786747828), (4161297,5999993,7429640428), (4162441,6001972,7388348336),
     (4163813,6004039,7330456214), (4165247,6006084,7557792585), (4166665,6008349,7518247713),
     (4168237,6010394,8280765082), (4169655,6012330,4857174624), (4170997,6014177,5999027313),
     (4172279,6016024,7610702933), (4173559,6017806,5032251248)]
    (by decide +kernel) batch2340

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2364 :
    let b : ℕ × ℕ × ℕ := (4189717,6041473,6356502452)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4174795,6019653,6723243497) (4189717,6041473,6356502452)
    [(4176077,6021413,4690856625), (4177297,6022952,6979958444), (4178365,6024514,5278095810),
     (4179449,6026295,7834803132), (4180685,6027967,6047932982), (4181843,6029639,4773792297),
     (4183003,6031464,7537461823), (4184269,6033334,6068269765), (4185567,6035270,4981268277),
     (4186909,6037271,8350906445), (4188297,6039317,7196258128)]
    (by decide +kernel) batch2352

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2376 :
    let b : ℕ × ℕ × ℕ := (4207921,6067897,5837241911)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4189717,6041473,6356502452) (4207921,6067897,5837241911)
    [(4191211,6043761,5776052515), (4192799,6046115,5450083106), (4194431,6048271,5366503797),
     (4195927,6050471,5477469452), (4197453,6052627,5789980514), (4198949,6054651,6306034370),
     (4200353,6056763,7134157794), (4201817,6058875,8328923368), (4203283,6061098,5078199616),
     (4204825,6063254,6381601027), (4206319,6065564,8461853144)]
    (by decide +kernel) batch2364

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2388 :
    let b : ℕ × ℕ × ℕ := (4227079,6095495,5780884108)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4207921,6067897,5837241911) (4227079,6095495,5780884108)
    [(4209541,6070185,8340759652), (4211127,6072584,6322015075), (4212791,6075049,5063163465),
     (4214501,6077271,8058409600), (4216041,6079516,6698831142), (4217599,6081651,5631693785),
     (4219081,6083896,5041895317), (4220637,6085987,4496164574), (4222087,6088408,4560691509),
     (4223767,6090807,4793738893), (4225431,6093184,5215875163)]
    (by decide +kernel) batch2376

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2400 :
    let b : ℕ × ℕ × ℕ := (4243891,6119358,7157371257)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4227079,6095495,5780884108) (4243891,6119358,7157371257)
    [(4228683,6097718,6467428009), (4230225,6099963,7575566803), (4231781,6102099,4416465492),
     (4233263,6104146,5134482351), (4234683,6106413,6767009295), (4236255,6108504,8559209475),
     (4237705,6110310,4913926392), (4238959,6111961,5372120405), (4240103,6113634,6068898668),
     (4241265,6115505,7730099451), (4242561,6117421,5160455999)]
    (by decide +kernel) batch2388

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2412 :
    let b : ℕ × ℕ × ℕ := (4260247,6143029,8305630688)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4243891,6119358,7157371257) (4260247,6143029,8305630688)
    [(4245235,6121340,5224609391), (4246609,6123123,7037410343), (4247845,6124885,4800987443),
     (4249067,6126602,6532873528), (4250259,6128562,5249746310), (4251619,6130522,4329156429),
     (4252977,6132591,7869073160), (4254413,6134837,8249849769), (4255971,6136951,8230470048),
     (4257437,6138999,8124038652), (4258857,6141003,8029608287)]
    (by decide +kernel) batch2400

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2424 :
    let b : ℕ × ℕ × ℕ := (4276549,6166244,6328384604)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4260247,6143029,8305630688) (4276549,6166244,6328384604)
    [(4261653,6145078,4496147495), (4263075,6147082,4862972191), (4264465,6149086,5416341791),
     (4265855,6151266,7105578689), (4267367,6153138,7593503748), (4268665,6155055,4323462975),
     (4269995,6156817,4467164070), (4271217,6158667,5080047620), (4272499,6160539,6023415016),
     (4273799,6162389,7195384794), (4275081,6164504,5535300311)]
    (by decide +kernel) batch2412

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2436 :
    let b : ℕ × ℕ × ℕ := (4289965,6185146,6155708316)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4276549,6166244,6328384604) (4289965,6185146,6155708316)
    [(4277755,6167918,6993014478), (4278917,6169570,7738768173), (4280063,6171421,5241242621),
     (4281347,6173117,6299185668), (4282523,6174946,4379596198), (4283791,6176642,5502221509),
     (4284967,6178096,5592051056), (4285977,6179638,6298393004), (4287045,6181026,6195000613),
     (4288009,6182546,7059251299), (4289063,6183846,6545807172)]
    (by decide +kernel) batch2424

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2448 :
    let b : ℕ × ℕ × ℕ := (4299883,6199358,6452829442)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4289965,6185146,6155708316) (4299883,6199358,6452829442)
    [(4290867,6186314,5110547060), (4291677,6187526,4489476409), (4292517,6188826,4374254139),
     (4293419,6190148,4410216432), (4294335,6191293,7465900789), (4295129,6192527,7022572752),
     (4295985,6193739,6521262793), (4296827,6194863,5561359199), (4297607,6195899,4342647667),
     (4298325,6196912,6672640062), (4299027,6198146,6607322671)]
    (by decide +kernel) batch2436

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2460 :
    let b : ℕ × ℕ × ℕ := (4311057,6215446,4646369509)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4299883,6199358,6452829442) (4311057,6215446,4646369509)
    [(4300723,6200658,7034095100), (4301625,6202002,8161521120), (4302557,6203303,4562334329),
     (4303461,6204757,6177940688), (4304469,6206344,4949014686), (4305569,6207710,6222972516),
     (4306517,6208900,6435605610), (4307343,6210266,8321952476), (4308289,6211567,5025584392),
     (4309193,6212955,6849109638), (4310155,6214255,8485801860)]
    (by decide +kernel) batch2448

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2472 :
    let b : ℕ × ℕ × ℕ := (4322279,6231602,6036276564)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4311057,6215446,4646369509) (4322279,6231602,6036276564)
    [(4311883,6216658,5284788618), (4312723,6218024,7380773474), (4313671,6219545,6348769125),
     (4314725,6220868,4303794642), (4315643,6222058,4991330115), (4316469,6223248,5851089437),
     (4317295,6224526,7776918488), (4318181,6226003,6787492321), (4319205,6227480,6010979007),
     (4320229,6228935,5248197202), (4321239,6230434,4941567844)]
    (by decide +kernel) batch2460

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2484 :
    let b : ℕ × ℕ × ℕ := (4331911,6245468,7343005444)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4322279,6231602,6036276564) (4331911,6245468,7343005444)
    [(4323089,6232660,6414104539), (4323823,6233762,7307333504), (4324587,6234776,7431315117),
     (4325291,6235680,6534110246), (4325917,6236716,6953930632), (4326637,6237863,4352952559),
     (4327431,6239185,7055242719), (4328349,6240420,5103383201), (4329205,6241831,4810264611),
     (4330183,6243109,7589683688), (4331071,6244322,5509099393)]
    (by decide +kernel) batch2472

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2496 :
    let b : ℕ × ℕ × ℕ := (4341975,6260130,7770345600)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4331911,6245468,7343005444) (4341975,6260130,7770345600)
    [(4332707,6246769,6198057797), (4333609,6248070,5290037437), (4334511,6249260,7765558117),
     (4335337,6250319,4727213396), (4336071,6251245,4754980578), (4336713,6252259,5502991494),
     (4337417,6253604,5297901696), (4338349,6254861,4509528317), (4339221,6256117,7771642234),
     (4340093,6257462,7761775895), (4341025,6258829,8126403654)]
    (by decide +kernel) batch2484

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2508 :
    let b : ℕ × ℕ × ℕ := (4351029,6272898,6687994484)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4341975,6260130,7770345600) (4351029,6272898,6687994484)
    [(4342877,6261321,6325974892), (4343703,6262556,5584534044), (4344559,6263769,4812145771),
     (4345401,6264893,7280149844), (4346181,6265908,4652408892), (4346885,6266878,5582319388),
     (4347557,6267848,6745192439), (4348229,6268885,4571021248), (4348949,6269943,6472724321),
     (4349683,6270913,7988152431), (4350355,6271884,4964968816)]
    (by decide +kernel) batch2496

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2520 :
    let b : ℕ × ℕ × ℕ := (4358555,6283484,6691214914)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4351029,6272898,6687994484) (4358555,6283484,6691214914)
    [(4351733,6273891,4373719812), (4352421,6274706,8574045266), (4352987,6275567,4550248154),
     (4353583,6276559,6068971942), (4354271,6277551,8145360503), (4354959,6278522,5301821790),
     (4355633,6279404,5981300921), (4356245,6280308,7048079696), (4356873,6281168,7742419775),
     (4357469,6281940,7340959419), (4358005,6282734,7264362234)]
    (by decide +kernel) batch2508

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2532 :
    let b : ℕ × ℕ × ℕ := (4364323,6291799,7993566223)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4358555,6283484,6691214914) (4364323,6291799,7993566223)
    [(4359075,6284190,5729314565), (4359565,6284874,4737663236), (4360039,6285579,8173182782),
     (4360529,6286241,6544979170), (4360987,6286859,4864781438), (4361417,6287454,6975729844),
     (4361829,6288138,5863539922), (4362303,6288733,8453804845), (4362717,6289461,7736368595),
     (4363221,6290189,7103745677), (4363725,6291049,8299064223)]
    (by decide +kernel) batch2520

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2544 :
    let b : ℕ × ℕ × ℕ := (4369677,6299476,4797048769)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4364323,6291799,7993566223) (4369677,6299476,4797048769)
    [(4364843,6292483,6863507467), (4365317,6293233,6664840873), (4365837,6293851,5109791901),
     (4366265,6294380,6693310109), (4366633,6294887,8439577615), (4366985,6295615,7977528105),
     (4367489,6296233,6181969818), (4367919,6296740,7847174426), (4368269,6297314,5637683380),
     (4368667,6298064,5620462600), (4369189,6298770,5182942716)]
    (by decide +kernel) batch2532

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2556 :
    let b : ℕ × ℕ × ℕ := (4376503,6309535,6574678088)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4369677,6299476,4797048769) (4376503,6309535,6574678088)
    [(4370167,6300159,8555103970), (4370641,6300711,5981153041), (4371025,6301262,8381330258),
     (4371407,6301946,7540741298), (4371881,6302520,5532784294), (4372279,6303248,5443468066),
     (4372783,6304108,6897078516), (4373381,6305211,6950979289), (4374145,6306380,8002660957),
     (4374957,6307550,4652049128), (4375767,6308609,4423873710)]
    (by decide +kernel) batch2544

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2568 :
    let b : ℕ × ℕ × ℕ := (4383847,6320302,4781077521)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4376503,6309535,6574678088) (4383847,6320302,4781077521)
    [(4377145,6310462,4917689523), (4377787,6311344,6796728371), (4378399,6312205,4525197696),
     (4378997,6312844,7878750636), (4379439,6313550,7833073743), (4379929,6314367,4850179539),
     (4380497,6315382,4456926442), (4381201,6316308,6931957581), (4381843,6317169,4757954087),
     (4382439,6318184,4462032562), (4383143,6319198,8423696227)]
    (by decide +kernel) batch2556

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2580 :
    let b : ℕ × ℕ × ℕ := (4392065,6332040,7504040098)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4383847,6320302,4781077521) (4392065,6332040,7504040098)
    [(4384613,6321427,5720031080), (4385393,6322596,7548021594), (4386205,6323589,7035241625),
     (4386893,6324626,7228576657), (4387613,6325663,7481450186), (4388331,6326612,6512653123),
     (4388989,6327406,8313994610), (4389541,6328267,6114502103), (4390137,6329238,5674293944),
     (4390811,6330187,5064008289), (4391469,6331047,7572305122)]
    (by decide +kernel) batch2568

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2592 :
    let b : ℕ × ℕ × ℕ := (4398511,6341000,5018515911)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4392065,6332040,7504040098) (4398511,6341000,5018515911)
    [(4392755,6333033,7483680240), (4393443,6333916,5962287207), (4394055,6334732,8314544245),
     (4394621,6335505,5307610235), (4395157,6336167,5388608589), (4395617,6336807,5237977864),
     (4396061,6337491,5609645350), (4396535,6338219,6622547533), (4397041,6338992,4310007398),
     (4397577,6339676,4662764961), (4398051,6340338,4830471023)]
    (by decide +kernel) batch2580

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2604 :
    let b : ℕ × ℕ × ℕ := (4403071,6347576,7976079960)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4398511,6341000,5018515911) (4403071,6347576,7976079960)
    [(4398969,6341551,8246943431), (4399351,6342081,6475619825), (4399719,6342611,5095680143),
     (4400087,6343185,4420612035), (4400485,6343802,8461656806), (4400913,6344354,7029282367),
     (4401295,6344862,5316341976), (4401649,6345303,6971194185), (4401955,6345767,4804589658),
     (4402275,6346318,8048017893), (4402659,6346914,7440260070)]
    (by decide +kernel) batch2592

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2616 :
    let b : ℕ × ℕ × ℕ := (4408031,6354440,8211500727)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4403071,6347576,7976079960) (4408031,6354440,8211500727)
    [(4403531,6348150,7058997555), (4403929,6348768,6904700003), (4404357,6349342,6141955283),
     (4404755,6349938,5752348327), (4405169,6350644,6899981383), (4405659,6351328,7905698277),
     (4406133,6351880,6763460708), (4406515,6352476,6403756986), (4406929,6353050,5784149386),
     (4407327,6353580,4743720858), (4407695,6354065,7059730100)]
    (by decide +kernel) batch2604

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2628 :
    let b : ℕ × ℕ × ℕ := (4411139,6359076,4613039918)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4408031,6354440,8211500727) (4411139,6359076,4613039918)
    [(4408291,6354794,4548903096), (4408537,6355125,4799392049), (4408767,6355478,5327146035),
     (4409011,6355897,6873744074), (4409303,6356294,8447794324), (4409577,6356648,4702069225),
     (4409823,6356979,4983395695), (4410053,6357288,5027061996), (4410267,6357707,6521670244),
     (4410557,6358126,8470495063), (4410849,6358546,5508022772)]
    (by decide +kernel) batch2616

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2640 :
    let b : ℕ × ℕ × ℕ := (4415519,6365499,5967194202)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4411139,6359076,4613039918) (4415519,6365499,5967194202)
    [(4411507,6359539,6654960208), (4411829,6360025,5056114011), (4412165,6360378,5680649874),
     (4412411,6360775,7070740004), (4412685,6361173,4404635626), (4412961,6361526,4963265842),
     (4413207,6362122,4897061505), (4413621,6362806,5935661888), (4414095,6363534,7992391695),
     (4414599,6364263,5398554103), (4415105,6364859,5382846783)]
    (by decide +kernel) batch2628

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2652 :
    let b : ℕ × ℕ × ℕ := (4421551,6374351,6517944461)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4415519,6365499,5967194202) (4421551,6374351,6517944461)
    [(4415963,6366117,6300173561), (4416391,6366779,7393612404), (4416851,6367419,8265609489),
     (4417295,6368104,5139508111), (4417769,6368832,7111930646), (4418275,6369627,5773853016),
     (4418825,6370377,8483461185), (4419345,6371106,5938655108), (4419851,6371945,5419907278),
     (4420433,6372717,8491010914), (4420969,6373556,7822047570)]
    (by decide +kernel) batch2640

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2664 :
    let b : ℕ × ℕ × ℕ := (4431351,6389121,6416504004)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4421551,6374351,6517944461) (4431351,6389121,6416504004)
    [(4422103,6375367,4626447644), (4422807,6376382,6611685722), (4423511,6377486,5885560230),
     (4424277,6378568,5010088003), (4425027,6379760,5617525507), (4425855,6380974,6714156415),
     (4426697,6382166,7676873816), (4427523,6383403,4940413615), (4428381,6384794,4697859809),
     (4429345,6386162,8569950913), (4430295,6387686,5804052585)]
    (by decide +kernel) batch2652

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2676 :
    let b : ℕ × ℕ × ℕ := (4443589,6407360,7354629100)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4431351,6389121,6416504004) (4443589,6407360,7354629100)
    [(4432347,6390534,6812685582), (4433327,6391903,6571008610), (4434277,6393250,6075408054),
     (4435211,6394509,4553291319), (4436085,6395789,7302622696), (4436973,6397136,7010070060),
     (4437907,6398549,8070573013), (4438887,6400095,6608249845), (4439959,6401729,6907302933),
     (4441093,6403407,8238119251), (4442257,6405329,4706449103)]
    (by decide +kernel) batch2664

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2688 :
    let b : ℕ × ℕ × ℕ := (4460133,6431257,7543991837)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4443589,6407360,7354629100) (4460133,6431257,7543991837)
    [(4444997,6409259,8352220865), (4446315,6411159,4865828565), (4447633,6413014,5171363942),
     (4448919,6414803,4718891390), (4450161,6416834,8450156869), (4451569,6418933,4648243396),
     (4453025,6420876,6939141513), (4454373,6422974,8106809509), (4455829,6425073,4877869700),
     (4457285,6427061,4472528192), (4458663,6429181,6079056771)]
    (by decide +kernel) batch2676

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2700 :
    let b : ℕ × ℕ × ℕ := (4477877,6457038,6621476900)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4460133,6431257,7543991837) (4477877,6457038,6621476900)
    [(4461573,6433356,5127993565), (4463029,6435631,5904941295), (4464607,6437641,6668786646),
     (4466001,6439696,4397709475), (4467427,6441860,8187371566), (4468927,6444136,5401434932),
     (4470507,6446389,6931341739), (4472069,6448444,5179018875), (4473495,6450543,4539953208),
     (4474951,6452641,8208787895), (4476405,6454762,8168694841)]
    (by decide +kernel) batch2688

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2712 :
    let b : ℕ × ℕ × ℕ := (4498461,6486980,8436072347)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4477877,6457038,6621476900) (4498461,6486980,8436072347)
    [(4479455,6459248,4564903082), (4480989,6461413,5715557138), (4482491,6463534,6470182668),
     (4483961,6465744,4939669290), (4485495,6468196,8144251116), (4487195,6470870,6844293683),
     (4489049,6473699,4851167100), (4491011,6476395,4824589380), (4492881,6479113,5414436713),
     (4494767,6481787,5582625937), (4496621,6484439,5639462522)]
    (by decide +kernel) batch2700

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2724 :
    let b : ℕ × ℕ × ℕ := (4518669,6515760,6809942241)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4498461,6486980,8436072347) (4518669,6515760,6809942241)
    [(4500223,6489434,4989344773), (4501927,6491865,5732237494), (4503613,6494429,5260292782),
     (4505391,6497147,8319437094), (4507275,6499822,5984115558), (4509131,6502342,5464704268),
     (4510879,6504685,5847687507), (4512505,6506962,5225584668), (4514083,6509150,7235695970),
     (4515601,6511339,5177762377), (4517119,6513572,4444215468)]
    (by decide +kernel) batch2712

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2736 :
    let b : ℕ × ℕ × ℕ := (4535385,6539462,7109937169)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4518669,6515760,6809942241) (4535385,6539462,7109937169)
    [(4520187,6518015,6753132770), (4521751,6520138,4417966692), (4523223,6522194,4758755141),
     (4524649,6524051,5347095673), (4525937,6525930,6648027173), (4527241,6527920,6202150278),
     (4528621,6529910,5943822629), (4530001,6531944,6825919592), (4531411,6533956,7466088317),
     (4532807,6535814,4882454879), (4534097,6537671,6543942959)]
    (by decide +kernel) batch2724

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2748 :
    let b : ℕ × ℕ × ℕ := (4549435,6559410,5976289120)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4535385,6539462,7109937169) (4549435,6559410,5976289120)
    [(4536627,6541187,6249360281), (4537823,6542846,4429768546), (4538973,6544394,4319022220),
     (4540047,6545986,5017157306), (4541151,6547733,5165873375), (4542363,6549369,7289475894),
     (4543499,6550962,4468680515), (4544603,6552620,7093349189), (4545753,6554345,7301943221),
     (4546949,6556159,5290183097), (4548207,6557928,6664100587)]
    (by decide +kernel) batch2736

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2760 :
    let b : ℕ × ℕ × ℕ := (4563365,6579959,5917414015)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4549435,6559410,5976289120) (4563365,6579959,5917414015)
    [(4550463,6561002,8190434635), (4551567,6562506,8234970566), (4552611,6564077,5380007914),
     (4553699,6565802,6348046580), (4554897,6567682,6792445867), (4556201,6569607,4385355766),
     (4557535,6571509,5347068902), (4558855,6573212,6326905792), (4560037,6574849,5952097691),
     (4561171,6576353,6907674691), (4562215,6578012,7327294542)]
    (by decide +kernel) batch2748

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2772 :
    let b : ℕ × ℕ × ℕ := (4579385,6603079,5116219986)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4563365,6579959,5917414015) (4579385,6603079,5116219986)
    [(4564715,6581972,6305763523), (4566113,6583963,6343649480), (4567493,6585998,7777741926),
     (4568905,6588211,4854468854), (4570439,6590202,5304700152), (4571821,6592016,5991063424),
     (4573079,6593720,4503664526), (4574261,6595512,4891115388), (4575503,6597282,4974766960),
     (4576731,6599207,4759004529), (4578067,6601109,8548114510)]
    (by decide +kernel) batch2760

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2784 :
    let b : ℕ × ℕ × ℕ := (4595763,6626735,5963492704)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4579385,6603079,5116219986) (4595763,6626735,5963492704)
    [(4580753,6605070,6864073593), (4582133,6606951,6084088612), (4583439,6608898,7211224736),
     (4584789,6610956,6836743136), (4586215,6612970,5578608460), (4587613,6615006,5126083171),
     (4589025,6616820,7888545638), (4590283,6618679,7443391145), (4591573,6620671,6184334389),
     (4592955,6622685,5769367107), (4594351,6624721,6056534757)]
    (by decide +kernel) batch2772

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2796 :
    let b : ℕ × ℕ × ℕ := (4612497,6651149,7765899699)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4595763,6626735,5963492704) (4612497,6651149,7765899699)
    [(4597161,6628860,4774564594), (4598635,6631007,4322791260), (4600123,6632954,7049507763),
     (4601475,6634791,7426147256), (4602749,6636651,4399352053), (4604039,6638554,6425109375),
     (4605359,6640436,4381262021), (4606663,6642295,5573677775), (4607953,6644331,7699211133),
     (4609365,6646567,6380815844), (4610917,6648847,6599887515)]
    (by decide +kernel) batch2784

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2808 :
    let b : ℕ × ℕ × ℕ := (4630311,6676677,4867571837)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4612497,6651149,7765899699) (4630311,6676677,4867571837)
    [(4614095,6653407,7823140094), (4615661,6655555,5064894206), (4617151,6657503,5719877647),
     (4618501,6659628,7160531144), (4619975,6661886,8224093276), (4621541,6664167,5385100377),
     (4623125,6666159,8268841652), (4624505,6668174,7189858097), (4625903,6670433,4707154652),
     (4627471,6672536,6412045027), (4628929,6674529,5515943771)]
    (by decide +kernel) batch2796

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2820 :
    let b : ℕ × ℕ × ℕ := (4647053,6700549,7481244915)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4630311,6676677,4867571837) (4647053,6700549,7481244915)
    [(4631801,6678802,8013313675), (4633275,6680773,6791769601), (4634643,6682766,6528468440),
     (4636025,6684870,5318167443), (4637485,6686951,8069204546), (4638927,6688944,8424282787),
     (4640309,6691093,4582250430), (4641801,6693196,8383553331), (4643259,6695123,7024107854),
     (4644595,6696939,7253718409), (4645855,6698667,5096317096)]
    (by decide +kernel) batch2808

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2832 :
    let b : ℕ × ℕ × ℕ := (4661311,6720684,5014793539)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4647053,6700549,7481244915) (4661311,6720684,5014793539)
    [(4648359,6702631,7071778391), (4649803,6704780,4690451948), (4651295,6706795,6901558806),
     (4652691,6708545,6015983672), (4653905,6710273,4836499428), (4655105,6712000,7933017180),
     (4656301,6713595,7105560009), (4657409,6715013,5614563791), (4658391,6716386,7291002336),
     (4659345,6717804,5916789763), (4660327,6719222,4870481202)]
    (by decide +kernel) batch2820

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2844 :
    let b : ℕ × ℕ × ℕ := (4673973,6739138,7105830909)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4661311,6720684,5014793539) (4673973,6739138,7105830909)
    [(4662325,6722168,5821196879), (4663355,6723608,5546642867), (4664353,6725181,5066433219),
     (4665445,6726665,6142126877), (4666473,6728127,6801938293), (4667487,6729501,4986704264),
     (4668441,6730985,6321860010), (4669471,6732691,5934634334), (4670653,6734198,4314989165),
     (4671699,6735793,4903967303), (4672805,6737477,4363614662)]
    (by decide +kernel) batch2832

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2856 :
    let b : ℕ × ℕ × ℕ := (4690711,6763779,5204940668)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4673973,6739138,7105830909) (4690711,6763779,5204940668)
    [(4675125,6740733,8510759146), (4676231,6742639,5932027353), (4677553,6744500,6808121177),
     (4678845,6746184,6677839382), (4680013,6748201,4313200032), (4681411,6750150,8225668678),
     (4682763,6752211,6966141581), (4684193,6754449,7331806234), (4685745,6756643,6399207952),
     (4687267,6759125,6092918872), (4688989,6761607,6027122585)]
    (by decide +kernel) batch2844

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2868 :
    let b : ℕ × ℕ × ℕ := (4709543,6790996,8454427929)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4690711,6763779,5204940668) (4709543,6790996,8454427929)
    [(4692217,6765862,5939787824), (4693661,6767879,4985769543), (4695061,6769962,6033777983),
     (4696505,6772289,6503317368), (4698119,6774794,4486960557), (4699857,6776988,5248376960),
     (4701379,6779492,7841230258), (4703115,6781864,6137510050), (4704761,6784302,7039647372),
     (4706453,6786630,4720997018), (4708067,6788758,4659258240)]
    (by decide +kernel) batch2856

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2880 :
    let b : ℕ × ℕ × ℕ := (4727903,6817534,5824745628)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4709543,6790996,8454427929) (4727903,6817534,5824745628)
    [(4711095,6793147,4983016818), (4712587,6795319,6812445429), (4714093,6797314,7549930195),
     (4715477,6799420,7723322108), (4716939,6801571,5139154745), (4718431,6803810,5633826243),
     (4719983,6806116,4546973035), (4721583,6808443,8553896663), (4723197,6810794,4692172424),
     (4724827,6812900,5784393396), (4726289,6815228,6051989448)]
    (by decide +kernel) batch2868

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2892 :
    let b : ℕ × ℕ × ℕ := (4748283,6847028,5372801303)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4727903,6817534,5824745628) (4748283,6847028,5372801303)
    [(4729503,6819596,6197186572), (4730933,6821813,7884827649), (4732471,6824186,6018519283),
     (4734117,6826803,4501176882), (4735931,6829397,6227382585), (4737731,6832147,5280516784),
     (4739639,6834719,7068384740), (4741423,6837114,7445616951), (4743083,6839709,6155992767),
     (4744883,6842171,5069471603), (4746591,6844610,7698560328)]
    (by decide +kernel) batch2880

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2904 :
    let b : ℕ × ℕ × ℕ := (4766283,6872759,4740006598)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4748283,6847028,5372801303) (4766283,6872759,4740006598)
    [(4749959,6849312,7390920747), (4751545,6851552,8207696327), (4753097,6853637,7867867549),
     (4754545,6855611,8313339523), (4755913,6857763,6149132522), (4757405,6859759,7768753655),
     (4758791,6861822,7360410762), (4760221,6864063,4926732601), (4761775,6866370,4981915807),
     (4763375,6868566,5526900454), (4764899,6870562,8045230249)]
    (by decide +kernel) batch2892

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2916 :
    let b : ℕ × ℕ × ℕ := (4782997,6896743,5203594852)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4766283,6872759,4740006598) (4782997,6896743,5203594852)
    [(4767807,6874999,7442408547), (4769361,6877329,5045049499), (4770977,6879569,8467002745),
     (4772531,6881566,7113717635), (4773917,6883363,7681931429), (4775163,6885316,5251844523),
     (4776517,6887246,6445589632), (4777855,6889154,7124624022), (4779179,6891018,6213582367),
     (4780473,6892793,6582419298), (4781703,6894657,6004430716)]
    (by decide +kernel) batch2904

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2928 :
    let b : ℕ × ℕ × ℕ := (4797449,6917115,5094896557)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4782997,6896743,5203594852) (4797449,6917115,5094896557)
    [(4784443,6898651,6470641206), (4785767,6900493,5559185998), (4787045,6902312,8556814010),
     (4788305,6904110,5892330266), (4789553,6905952,5402493072), (4790831,6907661,4561918437),
     (4792017,6909325,6031215975), (4793171,6910901,4761455843), (4794263,6912432,5854309924),
     (4795325,6913941,6390954836), (4796373,6915495,4630416602)]
    (by decide +kernel) batch2916

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2940 :
    let b : ℕ × ℕ × ℕ := (4812291,6938667,6524322965)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4797449,6917115,5094896557) (4812291,6938667,6524322965)
    [(4798573,6918691,4356163926), (4799667,6920266,7572158416), (4800759,6921864,7653502820),
     (4801867,6923529,5899167354), (4803023,6925238,6068797324), (4804207,6927236,4635853190),
     (4805593,6929189,5527984817), (4806949,6931253,6684480578), (4808379,6933273,6317152517),
     (4809781,6935160,5397745484), (4811089,6936891,7243036725)]
    (by decide +kernel) batch2928

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2952 :
    let b : ℕ × ℕ × ℕ := (4827427,6960179,8040557780)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4812291,6938667,6524322965) (4827427,6960179,8040557780)
    [(4813523,6940399,4553035966), (4814723,6942152,7433449687), (4815939,6943817,7134100426),
     (4817095,6945593,6962964024), (4818327,6947480,6931006693), (4819635,6949345,6139469419),
     (4820929,6951188,4836578452), (4822207,6953186,5174011974), (4823593,6955139,8573356447),
     (4824947,6957049,5505401748), (4826273,6958714,6198844823)]
    (by decide +kernel) batch2940

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2964 :
    let b : ℕ × ℕ × ℕ := (4841457,6980963,7005759171)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4827427,6960179,8040557780) (4841457,6980963,7005759171)
    [(4828443,6961800,7082527792), (4829567,6963465,8411236991), (4830723,6964975,7568884411),
     (4831771,6966285,7749812279), (4832679,6967817,8269021811), (4833741,6969261,5071766797),
     (4834743,6970771,4834391438), (4835791,6972503,4845602078), (4836991,6974501,6823440847),
     (4838377,6976766,6826481853), (4839949,6978942,7950555731)]
    (by decide +kernel) batch2952

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2976 :
    let b : ℕ × ℕ × ℕ := (4857201,7003395,4765839090)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4841457,6980963,7005759171) (4857201,7003395,4765839090)
    [(4842859,6982940,4758888158), (4844231,6984761,4843115377), (4845495,6986537,7554759336),
     (4846727,6988247,7800753409), (4847913,6990046,7327033029), (4849159,6991934,6267953623),
     (4850469,6993866,7333751263), (4851809,6995821,5080852687), (4853165,6997886,7473032187),
     (4854597,6999796,8126791398), (4855923,7001640,5831536837)]
    (by decide +kernel) batch2964

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch2988 :
    let b : ℕ × ℕ × ℕ := (4873473,7027297,6202404687)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4857201,7003395,4765839090) (4873473,7027297,6202404687)
    [(4858419,7005149,7949075200), (4859635,7007015,7057651733), (4860929,7008948,4982460216),
     (4862271,7010836,5361142392), (4863581,7012546,7232734862), (4864767,7014346,4492622732),
     (4866015,7016278,6948526837), (4867355,7018477,8190215389), (4868881,7020743,7772114570),
     (4870451,7022898,7218326129), (4871947,7025098,4663403458)]
    (by decide +kernel) batch2976

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3000 :
    let b : ℕ × ℕ × ℕ := (4890717,7052516,5063559299)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4873473,7027297,6202404687) (4890717,7052516,5063559299)
    [(4874997,7029252,6521961726), (4876353,7031118,7703945297), (4877649,7033096,4954245637),
     (4879021,7034940,5274761016), (4880299,7036939,8291390647), (4881685,7039050,7125855350),
     (4883151,7041183,7322671823), (4884629,7043294,6659875168), (4886093,7045472,4921019580),
     (4887605,7047649,7490880531), (4889115,7049960,7365928573)]
    (by decide +kernel) batch2988

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3012 :
    let b : ℕ × ℕ × ℕ := (4914485,7087031,7215254599)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4890717,7052516,5063559299) (4914485,7087031,7215254599)
    [(4892491,7055071,7230814588), (4894263,7057782,7928706256), (4896143,7060605,4926372427),
     (4898101,7063605,5556425989), (4900149,7066650,4521296291), (4902197,7069783,7239155989),
     (4904245,7072539,6926340674), (4906293,7075406,7645326703), (4908341,7078585,5009682799),
     (4910389,7081408,4485764381), (4912437,7084253,4969087366)]
    (by decide +kernel) batch3000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3024 :
    let b : ℕ × ℕ × ℕ := (4938201,7121269,4725132099)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4914485,7087031,7215254599) (4938201,7121269,4725132099)
    [(4916431,7090010,5741855626), (4918479,7092522,5476946626), (4920239,7095212,4876474846),
     (4922105,7098102,4783982423), (4924109,7101058,7993981233), (4926157,7103926,7419861179),
     (4928149,7106794,7258260614), (4930139,7109685,4396559963), (4932143,7112597,6603801535),
     (4934163,7115465,7557984212), (4936153,7118423,4370270124)]
    (by decide +kernel) batch3012

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3036 :
    let b : ℕ × ℕ × ℕ := (4962513,7156673,7359684249)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4938201,7121269,4725132099) (4962513,7156673,7359684249)
    [(4940179,7124137,6325372988), (4942167,7127028,5257621115), (4944173,7129896,7830089213),
     (4946163,7133099,4535124953), (4948211,7135812,4711858939), (4950259,7138725,5715350360),
     (4952287,7141794,5845349474), (4954335,7144885,7480295425), (4956383,7147799,5343096048),
     (4958431,7150868,6478594514), (4960479,7153470,7905309596)]
    (by decide +kernel) batch3024

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3048 :
    let b : ℕ × ℕ × ℕ := (4987089,7192823,7852539019)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4962513,7156673,7359684249) (4987089,7192823,7852539019)
    [(4964561,7159698,7552981728), (4966609,7162835,4763771838), (4968657,7165971,6380111245),
     (4970705,7168729,8100575499), (4972753,7171710,7424890820), (4974801,7174402,6266602645),
     (4976849,7177650,6222154458), (4978897,7180787,5565081429), (4980945,7183746,5341301018),
     (4982993,7186482,7760215933), (4985041,7189642,4917348016)]
    (by decide +kernel) batch3036

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3060 :
    let b : ℕ × ℕ × ℕ := (5011665,7227939,6404643348)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (4987089,7192823,7852539019) (5011665,7227939,6404643348)
    [(4989137,7195760,7898856150), (4991185,7198875,8410721700), (4993233,7201968,7964822155),
     (4995281,7204683,6575943226), (4997329,7207442,8092368201), (4999377,7210313,6310267774),
     (5001425,7213540,5396645901), (5003473,7216121,7566925333), (5005521,7219037,4904857188),
     (5007569,7222152,8277697844), (5009617,7224979,5885064392)]
    (by decide +kernel) batch3048

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3072 :
    let b : ℕ × ℕ × ℕ := (5036241,7263311,5462085326)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5011665,7227939,6404643348) (5036241,7263311,5462085326)
    [(5013713,7230699,5919128044), (5015761,7233771,4395647337), (5017809,7236597,7689222166),
     (5019857,7239580,6223115472), (5021905,7242719,4682304778), (5023953,7245301,5278786983),
     (5026001,7248595,7895842675), (5028049,7251667,8206558897), (5030097,7254561,8444532605),
     (5032145,7257634,4914418590), (5034193,7260372,6285580788)]
    (by decide +kernel) batch3060

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3084 :
    let b : ℕ × ℕ × ℕ := (5060817,7298761,4767609659)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5036241,7263311,5462085326) (5060817,7298761,4767609659)
    [(5038289,7266138,8029996789), (5040337,7269033,5380177861), (5042385,7272128,4975079884),
     (5044433,7275045,4453791368), (5046481,7277806,4616993414), (5048529,7280656,5277001319),
     (5050577,7283506,6357980824), (5052625,7286579,6476372440), (5054673,7289585,7976678500),
     (5056721,7292792,6968544006), (5058769,7295999,6456578860)]
    (by decide +kernel) batch3072

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3096 :
    let b : ℕ × ℕ × ℕ := (5085393,7334110,7132409692)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5060817,7298761,4767609659) (5085393,7334110,7132409692)
    [(5062865,7301589,6506397237), (5064913,7304484,8217208874), (5066961,7307402,6609858384),
     (5069009,7310275,7676709472), (5071057,7313394,4723142858), (5073105,7316200,6866161254),
     (5075153,7319252,5350156678), (5077201,7322148,4626775880), (5079249,7325244,5901435609),
     (5081297,7328051,5264934927), (5083345,7331125,6188975351)]
    (by decide +kernel) batch3084

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3108 :
    let b : ℕ × ℕ × ℕ := (5109969,7369226,4907343137)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5085393,7334110,7132409692) (5109969,7369226,4907343137)
    [(5087441,7337185,4686457291), (5089489,7340014,6209147594), (5091537,7342977,6920911016),
     (5093585,7346052,5372449340), (5095633,7348859,6832575549), (5097681,7351889,8033715568),
     (5099729,7354764,5077974218), (5101777,7357928,5390803488), (5103825,7360602,5191386331),
     (5105873,7363253,8583122022), (5107921,7366195,6027290029)]
    (by decide +kernel) batch3096

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3120 :
    let b : ℕ × ℕ × ℕ := (5134545,7404976,7124965589)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5109969,7369226,4907343137) (5134545,7404976,7124965589)
    [(5112017,7372145,6285143086), (5114065,7375154,4683070141), (5116113,7378051,5460590519),
     (5118161,7380993,5000413170), (5120209,7383823,7127859914), (5122257,7386944,4478069369),
     (5124305,7390198,4937083467), (5126353,7393140,5585214190), (5128401,7395926,6514364115),
     (5130449,7398690,6529343754), (5132497,7401811,5421036774)]
    (by decide +kernel) batch3108

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3132 :
    let b : ℕ × ℕ × ℕ := (5159121,7440225,6136690692)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5134545,7404976,7124965589) (5159121,7440225,6136690692)
    [(5136593,7407941,6409792349), (5138641,7410817,5408784271), (5140689,7413916,4585172230),
     (5142737,7416814,5250142519), (5144785,7419801,7168701309), (5146833,7422833,7766919672),
     (5148881,7425420,4726379710), (5150929,7428340,8172598163), (5152977,7431484,7272228853),
     (5155025,7434517,4898472693), (5157073,7437304,5753333672)]
    (by decide +kernel) batch3120

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3144 :
    let b : ℕ × ℕ × ℕ := (5183697,7475150,6504226423)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5159121,7440225,6136690692) (5183697,7475150,6504226423)
    [(5161169,7443191,5213743191), (5163217,7446157,4663254994), (5165265,7448877,7139208982),
     (5167313,7451866,4367819546), (5169361,7454832,4577432917), (5171409,7457954,5470730412),
     (5173457,7460875,8370621439), (5175505,7463864,6341933222), (5177553,7466518,6907142733),
     (5179601,7469440,6180298757), (5181649,7472384,7204310043)]
    (by decide +kernel) batch3132

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3156 :
    let b : ℕ × ℕ × ℕ := (5207259,7509818,6461343615)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5183697,7475150,6504226423) (5207259,7509818,6461343615)
    [(5185637,7478005,7184666594), (5187617,7480816,5443668573), (5189567,7483716,5077855902),
     (5191579,7486593,8047899798), (5193575,7489270,7845832566), (5195431,7491925,6447385647),
     (5197273,7494691,8069439911), (5199191,7497592,4790229761), (5201203,7500425,6270704467),
     (5203169,7503370,6317884417), (5205211,7506516,5829083093)]
    (by decide +kernel) batch3144

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3168 :
    let b : ℕ × ℕ × ℕ := (5231815,7545054,7495803501)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5207259,7509818,6461343615) (5231815,7545054,7495803501)
    [(5209307,7512429,4725179266), (5211355,7515151,5341678381), (5213383,7518364,5912745694),
     (5215431,7521421,6039434766), (5217479,7524277,7298710957), (5219527,7527134,4636607751),
     (5221575,7530236,4297041444), (5223623,7533092,6030605632), (5225671,7536194,6246170765),
     (5227719,7539006,6249075996), (5229767,7542019,5970751076)]
    (by decide +kernel) batch3156

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3180 :
    let b : ℕ × ℕ × ℕ := (5256391,7581038,5371117849)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5231815,7545054,7495803501) (5256391,7581038,5371117849)
    [(5233863,7547911,6773322085), (5235911,7550813,5005551148), (5237959,7553714,7794454761),
     (5240007,7556817,5892782778), (5242055,7559719,5068312211), (5244103,7563045,4990721850),
     (5246151,7565857,7789773419), (5248199,7568983,4587600287), (5250247,7572130,7139372959),
     (5252295,7575099,7768122365), (5254343,7578091,5567678360)]
    (by decide +kernel) batch3168

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3192 :
    let b : ℕ × ℕ × ℕ := (5280967,7616452,4815044321)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5256391,7581038,5371117849) (5280967,7616452,4815044321)
    [(5258439,7583695,4629610985), (5260487,7586642,4950231118), (5262535,7589656,5495834385),
     (5264583,7592759,7978215034), (5266631,7595707,4972213920), (5268679,7598498,5294818876),
     (5270727,7601579,7197014112), (5272775,7604683,6479203566), (5274823,7607742,7793347719),
     (5276871,7610601,5023514290), (5278919,7613392,6826911961)]
    (by decide +kernel) batch3180

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3204 :
    let b : ℕ × ℕ × ℕ := (5305543,7651943,7053492496)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5280967,7616452,4815044321) (5305543,7651943,7053492496)
    [(5283015,7619243,7218856813), (5285063,7621834,5675164751), (5287111,7624581,5891006027),
     (5289159,7627797,6503705839), (5291207,7630946,7570990802), (5293255,7633895,4589209512),
     (5295303,7636977,5924421173), (5297351,7639903,6300530513), (5299399,7642785,4415787091),
     (5301447,7645800,6630217217), (5303495,7648771,6550637038)]
    (by decide +kernel) batch3192

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3216 :
    let b : ℕ × ℕ × ℕ := (5330119,7686954,5263188847)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5305543,7651943,7053492496) (5330119,7686954,5263188847)
    [(5307591,7654892,6109762250), (5309639,7657662,6759205162), (5311687,7660321,4822742784),
     (5313735,7663337,4946394535), (5315783,7666286,5252798770), (5317831,7669257,7427949573),
     (5319879,7672318,7155957317), (5321927,7674977,6430638238), (5323975,7678038,6883171740),
     (5326023,7681166,7960256705), (5328071,7684138,7298489900)]
    (by decide +kernel) batch3204

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3228 :
    let b : ℕ × ℕ × ℕ := (5354695,7722511,6477461441)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5330119,7686954,5263188847) (5354695,7722511,6477461441)
    [(5332167,7690082,7144892189), (5334215,7693010,4714047803), (5336263,7696071,6924120599),
     (5338311,7698954,6243488801), (5340359,7701949,4944129854), (5342407,7704966,5247637083),
     (5344455,7708028,4758295770), (5346503,7711157,4714825371), (5348551,7713906,5067695238),
     (5350599,7716610,7025989357), (5352647,7719583,5936661592)]
    (by decide +kernel) batch3216

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3240 :
    let b : ℕ × ℕ × ℕ := (5379271,7758191,5261465150)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5354695,7722511,6477461441) (5379271,7758191,5261465150)
    [(5356743,7725640,8377354047), (5358791,7728457,5941627009), (5360839,7731542,5243272789),
     (5362887,7734448,5456148278), (5364935,7737220,5462011403), (5366983,7740148,8036704898),
     (5369031,7743122,5095964070), (5371079,7745894,5876470542), (5373127,7748756,4785979296),
     (5375175,7751886,5001113311), (5377223,7755217,6439546081)]
    (by decide +kernel) batch3228

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3252 :
    let b : ℕ × ℕ × ℕ := (5403847,7793389,5906029812)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5379271,7758191,5261465150) (5403847,7793389,5906029812)
    [(5381319,7760986,4935226137), (5383367,7764317,7535732983), (5385415,7767358,7570422473),
     (5387463,7770176,5261947402), (5389511,7773195,4565163343), (5391559,7776057,5767395387),
     (5393607,7778852,7180801364), (5395655,7781737,6423287286), (5397703,7784577,7284459274),
     (5399751,7787731,4642147068), (5401799,7790504,5430553069)]
    (by decide +kernel) batch3240

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3264 :
    let b : ℕ × ℕ × ℕ := (5428423,7828866,5822400464)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5403847,7793389,5906029812) (5428423,7828866,5822400464)
    [(5405895,7796229,8127588763), (5407943,7799271,7214694554), (5409991,7802157,4542227703),
     (5412039,7805266,4793418877), (5414087,7808062,4803001251), (5416135,7811171,5629474886),
     (5418183,7814034,6668865278), (5420231,7816942,6936392176), (5422279,7819895,6323426702),
     (5424327,7823005,4575177650), (5426375,7825980,5961744327)]
    (by decide +kernel) batch3252

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3276 :
    let b : ℕ × ℕ × ℕ := (5452999,7864331,5585560486)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5428423,7828866,5822400464) (5452999,7864331,5585560486)
    [(5430471,7832020,8263753945), (5432519,7834862,5306334354), (5434567,7837815,6518434031),
     (5436615,7840522,7784933830), (5438663,7843811,8103047442), (5440711,7846787,7502789202),
     (5442759,7849607,4716176145), (5444807,7852448,8089947592), (5446855,7855268,5584381152),
     (5448903,7858490,7001299893), (5450951,7861578,7711950115)]
    (by decide +kernel) batch3264

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3288 :
    let b : ℕ × ℕ × ℕ := (5477575,7899828,8437604561)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5452999,7864331,5585560486) (5477575,7899828,8437604561)
    [(5455047,7867218,5117030378), (5457095,7870373,7238636115), (5459143,7873439,7528749420),
     (5461191,7876461,4867045079), (5463239,7879594,6200402290), (5465287,7882414,6563406306),
     (5467335,7885212,5573748412), (5469383,7888144,6100038177), (5471431,7890897,6703457673),
     (5473479,7893941,7648194605), (5475527,7896829,5690159373)]
    (by decide +kernel) batch3276

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3300 :
    let b : ℕ × ℕ × ℕ := (5502151,7935135,5752423508)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5477575,7899828,8437604561) (5502151,7935135,5752423508)
    [(5479623,7902403,5259033792), (5481671,7905694,4358228900), (5483719,7908671,5749458579),
     (5485767,7911581,7133399478), (5487815,7914357,7401207973), (5489863,7917268,5046196741),
     (5491911,7920111,6448590259), (5493959,7923044,6350163477), (5496007,7926246,5240761230),
     (5498055,7929067,5891180999), (5500103,7932246,8260404364)]
    (by decide +kernel) batch3288

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3312 :
    let b : ℕ × ℕ × ℕ := (5526727,7969936,7814445295)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5502151,7935135,5752423508) (5526727,7969936,7814445295)
    [(5504199,7938158,5355629637), (5506247,7941181,5252205938), (5508295,7944226,7099803929),
     (5510343,7946936,5405939768), (5512391,7949847,6284704679), (5514439,7952691,6762507064),
     (5516487,7955670,4917719960), (5518535,7958671,4945849850), (5520583,7961201,8394662292),
     (5522631,7964225,6132038099), (5524679,7967114,7232515346)]
    (by decide +kernel) batch3300

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3324 :
    let b : ℕ × ℕ × ℕ := (5551123,8004949,7796061533)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5526727,7969936,7814445295) (5551123,8004949,7796061533)
    [(5528775,7972871,4404815148), (5530823,7975603,6925476593), (5532761,7978493,4940321089),
     (5534765,7981472,5589677202), (5536813,7984832,5788976251), (5538861,7987878,8305903110),
     (5540909,7990947,8287632465), (5542957,7993524,4847932088), (5545005,7996302,4553816988),
     (5547053,7999124,7827652304), (5549075,8002104,6251200379)]
    (by decide +kernel) batch3312

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3336 :
    let b : ℕ × ℕ × ℕ := (5574385,8038785,4385268618)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5551123,8004949,7796061533) (5574385,8038785,4385268618)
    [(5553115,8007705,6632843489), (5555027,8010483,7789035117), (5556955,8013082,8070493971),
     (5558757,8015883,6847076203), (5560699,8018662,4574966025), (5562627,8021530,4930423471),
     (5564617,8024107,4515018338), (5566405,8026796,4423096460), (5568269,8029709,4779610784),
     (5570289,8032689,6327020760), (5572337,8035983,7305396410)]
    (by decide +kernel) batch3324

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3348 :
    let b : ℕ × ℕ × ℕ := (5598361,8073032,7811255192)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5574385,8038785,4385268618) (5598361,8073032,7811255192)
    [(5576433,8041698,5727937233), (5578481,8044253,5248932594), (5580377,8047189,5016733761),
     (5582415,8050035,6387602748), (5584389,8053038,7892941577), (5586437,8056019,7674568287),
     (5588485,8058911,4978315551), (5590533,8061511,5182452979), (5592349,8064335,6219455166),
     (5594307,8067227,4620628165), (5596313,8070185,8533874155)]
    (by decide +kernel) batch3336

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3360 :
    let b : ℕ × ℕ × ℕ := (5621659,8106325,8050663645)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5598361,8073032,7811255192) (5621659,8106325,8050663645)
    [(5600339,8076081,6299650466), (5602387,8078794,4453264611), (5604337,8081618,6987331833),
     (5606295,8084129,6333562706), (5608037,8086887,4534902564), (5609949,8089689,6042228439),
     (5611893,8092671,5387502255), (5613941,8095518,7015422287), (5615937,8098298,7980975891),
     (5617865,8100989,5887142906), (5619731,8103769,7280352506)]
    (by decide +kernel) batch3348

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3372 :
    let b : ℕ × ℕ × ℕ := (5643421,8137497,4644769921)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5621659,8106325,8050663645) (5643421,8137497,4644769921)
    [(5623433,8108792,5725234698), (5625143,8111348,6803475627), (5626917,8113882,6254219382),
     (5628673,8116618,5242267025), (5630571,8119197,4664798542), (5632361,8121865,6988535747),
     (5634211,8124556,7314971333), (5636077,8127382,5854526175), (5638037,8130118,5995642039),
     (5639935,8132675,4794507693), (5641709,8135142,4867611919)]
    (by decide +kernel) batch3360

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3384 :
    let b : ℕ × ℕ × ℕ := (5661701,8163673,6023039047)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5643421,8137497,4644769921) (5661701,8163673,6023039047)
    [(5645053,8139829,6793555811), (5646671,8141982,7592452274), (5648165,8144293,4371649770),
     (5649767,8146356,6262739242), (5651199,8148577,4626729675), (5652739,8150820,4724466055),
     (5654295,8153018,5469391854), (5655819,8155351,4881192304), (5657437,8157437,5345817667),
     (5658885,8159456,4891063993), (5660285,8161497,6171255631)]
    (by decide +kernel) batch3372

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3396 :
    let b : ℕ × ℕ × ℕ := (5678459,8187611,6401918306)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5661701,8163673,6023039047) (5678459,8187611,6401918306)
    [(5663209,8165939,5007969404), (5664781,8168092,7614376113), (5666275,8170134,5287414054),
     (5667691,8172130,8234050526), (5669075,8173993,4302804718), (5670367,8175877,6201926939),
     (5671675,8177694,7367990182), (5672935,8179758,7714597617), (5674367,8181665,7969755129),
     (5675689,8183662,7047122934), (5677075,8185659,6361619566)]
    (by decide +kernel) batch3384

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3408 :
    let b : ℕ × ℕ × ℕ := (5693541,8209422,5262182452)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5678459,8187611,6401918306) (5693541,8209422,5262182452)
    [(5679813,8189473,7832881385), (5681105,8191179,4673268310), (5682289,8192861,8374719427),
     (5683455,8194522,5625566744), (5684607,8196205,5197387502), (5685775,8198045,5124390700),
     (5687051,8199885,5143876188), (5688327,8201613,4585493445), (5689525,8203363,5638464357),
     (5690739,8205248,5500230351), (5692047,8207402,6644628778)]
    (by decide +kernel) batch3396

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3420 :
    let b : ℕ × ℕ × ℕ := (5712953,8237745,7271833382)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5693541,8209422,5262182452) (5712953,8237745,7271833382)
    [(5694943,8211441,8517474144), (5696343,8213506,6507915932), (5697775,8215773,5000106782),
     (5699347,8218241,7781699430), (5701059,8220800,5332153392), (5702835,8223246,6511431392),
     (5704531,8225850,4416836931), (5706337,8228363,7257362369), (5708079,8230810,4903146454),
     (5709777,8233166,7984840911), (5711411,8235388,8416722726)]
    (by decide +kernel) batch3408

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3432 :
    let b : ℕ × ℕ × ℕ := (5735545,8270363,6343329867)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5712953,8237745,7271833382) (5735545,8270363,6343329867)
    [(5714587,8240349,6060088123), (5716393,8242975,7132177828), (5718215,8245759,4761446060),
     (5720147,8248654,7792787746), (5722155,8251528,4894121723), (5724147,8254266,7952587290),
     (5726047,8256960,7234216006), (5727915,8259811,7573289216), (5729893,8262483,5463363549),
     (5731747,8265312,4561679740), (5733709,8267961,5206857281)]
    (by decide +kernel) batch3420

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3444 :
    let b : ℕ × ℕ × ℕ := (5756493,8300878,7118490127)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5735545,8270363,6343329867) (5756493,8300878,7118490127)
    [(5737211,8272653,6671185126), (5738801,8274943,7228325305), (5740389,8277435,8477630006),
     (5742117,8279905,7496535681), (5743831,8282600,4958565864), (5745699,8285227,5304109113),
     (5747521,8287697,5200948799), (5749235,8290212,4950747683), (5750979,8292749,6677491910),
     (5752739,8295399,5650541006), (5754577,8298161,6035065760)]
    (by decide +kernel) batch3432

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3456 :
    let b : ℕ × ℕ × ℕ := (5776121,8328728,4887998187)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5756493,8300878,7118490127) (5776121,8328728,4887998187)
    [(5758377,8303438,7613400287), (5760153,8305998,8447610474), (5761929,8308581,6671951165),
     (5763721,8310962,5002485773), (5765373,8313342,7740157103), (5767023,8315566,5319009437),
     (5768565,8317722,5779436192), (5770061,8319743,7609196978), (5771463,8321832,6672509524),
     (5772911,8324213,5943095505), (5774563,8326459,6401971983)]
    (by decide +kernel) batch3444

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3468 :
    let b : ℕ × ℕ × ℕ := (5791701,8350517,8038318656)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5776121,8328728,4887998187) (5791701,8350517,8038318656)
    [(5777695,8330704,7644118763), (5779065,8332659,4432521271), (5780421,8334500,8450965880),
     (5781699,8336410,5374135468), (5783023,8338364,6619896655), (5784379,8340206,6675660551),
     (5785657,8342048,6857891573), (5786933,8343778,5743894357), (5788133,8345508,4889533694),
     (5789333,8347215,6127631071), (5790517,8348922,7801455690)]
    (by decide +kernel) batch3456

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3480 :
    let b : ℕ × ℕ × ℕ := (5805961,8371345,4667075109)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5791701,8350517,8038318656) (5805961,8371345,4667075109)
    [(5792809,8352315,4795362338), (5794055,8354134,8035399447), (5795317,8355954,6851978698),
     (5796579,8357527,5425601082), (5797671,8359369,6618440603), (5798949,8361122,4496230306),
     (5800165,8362829,6493144260), (5801349,8364357,5697637580), (5802407,8366042,6132272267),
     (5803577,8367660,5060183531), (5804699,8369480,4922683266)]
    (by decide +kernel) batch3468

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3492 :
    let b : ℕ × ℕ × ℕ := (5821999,8394490,5420019671)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5805961,8371345,4667075109) (5821999,8394490,5420019671)
    [(5807255,8373255,4315704194), (5808579,8375299,7174990037), (5809997,8377322,4397979838),
     (5811401,8379389,5285200622), (5812835,8381321,7339646047), (5814175,8383141,8136736451),
     (5815437,8385164,5430429526), (5816841,8387141,7697995972), (5818211,8388872,4878504012),
     (5819411,8390692,5824196200), (5820675,8392602,6560616276)]
    (by decide +kernel) batch3480

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3504 :
    let b : ℕ × ℕ × ℕ := (5835671,8413998,5919406489)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5821999,8394490,5420019671) (5835671,8413998,5919406489)
    [(5823309,8396378,4567377466), (5824619,8398131,4375200843), (5825835,8399816,6368376283),
     (5827003,8401299,7818065692), (5828031,8402783,4858143004), (5829061,8404311,5898136563),
     (5830121,8405839,7248117317), (5831181,8407413,4356257326), (5832273,8409098,6893597444),
     (5833441,8410627,4396741378), (5834501,8412312,7165422146)]
    (by decide +kernel) batch3492

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3516 :
    let b : ℕ × ℕ × ℕ := (5848237,8432183,4956469542)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5835671,8413998,5919406489) (5848237,8432183,4956469542)
    [(5836839,8415571,7613405059), (5837931,8416875,6012151839), (5838835,8418314,4360782640),
     (5839833,8419797,6197599737), (5840863,8421348,6014179588), (5841937,8422764,6471171479),
     (5842921,8424180,7046233786), (5843903,8425821,6672804899), (5845041,8427372,6792937619),
     (5846117,8428743,7879729966), (5847067,8430429,7543562124)]
    (by decide +kernel) batch3504

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3528 :
    let b : ℕ × ℕ × ℕ := (5863035,8453090,7823591049)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5848237,8432183,4956469542) (5863035,8453090,7823591049)
    [(5849453,8434026,6259020396), (5850731,8435735,4371717654), (5851917,8437713,5272261585),
     (5853289,8439714,4518867653), (5854677,8441579,8564014509), (5855971,8443490,8059464505),
     (5857297,8445244,5970549179), (5858513,8446975,6443737647), (5859713,8448526,7796249645),
     (5860789,8450190,6367474023), (5861943,8451764,5527106151)]
    (by decide +kernel) batch3516

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3540 :
    let b : ℕ × ℕ × ℕ := (5875137,8470583,8299940893)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5863035,8453090,7823591049) (5875137,8470583,8299940893)
    [(5863955,8454574,7301831431), (5864985,8456058,6886805934), (5866013,8457497,6722395194),
     (5867011,8458914,4741788919), (5867995,8460465,6335396518), (5869071,8461769,6813367874),
     (5869975,8463118,7241786092), (5870911,8464512,7611291509), (5871877,8465974,5544442269),
     (5872891,8467638,5276393313), (5874045,8469212,5290268491)]
    (by decide +kernel) batch3528

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3552 :
    let b : ℕ × ℕ × ℕ := (5889519,8492082,5782066747)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5875137,8470583,8299940893) (5889519,8492082,5782066747)
    [(5876089,8472157,8546235563), (5877181,8473642,4621285631), (5878211,8475193,6956540021),
     (5879285,8476655,5496037025), (5880299,8478094,6267619154), (5881299,8479646,4894223498),
     (5882375,8481490,4905795127), (5883653,8483469,4754854484), (5885027,8485605,6289309847),
     (5886507,8487697,4320399636), (5887959,8489945,8146624856)]
    (by decide +kernel) batch3540

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3564 :
    let b : ℕ × ℕ × ℕ := (5908021,8519027,7625578586)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5889519,8492082,5782066747) (5908021,8519027,7625578586)
    [(5891001,8494016,6330593652), (5892341,8496040,6884510749), (5893745,8498222,5166717571),
     (5895259,8500516,5447762935), (5896851,8502855,5821848783), (5898473,8505217,4507539064),
     (5900111,8507421,5279508302), (5901639,8509760,6151122419), (5903263,8512077,5234030541),
     (5904869,8514326,6564870009), (5906429,8516620,8379672973)]
    (by decide +kernel) batch3552

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3576 :
    let b : ℕ × ℕ × ℕ := (5931091,8553065,7698594523)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5908021,8519027,7625578586) (5931091,8553065,7698594523)
    [(5909689,8521389,7195977902), (5911329,8523931,6801543884), (5913091,8526496,4678765332),
     (5914871,8529263,4579191689), (5916789,8532165,4590913887), (5918803,8535269,6651811452),
     (5920851,8538171,7279056415), (5922899,8541321,5787437813), (5924947,8544088,6973779261),
     (5926995,8547193,6101019200), (5929043,8550050,7979883440)]
    (by decide +kernel) batch3564

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3588 :
    let b : ℕ × ℕ × ℕ := (5955667,8588620,5428378981)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5931091,8553065,7698594523) (5955667,8588620,5428378981)
    [(5933139,8556080,7787081660), (5935187,8559073,5822757565), (5937235,8561931,4535093603),
     (5939283,8565013,7465453975), (5941331,8568029,4543041683), (5943379,8570999,5767682361),
     (5945427,8573834,7553847604), (5947475,8576737,7369597389), (5949523,8579775,7640377074),
     (5951571,8582498,7939892650), (5953619,8585492,4481642231)]
    (by decide +kernel) batch3576

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3600 :
    let b : ℕ × ℕ × ℕ := (5979583,8622586,4372667594)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5955667,8588620,5428378981) (5979583,8622586,4372667594)
    [(5957715,8591321,4501481620), (5959763,8594314,5838157617), (5961811,8597397,8091122474),
     (5963859,8600278,7919585860), (5965907,8603249,8284972907), (5967955,8606018,6070887234),
     (5970003,8608922,4820264704), (5972043,8611780,7894584291), (5974025,8614549,6571016841),
     (5975945,8617205,7752933703), (5977789,8619794,6574421592)]
    (by decide +kernel) batch3588

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma batch3611 :
    let b : ℕ × ℕ × ℕ := (6000001,8651786,7359737895)
    2^b.2.1 * b.2.2 ≤ primorial b.1 ∧ ∀ n : ℕ, 3594641 ≤ n → n < b.1 →
      99932000 * (n + 1) + 68000 * 3594641 ≤
        69314718 * Nat.log 2 (primorial n) + 315500000000 := by
  exact advance wheel_ok (5979583,8622586,4372667594) (6000001,8651786,7359737895)
    [(5981521,8625264,8215391662), (5983377,8627853,7754089072), (5985173,8630487,7714936175),
     (5987001,8633347,4355211625), (5988985,8636183,7159707818), (5990951,8639155,6517500723),
     (5992999,8641812,5371495145), (5994855,8644559,4802646941), (5996761,8647148,5854381793),
     (5998557,8649512,6624509540)]
    (by decide +kernel) batch3600

lemma log_start : log 3594641 ≤ 15.095 := by
  apply (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3594641)).mpr
  have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.095) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [show (15.095 : ℝ) = (15 : ℕ) * (1 : ℝ) + 0.095 by norm_num, exp_add, exp_nat_mul]
  calc
    _ ≤ (2.7182818283 : ℝ)^15 * 1.09965 := by norm_num
    _ ≤ _ := by gcongr <;> first | exact exp_one_gt_d9.le | linarith

lemma bits (n : ℕ) :
    0.69314718 * (Nat.log 2 (primorial n) : ℝ) ≤ log (primorial n) := by
  have h : (2 : ℝ) ^ Nat.log 2 (primorial n) ≤ primorial n := by
    exact_mod_cast Nat.pow_log_le_self 2 (primorial_pos n).ne'
  have hh := log_le_log (by positivity) h
  rw [log_pow] at hh
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (0.69314718 : ℝ) ≤ log 2)
    (Nat.cast_nonneg _)) hh

lemma log_envelope (x : ℝ) (hx : 3594641 ≤ x) (hu : x ≤ 6000000) :
    3155 + 0.00068 * (x - 3594641) ≤ 0.2 * x / (log x)^2 := by
  have hp : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have ht := log_le_sub_one_of_pos (show 0 < x / 3594641 by positivity)
  rw [log_div hp.ne' (by norm_num)] at ht
  have ht' : log x ≤ 15.095 + (x - 3594641) / 3594641 := by linarith [log_start]
  rw [le_div_iff₀ (by positivity : 0 < log x ^ 2)]
  have hd : 0 ≤ x - 3594641 := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le ht' 2)
    (by positivity : 0 ≤ 3155 + 0.00068 * (x - 3594641)))
  have h2 := mul_le_mul_of_nonneg_right (show x - 3594641 ≤ 2500000 by linarith) hd
  have h3 := mul_le_mul_of_nonneg_right h2 hd
  linarith only [hd, h2, h3]

lemma small_range (x : ℝ) (hx : 3594641 ≤ x) (hu : x ≤ 6000000) :
    x - 0.2 * x / (log x)^2 ≤ theta x := by
  have hn : 3594641 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hn' : ⌊x⌋₊ ≤ 6000000 := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ x by linarith)).trans hu
  have hc := batch3611.2 ⌊x⌋₊ hn (lt_of_le_of_lt hn' (by decide : 6000000 < 6000001))
  have hc' : (99932000 : ℝ) * (⌊x⌋₊ + 1) + 68000 * 3594641 ≤
      69314718 * (Nat.log 2 (primorial ⌊x⌋₊) : ℝ) + 315500000000 := by
    exact_mod_cast hc
  rw [theta_eq_log_primorial]
  linarith only [hc', bits ⌊x⌋₊, Nat.lt_floor_add_one x, log_envelope x hx hu]

/-- For t ≥ a ≥ 2k, compare t^k to the exponential by its tangent bound. -/
lemma growth {a t c : ℝ} (k : ℕ) (hk : 0 < (k : ℝ)) (hka : 2 * k ≤ a)
    (ht : a ≤ t) (ha : a^k ≤ c * exp (a/2)) :
    t^k ≤ c * exp (t/2) := by
  have ha0 : 0 < a := by linarith
  have h : t ≤ a * exp ((t - a) / (2 * k)) := by
    have h' : (t - a) / a ≤ (t - a) / (2 * k) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr ht) (by positivity) hka
    rw [mul_comm, ← div_le_iff₀ ha0]
    calc
      _ = (t - a) / a + 1 := by field_simp; ring
      _ ≤ _ := by linarith [add_one_le_exp ((t - a) / (2 * k))]
  calc
    _ ≤ (a * exp ((t - a) / (2 * k))) ^ k := pow_le_pow_left₀ (by linarith) h k
    _ = a^k * exp ((t - a) / 2) := by
      rw [mul_pow, ← exp_nat_mul, show (k : ℝ) * ((t - a) / (2 * k)) = (t - a) / 2 by
        field_simp]
    _ ≤ c * exp (a/2) * exp ((t - a) / 2) :=
      mul_le_mul_of_nonneg_right ha (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

lemma exp_half_log {x : ℝ} (hp : 0 < x) : exp (log x / 2) = √x := by
  rw [← log_sqrt hp.le, exp_log (sqrt_pos.2 hp)]

lemma middle (x : ℝ) (hx : 6000000 ≤ x) :
    1.95 * √x ≤ 0.2 * x / (log x)^2 := by
  have hp : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have he : (15.75 : ℝ)^2 ≤ (0.2 / 1.95) * exp (15.75/2) := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.875) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    rw [show (15.75 : ℝ) / 2 = (7 : ℕ) * (1 : ℝ) + 0.875 by norm_num, exp_add,
      exp_nat_mul]
    calc
      _ ≤ (0.2 / 1.95) * ((2.718 : ℝ)^7 * 2.3) := by norm_num
      _ ≤ _ := by gcongr <;> linarith [exp_one_gt_d9]
  have h : (log x)^2 ≤ (0.2 / 1.95) * √x := by
    rcases le_total (log x) 15.75 with h | h
    · have hs : (2440 : ℝ) ≤ √x := by
        apply (le_sqrt (by norm_num) hp.le).mpr
        linarith
      linarith [pow_le_pow_left₀ hl.le h 2]
    · rw [← exp_half_log hp]
      exact growth 2 (by norm_num) (by norm_num) h he
  rw [le_div_iff₀ (by positivity : 0 < log x ^ 2)]
  linarith only [mul_le_mul_of_nonneg_right h (sqrt_nonneg x), sq_sqrt hp.le,
    show √x * √x = x from mul_self_sqrt hp.le]

lemma log_tail {x : ℝ} (hx : 10^19 ≤ x) : 43 ≤ log x := by
  apply (le_log_iff_exp_le (by linarith : 0 < x)).mpr
  rw [show (43 : ℝ) = (43 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
  calc
    _ ≤ (2.7182818286 : ℝ)^43 := by gcongr; exact exp_one_lt_d9.le
    _ ≤ 10^19 := by norm_num
    _ ≤ x := hx

lemma log_fourth {x : ℝ} (hx : 10^19 ≤ x) : (log x)^4 ≤ 0.002 * √x := by
  rw [← exp_half_log (by linarith : 0 < x)]
  apply growth 4 (by norm_num) (by norm_num) (log_tail hx)
  rw [show (43 : ℝ) / 2 = (21 : ℕ) * (1 : ℝ) + 0.5 by norm_num, exp_add, exp_nat_mul]
  calc
    _ ≤ 0.002 * ((2.718 : ℝ)^21 * 1.5) := by norm_num
    _ ≤ _ := by gcongr <;> linarith [exp_one_gt_d9, add_one_le_exp 0.5]

lemma tail_gap (x : ℝ) (hx : 10^19 ≤ x) :
    psi x - theta x ≤ 0.01 * x / (log x)^2 := by
  have hp : 0 < x := by linarith
  have hl := log_tail hx
  have hl' : 0 < log x := by linarith
  have h3 : (log x)^3 ≤ 0.002 * √x :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ log x) (by decide : 3 ≤ 4)).trans (log_fourth hx)
  apply le_trans (psi_sub_theta_le (by linarith : 1 ≤ x))
  rw [le_div_iff₀ (by positivity : 0 < log x ^ 2)]
  linarith only [mul_le_mul_of_nonneg_left h3 (sqrt_nonneg x), mul_self_sqrt hp.le, hp]

lemma fourth_exp (u : ℝ) (hu : 0 ≤ u) : u^4 ≤ 5 * exp u := by
  have h : u ≤ 4 * exp (u / 4 - 1) := by linarith [add_one_le_exp (u / 4 - 1)]
  have he : (4 : ℝ)^4 ≤ 5 * exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    calc
      _ ≤ 5 * (2.718 : ℝ)^4 := by norm_num
      _ ≤ _ := by gcongr; linarith [exp_one_gt_d9]
  calc
    _ ≤ (4 * exp (u / 4 - 1))^4 := pow_le_pow_left₀ hu h 4
    _ = 4^4 * exp (u - 4) := by rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
    _ ≤ 5 * exp 4 * exp (u - 4) := mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

lemma zero_term {x y b : ℝ} (hx : 10^19 ≤ x) (hy : 0 < y) (hyx : y ≤ x)
    (hb : 0 < b) (hb' : b < 1) :
    exp ((1 + b) * log y) * (log x)^4 ≤
      (if b ≤ 1/2 then 0.002 else 5 / (1 - b)^4) * x^2 := by
  have xp : 0 < x := by linarith
  have hl := log_tail hx
  have lp : 0 < log x := by linarith
  have ht : (log x)^4 ≤
      (if b ≤ 1/2 then 0.002 else 5 / (1 - b)^4) * exp ((1 - b) * log x) := by
    split_ifs with h
    · apply (log_fourth hx).trans
      rw [← exp_half_log xp]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by norm_num)
    · have hpos : 0 < 1 - b := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
      exact fourth_exp _ (by positivity)
  calc
    _ ≤ exp ((1 + b) * log x) * (log x)^4 := by
      gcongr
    _ ≤ exp ((1 + b) * log x) *
        ((if b ≤ 1/2 then 0.002 else 5 / (1 - b)^4) * exp ((1 - b) * log x)) :=
      mul_le_mul_of_nonneg_left ht (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← exp_add, show (1 + b) * log x + (1 - b) * log x =
        (2 : ℕ) * log x by push_cast; ring, exp_nat_mul, exp_log xp]

lemma integral_bound (hformula : H2) (hregion : H3) (hsum : H4) {x y : ℝ} (hx : 10^19 ≤ x)
    (hy : 10^18 ≤ y) (hyx : y ≤ x) :
    |(∫ t in (0 : ℝ)..y, psi t) - y^2 / 2| ≤ 0.0081 * (x / (log x)^2)^2 := by
  have hp : 0 < x := by linarith
  have hpy : 0 < y := by linarith
  have hl := log_tail hx
  have hl' : 0 < log x := by linarith
  obtain ⟨S, hS, h⟩ := hformula y hy
  have hs : √x ≤ x / 100 := by
    apply (sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [mul_nonneg hp.le (show 0 ≤ x - 10000 by linarith)]
  have he : 4 * y * (log x)^4 ≤ 0.0001 * x^2 := by
    calc
      _ ≤ 4 * x * (0.002 * (x / 100)) := by
        apply mul_le_mul _ ((log_fourth hx).trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
          (by positivity) (by positivity)
        linarith
      _ ≤ _ := by nlinarith
  apply h.trans
  rw [div_pow, ← pow_mul, show 2 * 2 = 4 from rfl, ← mul_div_assoc,
      le_div_iff₀ (by positivity), add_mul, Finset.sum_mul]
  have hz := mul_le_mul_of_nonneg_right (weighted hregion hsum S hS) (sq_nonneg x)
  rw [Finset.sum_mul] at hz
  rw [show (0.0081 : ℝ) * x^2 = 0.0001 * x^2 + 0.008 * x^2 by ring]
  refine add_le_add he (le_trans (Finset.sum_le_sum ?_) hz)
  intro z hz'
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (zero_term hx hpy hyx (hS z hz').2.1 (hS z hz').2.2) (by positivity)

/-- Recover a pointwise lower bound by averaging to the left over a
window of length 0.18 d. The quadratic main term loses half the
window, and the two errors together cost the other half. -/
lemma unsmooth {x d : ℝ} (hd : 0 < d)
    (h : |(∫ t in (0 : ℝ)..x, psi t) - x^2 / 2| ≤ 0.0081 * d^2)
    (h' : |(∫ t in (0 : ℝ)..(x - 0.18 * d), psi t) -
      (x - 0.18 * d)^2 / 2| ≤ 0.0081 * d^2) :
    x - 0.18 * d ≤ psi x := by
  let y := x - 0.18 * d
  have hy : y ≤ x := by dsimp [y]; linarith
  have hu : (∫ t in y..x, psi t) ≤ ∫ _t in y..x, psi x :=
    intervalIntegral.integral_mono_on hy psi_mono.intervalIntegrable intervalIntegrable_const
      (fun _ ht => psi_mono ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hu
  have ha : (∫ t in (0 : ℝ)..y, psi t) + (∫ t in y..x, psi t) =
      ∫ t in (0 : ℝ)..x, psi t :=
    intervalIntegral.integral_add_adjacent_intervals psi_mono.intervalIntegrable
      psi_mono.intervalIntegrable
  apply le_of_mul_le_mul_left _ hd
  dsimp [y] at ha hu
  linarith only [ha, hu, (abs_le.mp h).1, (abs_le.mp h').2]

lemma large_range (hformula : H2) (hregion : H3) (hsum : H4) (x : ℝ) (hx : 10^19 ≤ x) :
    x - 0.2 * x / (log x)^2 ≤ theta x := by
  have hp : 0 < x := by linarith
  have hl := log_tail hx
  have hl' : 0 < log x := by linarith
  have hd : 0 < x / (log x)^2 := by positivity
  have hdx : x / (log x)^2 ≤ x :=
    div_le_self hp.le (by nlinarith)
  have hy : 10^18 ≤ x - 0.18 * (x / (log x)^2) := by linarith
  have hyx : x - 0.18 * (x / (log x)^2) ≤ x := by linarith
  have hpsi := unsmooth hd (integral_bound hformula hregion hsum hx (by linarith) le_rfl)
    (integral_bound hformula hregion hsum hx hy hyx)
  have hg := tail_gap x hx
  rw [mul_div_assoc] at hg ⊢
  linarith only [hpsi, hg, hd]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a165660_R1_H2_R1.H1 := by
  intro hmid hformula hregion hsum x hx
  rcases le_total x 6000000 with hu | hl
  · exact small_range x hx hu
  rcases le_total x (10^19) with hu | hu
  · linarith only [hmid x hl hu, middle x hl]
  · exact large_range hformula hregion hsum x hu

end OMA.R_oeis_a165660_R1_H2_R1_H1_R1
