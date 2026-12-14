import OMAReductions.R_TwinPrimes_twin_primes_R3
import Mathlib

-- Credit: @mattdax

/-!
# A proper-divisor estimate for the rough-candidate comparison

Put X = N^5. For the odd integers put w(q^a) = (q-1)^(-a) and extend multiplicatively.
The short weight W(d) sums w(k) over N < d*k ≤ N². On squarefree odd d,
w(d*k) = w(k)/φ(d). This converts the short part of the Möbius identity
into an ordinary distribution estimate for primes in reduced residue classes.

The fourth hypothesis contains the parity difficulty. Both endpoints of the
divisor sum disappear identically, so that only composite shifts enter it.
-/

namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1

open Finset Filter
open scoped ArithmeticFunction ArithmeticFunction.Moebius

/-- Uniform upper sieve for the candidate count. -/
def H1 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    (((Finset.range X).filter (fun p =>
      decide (Nat.Prime p ∧ ∀ d : Fin (p+3),
        2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)).card : ℝ) *
      Real.log X ^ 2 ≤ 21000 * (X : ℝ)

/-- Two Mertens bounds for the odd weight, independent of the shift. -/
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
    (∑ r ∈ (Ioc 0 (N^2)).filter (fun r => Odd r), w r) ≤ K * Real.log N ∧
    Real.log N - K ≤ ∑ r ∈ (Ioc N (N^2)).filter (fun r => Odd r), w r * Λ r

/-- Distribution in the class -2 for odd moduli up to X^(2/5), for two log weights.
The common normalization V disappears from the divisor calculation. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ V : ℝ,
    let X := N^5
    let P := (Ioc X (2*X)).filter Nat.Prime
    ∑ d ∈ (Ioc 0 (N^2)).filter (fun d => Odd d),
      (|(∑ p ∈ P with d ∣ p+2, Real.log p * Real.log (p+2 : ℕ)) - V / d.totient| +
        2 * Real.log N * |(∑ p ∈ P with d ∣ p+2, Real.log p) - (X : ℝ) / d.totient|) ≤
      ε * (X : ℝ)

/-- One-sided estimate for the complementary signed sum over proper factorizations.
The threshold permits any fixed positive fraction of the main term to survive. -/
def H4 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
    let W := fun d : ℕ =>
      ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
    (δ - 1) * (X : ℝ) * Real.log N ≤
      ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, Real.log p *
        ∑ d ∈ (p+2).divisors with 1 < d ∧ d < p+2,
          (μ d : ℝ) * (W 1 - W d) * (Real.log (p+2 : ℕ) - Real.log d)

lemma log_identity (n : ℕ) (hn : 1 < n) (A B : ℝ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * (A - B * Real.log d) = B * Λ n := by
  have hz : ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta]
    simp [hn.ne']
  calc
    _ = (∑ d ∈ n.divisors, (μ d : ℝ)) * A -
          B * (∑ d ∈ n.divisors, (μ d : ℝ) * ArithmeticFunction.log d) := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun d _ => by rw [ArithmeticFunction.log_apply]; ring
    _ = _ := by rw [hz, ArithmeticFunction.sum_moebius_mul_log_eq]; ring

lemma weight_facts (w : ℕ → ℝ)
    (hw : ∀ r : ℕ, w r = ∏ q ∈ r.primeFactors,
      (1 / ((q : ℝ) - 1)) ^ (r.factorization q)) :
    (∀ r, 0 ≤ w r) ∧ (∀ d k : ℕ, Squarefree d → 0 < k → w (d*k) = w k / d.totient) := by
  constructor
  · intro r
    rw [hw]
    refine prod_nonneg fun q hq => pow_nonneg (div_nonneg zero_le_one ?_) _
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)
  intro d k hd hk
  have hm : w (d*k) = w d * w k := by
    let f : ℕ → ℕ → ℝ := fun q e => (1 / ((q : ℝ) - 1)) ^ e
    have h : ∀ r : ℕ, w r = r.factorization.prod f := fun r => by
      rw [hw, Finsupp.prod, Nat.support_factorization]
    rw [h, h, h, Nat.factorization_mul hd.ne_zero hk.ne', Finsupp.prod_add_index']
    · intro i; simp [f]
    · intro i a b; exact pow_add _ _ _
  have ht : d.totient = ∏ q ∈ d.primeFactors, (q - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
        Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
  have he : w d = 1 / (d.totient : ℝ) := by
    rw [hw, ht, Nat.cast_prod, one_div, ← prod_inv_distrib]
    apply prod_congr rfl
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_eq_one_of_squarefree hd hp (Nat.dvd_of_mem_primeFactors hq),
      pow_one, one_div, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [hm, he]
  ring

lemma weight_change {N d : ℕ} (hd : Odd d) (w : ℕ → ℝ)
    (hw : ∀ d k : ℕ, Squarefree d → 0 < k → w (d*k) = w k / d.totient) :
    (μ d : ℝ) * (∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k) /
      d.totient = (μ d : ℝ) * (∑ r ∈ (Ioc N (N^2)).filter (fun r => Odd r ∧ d ∣ r), w r) := by
  by_cases hs : Squarefree d
  · rw [mul_div_assoc, sum_div]
    congr 1
    apply Finset.sum_bij (fun k _ => d*k)
    · intro k hk
      obtain ⟨_, ho, hl, hu⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩, hd.mul ho, dvd_mul_right _ _⟩
    · exact fun k _ j _ h => Nat.eq_of_mul_eq_mul_left hd.pos h
    · intro r hr
      obtain ⟨hi, ho, k, rfl⟩ := mem_filter.mp hr
      have hk := Odd.of_dvd_nat ho (dvd_mul_left k d)
      have hle := (Nat.le_of_dvd ho.pos (dvd_mul_left k d)).trans (mem_Ioc.mp hi).2
      exact ⟨k, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk.pos, hle⟩, hk, mem_Ioc.mp hi⟩, rfl⟩
    · exact fun k hk => (hw d k hs (mem_Ioc.mp (mem_filter.mp hk).1).1).symm
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

lemma short_model {N : ℕ} (hN : 1 ≤ N) (w W : ℕ → ℝ)
    (hw : ∀ d k : ℕ, Squarefree d → 0 < k → w (d*k) = w k / d.totient)
    (hW : ∀ d : ℕ, W d =
      ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k)
    (V X : ℝ) :
    ∑ d ∈ (Ioc 0 (N^2)).filter (fun d => Odd d),
      (μ d : ℝ) * W d * (V / d.totient - Real.log d * (X / d.totient)) =
      X * ∑ r ∈ (Ioc N (N^2)).filter (fun r => Odd r), w r * Λ r := by
  let D := (Ioc 0 (N^2)).filter (fun d => Odd d)
  let B := (Ioc N (N^2)).filter (fun r => Odd r)
  have hdiv : ∀ r ∈ B, D.filter (fun d => d ∣ r) = r.divisors := by
    intro r hr
    obtain ⟨hi, ho⟩ := mem_filter.mp hr
    ext d
    simp only [D, mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, ho.pos.ne'⟩, fun h =>
      ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1 ho.pos, (Nat.le_of_dvd ho.pos h.1).trans
        (mem_Ioc.mp hi).2⟩, Odd.of_dvd_nat ho h.1⟩, h.1⟩⟩
  calc
    _ = ∑ d ∈ D, ∑ r ∈ B, if d ∣ r then
        w r * ((μ d : ℝ) * (V - X * Real.log d)) else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← sum_mul, show B.filter (fun r => d ∣ r) =
        (Ioc N (N^2)).filter (fun r => Odd r ∧ d ∣ r) by simp only [B, filter_filter]]
      have he := weight_change (N := N) (mem_filter.mp hd).2 w hw
      rw [hW]
      calc
        _ = ((μ d : ℝ) * (∑ k ∈ (Ioc 0 (N^2)).filter
            (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k) / d.totient) *
            (V - X * Real.log d) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro r hr
      have hr1 : 1 < r := lt_of_le_of_lt hN (mem_Ioc.mp (mem_filter.mp hr).1).1
      rw [← sum_filter, hdiv r hr, ← mul_sum, log_identity _ hr1]
      ring

lemma short_expand (N : ℕ) (W : ℕ → ℝ) (hW : ∀ d, N^2 < d → W d = 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Odd (p+2)) :
    ∑ p ∈ P, Real.log p * (∑ d ∈ (p+2).divisors,
      (μ d : ℝ) * W d * (Real.log (p+2 : ℕ) - Real.log d)) =
    ∑ d ∈ (Ioc 0 (N^2)).filter (fun d => Odd d),
      (μ d : ℝ) * W d * ((∑ p ∈ P with d ∣ p+2, Real.log p * Real.log (p+2 : ℕ)) -
        Real.log d * (∑ p ∈ P with d ∣ p+2, Real.log p)) := by
  let D := (Ioc 0 (N^2)).filter (fun d => Odd d)
  calc
    _ = ∑ p ∈ P, ∑ d ∈ D, if d ∣ p+2 then
        (μ d : ℝ) * W d * (Real.log p * Real.log (p+2 : ℕ) - Real.log d * Real.log p)
      else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, mul_sum]
      symm
      apply sum_congr_of_eq_on_inter
      · intro d hd he
        exact (he (Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩)).elim
      · intro d hd he
        have hdv := (Nat.mem_divisors.mp hd).1
        have ho := Odd.of_dvd_nat (hP p hp) hdv
        have hlt : N^2 < d := by
          by_contra! h
          exact he (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨ho.pos, h⟩, ho⟩, hdv⟩)
        simp [hW d hlt]
      · intro d _ _; ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← mul_sum, sum_sub_distrib, ← mul_sum]

lemma weight_bounds {N : ℕ} (w W : ℕ → ℝ) (B : ℝ)
    (h : ∀ k : ℕ, 0 ≤ w k)
    (hb : ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k), w k ≤ B)
    (hW : ∀ d : ℕ, W d =
      ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k) :
    (∀ d, 0 ≤ W d ∧ W d ≤ B) ∧ (∀ d, N^2 < d → W d = 0) := by
  constructor
  · intro d
    rw [hW]
    refine ⟨sum_nonneg fun k _ => h k, le_trans ?_ hb⟩
    apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => h k)
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.1⟩
  · intro d hd
    rw [hW]
    apply sum_eq_zero
    intro k hk
    obtain ⟨hi, _, _, hu⟩ := mem_filter.mp hk
    have hdk : d ≤ d*k := Nat.le_mul_of_pos_right d (mem_Ioc.mp hi).1
    omega

lemma short_error {N : ℕ} (W T P : ℕ → ℝ) {V X B E : ℝ}
    (hb : 0 ≤ B) (hW : ∀ d, 0 ≤ W d ∧ W d ≤ B)
    (he : ∑ d ∈ (Ioc 0 (N^2)).filter (fun d => Odd d),
      (|T d - V / d.totient| + 2 * Real.log N * |P d - X / d.totient|) ≤ E) :
    (∑ d ∈ (Ioc 0 (N^2)).filter (fun d => Odd d),
      (μ d : ℝ) * W d * (V / d.totient - Real.log d * (X / d.totient))) -
    (∑ d ∈ (Ioc 0 (N^2)).filter (fun d => Odd d),
      (μ d : ℝ) * W d * (T d - Real.log d * P d)) ≤ B * E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hb)
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd1, hd2⟩ := mem_Ioc.mp (mem_filter.mp hd).1
  have hm : |(μ d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hc : |(μ d : ℝ) * W d| ≤ B := by
    rw [abs_mul, abs_of_nonneg (hW d).1]
    exact (mul_le_of_le_one_left (hW d).1 hm).trans (hW d).2
  have hd' : Real.log d ≤ 2 * Real.log N := by
    have h := Real.log_le_log (by exact_mod_cast hd1 : (0:ℝ) < d)
      (by exact_mod_cast hd2 : (d:ℝ) ≤ (N:ℝ)^2)
    simpa using h
  rw [← mul_sub]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul, show V / d.totient - Real.log d * (X / d.totient) -
        (T d - Real.log d * P d) =
      Real.log d * (P d - X / d.totient) - (T d - V / d.totient) by ring]
  refine mul_le_mul hc ((abs_sub _ _).trans ?_) (abs_nonneg _) hb
  rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg d), add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hd' (abs_nonneg _))

lemma split_shift (m : ℕ) (hm : 1 < m) (W : ℕ → ℝ) :
    (∑ d ∈ m.divisors, (μ d : ℝ) * W d * (Real.log m - Real.log d)) +
      (∑ d ∈ m.divisors with 1 < d ∧ d < m,
        (μ d : ℝ) * (W 1 - W d) * (Real.log m - Real.log d)) = W 1 * Λ m := by
  have h : (∑ d ∈ m.divisors with 1 < d ∧ d < m,
      (μ d : ℝ) * (W 1 - W d) * (Real.log m - Real.log d)) =
      ∑ d ∈ m.divisors, (μ d : ℝ) * (W 1 - W d) * (Real.log m - Real.log d) := by
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have hd1 := Nat.pos_of_mem_divisors hd
    have hd2 := Nat.le_of_dvd (by omega : 0 < m) (Nat.mem_divisors.mp hd).1
    have ht : ¬(1 < d ∧ d < m) := fun h => hn (mem_filter.mpr ⟨hd,h⟩)
    rcases (show d = 1 ∨ d = m by omega) with rfl | rfl <;> simp
  rw [h, ← sum_add_distrib]
  have hf := log_identity m hm (Real.log m) 1
  rw [one_mul] at hf
  rw [← hf, mul_sum]
  exact sum_congr rfl fun d _ => by ring

set_option maxHeartbeats 800000 in
lemma positive_shift (h2 : H2) (h3 : H3) (h4 : H4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * ((N^5 : ℕ) : ℝ) ≤
        ∑ p ∈ (Ioc (N^5) (2*(N^5))).filter Nat.Prime,
          Real.log p * Λ (p+2) := by
  obtain ⟨K, hK, hb⟩ := h2
  obtain ⟨δ, hδ, ha⟩ := h4
  let ε := δ / (4*K)
  have hε : 0 < ε := by unfold ε; positivity
  have hke : K * ε = δ / 4 := by unfold ε; field_simp
  refine ⟨δ / (2*K), by positivity, ?_⟩
  filter_upwards [hb, ha, h3 ε hε, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (4*K / δ)] with N hb ha ht hn hl
  let X := N^5
  let P := (Ioc X (2*X)).filter Nat.Prime
  let D := (Ioc 0 (N^2)).filter (fun d => Odd d)
  let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
  let W := fun d : ℕ =>
    ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
  let T := fun d : ℕ => ∑ p ∈ P with d ∣ p+2, Real.log p * Real.log (p+2 : ℕ)
  let A := fun d : ℕ => ∑ p ∈ P with d ∣ p+2, Real.log p
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hδL : 4*K ≤ L * δ := (div_le_iff₀ hδ).mp hl
  have hX : 0 ≤ (X:ℝ) := by positivity
  have hP : ∀ p ∈ P, Odd (p+2) := by
    intro p hp
    obtain ⟨hi, hp⟩ := mem_filter.mp hp
    have hpx := (mem_Ioc.mp hi).1
    have hx : 2 ≤ X := hn.trans (Nat.le_self_pow (by decide : 5 ≠ 0) N)
    exact (hp.odd_of_ne_two (by omega)).add_even (by decide)
  obtain ⟨V, hv⟩ := ht
  obtain ⟨hnn, hmul⟩ := weight_facts w (fun _ => rfl)
  obtain ⟨hWB, hsup⟩ := weight_bounds (N := N) w W (K * L) hnn hb.1 (fun _ => rfl)
  have herr := short_error (N := N) W T A (B := K*L) (E := ε * (X:ℝ)) (V := V) (X := X)
    (by positivity) hWB hv
  rw [short_model (by omega : 1 ≤ N) w W hmul (fun _ => rfl)] at herr
  have hm := mul_le_mul_of_nonneg_left hb.2 hX
  let S := ∑ d ∈ D, (μ d : ℝ) * W d * (T d - Real.log d * A d)
  have hlow : (L - K) * X - (δ/4) * L * X ≤ S := by
    have hu : K * L * (ε * (X : ℝ)) = δ/4 * L * X := by rw [← hke]; ring
    rw [hu] at herr
    linarith only [hm, herr]
  have hfull : S +
      (∑ p ∈ P, Real.log p *
        ∑ d ∈ (p+2).divisors with 1 < d ∧ d < p+2,
          (μ d : ℝ) * (W 1 - W d) * (Real.log (p+2 : ℕ) - Real.log d)) =
      W 1 * (∑ p ∈ P, Real.log p * Λ (p+2)) := by
    unfold S T A D
    rw [← short_expand N W hsup P hP, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro p _
    rw [← mul_add, split_shift (p+2) (by omega)]
    ring
  have hs : (δ/2) * L * X ≤ W 1 * (∑ p ∈ P, Real.log p * Λ (p+2)) := by
    rw [← hfull]
    refine le_trans ?_ (add_le_add hlow ha)
    linarith only [mul_le_mul_of_nonneg_right hδL hX]
  have hnn' : 0 ≤ ∑ p ∈ P, Real.log p * Λ (p+2) :=
    sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  exact (mul_le_mul_iff_right₀ (mul_pos hK hL)).mp (calc
    (K*L) * (δ / (2*K) * (X:ℝ)) = δ/2 * L * X := by field_simp
    _ ≤ _ := hs.trans (mul_le_mul_of_nonneg_right (hWB 1).2 hnn'))

/-- A shift by two is injective. Its contribution on nonprimes is bounded by ψ - θ. -/
lemma power_loss (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, 0 < p ∧ p ≤ X) →
      (∑ p ∈ P with ¬ (p+2).Prime, Real.log p * Λ (p+2)) ≤ ε * X := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hε' : 0 < ε / (2*D) := by positivity
  filter_upwards [eventually_ge_atTop 1,
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).def hε').natCast_atTop]
    with X hx hl
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg X),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _),
      ← Real.sqrt_eq_rpow] at hl
  intro P hP
  let S := P.filter (fun p => ¬ (p+2).Prime)
  have hsum : (∑ p ∈ S, Λ (p+2)) ≤ D * (2 * Real.sqrt X) := by
    have hmain := hC ((4*X : ℕ) : ℝ)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Nat.cast_mul,
        Nat.cast_ofNat, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at hmain
    rw [show (∑ p ∈ S, Λ (p+2)) = ∑ n ∈ S.image (fun p => p+2), Λ n from
      (sum_image (by intro p _ q _ e; simp at e; exact e)).symm]
    refine le_trans ?_ (hmain.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    have hpx := hP p (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, (mem_filter.mp hp).2⟩
  calc
    _ ≤ Real.log X * ∑ p ∈ S, Λ (p+2) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_
        ArithmeticFunction.vonMangoldt_nonneg
      obtain ⟨ha,hb⟩ := hP p (mem_filter.mp hp).1
      exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hb)
    _ ≤ (ε / (2*D) * Real.sqrt X) * (D * (2 * Real.sqrt X)) :=
      mul_le_mul hl hsum (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
    _ = ε * (X : ℝ) := by
      calc
        _ = ε * Real.sqrt X ^ 2 := by field_simp
        _ = _ := by rw [Real.sq_sqrt (by positivity)]

lemma twins_lower (h2 : H2) (h3 : H3) (h4 : H4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, 4 * N^5 ≤ X →
      c * ((N^5 : ℕ) : ℝ) ≤
        (((Finset.range X).filter (fun p =>
          decide (Nat.Prime p ∧ Nat.Prime (p+2)) = true)).card : ℝ) * Real.log X ^ 2 := by
  obtain ⟨c, hc, hl⟩ := positive_shift h2 h3 h4
  obtain ⟨M, hM⟩ := eventually_atTop.1 (power_loss (c/4) (by positivity))
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [hl, eventually_ge_atTop M, eventually_ge_atTop 2] with N hn hm hn2
  intro X hX
  let P := (Ioc (N^5) (2*(N^5))).filter Nat.Prime
  have hn5 := Nat.le_self_pow (by decide : 5 ≠ 0) N
  have hP : ∀ p ∈ P, 0 < p ∧ p ≤ 2 * N^5 := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact ⟨by omega, hb⟩
  have he := hM (2*N^5) (by omega) P hP
  have hf := sum_filter_add_sum_filter_not P (fun p => (p+2).Prime)
    (fun p => Real.log p * Λ (p+2))
  have hlow : c/2 * ((N^5 : ℕ) : ℝ) ≤
      ∑ p ∈ P with (p+2).Prime, Real.log p * Λ (p+2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat] at he
    linarith only [hf, he, hn]
  refine le_trans hlow ?_
  let T := (Finset.range X).filter (fun p => decide (Nat.Prime p ∧ Nat.Prime (p+2)) = true)
  rw [show (T.card : ℝ) * Real.log X ^ 2 = ∑ _ ∈ T, Real.log X ^ 2 by simp]
  refine le_trans (b := ∑ _ ∈ P.filter (fun p => (p+2).Prime), Real.log X ^ 2) ?_ ?_
  · apply sum_le_sum
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    have hpX := hP p ha
    rw [ArithmeticFunction.vonMangoldt_apply_prime hb, sq]
    exact mul_le_mul (Real.log_le_log (by exact_mod_cast hpX.1)
      (by exact_mod_cast (show p ≤ X by omega)))
      (Real.log_le_log (by positivity) (by exact_mod_cast (show p+2 ≤ X by omega)))
      (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    have hpX := hP p ha
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      decide_eq_true_eq.mpr ⟨(mem_filter.mp ha).2, hb⟩⟩

lemma choose_interval {M X : ℕ} (hm : 1 ≤ M) (hx : 4*M^5 ≤ X) :
    ∃ N : ℕ, M ≤ N ∧ 4*N^5 ≤ X ∧ X ≤ 128*N^5 := by
  let P := fun n : ℕ => 4*n^5 ≤ X
  let N := Nat.findGreatest P X
  have hm5 := Nat.le_self_pow (by decide : 5 ≠ 0) M
  have hmX : M ≤ X := by omega
  have hmn : M ≤ N := Nat.le_findGreatest (P := P) hmX hx
  have hn : 4*N^5 ≤ X := Nat.findGreatest_spec (P := P) hmX hx
  have hu : X < 4*(N+1)^5 := by
    by_contra! h
    have h' := Nat.le_self_pow (by decide : 5 ≠ 0) (N+1)
    exact Nat.not_succ_le_self N (Nat.le_findGreatest (P := P) (by omega : N+1 ≤ X) h)
  exact ⟨N, hmn, hn, hu.le.trans (calc
    4*(N+1)^5 ≤ 4*(2*N)^5 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 5)
    _ = 128*N^5 := by ring)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨c,hc,h⟩ := twins_lower h2 h3 h4
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  obtain ⟨T,hT⟩ := eventually_atTop.1 h1
  obtain ⟨A,hA⟩ := exists_nat_gt ((21000 * 128) / c)
  let C := A + 4*(M+1)^5 + T + 2
  refine ⟨C, by omega, ?_⟩
  intro X
  by_cases hx : X ≤ C
  · have hle := Finset.card_filter_le (s := Finset.range X) (fun p =>
      decide (Nat.Prime p ∧ ∀ d : Fin (p+3),
        2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
    rw [card_range] at hle
    omega
  obtain ⟨N, hn, hlow, hu⟩ := choose_interval (by omega : 1 ≤ M+1) (by omega : 4*(M+1)^5 ≤ X)
  have hb := hM N (by omega) X hlow
  have ht := hT X (by omega)
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hAC : (A:ℝ) ≤ C := by exact_mod_cast (show A ≤ C by omega)
  have hK := (div_le_iff₀ hc).mp (hA.le.trans hAC)
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hL)).mp
  refine ht.trans ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C))
  have hu' : (X : ℝ) ≤ 128 * ((N^5 : ℕ) : ℝ) := by exact_mod_cast hu
  linarith only [hu', mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (N^5))]

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1
