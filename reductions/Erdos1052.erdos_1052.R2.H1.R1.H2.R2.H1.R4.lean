import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Exact q-adic valuation conservation and three-way source trichotomy for repeated shift-suppliers

Reduction `R4` of `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1` (uniform bound on the number of
repeated odd prime factors `q in R` dividing `p + 1` for some simple odd prime factor `p in S`
of a unitary perfect number `n` with `4 <= S.card`).

We prove four unconditional structural results:
1. `one_le_two_factorization`: every unitary perfect number `n` with `1 <= S.card` (and in
   particular `4 <= S.card`) satisfies `1 <= n.factorization 2` (`2 in n.primeFactors`).
2. `repeated_valuation_conservation`: for every `q in R`, the `q`-adic valuation of `n` splits
   additively across the seed, simple shifts, and distinct repeated-core shifts (since
   `1 + q ^ n.factorization q` is coprime to `q`):
   `n.factorization q = (2 ^ n.factorization 2 + 1).factorization q +`
   `(∑ p ∈ S, (p + 1).factorization q) + ∑ r ∈ R.erase q, (1 + r ^ n.factorization r).factorization q`.
3. `not_dvd_seed_of_mod_eight_eq_seven`: by quadratic reciprocity (`IsSquare (2 : ZMod q)` with
   `(q - 1) / 2` odd), no prime `q` with `q % 8 = 7` can ever divide `2 ^ a + 1`.
4. `small_repeated_lt_eleven_le_three`: at most `3` primes of `R` satisfy `q < 11` (`{3, 5, 7}`).

Since every `q in R` has `2 <= n.factorization q` while `exists p in S, q | p + 1` gives
`1 <= ∑ p ∈ S, (p + 1).factorization q`, every remaining `q >= 11` falls into one of three
mutually exclusive valuation-source regimes:
- `H1` (`S`-quadratic/multi-supplied): `2 <= ∑ p ∈ S, (p + 1).factorization q` (`q^2 | ∏_{p ∈ S} (p + 1)`).
- `H2` (seed-co-supplied): `(∑ p ∈ S, (p + 1).factorization q) = 1`, `q | 2 ^ n.factorization 2 + 1`,
  and `q % 8 != 7`.
- `H3` (core-cross-fed): `(∑ p ∈ S, (p + 1).factorization q) = 1`, `¬ q | 2 ^ n.factorization 2 + 1`,
  `2 <= R.card`, and `exists r in R.erase q, q | 1 + r ^ n.factorization r`.

Credit: @dguera
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R4

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

/-- Uniform bound on repeated odd primes `q >= 11` whose total `q`-adic valuation across
simple-prime shifts satisfies `2 <= ∑ p ∈ S, (p + 1).factorization q`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → 1 ≤ n.factorization 2 →
    (R.filter (fun q => 11 ≤ q ∧ 2 ≤ ∑ p ∈ S, (p + 1).factorization q)).card ≤ K

/-- Uniform bound on repeated odd primes `q >= 11` supplied to the exact first power by `S`
and co-supplied by the dyadic seed `2 ^ n.factorization 2 + 1` (which forces `q % 8 != 7`). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → 1 ≤ n.factorization 2 →
    (R.filter (fun q => 11 ≤ q ∧ q % 8 ≠ 7 ∧
      (∑ p ∈ S, (p + 1).factorization q) = 1 ∧
      q ∣ 2 ^ n.factorization 2 + 1)).card ≤ K

/-- Uniform bound on repeated odd primes `q >= 11` supplied to the exact first power by `S`,
coprime to `2 ^ n.factorization 2 + 1`, and cross-fed by another repeated prime power in `R`. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → 1 ≤ n.factorization 2 → 2 ≤ R.card →
    (R.filter (fun q => 11 ≤ q ∧
      (∑ p ∈ S, (p + 1).factorization q) = 1 ∧
      ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧
      ∃ r ∈ R.erase q, q ∣ 1 + r ^ n.factorization r)).card ≤ K

theorem prod_factorization_eq_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod0 : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Nat.factorization_mul ha0 hprod0, Finsupp.coe_add, Pi.add_apply, ih hs0]

theorem repeated_odd_facts {n q : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    q.Prime ∧ q ≠ 2 ∧ 2 ≤ n.factorization q := by
  obtain ⟨hqf, hq2, hq1⟩ := Finset.mem_filter.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqf
  have hne0 : n.factorization q ≠ 0 := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hqf
  exact ⟨hqp, hq2, by omega⟩

/-- Every unitary perfect number `n` with at least two simple odd prime factors is even. -/
theorem one_le_two_factorization {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS2 : 2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    1 ≤ n.factorization 2 := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have h1lt : 1 < S.card := by change 2 ≤ S.card at hS2; omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1lt
  have hp₁M : p₁ ∈ n.primeFactors := (Finset.mem_filter.mp hp₁).1
  have hp₂M : p₂ ∈ n.primeFactors := (Finset.mem_filter.mp hp₂).1
  have hp₁_odd : Odd p₁ :=
    (Nat.prime_of_mem_primeFactors hp₁M).odd_of_ne_two (Finset.mem_filter.mp hp₁).2.1
  have hp₂_odd : Odd p₂ :=
    (Nat.prime_of_mem_primeFactors hp₂M).odd_of_ne_two (Finset.mem_filter.mp hp₂).2.1
  have hd₁ : 2 ∣ 1 + p₁ ^ n.factorization p₁ := by
    rw [(Finset.mem_filter.mp hp₁).2.2, pow_one]
    obtain ⟨k, hk⟩ := hp₁_odd; exact ⟨k + 1, by omega⟩
  have hd₂ : 2 ∣ 1 + p₂ ^ n.factorization p₂ := by
    rw [(Finset.mem_filter.mp hp₂).2.2, pow_one]
    obtain ⟨k, hk⟩ := hp₂_odd; exact ⟨k + 1, by omega⟩
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h4dvd : 4 ∣ 2 * n := by
    rw [← hsum]
    have hmul : 4 ∣ (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) :=
      Nat.mul_dvd_mul hd₁ hd₂
    rw [← Finset.prod_pair (f := fun p => 1 + p ^ n.factorization p) hne] at hmul
    exact hmul.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have h2dvd : 2 ∣ n := by obtain ⟨k, hk⟩ := h4dvd; exact ⟨k, by omega⟩
  have hpos2 : 1 ≤ n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2dvd
  omega

/-- Exact `q`-adic valuation conservation across the seed, simple shifts, and distinct core shifts. -/
theorem repeated_valuation_conservation {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ n.factorization 2)
    (hqR : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    n.factorization q = (2 ^ n.factorization 2 + 1).factorization q +
      (∑ p ∈ S, (p + 1).factorization q) +
      ∑ r ∈ R.erase q, (1 + r ^ n.factorization r).factorization q := by
  classical
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  obtain ⟨hqp, hq2, hqfac2⟩ := repeated_odd_facts hqR
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  let f := fun r : ℕ => 1 + r ^ n.factorization r
  have hpart : n.primeFactors.erase 2 = S ∪ R := by
    ext r
    simp only [S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S R := by
    refine Finset.disjoint_left.mpr fun r hrS hrR => ?_
    exact (Finset.mem_filter.mp hrR).2.2 (Finset.mem_filter.mp hrS).2.2
  have hprod_split : ∏ r ∈ n.primeFactors, f r =
      (2 ^ n.factorization 2 + 1) * ((∏ p ∈ S, (p + 1)) * (∏ r ∈ R, f r)) := by
    rw [← Finset.mul_prod_erase n.primeFactors f h2mem, hpart, Finset.prod_union hdisj]
    have hf2 : f 2 = 2 ^ n.factorization 2 + 1 := by dsimp [f]; rw [add_comm]
    have hfS : ∏ p ∈ S, f p = ∏ p ∈ S, (p + 1) := by
      apply Finset.prod_congr rfl
      intro p hpS
      dsimp [f]
      rw [(Finset.mem_filter.mp hpS).2.2, pow_one, add_comm]
    rw [hf2, hfS]
  have hS0 : (∏ p ∈ S, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hR0 : (∏ r ∈ R, f r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => by dsimp [f]; positivity
  have hval := congrArg (fun m : ℕ => m.factorization q) (hprod_split.symm.trans hsum)
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero hS0 hR0),
    Nat.factorization_mul hS0 hR0,
    Nat.factorization_mul (by decide : 2 ≠ 0) hpos.ne',
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add,
    prod_factorization_eq_sum S (fun p => p + 1) (fun _ _ => by positivity) q,
    prod_factorization_eq_sum R f (fun _ _ => by dsimp [f]; positivity) q] at hval
  have hself0 : (f q).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hqdvd_pow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have hqdvd1 : q ∣ 1 := (Nat.dvd_add_left hqdvd_pow).mp hdvd
    exact hqp.not_dvd_one hqdvd1
  have herase := Finset.add_sum_erase R (fun r => (f r).factorization q) hqR
  rw [hself0, zero_add] at herase
  rw [← herase, ← add_assoc] at hval
  exact hval.symm

/-- Quadratic-reciprocity seed exclusion: no prime `q` with `q % 8 = 7` divides `2 ^ a + 1`. -/
theorem not_dvd_seed_of_mod_eight_eq_seven {q a : ℕ} (hq : q.Prime) (hm8 : q % 8 = 7) :
    ¬ q ∣ 2 ^ a + 1 := by
  intro hdvd
  have hq7 : 7 ≤ q := by omega
  have hq_ne2 : q ≠ 2 := by omega
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq_ne2).mpr (Or.inr hm8)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [mul_zero] at hx
    have hdiv2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hx)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
    omega
  let m := (q - 1) / 2
  have hm_mul : 2 * m = q - 1 := by dsimp [m]; omega
  have hm_odd : Odd m := ⟨q / 8 * 2 + 1, by dsimp [m]; omega⟩
  have hpow1 : (2 : ZMod q) ^ m = 1 := by
    calc (2 : ZMod q) ^ m = (x * x) ^ m := by rw [hx]
      _ = (x ^ 2) ^ m := by rw [sq]
      _ = x ^ (2 * m) := by rw [← pow_mul]
      _ = x ^ (q - 1) := by rw [hm_mul]
      _ = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hdvd
  have hn : (2 : ZMod q) ^ a = -1 := by linear_combination hz
  have hbad : (1 : ZMod q) = -1 := calc
    (1 : ZMod q) = ((2 : ZMod q) ^ m) ^ a := by simp [hpow1]
    _ = ((2 : ZMod q) ^ a) ^ m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = -1 := by rw [hn, hm_odd.neg_one_pow]
  have htwo0 : (2 : ZMod q) = 0 := by linear_combination hbad
  have hdiv2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using htwo0)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
  omega

/-- At most three repeated odd primes of `n` are `< 11` (`{3, 5, 7}`). -/
theorem small_repeated_lt_eleven_le_three (n : ℕ) :
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
      (fun q => q < 11)).card ≤ 3 := by
  have hsub :
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter (fun q => q < 11) ⊆
        ({3, 5, 7} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqR, hq11⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hq2, _⟩ := repeated_odd_facts hqR
    have hq_odd : Odd q := hqp.odd_of_ne_two hq2
    have hq_ge2 := hqp.two_le
    obtain ⟨k, hk⟩ := hq_odd
    have h9 : q ≠ 9 := fun h => by subst h; norm_num at hqp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans (by decide)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2.H1 := by
  classical
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ ⟨K3, hK3⟩
  refine ⟨3 + K1 + K2 + K3, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have ha1 : 1 ≤ n.factorization 2 := one_le_two_factorization hn ((by decide : 2 ≤ 4).trans hS4)
  let Target := R.filter (fun q => ∃ p ∈ S, q ∣ p + 1)
  let D0 := R.filter (fun q => q < 11)
  let D1 := R.filter (fun q => 11 ≤ q ∧ 2 ≤ ∑ p ∈ S, (p + 1).factorization q)
  let D2 := R.filter (fun q => 11 ≤ q ∧ q % 8 ≠ 7 ∧
    (∑ p ∈ S, (p + 1).factorization q) = 1 ∧
    q ∣ 2 ^ n.factorization 2 + 1)
  let D3 := R.filter (fun q => 11 ≤ q ∧
    (∑ p ∈ S, (p + 1).factorization q) = 1 ∧
    ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧
    ∃ r ∈ R.erase q, q ∣ 1 + r ^ n.factorization r)
  have hcover : Target ⊆ D0 ∪ D1 ∪ D2 ∪ D3 := by
    intro q hqT
    obtain ⟨hqR, p₀, hp₀S, hqp₀⟩ := Finset.mem_filter.mp hqT
    by_cases hq11 : q < 11
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqR, hq11⟩)))
    · have hqge11 : 11 ≤ q := by omega
      obtain ⟨hqp, _, hqfac2⟩ := repeated_odd_facts hqR
      have hp₀_pos : 1 ≤ (p₀ + 1).factorization q :=
        hqp.factorization_pos_of_dvd (by positivity) hqp₀
      have hsum_pos : 1 ≤ ∑ p ∈ S, (p + 1).factorization q :=
        hp₀_pos.trans (Finset.single_le_sum (f := fun p => (p + 1).factorization q)
          (fun _ _ => Nat.zero_le _) hp₀S)
      by_cases hsum2 : 2 ≤ ∑ p ∈ S, (p + 1).factorization q
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqR, hqge11, hsum2⟩)))
      · have hsum1 : (∑ p ∈ S, (p + 1).factorization q) = 1 := by omega
        by_cases hseed : q ∣ 2 ^ n.factorization 2 + 1
        · have hm8 : q % 8 ≠ 7 := fun h7 => not_dvd_seed_of_mod_eight_eq_seven hqp h7 hseed
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hqR, hqge11, hm8, hsum1, hseed⟩))
        · have hcons := repeated_valuation_conservation hn ha1 hqR
          change n.factorization q = (2 ^ n.factorization 2 + 1).factorization q +
            (∑ p ∈ S, (p + 1).factorization q) +
            ∑ r ∈ R.erase q, (1 + r ^ n.factorization r).factorization q at hcons
          have hseed0 : (2 ^ n.factorization 2 + 1).factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hseed
          have hcore_pos : 1 ≤ ∑ r ∈ R.erase q, (1 + r ^ n.factorization r).factorization q := by
            omega
          obtain ⟨r, hr_mem, hr_pos⟩ :
              ∃ r ∈ R.erase q, 0 < (1 + r ^ n.factorization r).factorization q := by
            by_contra hall0
            push Not at hall0
            have h0 : ∑ r ∈ R.erase q, (1 + r ^ n.factorization r).factorization q = 0 :=
              Finset.sum_eq_zero fun r hr => Nat.le_zero.mp (hall0 r hr)
            omega
          have hrdvd : q ∣ 1 + r ^ n.factorization r :=
            Nat.dvd_of_factorization_pos hr_pos.ne'
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hqR, hqge11, hsum1, hseed, r, hr_mem, hrdvd⟩)
  have hD0 : D0.card ≤ 3 := small_repeated_lt_eleven_le_three n
  have hD1 : D1.card ≤ K1 := hK1 n hn hS4 ha1
  have hD2 : D2.card ≤ K2 := hK2 n hn hS4 ha1
  have hD3 : D3.card ≤ K3 := by
    by_cases hR2 : 2 ≤ R.card
    · exact hK3 n hn hS4 ha1 hR2
    · have hempty : D3 = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun q hqD3 => ?_
        obtain ⟨hqR, _, _, _, r, hr_erase, _⟩ := Finset.mem_filter.mp hqD3
        obtain ⟨hr_ne, hrR⟩ := Finset.mem_erase.mp hr_erase
        have h1lt : 1 < R.card := Finset.one_lt_card.mpr ⟨q, hqR, r, hrR, hr_ne.symm⟩
        omega
      rw [hempty]
      simp
  have hc0 := Finset.card_le_card hcover
  have hc1 := Finset.card_union_le (D0 ∪ D1 ∪ D2) D3
  have hc2 := Finset.card_union_le (D0 ∪ D1) D2
  have hc3 := Finset.card_union_le D0 D1
  dsimp only [Target] at hc0
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R4
