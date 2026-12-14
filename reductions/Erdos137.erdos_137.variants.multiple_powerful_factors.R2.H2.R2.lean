import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2
import Mathlib.RingTheory.Radical.NatInt

/-!
# Seven shifts and a primitive triple with one small summand

Reduction of the fixed-window step of @FelixDou. The identity used to
construct the triples in H2 is from the comment on that reduction.
H1 only concerns c^3 ≤ rad(abc)^5 when a^5 ≤ c. No variable exponent
or uniform estimate over all primitive triples occurs in the statement.

Write D(x) for the product of primes occurring exactly once in x.
If D(x)^48 ≤ t for seven terms in (t,t+11], their radicals have product
Z with Z^12 ≤ t^43 for all sufficiently large t. Our two inputs give
t^18 ≤ C Z^5 instead. Raising this to the twelfth power saves a factor t.
-/

open Filter UniqueFactorizationMonoid
open scoped BigOperators

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2

/-- A fixed power bound for primitive triples with a small first summand. -/
def H1 : Prop :=
  ∀ᶠ c : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    a + b = c → a ^ 5 ≤ c → c ^ 3 ≤ radical (a * b * c) ^ 5

/-- Produce such a triple and control its radical by seven terms of the window. -/
def H2 : Prop :=
  ∀ᶠ t : ℕ in atTop, ∃ s : Finset ℕ, s ⊆ Finset.Ioc t (t + 11) ∧ s.card = 7 ∧
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
      a ^ 5 ≤ c ∧ t ≤ c ∧ t ^ 6 ≤ 34560 * c ∧
      radical (a * b * c) ≤ 6 * ∏ x ∈ s, radical x

-- @nathanrblum-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R1.lean#L23-L42 (via LTS Wiki)
lemma radical_sq_le_single (n : ℕ) (hn : n ≠ 0) :
    radical n ^ 2 ≤ n * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ^ 2 ∣ n), p := by
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ 2 := by
      rw [Nat.radical_eq_prod_primeFactors, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors,
        p ^ n.factorization p * (if ¬ p ^ 2 ∣ n then p else 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      by_cases hd : p ^ 2 ∣ n
      · simpa [hd] using Nat.pow_le_pow_right hprime.pos
          ((hprime.pow_dvd_iff_le_factorization hn).mp hd)
      · have hpos := hprime.factorization_pos_of_dvd hn hdvd
        have hlt : ¬ 2 ≤ n.factorization p :=
          fun h => hd ((hprime.pow_dvd_iff_le_factorization hn).mpr h)
        have he : n.factorization p = 1 := by omega
        rw [if_pos hd, he, pow_one, pow_two]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, Finset.prod_filter]

lemma seven_upper {t : ℕ} (ht : 2 ^ 336 ≤ t) (_ht' : 11 ≤ t)
    {s : Finset ℕ} (hs : s ⊆ Finset.Ioc t (t + 11)) (hc : s.card = 7)
    (h : ∀ x ∈ s, (∏ p ∈ x.primeFactors.filter (fun p => ¬ p ^ 2 ∣ x), p) ^ 48 ≤ t) :
    (∏ x ∈ s, radical x) ^ 12 ≤ t ^ 43 := by
  have per_term (x : ℕ) (hx : x ∈ s) :
      radical x ^ 96 ≤ (2 * t) ^ 48 * t := by
    have hb := Finset.mem_Ioc.mp (hs hx)
    calc
      _ = (radical x ^ 2) ^ 48 := by rw [← pow_mul]
      _ ≤ (x * ∏ p ∈ x.primeFactors.filter (fun p => ¬ p ^ 2 ∣ x), p) ^ 48 :=
        Nat.pow_le_pow_left (radical_sq_le_single x (by omega)) _
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (h x hx)
  have bound : ((∏ x ∈ s, radical x) ^ 12) ^ 8 ≤ (t ^ 43) ^ 8 := by
    calc
      _ = ∏ x ∈ s, radical x ^ 96 := by rw [← pow_mul, Finset.prod_pow]
      _ ≤ ∏ _x ∈ s, (2 * t) ^ 48 * t := Finset.prod_le_prod' per_term
      _ = ((2 * t) ^ 48 * t) ^ 7 := by rw [Finset.prod_const, hc]
      _ = 2 ^ 336 * t ^ 343 := by
        rw [mul_pow, ← pow_mul, mul_pow, mul_assoc, ← pow_add]
      _ ≤ t * t ^ 343 := Nat.mul_le_mul_right _ ht
      _ = (t ^ 43) ^ 8 := by ring
  exact le_of_not_gt fun hgt => (not_lt_of_ge bound) (Nat.pow_lt_pow_left hgt (by decide))

lemma lower {t a b c z : ℕ} (hc : t ^ 6 ≤ 34560 * c)
    (hr : radical (a * b * c) ≤ 6 * z)
    (hab : c ^ 3 ≤ radical (a * b * c) ^ 5) :
    t ^ 18 ≤ (34560 ^ 3 * 6 ^ 5) * z ^ 5 := by
  calc
    _ = (t ^ 6) ^ 3 := by rw [← pow_mul]
    _ ≤ (34560 * c) ^ 3 := Nat.pow_le_pow_left hc _
    _ = 34560 ^ 3 * c ^ 3 := by rw [mul_pow]
    _ ≤ 34560 ^ 3 * (6 * z) ^ 5 :=
      Nat.mul_le_mul_left _ (hab.trans (Nat.pow_le_pow_left hr _))
    _ = _ := by rw [mul_pow, ← mul_assoc]

lemma incompatible {t z K : ℕ} (ht : K ^ 12 < t)
    (hu : z ^ 12 ≤ t ^ 43) (hl : t ^ 18 ≤ K * z ^ 5) : False := by
  have hp : 0 < t := by omega
  have bad : t ^ 216 < t ^ 216 := by
    calc
      _ = (t ^ 18) ^ 12 := by rw [← pow_mul]
      _ ≤ (K * z ^ 5) ^ 12 := Nat.pow_le_pow_left hl _
      _ = K ^ 12 * (z ^ 12) ^ 5 := by ring
      _ ≤ K ^ 12 * (t ^ 43) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ < t * (t ^ 43) ^ 5 := Nat.mul_lt_mul_of_pos_right ht (by positivity)
      _ = _ := by ring
  exact (lt_irrefl _) bad

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H2 := by
  intro triples windows
  obtain ⟨N, hN⟩ := eventually_atTop.1 triples
  refine ⟨11, 48, by decide, by decide, ?_⟩
  filter_upwards [windows, eventually_ge_atTop N, eventually_ge_atTop (11 : ℕ),
    eventually_ge_atTop (2 ^ 336 : ℕ),
    eventually_gt_atTop ((34560 ^ 3 * 6 ^ 5 : ℕ) ^ 12)] with t hw ht ht' ht'' hlarge
  obtain ⟨s, hs, hcard, a, b, c, ha, hb, hab, heq, hsmall, htc, hc, hr⟩ := hw
  have hl := lower hc hr (hN c (ht.trans htc) a b ha hb hab heq hsmall)
  by_contra h
  push Not at h
  exact incompatible hlarge (seven_upper ht'' ht' hs hcard (fun x hx => h x (hs hx))) hl

end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2
