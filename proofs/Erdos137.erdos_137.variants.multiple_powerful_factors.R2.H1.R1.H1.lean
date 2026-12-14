import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H1_R1

-- Step Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H1.R1.H1: hypothesis H1 of reduction Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H1.R1
-- Credit: @NickPlaysCrypto
-- H1 := ∀ D k : ℕ, ∀ᶠ n in Filter.atTop, ∀ m : ℕ, 0 < m → m ≤ n →     ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧       p ∣ (∏ x ∈ Finset.Ioc m (m + n), x) ∧ ¬ p ^ 2 ∣ (∏ x ∈ Finset.Ioc m (m + n), x)

/-
Dyadic-window singly-dividing primes via Erdős's central binomial factorization bound:
For t = (m + n) / 2, every prime p ∈ (t, 2t] lies in (m, m + n] and satisfies 2p > m + n,
so p divides ∏_{x ∈ Ioc m (m + n)} x to exact exponent 1. Splitting the prime factorization
of centralBinom t at 2t/3 and t shows centralBinom t ≤ (2t)^sqrt(2t) * 4^(2t/3) * (2t)^|Q|,
where Q is the set of primes in (t, 2t]. Comparing with 4^t < t * centralBinom t forces
|Q| ≥ k for all sufficiently large t.
-/

open Finset Nat

private theorem pow_four_le_two_pow {m : ℕ} (hm : 16 ≤ m) : m ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have hk1 : 16 ≤ k := hk
      have hk2 : 16 * k ≤ k ^ 2 := by nlinarith
      have hk3 : 16 * k ^ 2 ≤ k ^ 3 := by nlinarith
      have hk4 : 16 * k ^ 3 ≤ k ^ 4 := by nlinarith
      have h1 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 4 := by nlinarith
      nlinarith
    calc (k + 1) ^ 4 ≤ 2 * k ^ 4 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private theorem centralBinom_le_with_top_primes (t : ℕ) (ht : 2 < t) :
    let Q := (Finset.Ioc t (2 * t)).filter Nat.Prime
    t.centralBinom ≤ (2 * t) ^ Nat.sqrt (2 * t) * 4 ^ (2 * t / 3) * (2 * t) ^ Q.card := by
  dsimp only
  set Q := (Finset.Ioc t (2 * t)).filter Nat.Prime
  have ht_pos : 0 < t := by omega
  have h2t_pos : 1 ≤ 2 * t := by omega
  let f : ℕ → ℕ := fun p => p ^ t.centralBinom.factorization p
  have hlow_eq :
      ∏ p ∈ (Finset.range (2 * t / 3 + 1)).filter Nat.Prime, f p =
      ∏ p ∈ Finset.range (2 * t / 3 + 1), f p := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime t.centralBinom h, pow_zero]
  have hdisj : Disjoint (Finset.range (2 * t / 3 + 1)) Q := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_range] at hp1
    have hp2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hsub : Finset.range (2 * t / 3 + 1) ∪ Q ⊆ Finset.range (2 * t + 1) := by
    intro p hp
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rw [Finset.mem_range] at hp1; omega
    · have hp2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).2
      omega
  have hsplit : t.centralBinom = (∏ p ∈ Finset.range (2 * t / 3 + 1), f p) * (∏ p ∈ Q, f p) := by
    rw [← Finset.prod_union hdisj]
    refine (Eq.trans ?_ t.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset hsub
    intro p hp hpnot
    rw [Finset.mem_range] at hp
    have hnot1 : ¬ p < 2 * t / 3 + 1 := fun h => hpnot (Finset.mem_union_left _ (Finset.mem_range.mpr h))
    have hnot2 : ¬ (t < p ∧ p ≤ 2 * t ∧ p.Prime) := fun ⟨h1, h2, h3⟩ =>
      hpnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, h3⟩))
    dsimp only [f]
    by_cases hpP : p.Prime
    · have hpt : p ≤ t := by by_contra hgt; exact hnot2 ⟨by omega, by omega, hpP⟩
      have h3p : 2 * t < 3 * p := by omega
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul ht hpt h3p, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime t.centralBinom hpP, pow_zero]
  have hlow_bound : ∏ p ∈ Finset.range (2 * t / 3 + 1), f p ≤
      (2 * t) ^ Nat.sqrt (2 * t) * 4 ^ (2 * t / 3) := by
    let S := (Finset.range (2 * t / 3 + 1)).filter Nat.Prime
    rw [← hlow_eq, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * t))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * t)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * t))).card = Nat.sqrt (2 * t) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right h2t_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * t / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hQ_bound : ∏ p ∈ Q, f p ≤ (2 * t) ^ Q.card := by
    calc ∏ p ∈ Q, f p ≤ ∏ _p ∈ Q, (2 * t) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * t) ^ Q.card := Finset.prod_const (2 * t)
  rw [hsplit]
  exact Nat.mul_le_mul hlow_bound hQ_bound

private theorem card_primes_Ioc_ge (k t : ℕ) (ht : max 1000000 ((k + 2) ^ 2) ≤ t) :
    k ≤ ((Finset.Ioc t (2 * t)).filter Nat.Prime).card := by
  by_contra hlt
  push Not at hlt
  set Q := (Finset.Ioc t (2 * t)).filter Nat.Prime
  have ht1 : 1000000 ≤ t := (le_max_left _ _).trans ht
  have htk : (k + 2) ^ 2 ≤ t := (le_max_right _ _).trans ht
  have hcb := centralBinom_le_with_top_primes t (by omega)
  have h4 := Nat.four_pow_lt_mul_centralBinom t (by omega)
  have hQle : Q.card ≤ k := hlt.le
  set a := Nat.sqrt (2 * t)
  set b := Nat.sqrt (a + 1)
  set r := b + 1
  have ha_le : a ^ 2 ≤ 2 * t := by simpa [sq] using Nat.sqrt_le (2 * t)
  have ha_lt : 2 * t < (a + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (2 * t)
  have hb_le : b ^ 2 ≤ a + 1 := by simpa [sq] using Nat.sqrt_le (a + 1)
  have hb_lt : a + 1 < r ^ 2 := by simpa [sq, r] using Nat.lt_succ_sqrt (a + 1)
  have ha_ge_1400 : 1400 ≤ a := by
    by_contra h
    have : (a + 1) ^ 2 ≤ 1400 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have ha_ge_k : k + 1 ≤ a := by
    by_contra h
    have : (a + 1) ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hb_ge_16 : 16 ≤ b := by
    by_contra h
    have : r ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hr_ge_16 : 16 ≤ r := by omega
  have h2t_lt_r4 : 2 * t < r ^ 4 := by
    have h1 : (a + 1) ^ 2 < (r ^ 2) ^ 2 := Nat.pow_lt_pow_left hb_lt (by norm_num)
    calc 2 * t < (a + 1) ^ 2 := ha_lt
      _ < (r ^ 2) ^ 2 := h1
      _ = r ^ 4 := by ring
  have h2t_le_2r : 2 * t ≤ 2 ^ r := h2t_lt_r4.le.trans (pow_four_le_two_pow hr_ge_16)
  have hr2_le : r ^ 2 ≤ 3 * a := by
    dsimp [r]
    nlinarith
  have hexp_bound : 2 * r * (a + k + 1) ≤ t := by
    have hsq1 : (2 * r * (a + k + 1)) ^ 2 ≤ (4 * r * a) ^ 2 := by
      have : 2 * r * (a + k + 1) ≤ 4 * r * a := by nlinarith
      exact Nat.pow_le_pow_left this 2
    have hsq2 : (4 * r * a) ^ 2 ≤ 48 * a ^ 3 := by
      have : (4 * r * a) ^ 2 = 16 * r ^ 2 * a ^ 2 := by ring
      rw [this]
      nlinarith
    have hsq3 : 48 * a ^ 3 ≤ t ^ 2 := by
      have h1 : 4 * (48 * a ^ 3) ≤ a ^ 4 := by nlinarith
      have h2 : a ^ 4 ≤ (2 * t) ^ 2 := by
        calc a ^ 4 = (a ^ 2) ^ 2 := by ring
          _ ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left ha_le 2
      nlinarith
    have hsq : (2 * r * (a + k + 1)) ^ 2 ≤ t ^ 2 := hsq1.trans (hsq2.trans hsq3)
    by_contra hgt
    have : t ^ 2 < (2 * r * (a + k + 1)) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have hmul_assoc : 2 * (r * (a + k + 1)) = 2 * r * (a + k + 1) := by ring
  have hrem : r * (a + k + 1) ≤ 2 * (t - 2 * t / 3) := by omega
  have hpow_le : t * (2 * t) ^ a * (2 * t) ^ Q.card ≤ 4 ^ (t - 2 * t / 3) := by
    have h1 : t * (2 * t) ^ a * (2 * t) ^ Q.card ≤ (2 * t) ^ (a + k + 1) := by
      calc t * (2 * t) ^ a * (2 * t) ^ Q.card
          ≤ (2 * t) * (2 * t) ^ a * (2 * t) ^ k :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
              (Nat.pow_le_pow_right (by omega) hQle)
        _ = (2 * t) ^ (a + k + 1) := by ring
    have h2 : (2 * t) ^ (a + k + 1) ≤ 2 ^ (r * (a + k + 1)) := by
      calc (2 * t) ^ (a + k + 1) ≤ (2 ^ r) ^ (a + k + 1) := Nat.pow_le_pow_left h2t_le_2r _
        _ = 2 ^ (r * (a + k + 1)) := (pow_mul 2 r _).symm
    have h3 : 2 ^ (r * (a + k + 1)) ≤ 4 ^ (t - 2 * t / 3) := by
      calc 2 ^ (r * (a + k + 1)) ≤ 2 ^ (2 * (t - 2 * t / 3)) := Nat.pow_le_pow_right (by norm_num) hrem
        _ = (2 ^ 2) ^ (t - 2 * t / 3) := pow_mul 2 2 _
        _ = 4 ^ (t - 2 * t / 3) := by norm_num
    exact h1.trans (h2.trans h3)
  have htotal : t * t.centralBinom ≤ 4 ^ t := by
    calc t * t.centralBinom
        ≤ t * ((2 * t) ^ a * 4 ^ (2 * t / 3) * (2 * t) ^ Q.card) := Nat.mul_le_mul_left t hcb
      _ = (t * (2 * t) ^ a * (2 * t) ^ Q.card) * 4 ^ (2 * t / 3) := by ring
      _ ≤ 4 ^ (t - 2 * t / 3) * 4 ^ (2 * t / 3) := Nat.mul_le_mul_right _ hpow_le
      _ = 4 ^ (t - 2 * t / 3 + 2 * t / 3) := (pow_add 4 _ _).symm
      _ = 4 ^ t := by rw [Nat.sub_add_cancel (by omega)]
  omega

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H1_R1.H1 := by
  intro _D k
  rw [Filter.eventually_atTop]
  refine ⟨2 * max 1000000 ((k + 2) ^ 2), fun n hn m hmpos hmn => ?_⟩
  let t := (m + n) / 2
  have ht_ge : max 1000000 ((k + 2) ^ 2) ≤ t := by dsimp [t]; omega
  let Q := (Finset.Ioc t (2 * t)).filter Nat.Prime
  have hQcard : k ≤ Q.card := card_primes_Ioc_ge k t ht_ge
  obtain ⟨P, hPQ, hPcard⟩ := Finset.exists_subset_card_eq hQcard
  refine ⟨P, hPcard, fun p hp => ?_⟩
  have hpQ := Finset.mem_filter.mp (hPQ hp)
  have hpIoc := Finset.mem_Ioc.mp hpQ.1
  have hpPrime : p.Prime := hpQ.2
  have hpm : m < p := by dsimp [t] at hpIoc; omega
  have hpmn : p ≤ m + n := by dsimp [t] at hpIoc; omega
  have hpMem : p ∈ Finset.Ioc m (m + n) := Finset.mem_Ioc.mpr ⟨hpm, hpmn⟩
  refine ⟨hpPrime, Finset.dvd_prod_of_mem (fun x => x) hpMem, ?_⟩
  intro hdvd2
  have hprod : ∏ x ∈ Finset.Ioc m (m + n), x = p * ∏ x ∈ (Finset.Ioc m (m + n)).erase p, x :=
    (Finset.mul_prod_erase (Finset.Ioc m (m + n)) (fun x => x) hpMem).symm
  rw [hprod, sq] at hdvd2
  have hdvd_rest : p ∣ ∏ x ∈ (Finset.Ioc m (m + n)).erase p, x :=
    (Nat.mul_dvd_mul_iff_left hpPrime.pos).mp hdvd2
  obtain ⟨x, hx, hpx⟩ := (hpPrime.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd_rest
  have hxne : x ≠ p := (Finset.mem_erase.mp hx).1
  have hxIoc := Finset.mem_Ioc.mp (Finset.mem_erase.mp hx).2
  obtain ⟨q, rfl⟩ := hpx
  have hq2 : 2 ≤ q := by
    by_contra hq
    interval_cases q
    · simp at hxIoc
    · exact hxne (mul_one p)
  have h2p_gt : m + n < 2 * p := by dsimp [t] at hpIoc; omega
  have hxp : 2 * p ≤ p * q := by nlinarith
  omega
