import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

-- Reduction OeisA67720.prime_add_one_of_a.R2.H3.R1 of step OeisA67720.prime_add_one_of_a.R2.H3
-- Proves unconditionally under R2.H3 that:
-- 1. k < rad_odd(k^2 + 1), so some odd prime s = 1 (mod 4) divides k^2 + 1 with exponent 1.
-- 2. The squarefull excess (k^2 + 1) / rad(k^2 + 1) divides (k + 1).totient.
-- 3. omega(k^2 + 1) >= 3 for all k, and omega(k^2 + 1) >= 4 when k is odd.
-- 4. 64 divides k * (k + 1).totient (hence 64 divides (k + 1).totient when k is odd).
-- 5. When k is odd, omega(k + 1) >= 3; when k is even and omega(k + 1) = 2, the other prime r < 2 * p.
-- Splits the remaining space into three mutually disjoint subproblems H1, H2, H3.

namespace OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1

private lemma prime_factor_totient_bound {p n : ℕ} (hp : p.Prime) (hn : p ∣ n) :
    p * n.totient ≤ (p - 1) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl⟩ := hn
    by_cases hm : m = 0
    · simp [hm]
    by_cases hd : p ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) hp.one_lt
      have h := Nat.mul_le_mul_left p (ih m hlt hd)
      nlinarith
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have h := Nat.mul_le_mul_left (p * (p - 1)) m.totient_le
      nlinarith

private lemma not_four_dvd_sq_add_one (k : ℕ) : ¬ 4 ∣ k ^ 2 + 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · intro ⟨t, ht⟩
    have : (m + m) ^ 2 + 1 = 4 * m ^ 2 + 1 := by ring
    omega
  · intro ⟨t, ht⟩
    have : (2 * m + 1) ^ 2 + 1 = 4 * (m ^ 2 + m) + 2 := by ring
    omega

private lemma prime_mod_four_of_dvd_sq_add_one {k p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ k ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  right
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(k : ZMod p), ?_⟩
    have h0 : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    rw [← sq]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  omega

private lemma pair_with {S : Finset ℕ} {p : ℕ} (hc : S.card = 2) (hp : p ∈ S) :
    ∃ s, p ≠ s ∧ S = {p, s} := by
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hc
  rw [hS] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨y, hxy, hS⟩
  · exact ⟨x, hxy.symm, by rw [hS, Finset.pair_comm]⟩

private lemma odd_primeFactors_nonempty {k : ℕ} (hk : 3 ≤ k) :
    ((k ^ 2 + 1).primeFactors.erase 2).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hz : k ^ 2 + 1 ≠ 0 := by positivity
  have hprod := Nat.prod_primeFactors_pow_factorization hz
  have hsub : (k ^ 2 + 1).primeFactors ⊆ {2} := by
    intro r hr
    by_contra hr2
    rw [Finset.mem_singleton] at hr2
    have hmem : r ∈ (k ^ 2 + 1).primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hr2, hr⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty r hmem
  rcases Finset.subset_singleton_iff.mp hsub with h0 | h2
  · rw [h0] at hprod
    simp at hprod
    nlinarith
  · rw [h2, Finset.prod_singleton] at hprod
    set e := (k ^ 2 + 1).factorization 2
    by_cases he : 2 ≤ e
    · have h4 : 4 ∣ k ^ 2 + 1 := by
        rw [hprod]
        exact dvd_trans (show 4 ∣ 2 ^ 2 by decide) (pow_dvd_pow 2 he)
      exact not_four_dvd_sq_add_one k h4
    · interval_cases e <;> nlinarith

private lemma prod_sub_one_erase_two (S : Finset ℕ) :
    ∏ r ∈ S, (r - 1) = ∏ r ∈ S.erase 2, (r - 1) := by
  by_cases h2 : 2 ∈ S
  · have h := (Finset.mul_prod_erase S (fun r => r - 1) h2).symm
    simpa using h
  · rw [Finset.erase_eq_of_notMem h2]

private lemma odd_radical_gt {k : ℕ} (hk : 3 ≤ k)
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient) :
    k < ∏ r ∈ (k ^ 2 + 1).primeFactors.erase 2, r := by
  let S := (k ^ 2 + 1).primeFactors
  let So := S.erase 2
  let B := ∏ r ∈ So, (r - 1)
  have hb : 0 < B := by
    apply Finset.prod_pos
    intro r hr
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).two_le
    omega
  have hd : k ∣ B := by
    have h := Nat.totient_mul_prod_primeFactors (k ^ 2 + 1)
    rw [heq, prod_sub_one_erase_two S] at h
    change k * _ * _ = (k ^ 2 + 1) * B at h
    have hv : k ∣ (k ^ 2 + 1) * B := by
      rw [← h]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [add_mul, one_mul] at hv
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (dvd_pow_self k (by decide : 2 ≠ 0)) B)).mpr hv
  refine lt_of_le_of_lt (Nat.le_of_dvd hb hd) ?_
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ (odd_primeFactors_nonempty hk)
  · intro r hr
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).two_le
    omega
  · intro r hr
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).two_le
    omega

private lemma exists_odd_exponent_one {k : ℕ} (hk : 3 ≤ k)
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient) :
    ∃ r ∈ (k ^ 2 + 1).primeFactors, r % 4 = 1 ∧ (k ^ 2 + 1).factorization r = 1 := by
  by_contra! hn
  have hz : k ^ 2 + 1 ≠ 0 := by positivity
  let S := (k ^ 2 + 1).primeFactors
  let So := S.erase 2
  have hle : (∏ r ∈ So, r) ^ 2 ≤ k ^ 2 + 1 := by
    rw [← Finset.prod_pow]
    have hsub : ∏ r ∈ So, r ^ 2 ≤ ∏ r ∈ So, r ^ ((k ^ 2 + 1).factorization r) := by
      apply Finset.prod_le_prod'
      intro r hr
      have hrmem : r ∈ S := Finset.mem_of_mem_erase hr
      have hrne2 : r ≠ 2 := Finset.ne_of_mem_erase hr
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hrmem
      have hr4 : r % 4 = 1 := (prime_mod_four_of_dvd_sq_add_one hrp hrd).resolve_left hrne2
      have h1 : 1 ≤ (k ^ 2 + 1).factorization r :=
        (hrp.pow_dvd_iff_le_factorization hz).mp (by simpa using hrd)
      have hne1 : (k ^ 2 + 1).factorization r ≠ 1 := hn r hrmem hr4
      exact pow_le_pow_right₀ hrp.one_le (by omega)
    have hle2 : ∏ r ∈ So, r ^ ((k ^ 2 + 1).factorization r) ≤
        ∏ r ∈ S, r ^ ((k ^ 2 + 1).factorization r) := by
      apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 2 S)
      intro r hr _
      exact one_le_pow₀ (Nat.prime_of_mem_primeFactors hr).one_le
    exact le_trans hsub (le_trans hle2 (Nat.prod_primeFactors_pow_factorization hz).symm.le)
  nlinarith [odd_radical_gt hk heq]

private lemma prod_sub_one_dvd_totient {n : ℕ} :
    (∏ r ∈ n.primeFactors, (r - 1)) ∣ n.totient := by
  let P := ∏ r ∈ n.primeFactors, r
  let Q := ∏ r ∈ n.primeFactors, (r - 1)
  have htot : n.totient * P = n * Q := Nat.totient_mul_prod_primeFactors n
  have hdvd : P ∣ n := Nat.prod_primeFactors_dvd n
  obtain ⟨e, he⟩ := hdvd
  have hpos : 0 < P := by
    apply Finset.prod_pos
    intro r hr
    exact (Nat.prime_of_mem_primeFactors hr).pos
  refine ⟨e, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    n.totient * P = n * Q := htot
    _ = (Q * e) * P := by rw [he]; ring

private lemma excess_dvd_totient {k : ℕ}
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient) :
    ((k ^ 2 + 1) / ∏ r ∈ (k ^ 2 + 1).primeFactors, r) ∣ (k + 1).totient := by
  let n := k ^ 2 + 1
  let P := ∏ r ∈ n.primeFactors, r
  let Q := ∏ r ∈ n.primeFactors, (r - 1)
  let E := n / P
  have hdvd : P ∣ n := Nat.prod_primeFactors_dvd n
  have hPpos : 0 < P := by
    apply Finset.prod_pos
    intro r hr
    exact (Nat.prime_of_mem_primeFactors hr).pos
  have hEP : E * P = n := Nat.div_mul_cancel hdvd
  have htot : n.totient = E * Q := by
    apply Nat.eq_of_mul_eq_mul_right hPpos
    calc
      n.totient * P = n * Q := Nat.totient_mul_prod_primeFactors n
      _ = (E * Q) * P := by rw [← hEP]; ring
  have hEdvd_mul : E ∣ k * (k + 1).totient := by
    rw [← heq, htot]
    exact dvd_mul_right E Q
  have hcop_nk : Nat.Coprime n k := by
    dsimp [n]
    have : k ^ 2 + 1 = 1 + k * k := by ring
    rw [this, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left k
  have hEdvd_n : E ∣ n := ⟨P, hEP.symm⟩
  have hcop_Ek : Nat.Coprime E k := hcop_nk.coprime_dvd_left hEdvd_n
  exact hcop_Ek.dvd_of_dvd_mul_left hEdvd_mul

private lemma interval (p m t : ℤ) (hp : 5 ≤ p) (hm : 0 < m)
    (ht : 2 ≤ t) (hsmall : m < (p - 1) ^ 2)
    (h : p ^ 3 * (m * t ^ 2) = ((p - 1) ^ 2 - m) ^ 2 + (p - 1) ^ 2 * t ^ 2) :
    p - 5 < m * t ^ 2 ∧ m * t ^ 2 < p - 1 := by
  have h4 : 4 ≤ t ^ 2 := by nlinarith
  have hx : 4 * m ≤ m * t ^ 2 := by nlinarith
  have hpos : 0 < (p - 1) ^ 2 := by nlinarith
  constructor
  · by_contra! hb
    have hbound := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 2 * p ^ 3 + (p - 1) ^ 2 by positivity)
    have hgap : 0 < p ^ 3 + 19 * p ^ 2 - 19 * p + 7 := by
      nlinarith [show 0 < p ^ 3 by positivity]
    linarith [mul_le_mul_of_nonneg_left hx hpos.le, sq_nonneg m,
      show 0 < (p - 1) ^ 2 * t ^ 2 by positivity]
  · by_contra! hb
    have hc : 0 < p ^ 3 - (p - 1) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ p - 1 by omega) (sq_nonneg p)]
    have hs : ((p - 1) ^ 2 - m) ^ 2 < (p - 1) ^ 4 := by
      nlinarith [mul_pos hm (sub_pos.mpr hsmall)]
    have he : t ^ 2 ≤ m * t ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hb hc.le,
      mul_le_mul_of_nonneg_left he hpos.le,
      show 0 < p * (p - 1) * (2 * p - 1) by
        exact mul_pos (mul_pos (by omega) (by omega)) (by omega)]

private lemma impossible (k p s t : ℤ) (a : ℕ) (ha : 3 ≤ a) (hk : 3 ≤ k)
    (hp : 5 ≤ p) (hr : p % 4 = 1) (ht : 2 ≤ t) (he : 2 ∣ t)
    (hf : k ^ 2 + 1 = p ^ a * s) (hd : k * t = (p - 1) * (s - 1)) : False := by
  let u := (p - 1) * k - p ^ a * t
  have hu : k * u = (p - 1) * (p ^ a - 1) := by
    unfold u
    linear_combination (p - 1) * hf - p ^ a * hd
  have hpow : 1 < p ^ a := one_lt_pow₀ (by omega) (by omega)
  have hup : 0 < u := by
    have : 0 < k * u := hu.symm ▸ mul_pos (by omega) (by omega)
    nlinarith
  let m := (p - 1) ^ 2 - t * u
  have hm : u ^ 2 + (p - 1) ^ 2 = p ^ a * m := by
    unfold m
    have hdef : u + p ^ a * t = (p - 1) * k := by unfold u; ring
    linear_combination u * hdef + (p - 1) * hu
  have hmp : 0 < m := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p ^ a by omega) hn]
  have hsmall : m < (p - 1) ^ 2 := sub_lt_self _ (mul_pos (by omega) hup)
  have hu2 : u < (p - 1) ^ 2 := by unfold m at hmp; nlinarith
  have ha3 : a = 3 := by
    by_contra hn
    have hl : p ^ 4 ≤ p ^ a := pow_le_pow_right₀ (by omega) (by omega)
    have hu4 : u ^ 2 < (p - 1) ^ 4 := by
      nlinarith [mul_pos (sub_pos.mpr hu2) (show 0 < (p - 1) ^ 2 + u by positivity)]
    have hgap : (p - 1) ^ 4 + (p - 1) ^ 2 < p ^ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ p - 2 by omega) (sq_nonneg p)]
    nlinarith [mul_nonneg (show 0 ≤ p ^ a by omega) (show 0 ≤ m - 1 by omega)]
  have hmain : p ^ 3 * (m * t ^ 2) = ((p - 1) ^ 2 - m) ^ 2 + (p - 1) ^ 2 * t ^ 2 := by
    rw [← ha3, ← mul_assoc, ← hm]
    unfold m
    ring
  obtain ⟨hlo, hhi⟩ := interval p m t hp hmp ht hsmall hmain
  have hx : 4 ∣ m * t ^ 2 := by
    obtain ⟨b, hb⟩ := he
    exact ⟨m * b ^ 2, by rw [hb]; ring⟩
  omega

private lemma exponent_eq_two {k p s a : ℕ} (hk : 3 ≤ k)
    (hp : p.Prime) (hs : s.Prime) (hne : p ≠ s) (ha : 2 ≤ a)
    (hf : k ^ 2 + 1 = p ^ a * s)
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient) : a = 2 := by
  by_contra hn
  have hsq : p ^ 2 ∣ k ^ 2 + 1 := by
    rw [hf]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) _
  have hpd : p ∣ k ^ 2 + 1 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  have hp2 : p ≠ 2 := by
    intro h
    exact not_four_dvd_sq_add_one k (by simpa [h] using hsq)
  have hr := (prime_mod_four_of_dvd_sq_add_one hp hpd).resolve_left hp2
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hc : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow h (by decide : 2 ≠ 0))).mpr hpd)
  have hprod : p ^ (a - 1) * ((p - 1) * (s - 1)) = k * (k + 1).totient := by
    rw [hf, Nat.totient_mul (((Nat.coprime_primes hp hs).mpr hne).pow_left a),
      Nat.totient_prime_pow hp (by omega), Nat.totient_prime hs, mul_assoc] at heq
    exact heq
  have hd : k ∣ (p - 1) * (s - 1) :=
    (hc.symm.pow_right (a - 1)).dvd_of_dvd_mul_left (by rw [hprod]; exact dvd_mul_right _ _)
  obtain ⟨t, ht⟩ := hd
  have htφ : p ^ (a - 1) * t = (k + 1).totient := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k by omega)
    rw [← hprod, ht]
    ring
  have het : Even t := by
    have h := Nat.totient_even (show 2 < k + 1 by omega)
    rw [← htφ, Nat.even_mul] at h
    exact h.resolve_left (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hp2).pow)
  have ht0 : t ≠ 0 := by
    intro hz
    have := Nat.totient_pos.mpr (show 0 < k + 1 by omega)
    rw [hz, mul_zero] at htφ
    omega
  have ht2 : 2 ≤ t := by obtain ⟨b, hb⟩ := het; omega
  have hsi := hs.two_le
  apply impossible k p s t a (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact_mod_cast (even_iff_two_dvd.mp het)
  · exact_mod_cast hf
  · have hcast := congrArg (fun n : ℕ => (n : ℤ)) ht.symm
    dsimp at hcast
    push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ s by omega)] at hcast
    exact hcast

private lemma deficit_upper (k p f : ℤ) (hp : 5 ≤ p) (hkp : p < k)
    (hodd : p % 4 = 1) (he : Even f) (hd : p ∣ f)
    (h : k * ((p - 1) * k - p * f) = (p - 1) * (p ^ 2 - 1)) :
    k < p ^ 2 ∧ k < f + 2 * p := by
  let u := (p - 1) * k - p * f
  change k * u = _ at h
  have hu : 0 < u := by
    have : 0 < k * u := by rw [h]; exact mul_pos (by omega) (by nlinarith)
    nlinarith
  obtain ⟨t, ht⟩ := hd
  let m := (p - 1) ^ 2 - t * u
  have hm : u ^ 2 + (p - 1) ^ 2 = p ^ 2 * m := by
    have hdef : u + p ^ 2 * t = (p - 1) * k := by unfold u; rw [ht]; ring
    unfold m
    linear_combination u * hdef + (p - 1) * h
  have hmpos : 0 < m := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hn]
  have hm2 : 2 ≤ m := by
    obtain ⟨b, hb⟩ := he
    let c := (p - 1) / 2
    have hc : p - 1 = 2 * c := by unfold c; omega
    have huv : u = 2 * (c * k - p * b) := by unfold u; rw [hc, hb]; ring
    have hm2' : m = 2 * (2 * c ^ 2 - t * (c * k - p * b)) := by unfold m; rw [hc, huv]; ring
    omega
  have hpu : p < u := by
    nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ m - 2 by omega)]
  have hk2 : k < p ^ 2 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ p by omega),
      mul_pos (sub_pos.mpr hpu) (show 0 < k by omega)]
  have hu2 : u < p ^ 2 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ p by omega),
      mul_pos (sub_pos.mpr hkp) hu]
  refine ⟨hk2, ?_⟩
  unfold u at hu2
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ p by omega)]

private lemma deficit_lower {k p q : ℕ} (hp : 5 ≤ p) (hr : p % 4 = 1)
    (hk : k < p ^ 2) (hc : ¬ (k + 1).Prime) (hq : q.Prime)
    (hqk : q ∣ k + 1) (hpq : p ∣ q - 1) : (k + 1).totient + 2 * p ≤ k := by
  have hq2 := hq.two_le
  have hbig : 2 * p + 1 ≤ q := by
    obtain ⟨b, hb⟩ := hpq
    have hb2 : 2 ≤ b := by
      by_contra! hn
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp at hb; omega
      · rw [mul_one] at hb
        obtain ⟨c, hh⟩ := hq.odd_of_ne_two (by omega)
        omega
    have hm := Nat.mul_le_mul_left p hb2
    omega
  obtain ⟨d, hd⟩ := hqk
  have hd2 : 2 ≤ d := by
    by_contra! hn
    have hd1 : d = 1 := by
      by_contra h
      have : d = 0 := by omega
      rw [this, mul_zero] at hd
      omega
    rw [hd1, mul_one] at hd
    exact hc (hd.symm ▸ hq)
  have hlt : d < q := by
    by_contra! hn
    nlinarith
  have hcop := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
  have heq : (k + 1).totient = (q - 1) * d.totient := by
    rw [hd, Nat.totient_mul hcop, Nat.totient_prime hq]
  have hltφ := Nat.totient_lt d (by omega)
  have hmul := Nat.mul_le_mul_left (q - 1) (show d.totient + 1 ≤ d by omega)
  have hsub : q - 1 + 1 = q := by omega
  have hprod : (q - 1 + 1) * d = q * d := by rw [hsub]
  nlinarith

private lemma exclude_square {k p s q : ℕ} (hk : 3 ≤ k) (hp : p.Prime)
    (hs : s.Prime) (hne : p ≠ s) (hr : p % 4 = 1)
    (hf : k ^ 2 + 1 = p ^ 2 * s) (heq : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hc : ¬ (k + 1).Prime) (hd : p ∣ (k + 1).totient)
    (hq : q.Prime) (hqk : q ∣ k + 1) (hpq : p ∣ q - 1) : False := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hkp : p < k := by
    have hs2 := hs.two_le
    nlinarith [Nat.mul_le_mul_left (p ^ 2) hs2]
  have hprod : p * (p - 1) * (s - 1) = k * (k + 1).totient := by
    rw [hf, Nat.totient_mul (((Nat.coprime_primes hp hs).mpr hne).pow_left 2),
      Nat.totient_prime_pow hp (by decide), Nat.totient_prime hs] at heq
    simpa using heq
  have he : Even ((k + 1).totient : ℤ) := by
    obtain ⟨b, hb⟩ := Nat.totient_even (show 2 < k + 1 by omega)
    exact ⟨b, by exact_mod_cast hb⟩
  have hz : (k : ℤ) * ((p - 1 : ℤ) * k - p * (k + 1).totient) = (p - 1 : ℤ) * (p ^ 2 - 1) := by
    have h1 := congrArg (fun n : ℕ => (n : ℤ)) hf
    have h2 := congrArg (fun n : ℕ => (n : ℤ)) hprod
    have hs2 := hs.two_le
    dsimp at h1 h2
    push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ s by omega)] at h1 h2
    linear_combination ((p : ℤ) - 1) * h1 + (p : ℤ) * h2
  obtain ⟨h1, h2⟩ := deficit_upper k p (k + 1).totient (by omega) (by omega)
    (by omega) he (by exact_mod_cast hd) hz
  have hl := deficit_lower hp5 hr (show k < p ^ 2 by exact_mod_cast h1) hc hq hqk hpq
  omega

private lemma three_prime_factors {k p : ℕ} (hk : 3 ≤ k)
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient) (hc : ¬ (k + 1).Prime)
    (hcard : 2 ≤ (k ^ 2 + 1).primeFactors.card)
    (hp : p.Prime) (hr : p % 4 = 1) (hsq : p ^ 2 ∣ k ^ 2 + 1)
    (hd : p ∣ (k + 1).totient)
    (hex : ∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) :
    3 ≤ (k ^ 2 + 1).primeFactors.card := by
  by_contra! hn
  have hz : k ^ 2 + 1 ≠ 0 := by omega
  have hpd : p ∣ k ^ 2 + 1 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  obtain ⟨s, hne, hS⟩ := pair_with (show (k ^ 2 + 1).primeFactors.card = 2 by omega)
    (Nat.mem_primeFactors.mpr ⟨hp, hpd, hz⟩)
  have hsMem : s ∈ (k ^ 2 + 1).primeFactors := by rw [hS]; simp
  obtain ⟨hs, hsd, _⟩ := Nat.mem_primeFactors.mp hsMem
  have hrad := odd_radical_gt hk heq
  have hle_rad : ∏ r ∈ (k ^ 2 + 1).primeFactors.erase 2, r ≤ ∏ r ∈ (k ^ 2 + 1).primeFactors, r := by
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 2 _)
    intro r hr _
    exact (Nat.prime_of_mem_primeFactors hr).one_le
  have hrad2 : k < p * s := by
    have hlt := lt_of_lt_of_le hrad hle_rad
    rwa [hS, Finset.prod_pair hne] at hlt
  have hb : (k ^ 2 + 1).factorization s = 1 := by
    have h1 : 1 ≤ (k ^ 2 + 1).factorization s :=
      (hs.pow_dvd_iff_le_factorization hz).mp (by simpa using hsd)
    by_contra hn2
    have hs2 : s ^ 2 ∣ k ^ 2 + 1 := (hs.pow_dvd_iff_le_factorization hz).mpr (by omega)
    have hdiv := (((Nat.coprime_primes hp hs).mpr hne).pow_left 2).pow_right 2
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (hdiv.mul_dvd_of_dvd_of_dvd hsq hs2)
    rw [← mul_pow] at hle
    nlinarith
  have hf := Nat.prod_primeFactors_pow_factorization hz
  rw [hS, Finset.prod_pair hne, hb, pow_one] at hf
  have ha := (hp.pow_dvd_iff_le_factorization hz).mp hsq
  have ha2 := exponent_eq_two hk hp hs hne ha hf heq
  rw [ha2] at hf
  obtain ⟨q, hq, hqk, hpq⟩ := hex
  exact exclude_square hk hp hs hne hr hf heq hc hd hq hqk hpq

private lemma interval_odd (p m t : ℤ) (hp : 5 ≤ p) (hm : 0 < m)
    (ht : 2 ≤ t) (hsmall : m < (p - 1) ^ 2)
    (h : 2 * p ^ 3 * (m * t ^ 2) = ((p - 1) ^ 2 - m) ^ 2 + (p - 1) ^ 2 * t ^ 2) :
    p - 5 < 2 * (m * t ^ 2) ∧ 2 * (m * t ^ 2) < p - 1 := by
  have h4 : 4 ≤ t ^ 2 := by nlinarith
  have hx : 4 * m ≤ m * t ^ 2 := by nlinarith
  have hpos : 0 < (p - 1) ^ 2 := by nlinarith
  constructor
  · by_contra! hb
    have hbound := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 4 * p ^ 3 + (p - 1) ^ 2 by positivity)
    have hgap : 0 < 3 * p ^ 3 + 31 * p ^ 2 - 27 * p + 9 := by
      nlinarith [show 0 < p ^ 3 by positivity]
    linarith [mul_le_mul_of_nonneg_left hx hpos.le, sq_nonneg m,
      show 0 < (p - 1) ^ 2 * t ^ 2 by positivity]
  · by_contra! hb
    have hc : 0 < 2 * p ^ 3 - (p - 1) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ p - 1 by omega) (sq_nonneg p)]
    have hs : ((p - 1) ^ 2 - m) ^ 2 < (p - 1) ^ 4 := by
      nlinarith [mul_pos hm (sub_pos.mpr hsmall)]
    have he : t ^ 2 ≤ m * t ^ 2 := by nlinarith
    have hgap2 : 0 < (p - 1) * (2 * p ^ 3 - (p - 1) ^ 2) - 2 * (p - 1) ^ 4 := by
      have hid : (p - 1) * (2 * p ^ 3 - (p - 1) ^ 2) - 2 * (p - 1) ^ 4 =
          (p - 1) * (p * (5 * p - 4) + 1) := by ring
      rw [hid]
      exact mul_pos (by omega) (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hb hc.le,
      mul_le_mul_of_nonneg_left he hpos.le]

private lemma impossible_odd (k p s t : ℤ) (a : ℕ) (ha : 3 ≤ a) (hk : 3 ≤ k)
    (hp : 5 ≤ p) (hr : p % 4 = 1) (ht : 2 ≤ t) (he : 2 ∣ t)
    (hf : k ^ 2 + 1 = 2 * p ^ a * s) (hd : k * t = (p - 1) * (s - 1)) : False := by
  let u := (p - 1) * k - 2 * p ^ a * t
  have hu : k * u = (p - 1) * (2 * p ^ a - 1) := by
    unfold u
    linear_combination (p - 1) * hf - 2 * p ^ a * hd
  have hpow : 1 < p ^ a := one_lt_pow₀ (by omega) (by omega)
  have hup : 0 < u := by
    have : 0 < k * u := hu.symm ▸ mul_pos (by omega) (by omega)
    nlinarith
  let m := (p - 1) ^ 2 - t * u
  have hm : u ^ 2 + (p - 1) ^ 2 = 2 * p ^ a * m := by
    unfold m
    have hdef : u + 2 * p ^ a * t = (p - 1) * k := by unfold u; ring
    linear_combination u * hdef + (p - 1) * hu
  have hmp : 0 < m := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * p ^ a by positivity) hn]
  have hsmall : m < (p - 1) ^ 2 := sub_lt_self _ (mul_pos (by omega) hup)
  have hu2 : u < (p - 1) ^ 2 := by unfold m at hmp; nlinarith
  have ha3 : a = 3 := by
    by_contra hn
    have hl : p ^ 4 ≤ p ^ a := pow_le_pow_right₀ (by omega) (by omega)
    have hu4 : u ^ 2 < (p - 1) ^ 4 := by
      nlinarith [mul_pos (sub_pos.mpr hu2) (show 0 < (p - 1) ^ 2 + u by positivity)]
    have hgap : (p - 1) ^ 4 + (p - 1) ^ 2 < p ^ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ p - 2 by omega) (sq_nonneg p)]
    nlinarith [mul_nonneg (show 0 ≤ 2 * p ^ a by positivity) (show 0 ≤ m - 1 by omega),
      show 0 < p ^ 4 by positivity]
  have hmain : 2 * p ^ 3 * (m * t ^ 2) = ((p - 1) ^ 2 - m) ^ 2 + (p - 1) ^ 2 * t ^ 2 := by
    have hm3 : u ^ 2 + (p - 1) ^ 2 = 2 * p ^ 3 * m := by simpa [ha3] using hm
    calc
      2 * p ^ 3 * (m * t ^ 2) = (2 * p ^ 3 * m) * t ^ 2 := by ring
      _ = (u ^ 2 + (p - 1) ^ 2) * t ^ 2 := by rw [← hm3]
      _ = ((p - 1) ^ 2 - m) ^ 2 + (p - 1) ^ 2 * t ^ 2 := by unfold m; ring
  obtain ⟨hlo, hhi⟩ := interval_odd p m t hp hmp ht hsmall hmain
  have hx : 4 ∣ 2 * (m * t ^ 2) := by
    obtain ⟨b, hb⟩ := he
    exact ⟨2 * m * b ^ 2, by rw [hb]; ring⟩
  omega

private lemma exponent_eq_two_odd {k p s a : ℕ} (hk : 3 ≤ k)
    (hp : p.Prime) (hs : s.Prime) (hp2 : p ≠ 2) (hs2 : s ≠ 2) (hne : p ≠ s) (ha : 2 ≤ a)
    (hf : k ^ 2 + 1 = 2 * p ^ a * s)
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient) : a = 2 := by
  by_contra hn
  have hpd : p ∣ k ^ 2 + 1 := by
    rw [hf]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 2) s
  have hr := (prime_mod_four_of_dvd_sq_add_one hp hpd).resolve_left hp2
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hc : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow h (by decide : 2 ≠ 0))).mpr hpd)
  have hcop2p : Nat.Coprime 2 (p ^ a) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_right a
  have hcop2ps : Nat.Coprime (2 * p ^ a) s :=
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two hs).mpr hs2.symm)
      (((Nat.coprime_primes hp hs).mpr hne).pow_left a)
  have hprod : p ^ (a - 1) * ((p - 1) * (s - 1)) = k * (k + 1).totient := by
    rw [hf, Nat.totient_mul hcop2ps, Nat.totient_mul hcop2p, Nat.totient_prime Nat.prime_two,
      Nat.totient_prime_pow hp (by omega), Nat.totient_prime hs] at heq
    simpa [mul_assoc] using heq
  have hd : k ∣ (p - 1) * (s - 1) :=
    (hc.symm.pow_right (a - 1)).dvd_of_dvd_mul_left (by rw [hprod]; exact dvd_mul_right _ _)
  obtain ⟨t, ht⟩ := hd
  have htφ : p ^ (a - 1) * t = (k + 1).totient := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k by omega)
    rw [← hprod, ht]; ring
  have het : Even t := by
    have h := Nat.totient_even (show 2 < k + 1 by omega)
    rw [← htφ, Nat.even_mul] at h
    exact h.resolve_left (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hp2).pow)
  have ht0 : t ≠ 0 := by
    intro hz
    have := Nat.totient_pos.mpr (show 0 < k + 1 by omega)
    rw [hz, mul_zero] at htφ; omega
  have ht2 : 2 ≤ t := by obtain ⟨b, hb⟩ := het; omega
  have hsi := hs.two_le
  apply impossible_odd k p s t a (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact_mod_cast (even_iff_two_dvd.mp het)
  · exact_mod_cast hf
  · have hcast := congrArg (fun n : ℕ => (n : ℤ)) ht.symm
    dsimp at hcast
    push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ s by omega)] at hcast
    exact hcast

private lemma deficit_upper_odd (k p f : ℤ) (hp : 5 ≤ p) (hkp : 3 * p < k)
    (hd : p ∣ f) (h : k * ((p - 1) * k - 2 * p * f) = (p - 1) * (2 * p ^ 2 - 1)) :
    k < 2 * p ^ 2 ∧ p < (p - 1) * k - 2 * p * f ∧ 3 * (k - 2 * f) < 8 * p := by
  let u := (p - 1) * k - 2 * p * f
  change k * u = _ at h
  have hu : 0 < u := by
    have : 0 < k * u := by rw [h]; exact mul_pos (by omega) (by nlinarith)
    nlinarith
  obtain ⟨t, ht⟩ := hd
  let m := (p - 1) ^ 2 - t * u
  have hm : u ^ 2 + (p - 1) ^ 2 = 2 * p ^ 2 * m := by
    have hdef : u + 2 * p ^ 2 * t = (p - 1) * k := by unfold u; rw [ht]; ring
    unfold m
    linear_combination u * hdef + (p - 1) * h
  have hmpos : 0 < m := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * p ^ 2 by positivity) hn]
  have hpu : p < u := by
    by_contra! hn
    have hu2 : u ^ 2 ≤ p ^ 2 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ 2 * p ^ 2 by positivity) (show 0 ≤ m - 1 by omega)]
  have hk2 : k < 2 * p ^ 2 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ p by omega),
      mul_pos (sub_pos.mpr hpu) (show 0 < k by omega)]
  have hu3 : 3 * u < 2 * p ^ 2 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ p by omega),
      mul_pos (sub_pos.mpr hkp) hu]
  have hid : p * (k - 2 * f) = k + u := by unfold u; ring
  refine ⟨hk2, hpu, ?_⟩
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ p by omega)]

private lemma exclude_twice_square {k p s q : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hp : p.Prime) (hs : s.Prime) (hs2 : s ≠ 2) (hne : p ≠ s) (hr : p % 4 = 1)
    (hf : k ^ 2 + 1 = 2 * p ^ 2 * s) (heq : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hd : p ∣ (k + 1).totient) (hq : q.Prime) (hqk : q ∣ k + 1) (hpq : p ∣ q - 1) :
    False := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hsd : s ∣ k ^ 2 + 1 := by rw [hf]; exact dvd_mul_left s _
  have hsr := (prime_mod_four_of_dvd_sq_add_one hs hsd).resolve_left hs2
  have hs5 : 5 ≤ s := by have := hs.two_le; omega
  have hkp : 3 * p < k := by
    by_contra! hn
    have h1 : k ^ 2 ≤ (3 * p) ^ 2 := Nat.pow_le_pow_left hn 2
    have h2 : 10 * p ^ 2 ≤ 2 * p ^ 2 * s := by nlinarith
    nlinarith
  have hcop2p : Nat.Coprime 2 (p ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_right 2
  have hcop2ps : Nat.Coprime (2 * p ^ 2) s :=
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two hs).mpr hs2.symm)
      (((Nat.coprime_primes hp hs).mpr hne).pow_left 2)
  have hprod : p * (p - 1) * (s - 1) = k * (k + 1).totient := by
    rw [hf, Nat.totient_mul hcop2ps, Nat.totient_mul hcop2p, Nat.totient_prime Nat.prime_two,
      Nat.totient_prime_pow hp (by decide), Nat.totient_prime hs] at heq
    simpa [mul_assoc] using heq
  have hz : (k : ℤ) * (((p : ℤ) - 1) * k - 2 * p * (k + 1).totient) =
      ((p : ℤ) - 1) * (2 * (p : ℤ) ^ 2 - 1) := by
    have h1 := congrArg (fun n : ℕ => (n : ℤ)) hf
    have h2 := congrArg (fun n : ℕ => (n : ℤ)) hprod
    dsimp at h1 h2
    push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ s by omega)] at h1 h2
    linear_combination ((p : ℤ) - 1) * h1 + 2 * (p : ℤ) * h2
  obtain ⟨hk2z, hpuz, hdefz⟩ := deficit_upper_odd k p (k + 1).totient (by omega) (by omega)
    (by exact_mod_cast hd) hz
  have hk2 : k < 2 * p ^ 2 := by exact_mod_cast hk2z
  have hbig : 2 * p + 1 ≤ q := by
    obtain ⟨b, hb⟩ := hpq
    have hb2 : 2 ≤ b := by
      by_contra! hn
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp at hb; have := hq.two_le; omega
      · rw [mul_one] at hb
        obtain ⟨c, hh⟩ := hq.odd_of_ne_two (by omega)
        omega
    have hm := Nat.mul_le_mul_left p hb2
    omega
  have h2k1 : 2 ∣ k + 1 := by rcases hodd with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
  have hcop2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by intro h; have := (Nat.dvd_prime hq).mp h; omega)
  have h2q_dvd : 2 * q ∣ k + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2k1 hqk
  obtain ⟨d, hd_eq⟩ := h2q_dvd
  have hd_pos : 1 ≤ d := by
    by_contra! hn
    have : d = 0 := by omega
    rw [this, mul_zero] at hd_eq; omega
  have hd_lt : d < q := by
    by_contra! hn
    nlinarith
  have hcop_q2d : q.Coprime (2 * d) :=
    Nat.Coprime.mul_right hcop2q.symm
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt))
  have hφ_eq : (k + 1).totient = (q - 1) * (2 * d).totient := by
    have : k + 1 = q * (2 * d) := by linarith
    rw [this, Nat.totient_mul hcop_q2d, Nat.totient_prime hq]
  have h2d_le : (2 * d).totient ≤ d := by
    have h := prime_factor_totient_bound Nat.prime_two ⟨d, rfl⟩
    omega
  by_cases hφd : (2 * d).totient = d
  · have hF : (k + 1).totient = (q - 1) * d := by rw [hφ_eq, hφd]
    have hidz : (p : ℤ) * ((k : ℤ) - 2 * (k + 1).totient) =
        (k : ℤ) + (((p : ℤ) - 1) * k - 2 * p * (k + 1).totient) := by ring
    have hFz : ((k + 1).totient : ℤ) = ((q : ℤ) - 1) * d := by
      have hc := congrArg (fun n : ℕ => (n : ℤ)) hF
      dsimp at hc
      push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at hc
      exact hc
    have hkz : (k : ℤ) + 1 = 2 * (q : ℤ) * d := by exact_mod_cast hd_eq
    have hbigz : 2 * (p : ℤ) + 1 ≤ q := by exact_mod_cast hbig
    have hdz : (1 : ℤ) ≤ d := by exact_mod_cast hd_pos
    nlinarith only [hidz, hFz, hkz, hpuz, hbigz, hdz]
  · have hφd_lt : (2 * d).totient + 1 ≤ d := by omega
    have hd2 : 2 ≤ d := by
      by_contra! hn
      have hd1 : d = 1 := by omega
      rw [hd1, mul_one, Nat.totient_prime Nat.prime_two] at hφd
      exact hφd rfl
    have hF_le : (k + 1).totient ≤ (q - 1) * (d - 1) := by
      rw [hφ_eq]
      exact Nat.mul_le_mul_left (q - 1) (by omega)
    have hFz_le : ((k + 1).totient : ℤ) ≤ ((q : ℤ) - 1) * ((d : ℤ) - 1) := by
      have hc := Int.ofNat_le.mpr hF_le
      push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub (show 1 ≤ d by omega)] at hc
      exact hc
    have hkz : (k : ℤ) + 1 = 2 * (q : ℤ) * d := by exact_mod_cast hd_eq
    have hbigz : 2 * (p : ℤ) + 1 ≤ q := by exact_mod_cast hbig
    have hd2z : (2 : ℤ) ≤ d := by exact_mod_cast hd2
    nlinarith only [hdefz, hFz_le, hkz, hbigz, hd2z]

private lemma four_prime_factors_of_odd {k p : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient) (hc : ¬ (k + 1).Prime)
    (hcard : 2 ≤ (k ^ 2 + 1).primeFactors.card)
    (hp : p.Prime) (hr : p % 4 = 1) (hsq : p ^ 2 ∣ k ^ 2 + 1)
    (hd : p ∣ (k + 1).totient)
    (hex : ∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) :
    4 ≤ (k ^ 2 + 1).primeFactors.card := by
  have h3 := three_prime_factors hk heq hc hcard hp hr hsq hd hex
  by_contra! hn
  have hc3 : (k ^ 2 + 1).primeFactors.card = 3 := by omega
  have hz : k ^ 2 + 1 ≠ 0 := by positivity
  have h2d : 2 ∣ k ^ 2 + 1 := by
    rcases hodd with ⟨m, rfl⟩
    exact ⟨2 * m ^ 2 + 2 * m + 1, by ring⟩
  have h2mem : 2 ∈ (k ^ 2 + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hz⟩
  have hv2 : (k ^ 2 + 1).factorization 2 = 1 := by
    have h1 : 1 ≤ (k ^ 2 + 1).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hz).mp (by simpa using h2d)
    by_contra hne1
    have h4 : 2 ^ 2 ∣ k ^ 2 + 1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hz).mpr (by omega)
    exact not_four_dvd_sq_add_one k (by simpa using h4)
  let So := (k ^ 2 + 1).primeFactors.erase 2
  have hSoc : So.card = 2 := by
    dsimp [So]
    rw [Finset.card_erase_of_mem h2mem, hc3]
  have hpd : p ∣ k ^ 2 + 1 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  have hp2 : p ≠ 2 := by omega
  have hpmem : p ∈ So := Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, hz⟩⟩
  obtain ⟨s, hne, hSo⟩ := pair_with hSoc hpmem
  have hsSo : s ∈ So := by rw [hSo]; simp
  have hs2 : s ≠ 2 := Finset.ne_of_mem_erase hsSo
  obtain ⟨hs, _, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hsSo)
  have hvp : 2 ≤ (k ^ 2 + 1).factorization p := (hp.pow_dvd_iff_le_factorization hz).mp hsq
  obtain ⟨r, hrmem, hr4, hvr⟩ := exists_odd_exponent_one hk heq
  have hrSo : r ∈ So := Finset.mem_erase.mpr ⟨by omega, hrmem⟩
  rw [hSo] at hrSo
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrSo
  have hvs : (k ^ 2 + 1).factorization s = 1 := by
    rcases hrSo with rfl | rfl <;> omega
  set a := (k ^ 2 + 1).factorization p
  have hf : k ^ 2 + 1 = 2 * p ^ a * s := by
    have hprod := Nat.prod_primeFactors_pow_factorization hz
    rw [← Finset.mul_prod_erase _ _ h2mem] at hprod
    change k ^ 2 + 1 = 2 ^ ((k ^ 2 + 1).factorization 2) *
        ∏ q ∈ So, q ^ ((k ^ 2 + 1).factorization q) at hprod
    rw [hv2, hSo, Finset.prod_pair hne, hvs, pow_one, pow_one, ← mul_assoc] at hprod
    exact hprod
  have ha2 := exponent_eq_two_odd hk hp hs hp2 hs2 hne hvp hf heq
  rw [ha2] at hf
  obtain ⟨q, hq, hqk, hpq⟩ := hex
  exact exclude_twice_square hk hodd hp hs hs2 hne hr hf heq hd hq hqk hpq

private lemma sixty_four_dvd_of_three_odd {k : ℕ}
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hcard : 3 ≤ ((k ^ 2 + 1).primeFactors.erase 2).card) :
    64 ∣ k * (k + 1).totient := by
  let So := (k ^ 2 + 1).primeFactors.erase 2
  have h1 : 4 ^ So.card ∣ ∏ q ∈ So, (q - 1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hqmem : q ∈ (k ^ 2 + 1).primeFactors := Finset.mem_of_mem_erase hq
    have hqne2 : q ≠ 2 := Finset.ne_of_mem_erase hq
    have hq4 : q % 4 = 1 :=
      (prime_mod_four_of_dvd_sq_add_one (Nat.prime_of_mem_primeFactors hqmem)
        (Nat.dvd_of_mem_primeFactors hqmem)).resolve_left hqne2
    omega
  have h2 : (∏ q ∈ So, (q - 1)) ∣ ∏ q ∈ (k ^ 2 + 1).primeFactors, (q - 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)
  have h3 : (∏ q ∈ (k ^ 2 + 1).primeFactors, (q - 1)) ∣ k * (k + 1).totient := by
    rw [← heq]
    exact prod_sub_one_dvd_totient
  have h64 : 64 ∣ 4 ^ So.card := by
    change 4 ^ 3 ∣ 4 ^ So.card
    exact pow_dvd_pow 4 hcard
  exact dvd_trans h64 (dvd_trans h1 (dvd_trans h2 h3))

private lemma three_succ_prime_factors_of_odd {k p : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hcard1 : 2 ≤ (k + 1).primeFactors.card)
    (hp : p.Prime) (hr : p % 4 = 1) (hsq : p ^ 2 ∣ k ^ 2 + 1)
    (hex : ∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) :
    3 ≤ (k + 1).primeFactors.card := by
  by_contra! hn
  have hc2 : (k + 1).primeFactors.card = 2 := by omega
  obtain ⟨q, hq, hqk, hpq⟩ := hex
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hbig : 2 * p + 1 ≤ q := by
    obtain ⟨b, hb⟩ := hpq
    have hb2 : 2 ≤ b := by
      by_contra! hlt
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp at hb; have := hq.two_le; omega
      · rw [mul_one] at hb
        obtain ⟨c, hh⟩ := hq.odd_of_ne_two (by omega)
        omega
    have hm := Nat.mul_le_mul_left p hb2
    omega
  have h2k1 : 2 ∣ k + 1 := by rcases hodd with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
  have h2mem : 2 ∈ (k + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2k1, by omega⟩
  have hqmem : q ∈ (k + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqk, by omega⟩
  obtain ⟨x, hxne, hS⟩ := pair_with hc2 h2mem
  have hqx : q = x := by
    rw [hS] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    rcases hqmem with rfl | rfl <;> omega
  rw [← hqx] at hxne hS
  have htot1 := Nat.totient_mul_prod_primeFactors (k + 1)
  rw [hS, Finset.prod_pair hxne, Finset.prod_pair hxne] at htot1
  have htot1' : (k + 1).totient * (2 * q) = (k + 1) * (q - 1) := by
    simpa using htot1
  have h2N : 2 ∣ k ^ 2 + 1 := by
    rcases hodd with ⟨m, rfl⟩
    exact ⟨2 * m ^ 2 + 2 * m + 1, by ring⟩
  obtain ⟨w, hw⟩ := h2N
  have hw_odd : ¬ 2 ∣ w := by
    intro ⟨u, hu⟩
    apply not_four_dvd_sq_add_one k
    exact ⟨u, by rw [hw, hu]; ring⟩
  have hcop2w : Nat.Coprime 2 w := Nat.prime_two.coprime_iff_not_dvd.mpr hw_odd
  have hpd : p ∣ k ^ 2 + 1 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  have hpw : p ∣ w := by
    rw [hw] at hpd
    exact (hp.dvd_mul.mp hpd).resolve_left (by intro h; have := Nat.le_of_dvd (by decide) h; omega)
  have hNtot : (k ^ 2 + 1).totient = w.totient := by
    rw [hw, Nat.totient_mul hcop2w, Nat.totient_prime Nat.prime_two]
    simp
  have hpbound : 2 * p * (k * (k + 1).totient) ≤ (p - 1) * (k ^ 2 + 1) := by
    have h1 := prime_factor_totient_bound hp hpw
    rw [← heq, hNtot]
    nlinarith
  have hmulq := Nat.mul_le_mul_left q hpbound
  have hlhs : q * (2 * p * (k * (k + 1).totient)) = p * k * ((k + 1) * (q - 1)) := by
    calc
      q * (2 * p * (k * (k + 1).totient)) = p * k * ((k + 1).totient * (2 * q)) := by ring
      _ = p * k * ((k + 1) * (q - 1)) := by rw [htot1']
  rw [hlhs] at hmulq
  have hk_lt : k ^ 2 + 1 < k * (k + 1) := by nlinarith
  have hrhs1 : q * ((p - 1) * (k ^ 2 + 1)) < q * ((p - 1) * (k * (k + 1))) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hk_lt (by omega)) hq.pos
  have hpq_ineq : q * (p - 1) < p * (q - 1) := by
    have hid : q * (p - 1) + (q - p) = p * (q - 1) := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show p ≤ q by omega]
      ring
    omega
  have hrhs2 : q * ((p - 1) * (k * (k + 1))) < p * k * ((k + 1) * (q - 1)) := by
    have h := Nat.mul_lt_mul_of_pos_right hpq_ineq (show 0 < k * (k + 1) by positivity)
    linarith
  omega

private lemma even_two_succ_bound {k p q : ℕ} (hk : 3 ≤ k)
    (heq : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hc2 : (k + 1).primeFactors.card = 2)
    (hp : p.Prime) (hr : p % 4 = 1) (hsq : p ^ 2 ∣ k ^ 2 + 1)
    (hq : q.Prime) (hqk : q ∣ k + 1) (hpq : p ∣ q - 1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ (k + 1).primeFactors = {q, r} ∧ r < 2 * p := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hbig : 2 * p + 1 ≤ q := by
    obtain ⟨b, hb⟩ := hpq
    have hb2 : 2 ≤ b := by
      by_contra! hlt
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp at hb; have := hq.two_le; omega
      · rw [mul_one] at hb
        obtain ⟨c, hh⟩ := hq.odd_of_ne_two (by omega)
        omega
    have hm := Nat.mul_le_mul_left p hb2
    omega
  have hqmem : q ∈ (k + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqk, by omega⟩
  obtain ⟨r, hqr, hS⟩ := pair_with hc2 hqmem
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (by rw [hS]; simp)
  refine ⟨r, hrp, hqr.symm, hS, ?_⟩
  have htot1 := Nat.totient_mul_prod_primeFactors (k + 1)
  rw [hS, Finset.prod_pair hqr, Finset.prod_pair hqr] at htot1
  have hpd : p ∣ k ^ 2 + 1 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  have hpbound := prime_factor_totient_bound hp hpd
  rw [heq] at hpbound
  have hk_lt : k ^ 2 + 1 < k * (k + 1) := by nlinarith
  have hstep : p * (k * (k + 1).totient) < (p - 1) * (k * (k + 1)) :=
    lt_of_le_of_lt hpbound (Nat.mul_lt_mul_of_pos_left hk_lt (by omega))
  have hpF_lt : p * (k + 1).totient < (p - 1) * (k + 1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    linarith
  have hmul_qr : p * ((k + 1).totient * (q * r)) < (p - 1) * (k + 1) * (q * r) := by
    have hqr_pos : 0 < q * r := Nat.mul_pos hq.pos hrp.pos
    have h := Nat.mul_lt_mul_of_pos_right hpF_lt hqr_pos
    linarith
  rw [htot1] at hmul_qr
  have hpqr_lt : p * ((q - 1) * (r - 1)) < (p - 1) * (q * r) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (k + 1))
    linarith
  by_contra! hge
  have hz : (p : ℤ) * (((q : ℤ) - 1) * ((r : ℤ) - 1)) < ((p : ℤ) - 1) * ((q : ℤ) * r) := by
    have hc := Int.ofNat_lt.mpr hpqr_lt
    push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub (show 1 ≤ r by omega),
      Nat.cast_sub (show 1 ≤ p by omega)] at hc
    exact hc
  have hdq : (0 : ℤ) ≤ (q : ℤ) - 2 * p - 1 := by omega
  have hdr : (0 : ℤ) ≤ (r : ℤ) - 2 * p := by omega
  nlinarith [mul_nonneg hdq hdr]

def H1 : Prop :=
  ∀ k p : ℕ, 3 ≤ k → Even k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ k ^ 2 + 1 →
    p ∣ (k + 1).totient → p ∣ (k - (k + 1).totient) ^ 2 + 1 →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ r ≠ q ∧
      (k + 1).primeFactors = {q, r} ∧ p ∣ q - 1 ∧ r < 2 * p) →
    (∃ s ∈ (k ^ 2 + 1).primeFactors, s % 4 = 1 ∧ (k ^ 2 + 1).factorization s = 1) →
    ((k ^ 2 + 1) / ∏ s ∈ (k ^ 2 + 1).primeFactors, s) ∣ (k + 1).totient →
    64 ∣ k * (k + 1).totient →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

def H2 : Prop :=
  ∀ k p : ℕ, 3 ≤ k → Even k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    3 ≤ (k + 1).primeFactors.card →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ k ^ 2 + 1 →
    p ∣ (k + 1).totient → p ∣ (k - (k + 1).totient) ^ 2 + 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) →
    (∃ s ∈ (k ^ 2 + 1).primeFactors, s % 4 = 1 ∧ (k ^ 2 + 1).factorization s = 1) →
    ((k ^ 2 + 1) / ∏ s ∈ (k ^ 2 + 1).primeFactors, s) ∣ (k + 1).totient →
    64 ∣ k * (k + 1).totient →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

def H3 : Prop :=
  ∀ k p : ℕ, 3 ≤ k → Odd k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    3 ≤ (k + 1).primeFactors.card →
    4 ≤ (k ^ 2 + 1).primeFactors.card →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ k ^ 2 + 1 →
    p ∣ (k + 1).totient → p ∣ (k - (k + 1).totient) ^ 2 + 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) →
    (∃ s ∈ (k ^ 2 + 1).primeFactors, s % 4 = 1 ∧ (k ^ 2 + 1).factorization s = 1) →
    ((k ^ 2 + 1) / ∏ s ∈ (k ^ 2 + 1).primeFactors, s) ∣ (k + 1).totient →
    64 ∣ (k + 1).totient →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

theorem main : H1 → H2 → H3 → OMA.R_OeisA67720_prime_add_one_of_a_R2.H3 := by
  intro h1 h2 h3 k p hk heq hc hsucc2 hcard2 hp hp4 hsq hpφ hpd2 hex hcot
  have hodd_exp := exists_odd_exponent_one hk heq
  have hexcess := excess_dvd_totient heq
  rcases Nat.even_or_odd k with heven | hodd
  · have hcard3 := three_prime_factors hk heq hc hcard2 hp hp4 hsq hpφ hex
    have hnot2 : 2 ∉ (k ^ 2 + 1).primeFactors := by
      intro hmem
      have h2d := Nat.dvd_of_mem_primeFactors hmem
      rcases heven with ⟨m, rfl⟩
      have : (m + m) ^ 2 + 1 = 2 * (2 * m ^ 2) + 1 := by ring
      omega
    have hodd3 : 3 ≤ ((k ^ 2 + 1).primeFactors.erase 2).card := by
      rw [Finset.erase_eq_of_notMem hnot2]
      exact hcard3
    have h64 := sixty_four_dvd_of_three_odd heq hodd3
    by_cases hsucc3 : 3 ≤ (k + 1).primeFactors.card
    · exact h2 k p hk heven heq hc hsucc3 hcard3 hp hp4 hsq hpφ hpd2 hex hodd_exp hexcess h64 hcot
    · have hsucc_eq2 : (k + 1).primeFactors.card = 2 := by omega
      obtain ⟨q, hq, hqk, hpq⟩ := hex
      obtain ⟨r, hrp, hrq, hS, hrlt⟩ :=
        even_two_succ_bound hk heq hsucc_eq2 hp hp4 hsq hq hqk hpq
      exact h1 k p hk heven heq hc hcard3 hp hp4 hsq hpφ hpd2
        ⟨q, r, hq, hrp, hrq, hS, hpq, hrlt⟩ hodd_exp hexcess h64 hcot
  · have hcard4 := four_prime_factors_of_odd hk hodd heq hc hcard2 hp hp4 hsq hpφ hex
    have hsucc3 := three_succ_prime_factors_of_odd hk hodd heq hsucc2 hp hp4 hsq hex
    have hodd3 : 3 ≤ ((k ^ 2 + 1).primeFactors.erase 2).card := by
      have := Finset.pred_card_le_card_erase (s := (k ^ 2 + 1).primeFactors) (a := 2)
      omega
    have h64_mul := sixty_four_dvd_of_three_odd heq hodd3
    have hcop64 : Nat.Coprime 64 k := by
      have h2k : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr
        (by intro h; rcases hodd with ⟨m, rfl⟩; omega)
      simpa using h2k.pow_left 6
    have h64 := hcop64.dvd_of_dvd_mul_left h64_mul
    exact h3 k p hk hodd heq hc hsucc3 hcard4 hp hp4 hsq hpφ hpd2 hex hodd_exp hexcess h64 hcot

end OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1
