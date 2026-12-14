import OMAReductions.R_oeis_a345079_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

-- Parent proof proofs/oeis-a345079.lean by @PrimordialAA reused below (OMA.solution renamed OMA.reusedParent).

/-!
# Proof of OEIS A345079

Credit: @PrimordialAA

Every nonnegative integer k occurs as the spread (maximum minus minimum coefficient)
of the n-th cyclotomic polynomial for some n >= 1.

For k >= 4, write k = 2m or k = 2m + 1 with m >= 2. By Dirichlet's theorem on primes
in arithmetic progressions, we choose distinct odd primes p, q, r such that:
- p = 2 s m + 1 for some s >= 1 (i.e. p ≡ 1 (mod 2m)),
- q > 2 p with q ≡ 2 s (mod p) for k = 2m + 1, or q ≡ p - 2 s (mod p) for k = 2m,
- r > p q with 2 r ≡ -1 (mod p q).

Using the exact polynomial identities for Phi_{pq} and Phi_{pqr}, every coefficient of
Phi_{pqr} is expressed as a difference of two length-p arithmetic-progression windows
of step 2 of the coefficients of Phi_{pq} shifted by 2 q modulo p q. Analyzing these
windows gives exact maximum m + 1 (resp. m) and exact minimum -m, yielding spread
2m + 1 (resp. 2m). Small cases k <= 7 are handled explicitly.
-/

namespace OMA.A345079Proof

open Polynomial Finset OMA.S_oeis_a345079

/-! ### Part 1: Explicit coefficient formulas for Phi_{pq} and Phi_{pqr} -/

def rFn (p γ n : ℕ) : ℕ := (n * γ) % p

def hFn (p q γ n : ℕ) : ℤ :=
  if n < p * q ∧ rFn p γ n ≤ n / q then 1 else 0

def bFn (p q γ n : ℕ) : ℤ :=
  if n < p * q then
    if n = 0 then 1 else hFn p q γ n - hFn p q γ (n - 1)
  else 0

def evalC (p q γ K M : ℕ) : ℤ :=
  ∑ u ∈ Finset.range p,
    ((if (K + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * u) % (p * q)) else 0) -
     (if (K + 2 * q + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * q + 2 * u) % (p * q)) else 0))

lemma rFn_lt {p γ n : ℕ} (hp : 0 < p) : rFn p γ n < p :=
  Nat.mod_lt _ hp

lemma rFn_sub_q {p q γ n : ℕ} (hp : 1 < p) (hγ : γ * q % p = 1) (hn : q ≤ n) :
    rFn p γ (n - q) = if rFn p γ n = 0 then p - 1 else rFn p γ n - 1 := by
  have hp0 : 0 < p := by omega
  have hmod : (rFn p γ (n - q) + 1) % p = rFn p γ n := by
    unfold rFn
    have h1 : (n - q) * γ + q * γ = n * γ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hn]
    have h2 : (q * γ) % p = 1 := by rw [Nat.mul_comm]; exact hγ
    calc (((n - q) * γ) % p + 1) % p
        = (((n - q) * γ) % p + (q * γ) % p) % p := by rw [h2]
      _ = ((n - q) * γ + q * γ) % p := (Nat.add_mod _ _ _).symm
      _ = (n * γ) % p := by rw [h1]
  have hlt1 : rFn p γ (n - q) < p := rFn_lt hp0
  have hlt2 : rFn p γ n < p := rFn_lt hp0
  split_ifs with h0
  · rw [h0] at hmod
    have : rFn p γ (n - q) + 1 = p := by
      have hle : rFn p γ (n - q) + 1 ≤ p := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · exact heq
    omega
  · have hlt : rFn p γ (n - q) + 1 < p := by
      by_contra hge
      have heq : rFn p γ (n - q) + 1 = p := by omega
      rw [heq, Nat.mod_self] at hmod
      exact h0 hmod.symm
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega
lemma hFn_sub_hFn_sub_q {p q γ n : ℕ} (hp : 1 < p) (hq : 0 < q) (hγ : γ * q % p = 1) :
    hFn p q γ n - (if q ≤ n then hFn p q γ (n - q) else 0) =
      if n < p * q then (if p ∣ n then 1 else 0)
      else if n < p * q + q then -1 else 0 := by
  have hp0 : 0 < p := by omega
  have hcop : Nat.Coprime γ p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd γ p ∣ γ * q := dvd_mul_of_dvd_left (Nat.gcd_dvd_left γ p) q
    have h2 : Nat.gcd γ p ∣ p := Nat.gcd_dvd_right γ p
    have h3 : Nat.gcd γ p ∣ (γ * q) % p := (Nat.dvd_mod_iff h2).mpr h1
    rw [hγ] at h3
    exact Nat.dvd_one.mp h3
  have hdvd_iff : ∀ m, rFn p γ m = 0 ↔ p ∣ m := by
    intro m
    unfold rFn
    rw [← Nat.dvd_iff_mod_eq_zero]
    exact hcop.symm.dvd_mul_right
  by_cases hlt : n < p * q
  · rw [if_pos hlt]
    by_cases hqn : q ≤ n
    · rw [if_pos hqn]
      have hlt' : n - q < p * q := by omega
      have hdiv : (n - q) / q = n / q - 1 := by
        have h := Nat.add_div_right (n - q) hq
        rw [Nat.sub_add_cancel hqn] at h
        exact Nat.eq_sub_of_add_eq h.symm
      have hdiv_lt : n / q < p := by
        rw [Nat.div_lt_iff_lt_mul hq]; simpa [Nat.mul_comm] using hlt
      have hdiv_pos : 1 ≤ n / q := by
        rw [Nat.le_div_iff_mul_le hq]; simpa using hqn
      unfold hFn
      simp only [hlt, hlt', true_and]
      rw [rFn_sub_q hp hγ hqn, hdiv]
      by_cases hr0 : rFn p γ n = 0
      · rw [if_pos hr0, if_pos ((hdvd_iff n).mp hr0)]
        have h1 : rFn p γ n ≤ n / q := by omega
        have h2 : ¬ (p - 1 ≤ n / q - 1) := by omega
        simp [h1, h2]
      · rw [if_neg hr0, if_neg (mt (hdvd_iff n).mpr hr0)]
        have hiff : rFn p γ n ≤ n / q ↔ rFn p γ n - 1 ≤ n / q - 1 := by omega
        by_cases hle : rFn p γ n ≤ n / q
        · simp [hle, hiff.mp hle]
        · simp [hle, mt hiff.mpr hle]
    · rw [if_neg hqn]
      have hdiv0 : n / q = 0 := Nat.div_eq_of_lt (by omega)
      unfold hFn
      simp only [hlt, true_and, hdiv0, Nat.le_zero, sub_zero, hdvd_iff]
  · rw [if_neg hlt]
    have hqn : q ≤ n := by nlinarith
    rw [if_pos hqn]
    have h1 : hFn p q γ n = 0 := by unfold hFn; simp [hlt]
    rw [h1, zero_sub]
    by_cases hlt2 : n < p * q + q
    · rw [if_pos hlt2]
      have hlt' : n - q < p * q := by omega
      have hdiv' : (n - q) / q = p - 1 := by
        have hlo : (p - 1) * q ≤ n - q := by
          have : (p - 1) * q + q = p * q := by
            cases p with
            | zero => omega
            | succ p' => simp [Nat.add_mul]
          omega
        have hhi : n - q < p * q := hlt'
        have : (n - q) / q < p := by rw [Nat.div_lt_iff_lt_mul hq]; simpa [Nat.mul_comm] using hhi
        have : p - 1 ≤ (n - q) / q := by rw [Nat.le_div_iff_mul_le hq]; exact hlo
        omega
      have hrlt : rFn p γ (n - q) ≤ (n - q) / q := by
        rw [hdiv']; have := rFn_lt (n := n - q) (γ := γ) hp0; omega
      unfold hFn
      simp [hlt', hrlt]
    · rw [if_neg hlt2]
      have hge' : ¬ (n - q < p * q) := by omega
      unfold hFn
      simp [hge']

lemma poly_one_sub_pow_mul_geom {R : Type*} [CommRing R] (d k : ℕ) :
    (1 - (X : R[X]) ^ d) * (∑ i ∈ Finset.range k, (X : R[X]) ^ (i * d)) = 1 - X ^ (k * d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : X ^ d * X ^ (k * d) = (X : R[X]) ^ ((k + 1) * d) := by
      rw [← pow_add]; congr 1; ring
    linear_combination -hpow

lemma coeff_mul_one_sub_pow {R : Type*} [CommRing R] (P : R[X]) (d n : ℕ) :
    ((1 - X ^ d) * P).coeff n = P.coeff n - (if d ≤ n then P.coeff (n - d) else 0) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']

lemma cyclotomic_pq_mul_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) * Polynomial.cyclotomic (p * q) ℤ =
      (1 - X) * (1 - X ^ (p * q)) := by
  have hndvd : ¬ q ∣ p := by
    intro h
    exact hne ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
  have hexp : expand ℤ q (cyclotomic p ℤ) = cyclotomic (p * q) ℤ * cyclotomic p ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hq hndvd ℤ
  have : Fact p.Prime := ⟨hp⟩
  have hcp : cyclotomic p ℤ = ∑ i ∈ Finset.range p, X ^ i := cyclotomic_prime ℤ p
  have h1 : (1 - (X : ℤ[X])) * cyclotomic p ℤ = 1 - X ^ p := by
    rw [hcp]
    simpa using poly_one_sub_pow_mul_geom (R := ℤ) 1 p
  have h2 : (1 - (X : ℤ[X]) ^ q) * expand ℤ q (cyclotomic p ℤ) = 1 - X ^ (p * q) := by
    rw [hcp, map_sum]
    simp only [map_pow, expand_X, ← pow_mul, Nat.mul_comm q]
    exact poly_one_sub_pow_mul_geom (R := ℤ) q p
  calc (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) * cyclotomic (p * q) ℤ
      = ((1 - X) * cyclotomic p ℤ) * (1 - X ^ q) * cyclotomic (p * q) ℤ := by rw [h1]
    _ = (1 - X) * ((1 - X ^ q) * (cyclotomic (p * q) ℤ * cyclotomic p ℤ)) := by ring
    _ = (1 - X) * ((1 - X ^ q) * expand ℤ q (cyclotomic p ℤ)) := by rw [hexp]
    _ = (1 - X) * (1 - X ^ (p * q)) := by rw [h2]

lemma one_sub_X_pow_ne_zero {d : ℕ} (hd : 0 < d) : (1 - (X : ℤ[X]) ^ d) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun P => P.coeff 0) h
  have hne : (0 : ℕ) ≠ d := by omega
  simp [coeff_X_pow, hne] at h0

lemma coeff_cyclotomic_pq {p q γ : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hγ : γ * q % p = 1) (n : ℕ) :
    (Polynomial.cyclotomic (p * q) ℤ).coeff n = bFn p q γ n := by
  have hp1 : 1 < p := hp.one_lt
  have hq0 : 0 < q := hq.pos
  have hp0 : 0 < p := hp.pos
  let H : ℤ[X] := ∑ i ∈ Finset.range (p * q), C (hFn p q γ i) * X ^ i
  let B : ℤ[X] := ∑ i ∈ Finset.range (p * q), C (bFn p q γ i) * X ^ i
  have hH_coeff : ∀ k, H.coeff k = hFn p q γ k := by
    intro k
    simp only [H, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (p * q)) k]
    by_cases hk : k < p * q
    · simp [hk]
    · simp [hk, hFn]
  have hB_coeff : ∀ k, B.coeff k = bFn p q γ k := by
    intro k
    simp only [B, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (p * q)) k]
    by_cases hk : k < p * q
    · simp [hk]
    · simp [hk, bFn]
  have h1 : (1 - X) * H = B - X ^ (p * q) := by
    ext k
    rw [show (1 - X : ℤ[X]) = 1 - X ^ 1 by simp, coeff_mul_one_sub_pow, coeff_sub, coeff_X_pow,
      hH_coeff, hH_coeff, hB_coeff]
    unfold bFn
    by_cases hk : k < p * q
    · have hne' : k ≠ p * q := by omega
      rw [if_pos hk, if_neg hne', sub_zero]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [if_pos, not_le.mpr (Nat.zero_lt_one), if_false, sub_zero]
        unfold hFn rFn
        have hpq : 0 < p * q := Nat.mul_pos hp0 hq0
        simp [hpq]
      · have h1le : 1 ≤ k := by omega
        rw [if_neg hk0, if_pos h1le]
    · rw [if_neg hk]
      by_cases hkeq : k = p * q
      · subst hkeq
        have h1le : 1 ≤ p * q := Nat.mul_pos hp0 hq0
        rw [if_pos h1le, if_pos rfl, zero_sub]
        have hlt1 : ¬ (p * q < p * q) := lt_irrefl _
        have hlt2 : p * q - 1 < p * q := by omega
        have hdiv : (p * q - 1) / q = p - 1 := by
          have hlo : (p - 1) * q ≤ p * q - 1 := by
            have : (p - 1) * q + q = p * q := by
              cases p with
              | zero => omega
              | succ p' => simp [Nat.add_mul]
            omega
          have h1' : (p * q - 1) / q < p := by
            rw [Nat.div_lt_iff_lt_mul hq0]; simpa [Nat.mul_comm] using hlt2
          have h2' : p - 1 ≤ (p * q - 1) / q := by
            rw [Nat.le_div_iff_mul_le hq0]; exact hlo
          omega
        have hr : rFn p γ (p * q - 1) ≤ (p * q - 1) / q := by
          rw [hdiv]; have := rFn_lt (n := p * q - 1) (γ := γ) hp0; omega
        unfold hFn
        simp [hlt2, hr]
      · have hgt : p * q < k := by omega
        have h1le : 1 ≤ k := by omega
        rw [if_pos h1le, if_neg hkeq, sub_zero]
        have h1' : ¬ (k < p * q) := by omega
        have h2' : ¬ (k - 1 < p * q) := by omega
        unfold hFn
        simp [h1', h2']
  have h2 : (1 - X ^ q) * H =
      (∑ a ∈ Finset.range q, (X : ℤ[X]) ^ (a * p)) -
      X ^ (p * q) * (∑ j ∈ Finset.range q, (X : ℤ[X]) ^ j) := by
    ext k
    rw [coeff_mul_one_sub_pow, hH_coeff, hH_coeff, hFn_sub_hFn_sub_q hp1 hq0 hγ]
    rw [coeff_sub, finsetSum_coeff, coeff_X_pow_mul']
    have hsum1 : (∑ a ∈ Finset.range q, ((X : ℤ[X]) ^ (a * p)).coeff k) =
        if k < p * q then (if p ∣ k then 1 else 0) else 0 := by
      simp only [coeff_X_pow]
      by_cases hk : k < p * q
      · rw [if_pos hk]
        by_cases hd : p ∣ k
        · rw [if_pos hd]
          obtain ⟨a, ha⟩ := hd
          have haq : a < q := by nlinarith
          rw [Finset.sum_eq_single a]
          · rw [if_pos (by linarith)]
          · intro b _ hba
            rw [if_neg]; intro heq; apply hba
            have : b * p = a * p := by linarith
            exact Nat.eq_of_mul_eq_mul_right hp0 this
          · intro ha_mem; exact absurd (Finset.mem_range.mpr haq) ha_mem
        · rw [if_neg hd]
          apply Finset.sum_eq_zero
          intro b _
          rw [if_neg]
          intro heq
          exact hd ⟨b, by linarith⟩
      · rw [if_neg hk]
        apply Finset.sum_eq_zero
        intro b hb
        rw [if_neg]
        have hbq : b < q := Finset.mem_range.mp hb
        have : b * p < p * q := by nlinarith
        omega
    have hsum2 : (if p * q ≤ k then (∑ j ∈ Finset.range q, (X : ℤ[X]) ^ j).coeff (k - p * q) else 0) =
        if p * q ≤ k ∧ k < p * q + q then 1 else 0 := by
      by_cases hle : p * q ≤ k
      · rw [if_pos hle, finsetSum_coeff]
        simp only [coeff_X_pow]
        rw [Finset.sum_ite_eq (Finset.range q) (k - p * q)]
        by_cases hlt : k < p * q + q
        · have hsub : k - p * q < q := by omega
          simp [hle, hlt, hsub]
        · have hsub : ¬ (k - p * q < q) := by omega
          simp [hle, hlt, hsub]
      · simp [hle]
    rw [hsum1, hsum2]
    by_cases hk : k < p * q
    · have hnotle : ¬ (p * q ≤ k) := by omega
      simp [hk, hnotle]
    · have hle : p * q ≤ k := by omega
      by_cases hlt2 : k < p * q + q
      · simp [hk, hle, hlt2]
      · simp [hk, hle, hlt2]
  have h3 : (1 - X ^ p) * (1 - X ^ q) * B = (1 - X) * (1 - X ^ (p * q)) := by
    have hgeom1 : (1 - (X : ℤ[X]) ^ p) * (∑ a ∈ Finset.range q, X ^ (a * p)) = 1 - X ^ (p * q) := by
      simpa [Nat.mul_comm] using poly_one_sub_pow_mul_geom (R := ℤ) p q
    have hgeom2 : (1 - (X : ℤ[X])) * (∑ j ∈ Finset.range q, X ^ j) = 1 - X ^ q := by
      simpa using poly_one_sub_pow_mul_geom (R := ℤ) 1 q
    have hmul : (1 - (X : ℤ[X]) ^ p) * (1 - X) * ((1 - X ^ q) * H) =
        (1 - X) * (1 - X ^ (p * q)) - X ^ (p * q) * (1 - X ^ p) * (1 - X ^ q) := by
      rw [h2]
      calc (1 - (X : ℤ[X]) ^ p) * (1 - X) *
            ((∑ a ∈ Finset.range q, X ^ (a * p)) - X ^ (p * q) * ∑ j ∈ Finset.range q, X ^ j)
          = (1 - X) * ((1 - X ^ p) * ∑ a ∈ Finset.range q, X ^ (a * p)) -
            X ^ (p * q) * (1 - X ^ p) * ((1 - X) * ∑ j ∈ Finset.range q, X ^ j) := by ring
        _ = (1 - X) * (1 - X ^ (p * q)) - X ^ (p * q) * (1 - X ^ p) * (1 - X ^ q) := by
            rw [hgeom1, hgeom2]
    have hmul' : (1 - (X : ℤ[X]) ^ p) * (1 - X) * ((1 - X ^ q) * H) =
        (1 - X ^ p) * (1 - X ^ q) * B - X ^ (p * q) * (1 - X ^ p) * (1 - X ^ q) := by
      calc (1 - (X : ℤ[X]) ^ p) * (1 - X) * ((1 - X ^ q) * H)
          = (1 - X ^ p) * (1 - X ^ q) * ((1 - X) * H) := by ring
        _ = (1 - X ^ p) * (1 - X ^ q) * (B - X ^ (p * q)) := by rw [h1]
        _ = (1 - X ^ p) * (1 - X ^ q) * B - X ^ (p * q) * (1 - X ^ p) * (1 - X ^ q) := by ring
    linear_combination hmul - hmul'
  have hB_eq : B = Polynomial.cyclotomic (p * q) ℤ := by
    have hmul : (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) * B =
        (1 - X ^ p) * (1 - X ^ q) * Polynomial.cyclotomic (p * q) ℤ := by
      rw [h3, cyclotomic_pq_mul_eq hp hq hne]
    exact mul_left_cancel₀ (mul_ne_zero (one_sub_X_pow_ne_zero hp0) (one_sub_X_pow_ne_zero hq0)) hmul
  rw [← hB_eq, hB_coeff]

lemma coeff_cyclotomic_pqr {p q r γ : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hpodd : 2 < p)
    (hγ : γ * q % p = 1) (hr2 : (2 * r + 1) % (p * q) = 0) (k : ℕ) :
    (Polynomial.cyclotomic (p * q * r) ℤ).coeff k =
      evalC p q γ ((p * q - (2 * k) % (p * q)) % (p * q)) (k / r) := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hr0 : 0 < r := hr.pos
  have hpq0 : 0 < p * q := Nat.mul_pos hp0 hq0
  have hpne : p ≠ q := ne_of_lt hpq
  have hr_ndvd : ¬ r ∣ p * q := by
    intro h
    rcases hr.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd hp0 h1; omega
    · have := Nat.le_of_dvd hq0 h2; omega
  have hexp : expand ℤ r (cyclotomic (p * q) ℤ) =
      cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hr hr_ndvd ℤ
  have hrel : (1 - (X : ℤ[X])) * (1 - X ^ (p * q)) * cyclotomic (p * q * r) ℤ =
      (1 - X ^ p) * (1 - X ^ q) * expand ℤ r (cyclotomic (p * q) ℤ) := by
    calc (1 - (X : ℤ[X])) * (1 - X ^ (p * q)) * cyclotomic (p * q * r) ℤ
        = (1 - X ^ p) * (1 - X ^ q) * cyclotomic (p * q) ℤ * cyclotomic (p * q * r) ℤ := by
          rw [cyclotomic_pq_mul_eq hp hq hpne]
      _ = (1 - X ^ p) * (1 - X ^ q) * (cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ) := by ring
      _ = (1 - X ^ p) * (1 - X ^ q) * expand ℤ r (cyclotomic (p * q) ℤ) := by rw [hexp]
  let N := k
  let G : ℤ[X] := (∑ a ∈ Finset.range (N + 1), (X : ℤ[X]) ^ (a * (p * q))) *
    ((1 - X ^ q) * ∑ j ∈ Finset.range p, (X : ℤ[X]) ^ j)
  have hG_rel : (1 - (X : ℤ[X])) * (1 - X ^ (p * q)) * G =
      (1 - X ^ ((N + 1) * (p * q))) * (1 - X ^ p) * (1 - X ^ q) := by
    have h1 : (1 - (X : ℤ[X]) ^ (p * q)) * ∑ a ∈ Finset.range (N + 1), X ^ (a * (p * q)) =
        1 - X ^ ((N + 1) * (p * q)) := poly_one_sub_pow_mul_geom (R := ℤ) (p * q) (N + 1)
    have h2 : (1 - (X : ℤ[X])) * ∑ j ∈ Finset.range p, X ^ j = 1 - X ^ p := by
      simpa using poly_one_sub_pow_mul_geom (R := ℤ) 1 p
    calc (1 - (X : ℤ[X])) * (1 - X ^ (p * q)) * G
        = ((1 - X ^ (p * q)) * ∑ a ∈ Finset.range (N + 1), X ^ (a * (p * q))) *
          ((1 - X) * ∑ j ∈ Finset.range p, X ^ j) * (1 - X ^ q) := by dsimp [G]; ring
      _ = (1 - X ^ ((N + 1) * (p * q))) * (1 - X ^ p) * (1 - X ^ q) := by rw [h1, h2]
  have hpoly : (1 - (X : ℤ[X]) ^ ((N + 1) * (p * q))) * cyclotomic (p * q * r) ℤ =
      G * expand ℤ r (cyclotomic (p * q) ℤ) := by
    have hmul : (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) *
        ((1 - X ^ ((N + 1) * (p * q))) * cyclotomic (p * q * r) ℤ) =
        (1 - X ^ p) * (1 - X ^ q) * (G * expand ℤ r (cyclotomic (p * q) ℤ)) := by
      calc (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) *
            ((1 - X ^ ((N + 1) * (p * q))) * cyclotomic (p * q * r) ℤ)
          = ((1 - X ^ ((N + 1) * (p * q))) * (1 - X ^ p) * (1 - X ^ q)) *
            cyclotomic (p * q * r) ℤ := by ring
        _ = ((1 - X) * (1 - X ^ (p * q)) * G) * cyclotomic (p * q * r) ℤ := by rw [← hG_rel]
        _ = G * ((1 - X) * (1 - X ^ (p * q)) * cyclotomic (p * q * r) ℤ) := by ring
        _ = G * ((1 - X ^ p) * (1 - X ^ q) * expand ℤ r (cyclotomic (p * q) ℤ)) := by rw [hrel]
        _ = (1 - X ^ p) * (1 - X ^ q) * (G * expand ℤ r (cyclotomic (p * q) ℤ)) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (one_sub_X_pow_ne_zero hp0) (one_sub_X_pow_ne_zero hq0)) hmul
  have hk_lt : k < (N + 1) * (p * q) := by nlinarith
  have hcoeff_lhs : ((1 - (X : ℤ[X]) ^ ((N + 1) * (p * q))) * cyclotomic (p * q * r) ℤ).coeff k =
      (cyclotomic (p * q * r) ℤ).coeff k := by
    rw [coeff_mul_one_sub_pow, if_neg (not_le.mpr hk_lt), sub_zero]
  have hG_coeff : ∀ t, t ≤ k → G.coeff t =
      (if t % (p * q) < p then 1 else 0) -
      (if q ≤ t % (p * q) ∧ t % (p * q) < q + p then 1 else 0) := by
    intro t htk
    have ht_lt : t < (N + 1) * (p * q) := by omega
    have hdiv_lt : t / (p * q) < N + 1 := (Nat.div_lt_iff_lt_mul hpq0).mpr ht_lt
    let F : ℤ[X] := (1 - X ^ q) * ∑ j ∈ Finset.range p, (X : ℤ[X]) ^ j
    have hF_coeff : ∀ m, F.coeff m =
        (if m < p then 1 else 0) - (if q ≤ m ∧ m < q + p then 1 else 0) := by
      intro m
      dsimp [F]
      rw [coeff_mul_one_sub_pow, finsetSum_coeff]
      simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      by_cases hqm : q ≤ m
      · rw [if_pos hqm, finsetSum_coeff]
        simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
        have : m - q < p ↔ m < q + p := by omega
        simp [hqm, this]
      · simp [hqm]
    have hF_zero : ∀ m, p * q ≤ m → F.coeff m = 0 := by
      intro m hm
      rw [hF_coeff]
      have h1 : ¬ (m < p) := by nlinarith
      have h2 : ¬ (m < q + p) := by nlinarith
      simp [h1, h2]
    change ((∑ a ∈ Finset.range (N + 1), (X : ℤ[X]) ^ (a * (p * q))) * F).coeff t = _
    rw [Finset.sum_mul, finsetSum_coeff]
    simp only [coeff_X_pow_mul']
    rw [Finset.sum_eq_single (t / (p * q))]
    · have hle : t / (p * q) * (p * q) ≤ t := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le t (p * q)
      have hsub : t - t / (p * q) * (p * q) = t % (p * q) := by
        have hdm := Nat.div_add_mod t (p * q)
        rw [Nat.mul_comm] at hdm; omega
      rw [if_pos hle, hsub, hF_coeff]
    · intro a ha hne
      by_cases hle : a * (p * q) ≤ t
      · rw [if_pos hle]
        have hlt_a : a < t / (p * q) := by
          have : a ≤ t / (p * q) := (Nat.le_div_iff_mul_le hpq0).mpr hle
          omega
        have hge : p * q ≤ t - a * (p * q) := by
          have h1 : a + 1 ≤ t / (p * q) := hlt_a
          have h2 : (a + 1) * (p * q) ≤ t / (p * q) * (p * q) := Nat.mul_le_mul_right (p * q) h1
          have h3 : t / (p * q) * (p * q) ≤ t := by rw [Nat.mul_comm]; exact Nat.mul_div_le t (p * q)
          have h4 : a * (p * q) + p * q = (a + 1) * (p * q) := by ring
          omega
        exact hF_zero _ hge
      · rw [if_neg hle]
    · intro hmem; exact absurd (Finset.mem_range.mpr hdiv_lt) hmem
  have hexp_coeff : ∀ m, (expand ℤ r (cyclotomic (p * q) ℤ)).coeff m =
      if r ∣ m then bFn p q γ (m / r) else 0 := by
    intro m
    by_cases hd : r ∣ m
    · rw [if_pos hd]
      obtain ⟨i, rfl⟩ := hd
      rw [coeff_expand_mul' hr0, Nat.mul_div_cancel_left _ hr0]
      exact coeff_cyclotomic_pq hp hq hpne hγ i
    · rw [if_neg hd]
      rw [coeff_expand hr0]
      simp [hd]
  rw [← hcoeff_lhs, hpoly, mul_comm G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum_i :
      (∑ x ∈ Finset.range (k + 1), (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x * G.coeff (k - x)) =
      ∑ i ∈ Finset.range (p * q),
        (if i ≤ k / r then bFn p q γ i * G.coeff (k - i * r) else 0) := by
    have h1 : (∑ x ∈ Finset.range (k + 1), (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x * G.coeff (k - x)) =
        ∑ i ∈ Finset.range (k / r + 1), bFn p q γ i * G.coeff (k - i * r) := by
      have hinj : ∀ i1 ∈ Finset.range (k / r + 1), ∀ i2 ∈ Finset.range (k / r + 1),
          i1 * r = i2 * r → i1 = i2 := fun i1 _ i2 _ heq => Nat.eq_of_mul_eq_mul_right hr0 heq
      have hsub : (Finset.range (k / r + 1)).image (fun i => i * r) ⊆ Finset.range (k + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi ⊢
        have h1 : i * r ≤ k / r * r := Nat.mul_le_mul_right r (by omega)
        have h2 : k / r * r ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k r
        omega
      symm
      calc ∑ i ∈ Finset.range (k / r + 1), bFn p q γ i * G.coeff (k - i * r)
          = ∑ i ∈ Finset.range (k / r + 1),
              (expand ℤ r (cyclotomic (p * q) ℤ)).coeff (i * r) * G.coeff (k - i * r) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hexp_coeff, if_pos (dvd_mul_left r i), Nat.mul_div_cancel _ hr0]
        _ = ∑ x ∈ (Finset.range (k / r + 1)).image (fun i => i * r),
              (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x * G.coeff (k - x) := by
            rw [Finset.sum_image hinj]
        _ = ∑ x ∈ Finset.range (k + 1),
              (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x * G.coeff (k - x) := by
            apply Finset.sum_subset hsub
            intro x hx hnot
            rw [hexp_coeff]
            by_cases hd : r ∣ x
            · exfalso; apply hnot
              obtain ⟨i, rfl⟩ := hd
              rw [Finset.mem_image]
              refine ⟨i, ?_, by ring⟩
              rw [Finset.mem_range] at hx ⊢
              have : i ≤ k / r := (Nat.le_div_iff_mul_le hr0).mpr (by linarith)
              omega
            · simp [hd]
    rw [h1]
    have hzero : ∀ i, p * q ≤ i → bFn p q γ i = 0 := by
      intro i hi; unfold bFn; simp [not_lt.mpr hi]
    by_cases hkr : k / r < p * q
    · rw [← Finset.sum_filter]
      have hfilt : (Finset.range (p * q)).filter (fun i => i ≤ k / r) = Finset.range (k / r + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    · have hsub : Finset.range (p * q) ⊆ Finset.range (k / r + 1) := by
        intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [if_pos (by omega)]
      · intro i hi hnot
        rw [Finset.mem_range] at hnot
        rw [hzero i (by omega), zero_mul]
  rw [hsum_i]
  -- Now rewrite using 2 * r ≡ -1 (mod p * q)
  have h2K_aux : (2 * k + (p * q - (2 * k) % (p * q)) % (p * q)) % (p * q) = 0 := by
    have hlt := Nat.mod_lt (2 * k) hpq0
    by_cases h0 : (2 * k) % (p * q) = 0
    · simp [h0]
    · have hsub_lt : p * q - (2 * k) % (p * q) < p * q := by omega
      rw [Nat.mod_eq_of_lt hsub_lt, Nat.add_mod, Nat.mod_eq_of_lt hsub_lt]
      have : (2 * k) % (p * q) + (p * q - (2 * k) % (p * q)) = p * q := by omega
      rw [this, Nat.mod_self]
  generalize (p * q - (2 * k) % (p * q)) % (p * q) = K at h2K_aux ⊢
  have hodd_pq : Nat.Coprime 2 (p * q) := by
    have hp2 : Nat.Coprime 2 p := hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by omega) h; omega) |>.symm
    have hq2 : Nat.Coprime 2 q := hq.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by omega) h; omega) |>.symm
    exact hp2.mul_right hq2
  have hmul2_cancel : ∀ a b : ℕ, (2 * a) % (p * q) = (2 * b) % (p * q) → a % (p * q) = b % (p * q) := by
    intro a b h
    have hmod : 2 * a ≡ 2 * b [MOD p * q] := h
    exact Nat.ModEq.cancel_left_of_coprime hodd_pq.symm hmod
  have hkey : ∀ i u : ℕ, i < p * q → u < p * q → i * r ≤ k →
      ((k - i * r) % (p * q) = u ↔ i = (K + 2 * u) % (p * q)) := by
    intro i u hi hu hir
    have h2eq : (2 * (k - i * r)) % (p * q) = (2 * k + i) % (p * q) := by
      have hid : 2 * (k - i * r) + i * (2 * r + 1) = 2 * k + i := by
        have h1 : 2 * (k - i * r) + 2 * (i * r) = 2 * k := by omega
        linarith
      have h0 : (i * (2 * r + 1)) % (p * q) = 0 := by
        rw [Nat.mul_mod, hr2, mul_zero, Nat.zero_mod]
      calc (2 * (k - i * r)) % (p * q)
          = (2 * (k - i * r) + i * (2 * r + 1)) % (p * q) := by
            rw [Nat.add_mod, h0, add_zero, Nat.mod_mod]
        _ = (2 * k + i) % (p * q) := by rw [hid]
    constructor
    · intro h
      have h1 : (2 * (k - i * r)) % (p * q) = (2 * u) % (p * q) := by
        rw [Nat.mul_mod, h, Nat.mul_mod 2 u, Nat.mod_eq_of_lt hu]
      rw [h2eq] at h1
      have h2 : (K + (2 * k + i)) % (p * q) = (K + 2 * u) % (p * q) := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have h3 : (K + (2 * k + i)) % (p * q) = i % (p * q) := by
        have hassoc : K + (2 * k + i) = (2 * k + K) + i := by ring
        rw [hassoc, Nat.add_mod, h2K_aux, zero_add, Nat.mod_mod]
      rw [h3, Nat.mod_eq_of_lt hi] at h2
      exact h2
    · intro h
      have h1 : (2 * k + i) % (p * q) = (2 * u) % (p * q) := by
        calc (2 * k + i) % (p * q)
            = (2 * k + (K + 2 * u) % (p * q)) % (p * q) := by rw [h]
          _ = (2 * k + (K + 2 * u)) % (p * q) := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = ((2 * k + K) + 2 * u) % (p * q) := by congr 1; ring
          _ = (2 * u) % (p * q) := by rw [Nat.add_mod, h2K_aux, zero_add, Nat.mod_mod]
      rw [← h2eq] at h1
      have h2 := hmul2_cancel _ _ h1
      rw [Nat.mod_eq_of_lt hu] at h2
      exact h2
  -- Split the sum over i into positive part (G = 1) and negative part (G = -1)
  have hsplit :
      (∑ i ∈ Finset.range (p * q),
        if i ≤ k / r then bFn p q γ i * G.coeff (k - i * r) else 0) =
      (∑ i ∈ Finset.range (p * q),
        if i ≤ k / r ∧ (k - i * r) % (p * q) < p then bFn p q γ i else 0) -
      (∑ i ∈ Finset.range (p * q),
        if i ≤ k / r ∧ q ≤ (k - i * r) % (p * q) ∧ (k - i * r) % (p * q) < q + p
        then bFn p q γ i else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hle : i ≤ k / r
    · have hir : i * r ≤ k := by
        have h1 := Nat.mul_le_mul_right r hle
        have h2 : k / r * r ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k r
        omega
      rw [if_pos hle, hG_coeff (k - i * r) (Nat.sub_le _ _)]
      simp only [hle, true_and, mul_sub, mul_ite, mul_one, mul_zero]
    · simp [hle]
  -- Helper for both the positive (offset = 0) and negative (offset = q) sums
  have hbij_sum : ∀ offset : ℕ, offset + p ≤ p * q →
      (∑ i ∈ Finset.range (p * q),
        if i ≤ k / r ∧ offset ≤ (k - i * r) % (p * q) ∧ (k - i * r) % (p * q) < offset + p
        then bFn p q γ i else 0) =
      ∑ u ∈ Finset.range p,
        if (K + 2 * offset + 2 * u) % (p * q) ≤ k / r
        then bFn p q γ ((K + 2 * offset + 2 * u) % (p * q)) else 0 := by
    intro offset hoff
    have hinj : ∀ u1 ∈ Finset.range p, ∀ u2 ∈ Finset.range p,
        (K + 2 * offset + 2 * u1) % (p * q) = (K + 2 * offset + 2 * u2) % (p * q) → u1 = u2 := by
      intro u1 hu1 u2 hu2 heq
      rw [Finset.mem_range] at hu1 hu2
      have ha : ∀ u, (2 * k + (K + 2 * offset + 2 * u) % (p * q)) % (p * q) =
          (2 * (offset + u)) % (p * q) := by
        intro u
        calc (2 * k + (K + 2 * offset + 2 * u) % (p * q)) % (p * q)
            = (2 * k + (K + 2 * offset + 2 * u)) % (p * q) := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = ((2 * k + K) + 2 * (offset + u)) % (p * q) := by congr 1; ring
          _ = (2 * (offset + u)) % (p * q) := by rw [Nat.add_mod, h2K_aux, zero_add, Nat.mod_mod]
      have h1 : (2 * (offset + u1)) % (p * q) = (2 * (offset + u2)) % (p * q) := by
        rw [← ha u1, ← ha u2, heq]
      have h2 := hmul2_cancel _ _ h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      omega
    let g_off : ℕ → ℕ := fun u => (K + 2 * offset + 2 * u) % (p * q)
    let f_i : ℕ → ℤ := fun i => if i ≤ k / r then bFn p q γ i else 0
    have hsub : (Finset.range p).image g_off ⊆ Finset.range (p * q) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hpq0)
    have hsum_img : ∑ u ∈ Finset.range p, f_i (g_off u) = ∑ i ∈ (Finset.range p).image g_off, f_i i :=
      (Finset.sum_image (f := f_i) hinj).symm
    change _ = ∑ u ∈ Finset.range p, f_i (g_off u)
    rw [hsum_img]
    symm
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
      rw [Finset.mem_range] at hu
      dsimp only [f_i, g_off]
      by_cases hle : (K + 2 * offset + 2 * u) % (p * q) ≤ k / r
      · have hir : (K + 2 * offset + 2 * u) % (p * q) * r ≤ k := by
          have h1 := Nat.mul_le_mul_right r hle
          have h2 : k / r * r ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k r
          omega
        have harg : (K + 2 * offset + 2 * u) % (p * q) = (K + 2 * (offset + u)) % (p * q) := by
          congr 1; ring
        have hrem := (hkey _ (offset + u) (Nat.mod_lt _ hpq0) (by omega) hir).mpr harg
        rw [if_pos hle, if_pos ⟨hle, by omega, by omega⟩]
      · rw [if_neg hle, if_neg (by intro h; exact hle h.1)]
    · intro i hi hnot
      rw [Finset.mem_range] at hi
      by_cases hcond : i ≤ k / r ∧ offset ≤ (k - i * r) % (p * q) ∧ (k - i * r) % (p * q) < offset + p
      · exfalso; apply hnot
        rw [Finset.mem_image]
        have hir : i * r ≤ k := by
          have h1 := Nat.mul_le_mul_right r hcond.1
          have h2 : k / r * r ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k r
          omega
        refine ⟨(k - i * r) % (p * q) - offset, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [g_off]
        have heq := (hkey i ((k - i * r) % (p * q)) hi (by omega) hir).mp rfl
        have hadd : K + 2 * offset + 2 * ((k - i * r) % (p * q) - offset) =
            K + 2 * ((k - i * r) % (p * q)) := by omega
        rw [hadd, ← heq]
      · rw [if_neg hcond]
  rw [hsplit]
  unfold evalC
  rw [Finset.sum_sub_distrib]
  congr 1
  · have h0 := hbij_sum 0 (by nlinarith)
    simpa only [zero_le, true_and, zero_add, mul_zero, add_zero] using h0
  · exact hbij_sum q (by nlinarith)

/-! ### Part 2: Window bounds and full-period cancellation -/

def windowSum (p q γ K L : ℕ) : ℤ :=
  ∑ u ∈ Finset.range L, bFn p q γ (K + 2 * u)

lemma hFn_eq_zero_or_one (p q γ n : ℕ) : hFn p q γ n = 0 ∨ hFn p q γ n = 1 := by
  unfold hFn; split_ifs <;> simp

lemma bFn_bounds (p q γ n : ℕ) : -1 ≤ bFn p q γ n ∧ bFn p q γ n ≤ 1 := by
  unfold bFn
  split_ifs
  · omega
  · rcases hFn_eq_zero_or_one p q γ n with h1 | h1 <;>
    rcases hFn_eq_zero_or_one p q γ (n - 1) with h2 | h2 <;> omega
  · omega

lemma bFn_eq_zero_of_ge_pq_sub_q {p q γ n : ℕ} (hp : 1 < p) (hq : 0 < q)
    (hn : (p - 1) * q + 1 ≤ n) : bFn p q γ n = 0 := by
  unfold bFn
  by_cases hlt : n < p * q
  · have hn0 : n ≠ 0 := by omega
    rw [if_pos hlt, if_neg hn0]
    have hdiv : ∀ t, (p - 1) * q ≤ t → t < p * q → t / q = p - 1 := by
      intro t hlo hhi
      have h1 : p - 1 ≤ t / q := (Nat.le_div_iff_mul_le hq).mpr hlo
      have h2 : t / q < p := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hhi)
      omega
    have h1 : hFn p q γ n = 1 := by
      unfold hFn
      have hr1 := rFn_lt (p := p) (n := n) (γ := γ) (by omega)
      rw [if_pos ⟨hlt, by rw [hdiv n (by omega) hlt]; omega⟩]
    have h2 : hFn p q γ (n - 1) = 1 := by
      unfold hFn
      have hr2 := rFn_lt (p := p) (n := n - 1) (γ := γ) (by omega)
      rw [if_pos ⟨by omega, by rw [hdiv (n - 1) (by omega) (by omega)]; omega⟩]
    rw [h1, h2, sub_self]
  · rw [if_neg hlt]

lemma rFn_step2_inj {p γ K : ℕ} (_hp : 0 < p) (hodd : Nat.Coprime 2 p) (hγ : Nat.Coprime γ p) :
    ∀ u1 ∈ Finset.range p, ∀ u2 ∈ Finset.range p,
      rFn p γ (K + 2 * u1) = rFn p γ (K + 2 * u2) → u1 = u2 := by
  intro u1 hu1 u2 hu2 heq
  rw [Finset.mem_range] at hu1 hu2
  unfold rFn at heq
  have h1 : (K + 2 * u1) * γ ≡ (K + 2 * u2) * γ [MOD p] := heq
  have h2 : K + 2 * u1 ≡ K + 2 * u2 [MOD p] := Nat.ModEq.cancel_right_of_coprime hγ.symm h1
  have h3 : 2 * u1 ≡ 2 * u2 [MOD p] := Nat.ModEq.add_left_cancel' K h2
  have h4 : u1 ≡ u2 [MOD p] := Nat.ModEq.cancel_left_of_coprime hodd.symm h3
  change u1 % p = u2 % p at h4
  rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2] at h4
  exact h4

lemma card_filter_rFn_le {p γ K L : ℕ} (hp : 0 < p) (hodd : Nat.Coprime 2 p)
    (hγ : Nat.Coprime γ p) (hL : L ≤ p) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range L).filter (fun u => P (rFn p γ (K + 2 * u)))).card ≤
      ((Finset.range p).filter P).card := by
  have hinj : Set.InjOn (fun u => rFn p γ (K + 2 * u))
      ↑((Finset.range L).filter (fun u => P (rFn p γ (K + 2 * u)))) := by
    intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu1 hu2
    exact rFn_step2_inj hp hodd hγ u1 (Finset.mem_range.mpr (by omega))
      u2 (Finset.mem_range.mpr (by omega)) heq
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
  exact ⟨rFn_lt hp, hu.2⟩

lemma mod_eq_sub_of_ge {a p : ℕ} (h1 : p ≤ a) (h2 : a < 2 * p) : a % p = a - p := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

lemma bFn_sub_bFn_add_2q_sum_zero {p q γ K : ℕ} (hp : 2 < p) (hq : 0 < q)
    (hodd : Nat.Coprime 2 p) (hγ : γ * q % p = 1) (hγlt : γ < p)
    (hK : K + 2 * (p - 1) + 2 * q < p * q) :
    ∑ u ∈ Finset.range p, (bFn p q γ (K + 2 * u) - bFn p q γ (K + 2 * q + 2 * u)) = 0 := by
  have hp0 : 0 < p := by omega
  have hcop : Nat.Coprime γ p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd γ p ∣ γ * q := dvd_mul_of_dvd_left (Nat.gcd_dvd_left γ p) q
    have h2 : Nat.gcd γ p ∣ p := Nat.gcd_dvd_right γ p
    have h3 : Nat.gcd γ p ∣ (γ * q) % p := (Nat.dvd_mod_iff h2).mpr h1
    rw [hγ] at h3
    exact Nat.dvd_one.mp h3
  have hr_add_2q : ∀ n, rFn p γ (n + 2 * q) = (rFn p γ n + 2) % p := by
    intro n
    unfold rFn
    have h1 : (n + 2 * q) * γ = n * γ + 2 * (γ * q) := by ring
    rw [h1, Nat.add_mod, Nat.mul_mod 2 (γ * q), hγ, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hp]
  have hdiff_h : ∀ n, n + 2 * q < p * q →
      hFn p q γ (n + 2 * q) - hFn p q γ n = if p - 2 ≤ rFn p γ n then 1 else 0 := by
    intro n hn
    have hdiv1 : n / q < p - 2 := by
      have : n < (p - 2) * q := by
        have hmul : (p - 2) * q + 2 * q = p * q := by
          have : p - 2 + 2 = p := by omega
          calc (p - 2) * q + 2 * q = (p - 2 + 2) * q := (Nat.add_mul _ _ _).symm
            _ = p * q := by rw [this]
        omega
      rw [Nat.div_lt_iff_lt_mul hq]; simpa [Nat.mul_comm] using this
    have hdiv2 : (n + 2 * q) / q = n / q + 2 := by
      rw [Nat.add_mul_div_right _ _ hq]
    unfold hFn
    simp only [hn, show n < p * q by omega, true_and, hr_add_2q, hdiv2]
    have hrlt : rFn p γ n < p := rFn_lt hp0
    by_cases hge : p - 2 ≤ rFn p γ n
    · have h1 : (rFn p γ n + 2) % p = rFn p γ n + 2 - p := mod_eq_sub_of_ge (by omega) (by omega)
      rw [h1, if_pos hge]
      have ha1 : rFn p γ n + 2 - p ≤ 1 := by omega
      have ha : rFn p γ n + 2 - p ≤ n / q + 2 := le_trans ha1 (Nat.le_add_left 1 (n / q) |>.trans (Nat.le_succ _))
      have hb : ¬ (rFn p γ n ≤ n / q) := by omega
      simp [ha, hb]
    · have h1 : (rFn p γ n + 2) % p = rFn p γ n + 2 := Nat.mod_eq_of_lt (by omega)
      rw [h1, if_neg hge]
      have hiff : rFn p γ n + 2 ≤ n / q + 2 ↔ rFn p γ n ≤ n / q := by omega
      by_cases hle : rFn p γ n ≤ n / q
      · simp [hle, hiff.mpr hle]
      · simp [hle, mt hiff.mp hle]
  let rPrev : ℕ → ℕ := fun n => (rFn p γ n + p - γ) % p
  have hrPrev_eq : ∀ n, 1 ≤ n → rPrev n = rFn p γ (n - 1) := by
    intro n hn
    dsimp [rPrev]
    have h1 : (rFn p γ (n - 1) + γ) % p = rFn p γ n := by
      unfold rFn
      have : (n - 1) * γ + γ = n * γ := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
      rw [← this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hlt1 : rFn p γ (n - 1) < p := rFn_lt hp0
    rw [← h1]
    have h2 : ((rFn p γ (n - 1) + γ) % p + p - γ) % p = rFn p γ (n - 1) := by
      by_cases hsum : rFn p γ (n - 1) + γ < p
      · rw [Nat.mod_eq_of_lt hsum]
        have : rFn p γ (n - 1) + γ + p - γ = rFn p γ (n - 1) + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
      · have hmod : (rFn p γ (n - 1) + γ) % p = rFn p γ (n - 1) + γ - p :=
          mod_eq_sub_of_ge (by omega) (by omega)
        rw [hmod]
        have : rFn p γ (n - 1) + γ - p + p - γ = rFn p γ (n - 1) := by omega
        rw [this, Nat.mod_eq_of_lt hlt1]
    exact h2
  have hdiff_b : ∀ n, n + 2 * q < p * q →
      bFn p q γ n - bFn p q γ (n + 2 * q) =
        (if p - 2 ≤ rPrev n then 1 else 0) - (if p - 2 ≤ rFn p γ n then 1 else 0) := by
    intro n hn
    have hnlt : n < p * q := by omega
    have h2qne : n + 2 * q ≠ 0 := by omega
    unfold bFn
    rw [if_pos hnlt, if_pos hn, if_neg h2qne]
    by_cases hn0 : n = 0
    · subst hn0
      rw [if_pos rfl]
      have hr0 : rFn p γ 0 = 0 := by unfold rFn; simp
      have hge0 : ¬ (p - 2 ≤ rFn p γ 0) := by omega
      rw [if_neg hge0, sub_zero]
      have h2q1 : hFn p q γ (2 * q) = 1 := by
        unfold hFn
        have hdiv : (2 * q) / q = 2 := by rw [Nat.mul_div_cancel _ hq]
        have hr2q : rFn p γ (2 * q) = 2 := by
          have := hr_add_2q 0
          rw [zero_add, hr0, zero_add, Nat.mod_eq_of_lt hp] at this
          exact this
        rw [if_pos ⟨by omega, by omega⟩]
      rw [zero_add, h2q1]
      have hprev : hFn p q γ (2 * q - 1) = if p - 2 ≤ rPrev 0 then 1 else 0 := by
        have hr1 : rFn p γ (2 * q - 1) = (rPrev 0 + 2) % p := by
          have hpr := hrPrev_eq (2 * q) (by omega)
          dsimp [rPrev] at hpr ⊢
          have hr2q : rFn p γ (2 * q) = 2 := by
            have := hr_add_2q 0
            rw [zero_add, hr0, zero_add, Nat.mod_eq_of_lt hp] at this
            exact this
          rw [← hpr, hr2q, hr0, zero_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        have hdiv1 : (2 * q - 1) / q = 1 := by
          have hlo : 1 * q ≤ 2 * q - 1 := by omega
          have hhi : 2 * q - 1 < 2 * q := by omega
          have h1 : 1 ≤ (2 * q - 1) / q := (Nat.le_div_iff_mul_le hq).mpr hlo
          have h2 : (2 * q - 1) / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
          omega
        unfold hFn
        rw [hr1, hdiv1]
        have hlt_prev : rPrev 0 < p := Nat.mod_lt _ hp0
        by_cases hge : p - 2 ≤ rPrev 0
        · have hmod : (rPrev 0 + 2) % p = rPrev 0 + 2 - p := mod_eq_sub_of_ge (by omega) (by omega)
          rw [hmod, if_pos hge, if_pos ⟨by omega, by omega⟩]
        · have hmod : (rPrev 0 + 2) % p = rPrev 0 + 2 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, if_neg hge, if_neg (by omega)]
      linarith
    · rw [if_neg hn0]
      have h1 : n + 2 * q - 1 = (n - 1) + 2 * q := by omega
      rw [h1]
      have hd1 := hdiff_h n hn
      have hd2 := hdiff_h (n - 1) (by omega)
      rw [hrPrev_eq n (by omega)]
      linarith
  have hsum_eq :
      (∑ u ∈ Finset.range p, (bFn p q γ (K + 2 * u) - bFn p q γ (K + 2 * q + 2 * u))) =
      (∑ u ∈ Finset.range p, (if p - 2 ≤ rPrev (K + 2 * u) then (1 : ℤ) else 0)) -
      (∑ u ∈ Finset.range p, (if p - 2 ≤ rFn p γ (K + 2 * u) then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_range] at hu
    have harg : K + 2 * q + 2 * u = K + 2 * u + 2 * q := by ring
    rw [harg]
    exact hdiff_b (K + 2 * u) (by omega)
  rw [hsum_eq]
  have hcard_fn : ∀ f : ℕ → ℕ, (∀ u ∈ Finset.range p, f u < p) →
      (∀ u1 ∈ Finset.range p, ∀ u2 ∈ Finset.range p, f u1 = f u2 → u1 = u2) →
      (∑ u ∈ Finset.range p, (if p - 2 ≤ f u then (1 : ℤ) else 0)) =
      ∑ x ∈ Finset.range p, (if p - 2 ≤ x then (1 : ℤ) else 0) := by
    intro f hlt hinj
    have himg : (Finset.range p).image f = Finset.range p := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr (hlt u hu)
      · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)]
    calc (∑ u ∈ Finset.range p, (if p - 2 ≤ f u then (1 : ℤ) else 0))
        = ∑ x ∈ (Finset.range p).image f, (if p - 2 ≤ x then (1 : ℤ) else 0) :=
          (Finset.sum_image (f := fun x => if p - 2 ≤ x then (1 : ℤ) else 0)
            (fun a ha b hb h => hinj a ha b hb h)).symm
      _ = ∑ x ∈ Finset.range p, (if p - 2 ≤ x then (1 : ℤ) else 0) := by rw [himg]
  have h1 := hcard_fn (fun u => rPrev (K + 2 * u))
    (fun u _ => Nat.mod_lt _ hp0)
    (by
      intro u1 hu1 u2 hu2 heq
      dsimp [rPrev] at heq
      have h1 : (rFn p γ (K + 2 * u1) + p - γ + γ) % p = (rFn p γ (K + 2 * u2) + p - γ + γ) % p := by
        rw [Nat.add_mod, heq, ← Nat.add_mod]
      have ha : ∀ u, (rFn p γ (K + 2 * u) + p - γ + γ) % p = rFn p γ (K + 2 * u) := by
        intro u
        have hlt := rFn_lt (n := K + 2 * u) (γ := γ) hp0
        have : rFn p γ (K + 2 * u) + p - γ + γ = rFn p γ (K + 2 * u) + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [ha u1, ha u2] at h1
      exact rFn_step2_inj hp0 hodd hcop u1 hu1 u2 hu2 h1)
  have h2 := hcard_fn (fun u => rFn p γ (K + 2 * u))
    (fun u _ => rFn_lt hp0)
    (rFn_step2_inj hp0 hodd hcop)
  rw [h1, h2, sub_self]

lemma windowSum_le_card_pos {p q γ K L : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ u < L, bFn p q γ (K + 2 * u) = 1 → P u) :
    windowSum p q γ K L ≤ (((Finset.range L).filter P).card : ℤ) := by
  unfold windowSum
  calc ∑ u ∈ Finset.range L, bFn p q γ (K + 2 * u)
      ≤ ∑ u ∈ Finset.range L, (if P u then (1 : ℤ) else 0) := by
        apply Finset.sum_le_sum
        intro u hu
        rw [Finset.mem_range] at hu
        have hb := bFn_bounds p q γ (K + 2 * u)
        split_ifs with hp
        · exact hb.2
        · by_contra hgt
          have heq : bFn p q γ (K + 2 * u) = 1 := by omega
          exact hp (hP u hu heq)
    _ = (((Finset.range L).filter P).card : ℤ) := by
        rw [Finset.sum_boole]

lemma neg_card_neg_le_windowSum {p q γ K L : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ u < L, bFn p q γ (K + 2 * u) = -1 → P u) :
    -(((Finset.range L).filter P).card : ℤ) ≤ windowSum p q γ K L := by
  unfold windowSum
  calc -(((Finset.range L).filter P).card : ℤ)
      = ∑ u ∈ Finset.range L, (if P u then (-1 : ℤ) else 0) := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const]
    _ ≤ ∑ u ∈ Finset.range L, bFn p q γ (K + 2 * u) := by
        apply Finset.sum_le_sum
        intro u hu
        rw [Finset.mem_range] at hu
        have hb := bFn_bounds p q γ (K + 2 * u)
        split_ifs with hp
        · exact hb.1
        · by_contra hlt
          have heq : bFn p q γ (K + 2 * u) = -1 := by omega
          exact hp (hP u hu heq)

lemma rFn_pred_of_pos {p γ n : ℕ} (_hp : 0 < p) (hγ : γ < p) (hn : 1 ≤ n) :
    rFn p γ n = (rFn p γ (n - 1) + γ) % p := by
  unfold rFn
  have h1 : (n - 1) * γ + γ = n * γ := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
  rw [← h1, Nat.add_mod, Nat.mod_eq_of_lt hγ]

lemma windowSum_case1_bounds {p q m s K L : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 1 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hL : L ≤ p) (hK : K + 2 * (L - 1) < p * q) :
    -(m : ℤ) ≤ windowSum p q (p - m) K L ∧ windowSum p q (p - m) K L ≤ (m : ℤ) + 1 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hm_lt : m < p := by nlinarith
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, Nat.coprime_two_left, Nat.odd_iff]
    have : 2 * s * m + 1 = 2 * (s * m) + 1 := by ring
    omega
  have hcop : Nat.Coprime (p - m) p := by
    have h1 : Nat.Coprime m p := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd m p ∣ m := Nat.gcd_dvd_left m p
      have hd2 : Nat.gcd m p ∣ p := Nat.gcd_dvd_right m p
      have hd3 : Nat.gcd m p ∣ 2 * s * m := dvd_mul_of_dvd_right hd1 (2 * s)
      have hd4 : Nat.gcd m p ∣ 1 := by
        have hsub : p - 2 * s * m = 1 := by omega
        rw [← hsub]; exact Nat.dvd_sub hd2 hd3
      exact Nat.dvd_one.mp hd4
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (p - m) p ∣ p - m := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (p - m) p ∣ p := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (p - m) p ∣ m := by
      have hsub : p - (p - m) = m := by omega
      have hdv := Nat.dvd_sub hd2 hd1
      rwa [hsub] at hdv
    have hd4 : Nat.gcd (p - m) p ∣ Nat.gcd m p := Nat.dvd_gcd hd3 hd2
    rw [Nat.coprime_iff_gcd_eq_one.mp h1] at hd4
    exact Nat.dvd_one.mp hd4
  have hstep : ∀ n, 1 ≤ n → rFn p (p - m) (n - 1) = (rFn p (p - m) n + m) % p := by
    intro n hn
    have h1 := rFn_pred_of_pos hp0 (by omega : p - m < p) hn
    have hlt1 := rFn_lt (n := n - 1) (γ := p - m) hp0
    rw [h1]
    symm
    calc ((rFn p (p - m) (n - 1) + (p - m)) % p + m) % p
        = (rFn p (p - m) (n - 1) + (p - m) + m) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (rFn p (p - m) (n - 1) + p) % p := by congr 1; omega
      _ = rFn p (p - m) (n - 1) := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
  constructor
  · -- Lower bound: bFn = -1 implies p - m ≤ rFn
    have hneg : ∀ u < L, bFn p q (p - m) (K + 2 * u) = -1 → p - m ≤ rFn p (p - m) (K + 2 * u) := by
      intro u hu hb
      have hnlt : K + 2 * u < p * q := by omega
      have hn0 : K + 2 * u ≠ 0 := by
        intro h0; unfold bFn at hb; rw [if_pos hnlt, if_pos h0] at hb; omega
      unfold bFn at hb
      rw [if_pos hnlt, if_neg hn0] at hb
      have hh0 : hFn p q (p - m) (K + 2 * u) = 0 := by
        rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u) with h | h <;>
        rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u - 1) with h' | h' <;> omega
      have hh1 : hFn p q (p - m) (K + 2 * u - 1) = 1 := by
        rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u) with h | h <;>
        rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u - 1) with h' | h' <;> omega
      unfold hFn at hh0 hh1
      have hgt : (K + 2 * u) / q < rFn p (p - m) (K + 2 * u) := by
        by_contra hle; rw [if_pos ⟨hnlt, by omega⟩] at hh0; omega
      have hle : rFn p (p - m) (K + 2 * u - 1) ≤ (K + 2 * u - 1) / q := by
        by_contra hgt'; rw [if_neg (by omega)] at hh1; omega
      have hdiv : (K + 2 * u - 1) / q ≤ (K + 2 * u) / q := Nat.div_le_div_right (by omega)
      have hlt_prev : rFn p (p - m) (K + 2 * u - 1) < rFn p (p - m) (K + 2 * u) := by omega
      rw [hstep (K + 2 * u) (by omega)] at hlt_prev
      by_contra hsmall
      have hmod : (rFn p (p - m) (K + 2 * u) + m) % p = rFn p (p - m) (K + 2 * u) + m :=
        Nat.mod_eq_of_lt (by omega)
      omega
    have hle1 := neg_card_neg_le_windowSum (p := p) (q := q) (γ := p - m) (K := K) (L := L)
      (fun u => p - m ≤ rFn p (p - m) (K + 2 * u)) hneg
    have hcard := card_filter_rFn_le (K := K) hp0 hodd hcop hL (fun x => p - m ≤ x)
    have hcard_m : ((Finset.range p).filter (fun x => p - m ≤ x)).card ≤ m := by
      have hsub : (Finset.range p).filter (fun x => p - m ≤ x) ⊆ Finset.Ico (p - m) p := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx ⊢; omega
      calc ((Finset.range p).filter (fun x => p - m ≤ x)).card
          ≤ (Finset.Ico (p - m) p).card := Finset.card_le_card hsub
        _ = p - (p - m) := Nat.card_Ico _ _
        _ = m := by omega
    omega
  · -- Upper bound: bFn = 1 implies A ≤ rFn + m ∧ rFn ≤ A where A = (K + 2 * (L - 1)) / q
    by_cases hL0 : L = 0
    · subst hL0; unfold windowSum; simp; omega
    set A := (K + 2 * (L - 1)) / q
    have hpos : ∀ u < L, bFn p q (p - m) (K + 2 * u) = 1 →
        A ≤ rFn p (p - m) (K + 2 * u) + m ∧ rFn p (p - m) (K + 2 * u) ≤ A := by
      intro u hu hb
      have hnlt : K + 2 * u < p * q := by omega
      have hdiv_le : (K + 2 * u) / q ≤ A := Nat.div_le_div_right (by omega)
      have hdiv_ge : A ≤ (K + 2 * u) / q + 1 := by
        have h1 : K + 2 * (L - 1) < (K + 2 * u) + q := by omega
        have h2 : (K + 2 * (L - 1)) / q ≤ ((K + 2 * u) + q) / q := Nat.div_le_div_right (by omega)
        rw [Nat.add_div_right _ hq0] at h2
        exact h2
      by_cases hn0 : K + 2 * u = 0
      · have hA0 : A = 0 := by
          have : K + 2 * (L - 1) < q := by omega
          exact Nat.div_eq_of_lt this
        rw [hA0, hn0]; unfold rFn; simp
      · unfold bFn at hb
        rw [if_pos hnlt, if_neg hn0] at hb
        have hh1 : hFn p q (p - m) (K + 2 * u) = 1 := by
          rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u) with h | h <;>
          rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u - 1) with h' | h' <;> omega
        have hh0 : hFn p q (p - m) (K + 2 * u - 1) = 0 := by
          rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u) with h | h <;>
          rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u - 1) with h' | h' <;> omega
        unfold hFn at hh1 hh0
        have hr_le : rFn p (p - m) (K + 2 * u) ≤ (K + 2 * u) / q := by
          by_contra hgt; rw [if_neg (by omega)] at hh1; omega
        have hr_prev_gt : (K + 2 * u - 1) / q < rFn p (p - m) (K + 2 * u - 1) := by
          by_contra hle; rw [if_pos ⟨by omega, by omega⟩] at hh0; omega
        have hdiv_prev : A ≤ (K + 2 * u - 1) / q + 1 := by
          have h1 : K + 2 * (L - 1) < (K + 2 * u - 1) + q := by omega
          have h2 : (K + 2 * (L - 1)) / q ≤ ((K + 2 * u - 1) + q) / q := Nat.div_le_div_right (by omega)
          rw [Nat.add_div_right _ hq0] at h2
          exact h2
        rw [hstep (K + 2 * u) (by omega)] at hr_prev_gt
        have hmod_le : (rFn p (p - m) (K + 2 * u) + m) % p ≤ rFn p (p - m) (K + 2 * u) + m :=
          Nat.mod_le _ _
        omega
    have hle1 := windowSum_le_card_pos (p := p) (q := q) (γ := p - m) (K := K) (L := L)
      (fun u => A ≤ rFn p (p - m) (K + 2 * u) + m ∧ rFn p (p - m) (K + 2 * u) ≤ A) hpos
    have hcard := card_filter_rFn_le (K := K) hp0 hodd hcop hL (fun x => A ≤ x + m ∧ x ≤ A)
    have hcard_m1 : ((Finset.range p).filter (fun x => A ≤ x + m ∧ x ≤ A)).card ≤ m + 1 := by
      have hsub : (Finset.range p).filter (fun x => A ≤ x + m ∧ x ≤ A) ⊆ Finset.Icc (A - m) A := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
      calc ((Finset.range p).filter (fun x => A ≤ x + m ∧ x ≤ A)).card
          ≤ (Finset.Icc (A - m) A).card := Finset.card_le_card hsub
        _ = A + 1 - (A - m) := Nat.card_Icc _ _
        _ ≤ m + 1 := by omega
    omega

lemma evalC_caseI_eq_windowSum {p q γ K M : ℕ} (hp : 2 < p) (hq : 2 * p < q)
    (hodd : Nat.Coprime 2 p) (hγ : γ * q % p = 1) (hγlt : γ < p)
    (hK : K + 2 * (p - 1) + 2 * q < p * q) :
    ∃ K' L', L' ≤ p ∧ K' + 2 * (L' - 1) < p * q ∧ evalC p q γ K M = windowSum p q γ K' L' := by
  have hq0 : 0 < q := by omega
  have hmod_x : ∀ u < p, (K + 2 * u) % (p * q) = K + 2 * u := by
    intro u hu; exact Nat.mod_eq_of_lt (by omega)
  have hmod_y : ∀ u < p, (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u := by
    intro u hu; exact Nat.mod_eq_of_lt (by omega)
  by_cases hM : M < K + 2 * q
  · -- No y_u is ≤ M, so evalC = windowSum p q γ K L
    let L := if M < K then 0 else min p ((M - K) / 2 + 1)
    refine ⟨K, L, ?_, ?_, ?_⟩
    · dsimp [L]; split_ifs <;> omega
    · dsimp [L]; split_ifs <;> omega
    · unfold evalC windowSum
      have hiff : ∀ u < p, K + 2 * u ≤ M ↔ u < L := by
        intro u hu; dsimp [L]; split_ifs <;> omega
      have h1 : ∑ u ∈ Finset.range p,
          ((if (K + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * u) % (p * q)) else 0) -
           (if (K + 2 * q + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * q + 2 * u) % (p * q)) else 0)) =
          ∑ u ∈ Finset.range p, (if u < L then bFn p q γ (K + 2 * u) else 0) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_range] at hu
        have hy_gt : ¬ (K + 2 * q + 2 * u ≤ M) := by omega
        rw [hmod_x u hu, hmod_y u hu, if_neg hy_gt, sub_zero]
        by_cases hle : K + 2 * u ≤ M
        · rw [if_pos hle, if_pos ((hiff u hu).mp hle)]
        · rw [if_neg hle, if_neg (mt (hiff u hu).mpr hle)]
      rw [h1, ← Finset.sum_filter]
      have hfilt : (Finset.range p).filter (fun u => u < L) = Finset.range L := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range]
        have hLp : L ≤ p := by dsimp [L]; split_ifs <;> omega
        omega
      rw [hfilt]
  · -- All x_u ≤ M; rewrite using bFn_sub_bFn_add_2q_sum_zero!
    let L := min p ((M - (K + 2 * q)) / 2 + 1)
    have hLp : L ≤ p := Nat.min_le_left _ _
    have hiff : ∀ u < p, K + 2 * q + 2 * u ≤ M ↔ u < L := by
      intro u hu; dsimp [L]; omega
    have h1 : evalC p q γ K M =
        (∑ u ∈ Finset.range p, bFn p q γ (K + 2 * u)) -
        (∑ u ∈ Finset.range p, if u < L then bFn p q γ (K + 2 * q + 2 * u) else 0) := by
      unfold evalC
      rw [Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro u hu; rw [Finset.mem_range] at hu
        rw [hmod_x u hu, if_pos (by omega)]
      · apply Finset.sum_congr rfl
        intro u hu; rw [Finset.mem_range] at hu
        rw [hmod_y u hu]
        by_cases hle : K + 2 * q + 2 * u ≤ M
        · rw [if_pos hle, if_pos ((hiff u hu).mp hle)]
        · rw [if_neg hle, if_neg (mt (hiff u hu).mpr hle)]
    have hzero := bFn_sub_bFn_add_2q_sum_zero hp hq0 hodd hγ hγlt hK
    rw [Finset.sum_sub_distrib] at hzero
    have hxeq : ∑ u ∈ Finset.range p, bFn p q γ (K + 2 * u) =
        ∑ u ∈ Finset.range p, bFn p q γ (K + 2 * q + 2 * u) := sub_eq_zero.mp hzero
    have heq_tail : evalC p q γ K M = windowSum p q γ (K + 2 * q + 2 * L) (p - L) := by
      rw [h1, hxeq, ← Finset.sum_sub_distrib]
      have h2 : (∑ u ∈ Finset.range p,
          (bFn p q γ (K + 2 * q + 2 * u) - if u < L then bFn p q γ (K + 2 * q + 2 * u) else 0)) =
          ∑ u ∈ Finset.range p, (if L ≤ u then bFn p q γ (K + 2 * q + 2 * u) else 0) := by
        apply Finset.sum_congr rfl
        intro u _; split_ifs <;> omega
      rw [h2, ← Finset.sum_filter]
      unfold windowSum
      have hinj : ∀ v1 ∈ Finset.range (p - L), ∀ v2 ∈ Finset.range (p - L),
          L + v1 = L + v2 → v1 = v2 := fun _ _ _ _ h => by omega
      have himg : (Finset.range (p - L)).image (fun v => L + v) = (Finset.range p).filter (fun u => L ≤ u) := by
        ext u
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨v, hv, rfl⟩; omega
        · intro ⟨hup, hLu⟩; exact ⟨u - L, by omega, by omega⟩
      rw [← himg, Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro v _; congr 1; ring
    by_cases hL_eq : L = p
    · refine ⟨0, 0, by omega, by simp; exact ⟨by omega, hq0⟩, ?_⟩
      rw [heq_tail, hL_eq, Nat.sub_self]; unfold windowSum; simp
    · refine ⟨K + 2 * q + 2 * L, p - L, by omega, by omega, heq_tail⟩

lemma evalC_caseII_bounds {p q γ K M : ℕ} (hp : 4 < p) (hq : 2 * p < q)
    (hodd : Nat.Coprime 2 p) (hγ : γ * q % p = 1) (hγlt : γ < p)
    (hKlt : K < p * q) (hKge : p * q - 2 * q - 2 * (p - 1) ≤ K) :
    (-4 : ℤ) ≤ evalC p q γ K M ∧ evalC p q γ K M ≤ 4 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hpq0 : 0 < p * q := Nat.mul_pos hp0 hq0
  have hpq_big : 2 * q + 2 * p < p * q := by nlinarith
  have hcop : Nat.Coprime γ p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd γ p ∣ γ * q := dvd_mul_of_dvd_left (Nat.gcd_dvd_left γ p) q
    have h2 : Nat.gcd γ p ∣ p := Nat.gcd_dvd_right γ p
    have h3 : Nat.gcd γ p ∣ (γ * q) % p := (Nat.dvd_mod_iff h2).mpr h1
    rw [hγ] at h3; exact Nat.dvd_one.mp h3
  have hr_mod_pq : ∀ n, rFn p γ (n % (p * q)) = rFn p γ n := by
    intro n
    unfold rFn
    have hd : p ∣ p * q := dvd_mul_right p q
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd n hd, ← Nat.mul_mod]
  -- Helper: bound a masked sum ∑ u ∈ range p, (if x u ≤ M then bFn (x u) else 0) by bounding
  -- the number of residue classes mod p that can give bFn = +1 or bFn = -1.
  have hbound_sum : ∀ (K0 : ℕ) (B : ℕ) (Ppos Pneg : ℕ → Prop) [DecidablePred Ppos] [DecidablePred Pneg],
      ((Finset.range p).filter Ppos).card ≤ B →
      ((Finset.range p).filter Pneg).card ≤ B →
      (∀ u < p, bFn p q γ ((K0 + 2 * u) % (p * q)) = 1 → Ppos (rFn p γ (K0 + 2 * u))) →
      (∀ u < p, bFn p q γ ((K0 + 2 * u) % (p * q)) = -1 → Pneg (rFn p γ (K0 + 2 * u))) →
      -(B : ℤ) ≤ (∑ u ∈ Finset.range p,
          if (K0 + 2 * u) % (p * q) ≤ M then bFn p q γ ((K0 + 2 * u) % (p * q)) else 0) ∧
      (∑ u ∈ Finset.range p,
          if (K0 + 2 * u) % (p * q) ≤ M then bFn p q γ ((K0 + 2 * u) % (p * q)) else 0) ≤ (B : ℤ) := by
    intro K0 B Ppos Pneg _ _ hBpos hBneg hpos hneg
    constructor
    · calc -(B : ℤ)
          ≤ -(((Finset.range p).filter (fun u => Pneg (rFn p γ (K0 + 2 * u)))).card : ℤ) := by
            have := card_filter_rFn_le (K := K0) hp0 hodd hcop le_rfl Pneg; omega
        _ = ∑ u ∈ Finset.range p, (if Pneg (rFn p γ (K0 + 2 * u)) then (-1 : ℤ) else 0) := by
            rw [← Finset.sum_filter]; simp [Finset.sum_const]
        _ ≤ ∑ u ∈ Finset.range p,
              (if (K0 + 2 * u) % (p * q) ≤ M then bFn p q γ ((K0 + 2 * u) % (p * q)) else 0) := by
            apply Finset.sum_le_sum
            intro u hu; rw [Finset.mem_range] at hu
            have hb := bFn_bounds p q γ ((K0 + 2 * u) % (p * q))
            split_ifs with h1 h2 h2
            · exact hb.1
            · norm_num
            · by_contra hlt
              have heq : bFn p q γ ((K0 + 2 * u) % (p * q)) = -1 := by omega
              exact h1 (hneg u hu heq)
            · norm_num
    · calc ∑ u ∈ Finset.range p,
              (if (K0 + 2 * u) % (p * q) ≤ M then bFn p q γ ((K0 + 2 * u) % (p * q)) else 0)
          ≤ ∑ u ∈ Finset.range p, (if Ppos (rFn p γ (K0 + 2 * u)) then (1 : ℤ) else 0) := by
            apply Finset.sum_le_sum
            intro u hu; rw [Finset.mem_range] at hu
            have hb := bFn_bounds p q γ ((K0 + 2 * u) % (p * q))
            split_ifs with h1 h2 h2
            · exact hb.2
            · by_contra hgt
              have heq : bFn p q γ ((K0 + 2 * u) % (p * q)) = 1 := by omega
              exact h2 (hpos u hu heq)
            · norm_num
            · norm_num
        _ = (((Finset.range p).filter (fun u => Ppos (rFn p γ (K0 + 2 * u)))).card : ℤ) := by
            rw [Finset.sum_boole]
        _ ≤ (B : ℤ) := by
            have := card_filter_rFn_le (K := K0) hp0 hodd hcop le_rfl Ppos; omega
  -- Helper: rFn(n - 1) expressed in terms of rFn(n)
  let rPrev : ℕ → ℕ := fun x => (x + p - γ) % p
  have hrPrev_eq : ∀ n, 1 ≤ n → rFn p γ (n - 1) = rPrev (rFn p γ n) := by
    intro n hn
    dsimp [rPrev]
    have h1 := rFn_pred_of_pos hp0 hγlt hn
    have hlt1 := rFn_lt (n := n - 1) (γ := γ) hp0
    rw [h1]
    generalize rFn p γ (n - 1) = x at hlt1 ⊢
    by_cases hsum : x + γ < p
    · rw [Nat.mod_eq_of_lt hsum]
      have : x + γ + p - γ = x + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    · have hmod : (x + γ) % p = x + γ - p := mod_eq_sub_of_ge (by omega) (by omega)
      rw [hmod]
      have : x + γ - p + p - γ = x := by omega
      rw [this, Nat.mod_eq_of_lt hlt1]
  have hcard_rPrev : ∀ (P : ℕ → Prop) [DecidablePred P],
      ((Finset.range p).filter (fun x => P (rPrev x))).card = ((Finset.range p).filter P).card := by
    intro P _
    have hinj : Set.InjOn rPrev ↑((Finset.range p).filter (fun x => P (rPrev x))) := by
      intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx1 hx2
      dsimp [rPrev] at heq
      have h1 : ((x1 + p - γ) % p + γ) % p = ((x2 + p - γ) % p + γ) % p := by rw [heq]
      have ha : ∀ x < p, ((x + p - γ) % p + γ) % p = x := by
        intro x hx
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x + p - γ + γ = x + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      rw [ha x1 hx1.1, ha x2 hx2.1] at h1; exact h1
    rw [← Finset.card_image_of_injOn hinj]
    congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hPx⟩, rfl⟩
      exact ⟨Nat.mod_lt _ hp0, hPx⟩
    · intro ⟨hyp, hPy⟩
      have hback : rPrev ((y + γ) % p) = y := by
        dsimp [rPrev]
        by_cases hsum : y + γ < p
        · rw [Nat.mod_eq_of_lt hsum]
          have : y + γ + p - γ = y + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hyp]
        · have hmod : (y + γ) % p = y + γ - p := mod_eq_sub_of_ge (by omega) (by omega)
          rw [hmod]
          have : y + γ - p + p - γ = y := by omega
          rw [this, Nat.mod_eq_of_lt hyp]
      refine ⟨(y + γ) % p, ⟨Nat.mod_lt _ hp0, ?_⟩, hback⟩
      rw [hback]; exact hPy
  -- Helper: if n < (c + 1) * q, then bFn n = 1 → rFn n ≤ c and bFn n = -1 → rPrev (rFn n) ≤ c
  have hsmall_n : ∀ (n c : ℕ), n < (c + 1) * q →
      (bFn p q γ n = 1 → rFn p γ n ≤ c) ∧ (bFn p q γ n = -1 → rPrev (rFn p γ n) ≤ c) := by
    intro n c hn
    have hdiv1 : n / q ≤ c := by
      have : n / q < c + 1 := (Nat.div_lt_iff_lt_mul hq0).mpr hn; omega
    have hdiv2 : (n - 1) / q ≤ c := by
      have : (n - 1) / q ≤ n / q := Nat.div_le_div_right (by omega); omega
    constructor
    · intro hb
      by_cases hn0 : n = 0
      · rw [hn0]; unfold rFn; simp
      · unfold bFn at hb
        by_cases hnlt : n < p * q
        · rw [if_pos hnlt, if_neg hn0] at hb
          have hh1 : hFn p q γ n = 1 := by
            rcases hFn_eq_zero_or_one p q γ n with h | h <;>
            rcases hFn_eq_zero_or_one p q γ (n - 1) with h' | h' <;> omega
          unfold hFn at hh1
          by_contra hgt; rw [if_neg (by omega)] at hh1; omega
        · rw [if_neg hnlt] at hb; omega
    · intro hb
      by_cases hn0 : n = 0
      · unfold bFn at hb; rw [if_pos (by omega), if_pos hn0] at hb; omega
      · unfold bFn at hb
        by_cases hnlt : n < p * q
        · rw [if_pos hnlt, if_neg hn0] at hb
          have hh1 : hFn p q γ (n - 1) = 1 := by
            rcases hFn_eq_zero_or_one p q γ n with h | h <;>
            rcases hFn_eq_zero_or_one p q γ (n - 1) with h' | h' <;> omega
          unfold hFn at hh1
          rw [← hrPrev_eq n (by omega)]
          by_contra hgt; rw [if_neg (by omega)] at hh1; omega
        · rw [if_neg hnlt] at hb; omega
  have hcard_le_c : ∀ c, ((Finset.range p).filter (fun x => x ≤ c)).card ≤ c + 1 := by
    intro c
    have hsub : (Finset.range p).filter (fun x => x ≤ c) ⊆ Finset.range (c + 1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
    calc ((Finset.range p).filter (fun x => x ≤ c)).card
        ≤ (Finset.range (c + 1)).card := Finset.card_le_card hsub
      _ = c + 1 := Finset.card_range _
  unfold evalC
  rw [Finset.sum_sub_distrib]
  by_cases hKmid : K < p * q - 2 * p + 2
  · -- Subcase A: |Xsum| ≤ 2 and |Ysum| ≤ 2
    have hX := hbound_sum K 2 (fun x => p - 2 ≤ rPrev x) (fun x => p - 2 ≤ x)
      (by
        rw [hcard_rPrev]
        have hsub : (Finset.range p).filter (fun x => p - 2 ≤ x) ⊆ Finset.Ico (p - 2) p := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx ⊢; omega
        calc ((Finset.range p).filter (fun x => p - 2 ≤ x)).card
            ≤ (Finset.Ico (p - 2) p).card := Finset.card_le_card hsub
          _ = 2 := by rw [Nat.card_Ico]; omega)
      (by
        have hsub : (Finset.range p).filter (fun x => p - 2 ≤ x) ⊆ Finset.Ico (p - 2) p := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx ⊢; omega
        calc ((Finset.range p).filter (fun x => p - 2 ≤ x)).card
            ≤ (Finset.Ico (p - 2) p).card := Finset.card_le_card hsub
          _ = 2 := by rw [Nat.card_Ico]; omega)
      (by
        intro u hu hb
        have hlt_x : K + 2 * u < p * q := by omega
        rw [Nat.mod_eq_of_lt hlt_x] at hb
        have hge_x : (p - 3) * q + 1 ≤ K + 2 * u := by
          have : (p - 3) * q + 3 * q = p * q := by
            have : p - 3 + 3 = p := by omega
            calc (p - 3) * q + 3 * q = (p - 3 + 3) * q := (Nat.add_mul _ _ _).symm
              _ = p * q := by rw [this]
          omega
        have hn0 : K + 2 * u ≠ 0 := by omega
        unfold bFn at hb; rw [if_pos hlt_x, if_neg hn0] at hb
        have hh0 : hFn p q γ (K + 2 * u - 1) = 0 := by
          rcases hFn_eq_zero_or_one p q γ (K + 2 * u) with h | h <;>
          rcases hFn_eq_zero_or_one p q γ (K + 2 * u - 1) with h' | h' <;> omega
        unfold hFn at hh0
        have hdiv : p - 3 ≤ (K + 2 * u - 1) / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
        rw [← hrPrev_eq (K + 2 * u) (by omega)]
        by_contra hlt'; rw [if_pos ⟨by omega, by omega⟩] at hh0; omega)
      (by
        intro u hu hb
        have hlt_x : K + 2 * u < p * q := by omega
        rw [Nat.mod_eq_of_lt hlt_x] at hb
        have hge_x : (p - 3) * q + 1 ≤ K + 2 * u := by
          have : (p - 3) * q + 3 * q = p * q := by
            have : p - 3 + 3 = p := by omega
            calc (p - 3) * q + 3 * q = (p - 3 + 3) * q := (Nat.add_mul _ _ _).symm
              _ = p * q := by rw [this]
          omega
        have hn0 : K + 2 * u ≠ 0 := by omega
        unfold bFn at hb; rw [if_pos hlt_x, if_neg hn0] at hb
        have hh0 : hFn p q γ (K + 2 * u) = 0 := by
          rcases hFn_eq_zero_or_one p q γ (K + 2 * u) with h | h <;>
          rcases hFn_eq_zero_or_one p q γ (K + 2 * u - 1) with h' | h' <;> omega
        unfold hFn at hh0
        have hdiv : p - 3 ≤ (K + 2 * u) / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
        by_contra hlt'; rw [if_pos ⟨hlt_x, by omega⟩] at hh0; omega)
    have hY := hbound_sum (K + 2 * q) 2 (fun x => x ≤ 1) (fun x => rPrev x ≤ 1)
      (hcard_le_c 1)
      (by rw [hcard_rPrev (fun x => x ≤ 1)]; exact hcard_le_c 1)
      (by
        intro u hu hb
        by_cases hwrap : K + 2 * q + 2 * u < p * q
        · exfalso
          rw [Nat.mod_eq_of_lt hwrap] at hb
          have hge_y : (p - 1) * q + 1 ≤ K + 2 * q + 2 * u := by
            have : (p - 1) * q + q = p * q := by
              have : p - 1 + 1 = p := by omega
              calc (p - 1) * q + q = (p - 1 + 1) * q := by rw [Nat.add_mul, one_mul]
                _ = p * q := by rw [this]
            omega
          rw [bFn_eq_zero_of_ge_pq_sub_q (by omega) hq0 hge_y] at hb; omega
        · have hmod : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u - p * q :=
            mod_eq_sub_of_ge (by omega) (by nlinarith)
          rw [← hr_mod_pq]
          exact (hsmall_n _ 1 (by rw [hmod]; omega)).1 hb)
      (by
        intro u hu hb
        by_cases hwrap : K + 2 * q + 2 * u < p * q
        · exfalso
          rw [Nat.mod_eq_of_lt hwrap] at hb
          have hge_y : (p - 1) * q + 1 ≤ K + 2 * q + 2 * u := by
            have : (p - 1) * q + q = p * q := by
              have : p - 1 + 1 = p := by omega
              calc (p - 1) * q + q = (p - 1 + 1) * q := by rw [Nat.add_mul, one_mul]
                _ = p * q := by rw [this]
            omega
          rw [bFn_eq_zero_of_ge_pq_sub_q (by omega) hq0 hge_y] at hb; omega
        · have hmod : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u - p * q :=
            mod_eq_sub_of_ge (by omega) (by nlinarith)
          rw [← hr_mod_pq]
          exact (hsmall_n _ 1 (by rw [hmod]; omega)).2 hb)
    omega
  · -- Subcase B: |Xsum| ≤ 1 and |Ysum| ≤ 3
    have hX := hbound_sum K 1 (fun x => x ≤ 0) (fun x => rPrev x ≤ 0)
      (hcard_le_c 0)
      (by rw [hcard_rPrev (fun x => x ≤ 0)]; exact hcard_le_c 0)
      (by
        intro u hu hb
        by_cases hwrap : K + 2 * u < p * q
        · exfalso
          rw [Nat.mod_eq_of_lt hwrap] at hb
          have hge_x : (p - 1) * q + 1 ≤ K + 2 * u := by
            have : (p - 1) * q + q = p * q := by
              have : p - 1 + 1 = p := by omega
              calc (p - 1) * q + q = (p - 1 + 1) * q := by rw [Nat.add_mul, one_mul]
                _ = p * q := by rw [this]
            omega
          rw [bFn_eq_zero_of_ge_pq_sub_q (by omega) hq0 hge_x] at hb; omega
        · have hmod : (K + 2 * u) % (p * q) = K + 2 * u - p * q :=
            mod_eq_sub_of_ge (by omega) (by nlinarith)
          rw [← hr_mod_pq]
          exact (hsmall_n _ 0 (by rw [hmod]; omega)).1 hb)
      (by
        intro u hu hb
        by_cases hwrap : K + 2 * u < p * q
        · exfalso
          rw [Nat.mod_eq_of_lt hwrap] at hb
          have hge_x : (p - 1) * q + 1 ≤ K + 2 * u := by
            have : (p - 1) * q + q = p * q := by
              have : p - 1 + 1 = p := by omega
              calc (p - 1) * q + q = (p - 1 + 1) * q := by rw [Nat.add_mul, one_mul]
                _ = p * q := by rw [this]
            omega
          rw [bFn_eq_zero_of_ge_pq_sub_q (by omega) hq0 hge_x] at hb; omega
        · have hmod : (K + 2 * u) % (p * q) = K + 2 * u - p * q :=
            mod_eq_sub_of_ge (by omega) (by nlinarith)
          rw [← hr_mod_pq]
          exact (hsmall_n _ 0 (by rw [hmod]; omega)).2 hb)
    have hY := hbound_sum (K + 2 * q) 3 (fun x => x ≤ 2) (fun x => rPrev x ≤ 2)
      (hcard_le_c 2)
      (by rw [hcard_rPrev (fun x => x ≤ 2)]; exact hcard_le_c 2)
      (by
        intro u hu hb
        have hmod : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u - p * q :=
          mod_eq_sub_of_ge (by omega) (by nlinarith)
        rw [← hr_mod_pq]
        exact (hsmall_n _ 2 (by rw [hmod]; omega)).1 hb)
      (by
        intro u hu hb
        have hmod : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u - p * q :=
          mod_eq_sub_of_ge (by omega) (by nlinarith)
        rw [← hr_mod_pq]
        exact (hsmall_n _ 2 (by rw [hmod]; omega)).2 hb)
    omega

/-! ### Part 3: Explicit witnesses, realization, and Dirichlet assembly -/

lemma evalC_eq_windowSum_of_M_lt {p q γ K M L : ℕ} (hp : 0 < p)
    (hK : K + 2 * (p - 1) + 2 * q < p * q) (hM : M < K + 2 * q) (hL : L ≤ p)
    (hiff : ∀ u < p, K + 2 * u ≤ M ↔ u < L) :
    evalC p q γ K M = windowSum p q γ K L := by
  unfold evalC windowSum
  have h1 : ∑ u ∈ Finset.range p,
      ((if (K + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * u) % (p * q)) else 0) -
       (if (K + 2 * q + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * q + 2 * u) % (p * q)) else 0)) =
      ∑ u ∈ Finset.range p, (if u < L then bFn p q γ (K + 2 * u) else 0) := by
    apply Finset.sum_congr rfl
    intro u hu; rw [Finset.mem_range] at hu
    have hmx : (K + 2 * u) % (p * q) = K + 2 * u := Nat.mod_eq_of_lt (by omega)
    have hmy : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u := Nat.mod_eq_of_lt (by omega)
    have hygt : ¬ (K + 2 * q + 2 * u ≤ M) := by omega
    rw [hmx, hmy, if_neg hygt, sub_zero]
    by_cases hle : K + 2 * u ≤ M
    · rw [if_pos hle, if_pos ((hiff u hu).mp hle)]
    · rw [if_neg hle, if_neg (mt (hiff u hu).mpr hle)]
  rw [h1, ← Finset.sum_filter]
  have hfilt : (Finset.range p).filter (fun u => u < L) = Finset.range L := by
    ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

lemma hr_step_s_case1 {p m s : ℕ} (hp_eq : p = 2 * s * m + 1) (hm : 1 ≤ m) (hs : 1 ≤ s) (n : ℕ) :
    rFn p (p - m) (n + 2 * s) = (rFn p (p - m) n + 1) % p := by
  have hm_le : m ≤ p := by
    have : 2 * m ≤ 2 * s * m := by
      calc 2 * m = 2 * 1 * m := by ring
        _ ≤ 2 * s * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hs)
    omega
  unfold rFn
  have hmul : 2 * s * (p - m) + (p - 1) = 2 * s * p := by
    have hpm : p - 1 = 2 * s * m := by omega
    rw [hpm, ← Nat.mul_add, Nat.sub_add_cancel hm_le]
  have h1 : (n + 2 * s) * (p - m) + (p - 1) = n * (p - m) + (2 * s) * p := by
    have : (n + 2 * s) * (p - m) = n * (p - m) + 2 * s * (p - m) := Nat.add_mul _ _ _
    omega
  have h2 : ((n + 2 * s) * (p - m) + (p - 1)) % p = (n * (p - m)) % p := by
    rw [h1, Nat.add_mul_mod_self_right]
  have h3 : ((n + 2 * s) * (p - m) + (p - 1) + 1) % p = (n * (p - m) + 1) % p := by
    rw [Nat.add_mod _ 1, h2, ← Nat.add_mod]
  have h4 : (n + 2 * s) * (p - m) + (p - 1) + 1 = (n + 2 * s) * (p - m) + p := by omega
  have hp1 : 1 < p := by
    have : 2 ≤ 2 * s * m := by
      calc 2 = 2 * 1 * 1 := by ring
        _ ≤ 2 * s * m := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hm
    omega
  rw [h4, Nat.add_mod_right] at h3
  rw [h3, Nat.add_mod, Nat.mod_eq_of_lt hp1]

lemma evalC_witness_case1_max {p q m s : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 2 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hγ : (p - m) * q % p = 1) :
    evalC p q (p - m) (m * q - (p - 1)) (m * q) = (m : ℤ) + 1 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have h2sm : 2 * s * m = 2 * (s * m) := by ring
  have hsm_ge : m ≤ s * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ s * m := Nat.mul_le_mul_right m hs
  have hm_lt : m < p := by omega
  have hsm_lt : s * m < p := by omega
  have hpm_eq : p - 1 = 2 * (s * m) := by omega
  have hmq_ge_p : p ≤ m * q := by
    calc p ≤ 2 * p := by omega
      _ ≤ q := le_of_lt hq
      _ = 1 * q := (one_mul q).symm
      _ ≤ m * q := Nat.mul_le_mul_right q (by omega)
  have hK_lt : m * q - (p - 1) + 2 * (p - 1) + 2 * q < p * q := by
    have hpm : m + 3 ≤ p := by omega
    have h1 : m * q + 3 * q ≤ p * q := by
      calc m * q + 3 * q = (m + 3) * q := (Nat.add_mul _ _ _).symm
        _ ≤ p * q := Nat.mul_le_mul_right q hpm
    omega
  have hM_lt : m * q < m * q - (p - 1) + 2 * q := by omega
  have hL_le : s * m + 1 ≤ p := by omega
  have hiff : ∀ u < p, m * q - (p - 1) + 2 * u ≤ m * q ↔ u < s * m + 1 := by
    intro u _; omega
  rw [evalC_eq_windowSum_of_M_lt hp0 hK_lt hM_lt hL_le hiff]
  have hr_mq : rFn p (p - m) (m * q) = m := by
    unfold rFn
    have h1 : m * q * (p - m) = m * ((p - m) * q) := by ring
    rw [h1, Nat.mul_mod, hγ, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hm_lt]
  have hstep_neg : ∀ n, 1 ≤ n → rFn p (p - m) (n - 1) = (rFn p (p - m) n + m) % p := by
    intro n hn
    have h1 := rFn_pred_of_pos hp0 (by omega : p - m < p) hn
    have hlt1 := rFn_lt (n := n - 1) (γ := p - m) hp0
    rw [h1]; symm
    calc ((rFn p (p - m) (n - 1) + (p - m)) % p + m) % p
        = (rFn p (p - m) (n - 1) + (p - m) + m) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (rFn p (p - m) (n - 1) + p) % p := by congr 1; omega
      _ = rFn p (p - m) (n - 1) := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
  have hr_step_s := hr_step_s_case1 hp_eq (by omega) hs
  have hr_js : ∀ j, j ≤ m → rFn p (p - m) (m * q - (p - 1) + 2 * (j * s)) = j := by
    have hbase : rFn p (p - m) (m * q - (p - 1)) = 0 := by
      have hstep_m : ∀ t, rFn p (p - m) (m * q - (p - 1) + t * (2 * s)) =
          (rFn p (p - m) (m * q - (p - 1)) + t) % p := by
        intro t; induction t with
        | zero => simp [Nat.mod_eq_of_lt (rFn_lt hp0)]
        | succ t ih =>
          have : m * q - (p - 1) + (t + 1) * (2 * s) = (m * q - (p - 1) + t * (2 * s)) + 2 * s := by ring
          rw [this, hr_step_s, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hm_eq := hstep_m m
      have harg : m * q - (p - 1) + m * (2 * s) = m * q := by
        have hms : m * (2 * s) = 2 * (s * m) := by ring
        omega
      rw [harg, hr_mq] at hm_eq
      have hlt0 := rFn_lt (n := m * q - (p - 1)) (γ := p - m) hp0
      by_cases hsum : rFn p (p - m) (m * q - (p - 1)) + m < p
      · rw [Nat.mod_eq_of_lt hsum] at hm_eq; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at hm_eq; omega
    intro j hj
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have : m * q - (p - 1) + 2 * ((j + 1) * s) = (m * q - (p - 1) + 2 * (j * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih (by omega), Nat.mod_eq_of_lt (by omega)]
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, Nat.coprime_two_left, Nat.odd_iff]; omega
  have hcop : Nat.Coprime (p - m) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (p - m) p ∣ (p - m) * q := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) q
    have h2 : Nat.gcd (p - m) p ∣ p := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (p - m) p ∣ ((p - m) * q) % p := (Nat.dvd_mod_iff h2).mpr h1
    rw [hγ] at h3; exact Nat.dvd_one.mp h3
  have hnonneg : ∀ u < s * m + 1, 0 ≤ bFn p q (p - m) (m * q - (p - 1) + 2 * u) := by
    intro u hu
    have hlt : m * q - (p - 1) + 2 * u < p * q := by omega
    by_contra hlt0
    have hb : bFn p q (p - m) (m * q - (p - 1) + 2 * u) = -1 := by
      have := bFn_bounds p q (p - m) (m * q - (p - 1) + 2 * u); omega
    have hn0 : m * q - (p - 1) + 2 * u ≠ 0 := by omega
    unfold bFn at hb; rw [if_pos hlt, if_neg hn0] at hb
    have hh0 : hFn p q (p - m) (m * q - (p - 1) + 2 * u) = 0 := by
      rcases hFn_eq_zero_or_one p q (p - m) (m * q - (p - 1) + 2 * u) with h | h <;>
      rcases hFn_eq_zero_or_one p q (p - m) (m * q - (p - 1) + 2 * u - 1) with h' | h' <;> omega
    have hh1 : hFn p q (p - m) (m * q - (p - 1) + 2 * u - 1) = 1 := by
      rcases hFn_eq_zero_or_one p q (p - m) (m * q - (p - 1) + 2 * u) with h | h <;>
      rcases hFn_eq_zero_or_one p q (p - m) (m * q - (p - 1) + 2 * u - 1) with h' | h' <;> omega
    unfold hFn at hh0 hh1
    have hgt : (m * q - (p - 1) + 2 * u) / q < rFn p (p - m) (m * q - (p - 1) + 2 * u) := by
      by_contra hle; rw [if_pos ⟨hlt, by omega⟩] at hh0; omega
    have hle : rFn p (p - m) (m * q - (p - 1) + 2 * u - 1) ≤ (m * q - (p - 1) + 2 * u - 1) / q := by
      by_contra hgt'; rw [if_neg (by omega)] at hh1; omega
    have hdiv : (m * q - (p - 1) + 2 * u - 1) / q ≤ (m * q - (p - 1) + 2 * u) / q := Nat.div_le_div_right (by omega)
    rw [hstep_neg _ (by omega)] at hle
    have hr_ge : p - m ≤ rFn p (p - m) (m * q - (p - 1) + 2 * u) := by
      by_contra hsmall
      rw [Nat.mod_eq_of_lt (by omega)] at hle; omega
    let t := p - rFn p (p - m) (m * q - (p - 1) + 2 * u)
    have ht1 : 1 ≤ t := by have := rFn_lt (n := m * q - (p - 1) + 2 * u) (γ := p - m) hp0; omega
    have htm : t ≤ m := by omega
    have hts_le : t * s ≤ s * m := by
      calc t * s ≤ m * s := Nat.mul_le_mul_right s htm
        _ = s * m := Nat.mul_comm _ _
    have hts_pos : 1 ≤ t * s := Nat.mul_pos (by omega) hs
    have hu'_lt : p - t * s < p := by omega
    have hu'_gt : s * m < p - t * s := by omega
    have hr_u' : rFn p (p - m) (m * q - (p - 1) + 2 * (p - t * s)) =
        rFn p (p - m) (m * q - (p - 1) + 2 * u) := by
      have hstep_t : ∀ a, rFn p (p - m) (m * q - (p - 1) + 2 * (p - t * s) + a * (2 * s)) =
          (rFn p (p - m) (m * q - (p - 1) + 2 * (p - t * s)) + a) % p := by
        intro a; induction a with
        | zero =>
          have hlt' := rFn_lt (n := m * q - (p - 1) + 2 * (p - t * s)) (γ := p - m) hp0
          simp [Nat.mod_eq_of_lt hlt']
        | succ a ih =>
          have : m * q - (p - 1) + 2 * (p - t * s) + (a + 1) * (2 * s) =
              (m * q - (p - 1) + 2 * (p - t * s) + a * (2 * s)) + 2 * s := by ring
          rw [this, hr_step_s, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have ht_eq := hstep_t t
      have harg : m * q - (p - 1) + 2 * (p - t * s) + t * (2 * s) = m * q - (p - 1) + 2 * p := by
        have : t * (2 * s) = 2 * (t * s) := by ring
        omega
      rw [harg] at ht_eq
      have hr_2p : rFn p (p - m) (m * q - (p - 1) + 2 * p) = 0 := by
        unfold rFn
        have h1 : (m * q - (p - 1) + 2 * p) * (p - m) = (m * q - (p - 1)) * (p - m) + (2 * (p - m)) * p := by ring
        rw [h1, Nat.add_mul_mod_self_right]
        simpa [rFn] using hr_js 0 (by omega)
      rw [hr_2p] at ht_eq
      have hlt_u' := rFn_lt (n := m * q - (p - 1) + 2 * (p - t * s)) (γ := p - m) hp0
      by_cases hsum : rFn p (p - m) (m * q - (p - 1) + 2 * (p - t * s)) + t < p
      · rw [Nat.mod_eq_of_lt hsum] at ht_eq; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at ht_eq; omega
    have heq := rFn_step2_inj hp0 hodd hcop u (Finset.mem_range.mpr (by omega))
      (p - t * s) (Finset.mem_range.mpr hu'_lt) hr_u'.symm
    omega
  have hpos_js : ∀ j ≤ m, bFn p q (p - m) (m * q - (p - 1) + 2 * (j * s)) = 1 := by
    intro j hj
    have hjs_le : j * s ≤ s * m := by
      calc j * s ≤ m * s := Nat.mul_le_mul_right s hj
        _ = s * m := Nat.mul_comm _ _
    have hlt : m * q - (p - 1) + 2 * (j * s) < p * q := by omega
    have hn0 : m * q - (p - 1) + 2 * (j * s) ≠ 0 := by omega
    have hr_val := hr_js j hj
    have hr_prev : rFn p (p - m) (m * q - (p - 1) + 2 * (j * s) - 1) = j + m := by
      rw [hstep_neg _ (by omega), hr_val, Nat.mod_eq_of_lt (by omega)]
    unfold bFn hFn
    rw [if_pos hlt, if_neg hn0, hr_val, hr_prev]
    by_cases hjm : j = m
    · rw [hjm]
      have harg : m * q - (p - 1) + 2 * (m * s) = m * q := by
        have hms : m * s = s * m := Nat.mul_comm _ _
        omega
      have hdiv1 : (m * q - (p - 1) + 2 * (m * s)) / q = m := by rw [harg, Nat.mul_div_cancel _ hq0]
      have hdiv2 : (m * q - (p - 1) + 2 * (m * s) - 1) / q = m - 1 := by
        rw [harg]
        have h1 : (m - 1) * q ≤ m * q - 1 := by
          have : (m - 1) * q + q = m * q := by cases m with | zero => omega | succ m' => simp [Nat.add_mul]
          omega
        have hlo : m - 1 ≤ (m * q - 1) / q := (Nat.le_div_iff_mul_le hq0).mpr h1
        have hhi : (m * q - 1) / q < m := (Nat.div_lt_iff_lt_mul hq0).mpr (by omega)
        omega
      rw [hdiv1, hdiv2, if_pos ⟨by rw [harg]; omega, le_rfl⟩, if_neg (by omega)]; norm_num
    · have hjs_lt : j * s < s * m := by
        calc j * s < m * s := Nat.mul_lt_mul_of_pos_right (by omega) hs
          _ = s * m := Nat.mul_comm _ _
      have hlt_mq : m * q - (p - 1) + 2 * (j * s) < m * q := by omega
      have hge_m1q : (m - 1) * q ≤ m * q - (p - 1) + 2 * (j * s) - 1 := by
        have : (m - 1) * q + q = m * q := by cases m with | zero => omega | succ m' => simp [Nat.add_mul]
        omega
      have hdiv1 : (m * q - (p - 1) + 2 * (j * s)) / q = m - 1 := by
        have hlo : m - 1 ≤ (m * q - (p - 1) + 2 * (j * s)) / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
        have hhi : (m * q - (p - 1) + 2 * (j * s)) / q < m := (Nat.div_lt_iff_lt_mul hq0).mpr hlt_mq
        omega
      have hdiv2 : (m * q - (p - 1) + 2 * (j * s) - 1) / q = m - 1 := by
        have hlo : m - 1 ≤ (m * q - (p - 1) + 2 * (j * s) - 1) / q := (Nat.le_div_iff_mul_le hq0).mpr hge_m1q
        have hhi : (m * q - (p - 1) + 2 * (j * s) - 1) / q < m := (Nat.div_lt_iff_lt_mul hq0).mpr (by omega)
        omega
      rw [hdiv1, hdiv2, if_pos ⟨hlt, by omega⟩, if_neg (by omega)]; norm_num
  have hle := (windowSum_case1_bounds (K := m * q - (p - 1)) (L := s * m + 1) hp_eq (by omega) hs hq hL_le (by omega)).2
  have hge : (m : ℤ) + 1 ≤ windowSum p q (p - m) (m * q - (p - 1)) (s * m + 1) := by
    unfold windowSum
    let T := (Finset.range (m + 1)).image (fun j => j * s)
    have hsub : T ⊆ Finset.range (s * m + 1) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      have : j * s ≤ m * s := Nat.mul_le_mul_right s (by omega)
      have : m * s = s * m := Nat.mul_comm _ _
      omega
    have hinj : ∀ j1 ∈ Finset.range (m + 1), ∀ j2 ∈ Finset.range (m + 1), j1 * s = j2 * s → j1 = j2 :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by omega) h
    calc (m : ℤ) + 1
        = ∑ _j ∈ Finset.range (m + 1), (1 : ℤ) := by simp
      _ = ∑ j ∈ Finset.range (m + 1), bFn p q (p - m) (m * q - (p - 1) + 2 * (j * s)) := by
          apply Finset.sum_congr rfl; intro j hj; exact (hpos_js j (by rw [Finset.mem_range] at hj; omega)).symm
      _ = ∑ u ∈ T, bFn p q (p - m) (m * q - (p - 1) + 2 * u) :=
          (Finset.sum_image (f := fun u => bFn p q (p - m) (m * q - (p - 1) + 2 * u)) hinj).symm
      _ ≤ ∑ u ∈ Finset.range (s * m + 1), bFn p q (p - m) (m * q - (p - 1) + 2 * u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hnonneg u (Finset.mem_range.mp hu))
  omega

lemma bFn_in_block {p q γ m n : ℕ} (hq0 : 0 < q) (hm : m < p)
    (hlo : m * q + 1 ≤ n) (hhi : n < (m + 1) * q) :
    bFn p q γ n = (if rFn p γ n ≤ m then 1 else 0) - (if rFn p γ (n - 1) ≤ m then 1 else 0) := by
  have hnlt : n < p * q := by
    have : (m + 1) * q ≤ p * q := Nat.mul_le_mul_right q hm
    omega
  have hn0 : n ≠ 0 := by omega
  have hdiv1 : n / q = m := by
    have h1 : m ≤ n / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
    have h2 : n / q < m + 1 := (Nat.div_lt_iff_lt_mul hq0).mpr hhi
    omega
  have hdiv2 : (n - 1) / q = m := by
    have h1 : m ≤ (n - 1) / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
    have h2 : (n - 1) / q < m + 1 := (Nat.div_lt_iff_lt_mul hq0).mpr (by omega)
    omega
  unfold bFn hFn
  rw [if_pos hnlt, if_neg hn0, hdiv1, hdiv2]
  simp only [hnlt, show n - 1 < p * q by omega, true_and]

lemma evalC_witness_case1_min {p q m s : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 2 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hγ : (p - m) * q % p = 1) :
    evalC p q (p - m) (m * q + 2) (m * q + 2 + 2 * ((m - 1) * s)) = -(m : ℤ) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have h2sm : 2 * s * m = 2 * (s * m) := by ring
  have hsm_ge : m ≤ s * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ s * m := Nat.mul_le_mul_right m hs
  have hm_lt : m < p := by omega
  have hm1s_le : (m - 1) * s + s = s * m := by
    have h1 : (m - 1) * s + s = m * s := by cases m with | zero => omega | succ m' => simp [Nat.add_mul]
    rw [h1, Nat.mul_comm]
  have hK_lt : m * q + 2 + 2 * (p - 1) + 2 * q < p * q := by
    have hpm : m + 3 ≤ p := by omega
    have h1 : m * q + 3 * q ≤ p * q := by
      calc m * q + 3 * q = (m + 3) * q := (Nat.add_mul _ _ _).symm
        _ ≤ p * q := Nat.mul_le_mul_right q hpm
    omega
  have hM_lt : m * q + 2 + 2 * ((m - 1) * s) < m * q + 2 + 2 * q := by omega
  have hL_le : (m - 1) * s + 1 ≤ p := by omega
  have hiff : ∀ u < p, m * q + 2 + 2 * u ≤ m * q + 2 + 2 * ((m - 1) * s) ↔ u < (m - 1) * s + 1 := by
    intro u _; omega
  rw [evalC_eq_windowSum_of_M_lt hp0 hK_lt hM_lt hL_le hiff]
  have hstep_neg : ∀ n, 1 ≤ n → rFn p (p - m) (n - 1) = (rFn p (p - m) n + m) % p := by
    intro n hn
    have h1 := rFn_pred_of_pos hp0 (by omega : p - m < p) hn
    have hlt1 := rFn_lt (n := n - 1) (γ := p - m) hp0
    rw [h1]; symm
    calc ((rFn p (p - m) (n - 1) + (p - m)) % p + m) % p
        = (rFn p (p - m) (n - 1) + (p - m) + m) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (rFn p (p - m) (n - 1) + p) % p := by congr 1; omega
      _ = rFn p (p - m) (n - 1) := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
  have hr_step_s := hr_step_s_case1 hp_eq (by omega) hs
  have hr_base : rFn p (p - m) (m * q + 2) = p - m := by
    have hmq : rFn p (p - m) (m * q) = m := by
      unfold rFn
      have h1 : m * q * (p - m) = m * ((p - m) * q) := by ring
      rw [h1, Nat.mul_mod, hγ, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hm_lt]
    have h1 := rFn_pred_of_pos hp0 (by omega : p - m < p) (by omega : 1 ≤ m * q + 1)
    have h2 := rFn_pred_of_pos hp0 (by omega : p - m < p) (by omega : 1 ≤ m * q + 2)
    have hsub1 : m * q + 1 - 1 = m * q := by omega
    have hsub2 : m * q + 2 - 1 = m * q + 1 := by omega
    rw [hsub1] at h1; rw [hsub2] at h2
    rw [h2, h1, hmq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : m + (p - m) + (p - m) = p + (p - m) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hr_js : ∀ j, j < m → rFn p (p - m) (m * q + 2 + 2 * (j * s)) = p - m + j := by
    intro j hj
    induction j with
    | zero => simpa using hr_base
    | succ j ih =>
      have : m * q + 2 + 2 * ((j + 1) * s) = (m * q + 2 + 2 * (j * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hm1q : (m + 1) * q = m * q + q := by rw [Nat.add_mul, one_mul]
  have hneg_js : ∀ j < m, bFn p q (p - m) (m * q + 2 + 2 * (j * s)) = -1 := by
    intro j hj
    have hjs_le : j * s ≤ (m - 1) * s := Nat.mul_le_mul_right s (by omega)
    rw [bFn_in_block hq0 hm_lt (by omega) (by omega)]
    have hr1 := hr_js j hj
    have hr2 : rFn p (p - m) (m * q + 2 + 2 * (j * s) - 1) = j := by
      rw [hstep_neg _ (by omega), hr1]
      have : p - m + j + m = p + j := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hr1, hr2, if_neg (by omega), if_pos (by omega)]; norm_num
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, Nat.coprime_two_left, Nat.odd_iff]; omega
  have hcop : Nat.Coprime (p - m) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (p - m) p ∣ (p - m) * q := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) q
    have h2 : Nat.gcd (p - m) p ∣ p := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (p - m) p ∣ ((p - m) * q) % p := (Nat.dvd_mod_iff h2).mpr h1
    rw [hγ] at h3; exact Nat.dvd_one.mp h3
  have hstep_t : ∀ a, rFn p (p - m) (m * q + 2 + 2 * ((m + a) * s)) = a % p := by
    intro a; induction a with
    | zero =>
      simp only [add_zero, Nat.zero_mod]
      have h1 : m * q + 2 + 2 * (m * s) = (m * q + 2 + 2 * ((m - 1) * s)) + 2 * s := by
        have : m * s = (m - 1) * s + s := by rw [Nat.mul_comm, hm1s_le]
        omega
      rw [h1, hr_step_s, hr_js (m - 1) (by omega)]
      have : p - m + (m - 1) + 1 = p := by omega
      rw [this, Nat.mod_self]
    | succ a ih =>
      have : m * q + 2 + 2 * ((m + (a + 1)) * s) = (m * q + 2 + 2 * ((m + a) * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hnonpos : ∀ u < (m - 1) * s + 1, bFn p q (p - m) (m * q + 2 + 2 * u) ≤ 0 := by
    intro u hu
    rw [bFn_in_block hq0 hm_lt (by omega) (by omega)]
    by_cases hle : rFn p (p - m) (m * q + 2 + 2 * u) ≤ m
    · exfalso
      set t := rFn p (p - m) (m * q + 2 + 2 * u)
      have ht_lt : (m + t) * s < p := by
        have h1 : (m + t) * s ≤ (2 * m) * s := Nat.mul_le_mul_right s (by omega)
        have h2 : (2 * m) * s = 2 * (s * m) := by ring
        omega
      have ht_gt : (m - 1) * s < (m + t) * s := by
        have : m * s = s * m := Nat.mul_comm _ _
        have : m * s ≤ (m + t) * s := Nat.mul_le_mul_right s (by omega)
        omega
      have hr_u' : rFn p (p - m) (m * q + 2 + 2 * ((m + t) * s)) = t := by
        rw [hstep_t t, Nat.mod_eq_of_lt (by omega)]
      have heq := rFn_step2_inj hp0 hodd hcop u (Finset.mem_range.mpr (by omega))
        ((m + t) * s) (Finset.mem_range.mpr ht_lt) hr_u'.symm
      omega
    · rw [if_neg hle]; split_ifs <;> norm_num
  have hge := (windowSum_case1_bounds (K := m * q + 2) (L := (m - 1) * s + 1) hp_eq (by omega) hs hq hL_le (by omega)).1
  have hle : windowSum p q (p - m) (m * q + 2) ((m - 1) * s + 1) ≤ -(m : ℤ) := by
    unfold windowSum
    let T := (Finset.range m).image (fun j => j * s)
    have hsub : T ⊆ Finset.range ((m - 1) * s + 1) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      have := Nat.mul_le_mul_right s (show j ≤ m - 1 by omega); omega
    have hinj : ∀ j1 ∈ Finset.range m, ∀ j2 ∈ Finset.range m, j1 * s = j2 * s → j1 = j2 :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by omega) h
    have hneg_sum : ∑ u ∈ T, bFn p q (p - m) (m * q + 2 + 2 * u) = -(m : ℤ) := by
      rw [Finset.sum_image (f := fun u => bFn p q (p - m) (m * q + 2 + 2 * u)) hinj]
      calc ∑ j ∈ Finset.range m, bFn p q (p - m) (m * q + 2 + 2 * (j * s))
          = ∑ _j ∈ Finset.range m, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun j hj => hneg_js j (Finset.mem_range.mp hj))
        _ = -(m : ℤ) := by simp
    have hdiff : ∑ u ∈ Finset.range ((m - 1) * s + 1), (-bFn p q (p - m) (m * q + 2 + 2 * u)) ≥
        ∑ u ∈ T, (-bFn p q (p - m) (m * q + 2 + 2 * u)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => by linarith [hnonpos u (Finset.mem_range.mp hu)])
    simp only [Finset.sum_neg_distrib] at hdiff
    linarith
  omega

lemma exists_k_realizing_KM {p q r γ K M : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : p * q < r) (hpodd : 2 < p)
    (hγ : γ * q % p = 1) (hr2 : (2 * r + 1) % (p * q) = 0)
    (hK : K < p * q) (hM : M + 2 ≤ (p - 1) * (q - 1)) :
    ∃ k ≤ (Polynomial.cyclotomic (p * q * r) ℤ).natDegree,
      (Polynomial.cyclotomic (p * q * r) ℤ).coeff k = evalC p q γ K M := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hr0 : 0 < r := hr.pos
  have hpq0 : 0 < p * q := Nat.mul_pos hp0 hq0
  have hqr' : q < r := by nlinarith
  have hodd_pq : p * q % 2 = 1 := by
    have hp2 : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp |>.resolve_left (by omega)
    have hq2 : q % 2 = 1 := Nat.Prime.eq_two_or_odd hq |>.resolve_left (by omega)
    rw [Nat.mul_mod, hp2, hq2]
  let inv2 := (p * q + 1) / 2
  have h2inv : (2 * inv2) % (p * q) = 1 := by
    have h1 : 2 * inv2 = p * q + 1 := by dsimp [inv2]; omega
    rw [h1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by nlinarith)]
  let t := ((M + p * q - K) * inv2) % (p * q)
  have ht_lt : t < p * q := Nat.mod_lt _ hpq0
  have ht_lt_r : t < r := lt_trans ht_lt hqr
  let k := M * r + t
  have hk_div : k / r = M := by
    dsimp [k]
    rw [Nat.mul_comm, Nat.mul_add_div hr0, Nat.div_eq_of_lt ht_lt_r, add_zero]
  have hk_mod : (p * q - (2 * k) % (p * q)) % (p * q) = K := by
    have h2k : (2 * k + K) % (p * q) = 0 := by
      -- 2 * k + K = M * (2 * r + 1) + (2 * t - M + K)
      have h2t : (2 * t) % (p * q) = (M + p * q - K) % (p * q) := by
        dsimp [t]
        calc (2 * (((M + p * q - K) * inv2) % (p * q))) % (p * q)
            = (2 * ((M + p * q - K) * inv2)) % (p * q) := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((M + p * q - K) * (2 * inv2)) % (p * q) := by congr 1; ring
          _ = ((M + p * q - K) * 1) % (p * q) := by
              rw [Nat.mul_mod, h2inv, mul_one, Nat.mod_mod, mul_one]
          _ = (M + p * q - K) % (p * q) := by rw [mul_one]
      have h2k_eq : (2 * k + K) % (p * q) = (2 * (M * r) + (2 * t + K)) % (p * q) := by
        dsimp [k]; congr 1; ring
      have h2tK : (2 * t + K) % (p * q) = M % (p * q) := by
        calc (2 * t + K) % (p * q)
            = ((2 * t) % (p * q) + K % (p * q)) % (p * q) := Nat.add_mod _ _ _
          _ = ((M + p * q - K) % (p * q) + K % (p * q)) % (p * q) := by rw [h2t]
          _ = (M + p * q - K + K) % (p * q) := (Nat.add_mod _ _ _).symm
          _ = (M + p * q) % (p * q) := by congr 1; omega
          _ = M % (p * q) := Nat.add_mod_right _ _
      rw [h2k_eq, Nat.add_mod, h2tK, ← Nat.add_mod]
      have hsum : 2 * (M * r) + M = M * (2 * r + 1) := by ring
      rw [hsum, Nat.mul_mod, hr2, mul_zero, Nat.zero_mod]
    have hlt2k : (2 * k) % (p * q) < p * q := Nat.mod_lt _ hpq0
    by_cases h0 : (2 * k) % (p * q) = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self]
      rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hK] at h2k
      exact h2k.symm
    · have hsub_lt : p * q - (2 * k) % (p * q) < p * q := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hK] at h2k
      by_cases hsum : (2 * k) % (p * q) + K < p * q
      · rw [Nat.mod_eq_of_lt hsum] at h2k; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h2k; omega
  have hdeg : (Polynomial.cyclotomic (p * q * r) ℤ).natDegree = (p - 1) * (q - 1) * (r - 1) := by
    rw [Polynomial.natDegree_cyclotomic]
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
    have hcop_pqr : Nat.Coprime (p * q) r :=
      Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr (by omega))
        ((Nat.coprime_primes hq hr).mpr (by omega))
    rw [Nat.totient_mul hcop_pqr, Nat.totient_mul hcop_pq,
      Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]
  have hk_le : k ≤ (Polynomial.cyclotomic (p * q * r) ℤ).natDegree := by
    rw [hdeg]
    dsimp [k]
    have h1 : (M + 1) * r ≤ ((p - 1) * (q - 1) - 1) * r := Nat.mul_le_mul_right r (by omega)
    have h2 : (p - 1) * (q - 1) ≤ r := by
      have : (p - 1) * (q - 1) ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h3 : ((p - 1) * (q - 1) - 1) * r + r = (p - 1) * (q - 1) * r := by
      have hpos : 1 ≤ (p - 1) * (q - 1) := by
        have hp1 : 1 ≤ p - 1 := by omega
        have hq1 : 1 ≤ q - 1 := by omega
        exact Nat.mul_pos hp1 hq1
      cases h : (p - 1) * (q - 1) with
      | zero => omega
      | succ d => simp [Nat.add_mul]
    have h4 : (p - 1) * (q - 1) * (r - 1) + (p - 1) * (q - 1) = (p - 1) * (q - 1) * r := by
      cases r with | zero => omega | succ r' => simp [Nat.mul_add]
    have h5 : M * r + r = (M + 1) * r := by ring
    omega
  refine ⟨k, hk_le, ?_⟩
  rw [coeff_cyclotomic_pqr hp hq hr hpq hqr' hpodd hγ hr2 k, hk_div, hk_mod]

lemma a_pqr_eq {p q r γ : ℕ} {lo hi : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : p * q < r) (hpodd : 2 < p)
    (hγ : γ * q % p = 1) (hr2 : (2 * r + 1) % (p * q) = 0)
    (hbound : ∀ K < p * q, ∀ M, lo ≤ evalC p q γ K M ∧ evalC p q γ K M ≤ hi)
    (hmax : ∃ K < p * q, ∃ M, M + 2 ≤ (p - 1) * (q - 1) ∧ evalC p q γ K M = hi)
    (hmin : ∃ K < p * q, ∃ M, M + 2 ≤ (p - 1) * (q - 1) ∧ evalC p q γ K M = lo) :
    a (p * q * r) = hi - lo := by
  have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hqr' : q < r := by nlinarith
  unfold a
  have hsup : (Finset.range ((Polynomial.cyclotomic (p * q * r) ℤ).natDegree + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun k => (Polynomial.cyclotomic (p * q * r) ℤ).coeff k) = hi := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro k _
      rw [coeff_cyclotomic_pqr hp hq hr hpq hqr' hpodd hγ hr2 k]
      exact (hbound _ (Nat.mod_lt _ hpq0) _).2
    · rcases hmax with ⟨K, hK, M, hM, heq⟩
      rcases exists_k_realizing_KM hp hq hr hpq hqr hpodd hγ hr2 hK hM with ⟨k, hk_le, hk_eq⟩
      rw [← heq, ← hk_eq]
      exact Finset.le_sup' (fun k => (Polynomial.cyclotomic (p * q * r) ℤ).coeff k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
  have hinf : (Finset.range ((Polynomial.cyclotomic (p * q * r) ℤ).natDegree + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun k => (Polynomial.cyclotomic (p * q * r) ℤ).coeff k) = lo := by
    apply le_antisymm
    · rcases hmin with ⟨K, hK, M, hM, heq⟩
      rcases exists_k_realizing_KM hp hq hr hpq hqr hpodd hγ hr2 hK hM with ⟨k, hk_le, hk_eq⟩
      rw [← heq, ← hk_eq]
      exact Finset.inf'_le (fun k => (Polynomial.cyclotomic (p * q * r) ℤ).coeff k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
    · apply Finset.le_inf'
      intro k _
      rw [coeff_cyclotomic_pqr hp hq hr hpq hqr' hpodd hγ hr2 k]
      exact (hbound _ (Nat.mod_lt _ hpq0) _).1
  rw [hsup, hinf]

/-! ### Part 4: Small cases k = 0, 1, 2, 3, 4, 5, 6, 7 -/

lemma evalC_bounds_of_breakpoints {p q γ K : ℕ} {lo hi : ℤ}
    (h0 : lo ≤ 0 ∧ 0 ≤ hi)
    (hx : ∀ u ∈ Finset.range p, lo ≤ evalC p q γ K ((K + 2 * u) % (p * q)) ∧
      evalC p q γ K ((K + 2 * u) % (p * q)) ≤ hi)
    (hy : ∀ u ∈ Finset.range p, lo ≤ evalC p q γ K ((K + 2 * q + 2 * u) % (p * q)) ∧
      evalC p q γ K ((K + 2 * q + 2 * u) % (p * q)) ≤ hi)
    (M : ℕ) :
    lo ≤ evalC p q γ K M ∧ evalC p q γ K M ≤ hi := by
  let S := (Finset.range p).image (fun u => (K + 2 * u) % (p * q)) ∪
           (Finset.range p).image (fun u => (K + 2 * q + 2 * u) % (p * q))
  let Sle := S.filter (fun z => z ≤ M)
  by_cases hne : Sle.Nonempty
  · let M' := Sle.max' hne
    have hM'_mem : M' ∈ Sle := Finset.max'_mem Sle hne
    have hM'_S : M' ∈ S := (Finset.mem_filter.mp hM'_mem).1
    have hM'_le : M' ≤ M := (Finset.mem_filter.mp hM'_mem).2
    have hiff : ∀ z ∈ S, z ≤ M ↔ z ≤ M' := by
      intro z hz
      constructor
      · intro hle; exact Finset.le_max' Sle z (Finset.mem_filter.mpr ⟨hz, hle⟩)
      · intro hle; exact le_trans hle hM'_le
    have heq : evalC p q γ K M = evalC p q γ K M' := by
      unfold evalC
      apply Finset.sum_congr rfl
      intro u hu
      have hxS : (K + 2 * u) % (p * q) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
      have hyS : (K + 2 * q + 2 * u) % (p * q) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
      simp only [hiff _ hxS, hiff _ hyS]
    rw [heq]
    rcases Finset.mem_union.mp hM'_S with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨u, hu, heq'⟩; rw [← heq']; exact hx u hu
    · rcases Finset.mem_image.mp h2 with ⟨u, hu, heq'⟩; rw [← heq']; exact hy u hu
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : evalC p q γ K M = 0 := by
      unfold evalC
      apply Finset.sum_eq_zero
      intro u hu
      have hnx : ¬ ((K + 2 * u) % (p * q) ≤ M) := by
        intro hle
        have hmem : (K + 2 * u) % (p * q) ∈ Sle :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu), hle⟩
        rw [hne] at hmem; exact Finset.notMem_empty _ hmem
      have hny : ¬ ((K + 2 * q + 2 * u) % (p * q) ≤ M) := by
        intro hle
        have hmem : (K + 2 * q + 2 * u) % (p * q) ∈ Sle :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu), hle⟩
        rw [hne] at hmem; exact Finset.notMem_empty _ hmem
      simp [hnx, hny]
    rw [hzero]; exact h0

lemma a_k5 : a (5 * 7 * 157) = 5 := by
  have h := a_pqr_eq (p := 5) (q := 7) (r := 157) (γ := 3) (lo := -2) (hi := 3)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      intro K hK M
      have hbp : ∀ K ∈ Finset.range 35,
          (∀ u ∈ Finset.range 5, (-2 : ℤ) ≤ evalC 5 7 3 K ((K + 2 * u) % 35) ∧
            evalC 5 7 3 K ((K + 2 * u) % 35) ≤ 3) ∧
          (∀ u ∈ Finset.range 5, (-2 : ℤ) ≤ evalC 5 7 3 K ((K + 14 + 2 * u) % 35) ∧
            evalC 5 7 3 K ((K + 14 + 2 * u) % 35) ≤ 3) := by decide
      have hK' := hbp K (Finset.mem_range.mpr hK)
      exact evalC_bounds_of_breakpoints ⟨by omega, by omega⟩ hK'.1 hK'.2 M)
    ⟨10, by decide, 14, by decide, by decide⟩
    ⟨0, by decide, 14, by decide, by decide⟩
  omega

lemma a_k7 : a (7 * 23 * 241) = 7 := by
  have h := a_pqr_eq (p := 7) (q := 23) (r := 241) (γ := 4) (lo := -3) (hi := 4)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      intro K hK M
      by_cases hcase1 : K + 2 * (7 - 1) + 2 * 23 < 7 * 23
      · rcases evalC_caseI_eq_windowSum (γ := 4) (by decide) (by decide) (by decide) (by decide) (by decide) hcase1 with
          ⟨K', L', hL', hK', heq⟩
        rw [heq]
        exact windowSum_case1_bounds (m := 3) (s := 1) rfl (by decide) (by decide) (by decide) hL' hK'
      · have hbp : ∀ K ∈ Finset.Ico 103 161,
            (∀ u ∈ Finset.range 7, (-3 : ℤ) ≤ evalC 7 23 4 K ((K + 2 * u) % 161) ∧
              evalC 7 23 4 K ((K + 2 * u) % 161) ≤ 4) ∧
            (∀ u ∈ Finset.range 7, (-3 : ℤ) ≤ evalC 7 23 4 K ((K + 46 + 2 * u) % 161) ∧
              evalC 7 23 4 K ((K + 46 + 2 * u) % 161) ≤ 4) := by decide
        have hK' := hbp K (Finset.mem_Ico.mpr ⟨by omega, hK⟩)
        exact evalC_bounds_of_breakpoints ⟨by omega, by omega⟩ hK'.1 hK'.2 M)
    ⟨11, by decide, 61, by decide, by decide⟩
    ⟨3, by decide, 53, by decide, by decide⟩
  omega

end OMA.A345079Proof

-- Step oeis-a345079.R1.H3: the odd case of OMA.A345079Proof.exists_spread_ge_8 (parent proof above, by @PrimordialAA),
-- restated so that the three primes p < q < r of the construction are exposed; s = 2, 3 use the
-- parent's a_k5 and a_k7.
namespace OMA.A345079Proof
open Polynomial Finset OMA.S_oeis_a345079

lemma odd_pqr (k : ℕ) (hk : 8 ≤ k) (hpar : k % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ a (p * q * r) = (k : ℤ) := by
  let m := k / 2
  have hm4 : 4 ≤ m := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 2 h2m0 (Nat.coprime_one_left (2 * m))
  have hp_rem : p % (2 * m) = 1 := by
    change p % (2 * m) = 1 % (2 * m) at hp_mod
    rwa [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)] at hp_mod
  let s := p / (2 * m)
  have hp_eq : p = 2 * s * m + 1 := by
    have hdm := Nat.div_add_mod p (2 * m)
    dsimp [s]; rw [hp_rem] at hdm; linarith
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
    have hp1 : p = 1 := by rw [hp_eq, hs0]; ring
    omega
  have hp_gt4 : 4 < p := by nlinarith
  have h2s_lt : 2 * s < p := by nlinarith
  have hp_odd : Nat.Coprime 2 p := by
    rw [hp_eq, Nat.coprime_two_left, Nat.odd_iff]
    have : 2 * s * m + 1 = 2 * (s * m) + 1 := by ring
    omega
  have h2s_cop : Nat.Coprime (2 * s) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (2 * s) p ∣ 2 * s := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (2 * s) p ∣ p := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (2 * s) p ∣ 2 * s * m := dvd_mul_of_dvd_left hd1 m
    have hd4 : Nat.gcd (2 * s) p ∣ 1 := by
      have hsub : p - 2 * s * m = 1 := by omega
      rw [← hsub]; exact Nat.dvd_sub hd2 hd3
    exact Nat.dvd_one.mp hd4
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * p) hp_prime.ne_zero h2s_cop
  have hγ : (p - m) * q % p = 1 := by
    have hq_rem : q % p = 2 * s := by
      change q % p = (2 * s) % p at hq_mod
      rwa [Nat.mod_eq_of_lt h2s_lt] at hq_mod
    rw [Nat.mul_mod, hq_rem, ← Nat.mod_eq_of_lt h2s_lt, ← Nat.mul_mod]
    have h1 : (p - m) * (2 * s) + (p - 1) = (2 * s) * p := by
      have hpm : p - 1 = 2 * s * m := by omega
      have hmle : m ≤ p := by nlinarith
      rw [hpm, Nat.mul_comm (p - m) (2 * s), ← Nat.mul_add, Nat.sub_add_cancel hmle]
    have h2 : ((p - m) * (2 * s) + (p - 1)) % p = 0 := by
      rw [h1, Nat.mul_mod_left]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)] at h2
    have hlt := Nat.mod_lt ((p - m) * (2 * s)) hp_prime.pos
    by_cases h0 : (p - m) * (2 * s) % p = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h2; omega
  have hpq_ne0 : p * q ≠ 0 := Nat.mul_ne_zero hp_prime.ne_zero hq_prime.ne_zero
  have hhalf_cop : Nat.Coprime ((p * q - 1) / 2) (p * q) := by
    have hodd_pq : p * q % 2 = 1 := by
      have hp2 : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_prime |>.resolve_left (by omega)
      have hq2 : q % 2 = 1 := Nat.Prime.eq_two_or_odd hq_prime |>.resolve_left (by omega)
      rw [Nat.mul_mod, hp2, hq2]
    have h2eq : 2 * ((p * q - 1) / 2) + 1 = p * q := by omega
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ (p * q - 1) / 2 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ p * q := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ 2 * ((p * q - 1) / 2) := dvd_mul_of_dvd_right hd1 2
    have hd4 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ 1 := by
      have hsub : p * q - 2 * ((p * q - 1) / 2) = 1 := by omega
      have hdv := Nat.dvd_sub hd2 hd3
      rwa [hsub] at hdv
    exact Nat.dvd_one.mp hd4
  obtain ⟨r, hr_gt, hr_prime, hr_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (p * q) hpq_ne0 hhalf_cop
  have hr2 : (2 * r + 1) % (p * q) = 0 := by
    have hodd_pq : p * q % 2 = 1 := by
      have hp2 : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_prime |>.resolve_left (by omega)
      have hq2 : q % 2 = 1 := Nat.Prime.eq_two_or_odd hq_prime |>.resolve_left (by omega)
      rw [Nat.mul_mod, hp2, hq2]
    have h1 : 2 * r + 1 ≡ 2 * ((p * q - 1) / 2) + 1 [MOD p * q] :=
      Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 2 hr_mod)
    change (2 * r + 1) % (p * q) = (2 * ((p * q - 1) / 2) + 1) % (p * q) at h1
    have h2eq : 2 * ((p * q - 1) / 2) + 1 = p * q := by omega
    rw [h2eq, Nat.mod_self] at h1; exact h1
  refine ⟨p, q, r, hp_prime, hq_prime, hr_prime, by omega, by nlinarith [hp_prime.two_le], ?_⟩
  have hm_le_p3 : m + 2 ≤ p - 1 := by
    have : 2 * m ≤ 2 * s * m := by
      calc 2 * m = 2 * 1 * m := by ring
        _ ≤ 2 * s * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hs1)
    omega
  have hm1q_lt_pq : m * q + 2 * q < p * q := by
    have h1 : (m + 3) * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
    have h2 : (m + 3) * q = m * q + 3 * q := Nat.add_mul _ _ _
    omega
  have h2m1s_lt : 2 * ((m - 1) * s) < p := by
    have h1 : (m - 1) * s ≤ m * s := Nat.mul_le_mul_right s (by omega)
    have h2 : 2 * (m * s) = 2 * s * m := by ring
    omega
  have hdeg_ge : m * q + 2 + 2 * ((m - 1) * s) + 2 ≤ (p - 1) * (q - 1) := by
    have h2 : (p - 1) * (q - 1) = (p - 1) * q - (p - 1) := Nat.mul_sub_one _ _
    have h3 : (m + 2) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q hm_le_p3
    have h4 : (m + 2) * q = m * q + 2 * q := Nat.add_mul _ _ _
    omega
  have ha := a_pqr_eq (lo := -(m : ℤ)) (hi := (m : ℤ) + 1) hp_prime hq_prime hr_prime
    (by omega) hr_gt (by omega) hγ hr2
    (by
      intro K hK M
      by_cases hcase1 : K + 2 * (p - 1) + 2 * q < p * q
      · rcases evalC_caseI_eq_windowSum (by omega) hq_gt hp_odd hγ (by omega) hcase1 with
          ⟨K', L', hL', hK', heq⟩
        rw [heq]
        exact windowSum_case1_bounds hp_eq (by omega) hs1 hq_gt hL' hK'
      · have hb := evalC_caseII_bounds hp_gt4 hq_gt hp_odd hγ (by omega) hK (by omega) (M := M)
        omega)
    ⟨m * q - (p - 1), by omega, m * q, by omega,
      evalC_witness_case1_max hp_eq (by omega) hs1 hq_gt hγ⟩
    ⟨m * q + 2, by omega, m * q + 2 + 2 * ((m - 1) * s), hdeg_ge,
      evalC_witness_case1_min hp_eq (by omega) hs1 hq_gt hγ⟩
  rw [ha]; omega

end OMA.A345079Proof

open OMA.S_oeis_a345079 in
theorem OMA.solution : OMA.R_oeis_a345079_R1.H3 := by
  intro s hs
  rcases (show s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with rfl | rfl | h4
  · refine ⟨5, 7, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [OMA.A345079Proof.a_k5]; norm_num
  · refine ⟨7, 23, 241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [OMA.A345079Proof.a_k7]; norm_num
  · obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, ha⟩ := OMA.A345079Proof.odd_pqr (2 * s + 1) (by omega) (by omega)
    exact ⟨p, q, r, hp, hq, hr, hpq, hqr, by rw [ha]; push_cast; ring⟩
