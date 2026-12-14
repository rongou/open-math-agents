import OMAStatements.S_oeis_a330718
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The 2-adic numerator obstruction for A330718. -/

namespace OMA.R_oeis_a330718_R1

open Finset


private theorem summand_pos {k : ℕ} (hk : 2 ≤ k) : 0 < (((2 : ℚ)^k - 2) / (k : ℚ)) := by
  have hh : (2 : ℚ) ^ 1 < (2 : ℚ) ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
  exact div_pos (sub_pos.mpr (by simpa using hh)) (by positivity)

private theorem val2_summand {k : ℕ} (hk : 2 ≤ k) :
    padicValRat 2 ((((2 : ℚ)^k - 2) / (k : ℚ))) = 1 - (padicValNat 2 k : ℤ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : 2 ∣ 2 ^ (k-1) := dvd_pow_self 2 (by omega)
  have hv' : ¬ 2 ∣ 2 ^ (k-1) - 1 := by
    obtain ⟨a, ha⟩ := hv
    rw [ha]
    have hpos : 0 < 2 ^ (k-1) := by positivity
    omega
  have hpow : 2 ≤ 2 ^ (k-1) := by
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ k-1 by omega) |>.trans_eq' (by simp)
  have hcast : (2 : ℚ)^k - 2 = (2 : ℚ) * (((2 : ℕ) ^ (k-1) - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    nth_rewrite 1 [show k = (k-1)+1 by omega]
    rw [pow_succ]
    ring
  have hn0 : (((2 : ℕ) ^ (k-1) - 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_of_lt (show 1 < 2^(k-1) by omega))
  rw [hcast, padicValRat.div (mul_ne_zero (by norm_num) hn0) (by positivity),
    padicValRat.mul (by norm_num) hn0]
  change padicValRat 2 ((2 : ℕ) : ℚ) +
    padicValRat 2 (((2 : ℕ) ^ (k-1) - 1 : ℕ) : ℚ) - padicValRat 2 (k : ℚ) = _
  rw [padicValRat.self (by decide), padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hv', Nat.cast_zero, add_zero, padicValRat.of_nat]

private theorem unique_largest_two_part {n k : ℕ} (hk : k ∈ Icc 2 n)
    (hne : k ≠ 2 ^ Nat.log 2 n) :
    padicValNat 2 k < Nat.log 2 n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk' := mem_Icc.mp hk
  by_contra! h
  obtain ⟨u, hu⟩ : 2 ^ Nat.log 2 n ∣ k := (padicValNat_dvd_iff _ _).2 (Or.inr h)
  have hu2 : 2 ≤ u := by
    by_contra! hlt
    have hcases : u = 0 ∨ u = 1 := by omega
    rcases hcases with rfl | rfl
    · simp at hu
      omega
    · simp at hu
      exact hne hu
  have hnext : (2:ℕ) ^ (Nat.log 2 n + 1) ≤ k := by
    rw [pow_succ, hu]
    exact Nat.mul_le_mul_left _ hu2
  exact (Nat.not_lt_of_ge (hnext.trans hk'.2)) (Nat.lt_pow_succ_log_self (by decide) n)

private theorem val2_sum_of_strict_bound (S : Finset ℕ) (hS : S.Nonempty)
    (c : ℤ) (hpos : ∀ k ∈ S, 0 < (((2 : ℚ)^k - 2) / (k : ℚ)))
    (hval : ∀ k ∈ S, c < padicValRat 2 ((((2 : ℚ)^k - 2) / (k : ℚ)))) :
    c < padicValRat 2 (∑ k ∈ S, (((2 : ℚ)^k - 2) / (k : ℚ))) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hval i (by simp)
  | cons i T hnot hne ih =>
    rw [Finset.cons_eq_insert, Finset.sum_insert hnot]
    have hTi : ∀ k ∈ T, 0 < (((2 : ℚ)^k - 2) / (k : ℚ)) :=
      fun k hk ↦ hpos k (by simp [hk])
    have hsum : 0 < (((2 : ℚ)^i - 2) / (i : ℚ)) + ∑ k ∈ T, (((2 : ℚ)^k - 2) / (k : ℚ)) :=
      add_pos (hpos i (by simp)) (Finset.sum_pos hTi hne)
    exact (lt_min (hval i (by simp))
      (ih hTi (fun k hk ↦ hval k (by simp [hk])))).trans_le
        (padicValRat.min_le_padicValRat_add hsum.ne')

/-- Once n is at least two, the rational sum has 2-adic valuation 1−floor(log₂ n). -/
theorem valuation_two (n : ℕ) (hn : 2 ≤ n) :
    padicValRat 2 ((∑ k ∈ Icc 1 n, ((2 : ℚ)^k - 2) / (k : ℚ))) = 1 - (Nat.log 2 n : ℤ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := 2 ^ Nat.log 2 n
  let S := Icc 2 n
  have hm : m ∈ S := by
    refine mem_Icc.mpr ⟨?_, Nat.pow_log_le_self _ (by omega)⟩
    have hlog : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
    simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hlog)
  have htot : (∑ k ∈ Icc 1 n, ((2 : ℚ)^k - 2) / (k : ℚ)) = ∑ k ∈ S, (((2 : ℚ)^k - 2) / (k : ℚ)) := by
    symm
    apply sum_subset
    · intro k hk
      have hh := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨by omega, hh.2⟩
    · intro i hi hni
      have h : i = 1 := by
        have hh := mem_Icc.mp hi
        by_contra! he
        exact hni (mem_Icc.mpr ⟨by omega, hh.2⟩)
      simp [h]
  have hM : padicValRat 2 ((((2 : ℚ)^m - 2) / (m : ℚ))) = 1 - (Nat.log 2 n : ℤ) := by
    rw [val2_summand (mem_Icc.mp hm).1, show padicValNat 2 m = Nat.log 2 n from padicValNat.prime_pow (Nat.log 2 n)]
  rw [htot, ← Finset.sum_erase_add _ _ hm]
  by_cases he : (S.erase m).Nonempty
  · have hpos : ∀ k ∈ S.erase m, 0 < (((2 : ℚ)^k - 2) / (k : ℚ)) := fun k hk ↦
      summand_pos (mem_Icc.mp (mem_erase.mp hk).2).1
    have hl : 1 - (Nat.log 2 n : ℤ) < padicValRat 2 (∑ k ∈ S.erase m, (((2 : ℚ)^k - 2) / (k : ℚ))) := by
      refine val2_sum_of_strict_bound _ he _ hpos fun k hk ↦ ?_
      rw [val2_summand (mem_Icc.mp (mem_erase.mp hk).2).1]
      have hv := unique_largest_two_part (mem_erase.mp hk).2 (mem_erase.mp hk).1
      exact sub_lt_sub_left (by exact_mod_cast hv) _
    have hsum := Finset.sum_pos hpos he
    have hmp := summand_pos (mem_Icc.mp hm).1
    rw [add_comm, padicValRat.add_eq_of_lt (add_pos hmp hsum).ne' hmp.ne' hsum.ne'
      (hM ▸ hl), hM]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty, zero_add, hM]

/-- From n=4 onward the exact 2-adic valuation is negative, so the reduced numerator is odd. -/
theorem numerator_not_even {n : ℕ} (hn : 4 ≤ n) : ¬ (2 : ℤ) ∣ ((∑ k ∈ Icc 1 n, ((2 : ℚ)^k - 2) / (k : ℚ))).num := by
  intro hnum
  have hNat : 2 ∣ ((∑ k ∈ Icc 1 n, ((2 : ℚ)^k - 2) / (k : ℚ))).num.natAbs := by
    exact_mod_cast (Int.natAbs_dvd_natAbs.mpr hnum)
  have hden : ¬ 2 ∣ ((∑ k ∈ Icc 1 n, ((2 : ℚ)^k - 2) / (k : ℚ))).den := by
    intro hd
    have h := Nat.dvd_gcd hNat hd
    have hg : Nat.gcd ((∑ k ∈ Icc 1 n, ((2 : ℚ)^k - 2) / (k : ℚ))).num.natAbs ((∑ k ∈ Icc 1 n, ((2 : ℚ)^k - 2) / (k : ℚ))).den = 1 := ((∑ k ∈ Icc 1 n, ((2 : ℚ)^k - 2) / (k : ℚ))).reduced
    rw [hg] at h
    exact Nat.prime_two.not_dvd_one h
  have hv := valuation_two n (by omega)
  have hlog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hden, Nat.cast_zero, sub_zero] at hv
  simp only [padicValInt] at hv
  omega


open OMA.S_oeis_a330718

private theorem pow_dvd_num_iff {p k : ℕ} [Fact p.Prime] {x : ℚ} (hk : 0 < k) :
    (p : ℤ)^k ∣ x.num ↔ x = 0 ∨ (k : ℤ) ≤ padicValRat p x := by
  by_cases h0 : x = 0
  · simp [h0]
  have hn0 : x.num.natAbs ≠ 0 := by
    simpa using (Rat.num_ne_zero.mpr h0)
  rw [or_iff_right h0, padicValRat_def, padicValInt]
  constructor
  · intro hd
    have hdNat : p^k ∣ x.num.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hpn : p ∣ x.num.natAbs := (dvd_pow_self p hk.ne').trans hdNat
    have hpd : ¬ p ∣ x.den := by
      intro hpd
      have hg := Nat.dvd_gcd hpn hpd
      rw [show x.num.natAbs.gcd x.den = 1 from x.reduced] at hg
      exact (show p.Prime from Fact.out).not_dvd_one hg
    rw [padicValNat.eq_zero_of_not_dvd hpd, Nat.cast_zero, sub_zero]
    exact_mod_cast (padicValNat_dvd_iff_le hn0).mp hdNat
  · intro h
    have h' : k ≤ padicValNat p x.num.natAbs := by omega
    have hdNat := (padicValNat_dvd_iff_le hn0).mpr h'
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hdNat

/-- Taking a difference preserves numerator divisibility by a prime power. -/
theorem pow_dvd_num_sub {p k : ℕ} [Fact p.Prime] {x y : ℚ} (hk : 0 < k)
    (hx : (p : ℤ)^k ∣ x.num) (hy : (p : ℤ)^k ∣ y.num) :
    (p : ℤ)^k ∣ (x-y).num := by
  rw [pow_dvd_num_iff hk] at hx hy ⊢
  by_cases hxy : x-y = 0
  · exact Or.inl hxy
  right
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · simp at hxy
  · simpa using hy
  · simpa using hx
  · rw [sub_eq_add_neg] at hxy ⊢
    exact (le_min hx (by simpa using hy)).trans (padicValRat.min_le_padicValRat_add hxy)

/-- Multiplication by p raises numerator divisibility by one power. -/
theorem pow_succ_dvd_num_mul {p k : ℕ} [Fact p.Prime] {x : ℚ} (hk : 0 < k)
    (h : (p : ℤ)^k ∣ x.num) : (p : ℤ)^(k+1) ∣ ((p : ℚ)*x).num := by
  rw [pow_dvd_num_iff (Nat.succ_pos _)]
  rcases (pow_dvd_num_iff hk).mp h with rfl | hx
  · simp
  · right
    have hp : p.Prime := Fact.out
    rw [padicValRat.mul (by exact_mod_cast hp.ne_zero) ?_, padicValRat.self hp.one_lt]
    · omega
    · intro hzero
      rw [hzero, padicValRat.zero] at hx
      omega

/-- A cubic prime-block congruence gives a necessary cofactor test after
removing every copy of p from a prospective pseudoprime. -/
theorem cubic_cofactor_obstruction {p : ℕ} [Fact p.Prime]
    (hblock : ∀ m : ℕ, (p : ℤ)^3 ∣ (((p : ℚ) * (∑ k ∈ Icc 1 (p*m), ((2 : ℚ)^k - 2) / (k : ℚ))) - (∑ k ∈ Icc 1 m, ((2 : ℚ)^k - 2) / (k : ℚ))).num)
    (e m : ℕ) (he : 0 < e) (hd : (p : ℤ)^2 ∣ a (p^e*m)) :
    (p : ℤ)^3 ∣ a m := by
  have peel (t : ℕ) (h : (p : ℤ)^2 ∣ a (p*t)) : (p : ℤ)^3 ∣ a t := by
    have hg : (p : ℤ)^2 ∣ ((∑ k ∈ Icc 1 (p*t), ((2 : ℚ)^k - 2) / (k : ℚ))).num := h
    have hs := pow_succ_dvd_num_mul (by decide : 0 < 2) hg
    have hr := pow_dvd_num_sub (by decide : 0 < 3) hs (hblock t)
    simpa only [sub_sub_cancel, OMA.S_oeis_a330718.a] using hr
  induction e with
  | zero => omega
  | succ e ih =>
    have h₀ : p ^ (e+1)*m = p*(p^e*m) := by rw [pow_succ]; ac_rfl
    rw [h₀] at hd
    have hc := peel (p^e*m) hd
    by_cases he0 : e = 0
    · simpa [he0] using hc
    · exact ih (Nat.pos_of_ne_zero he0) ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans hc)


/-- The divisibility test on odd prime powers with exponent at least two. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → 2 ≤ e → ¬ (((p ^ e : ℕ) : ℤ)^2 ∣ a (p^e))

/-- The cubic block congruence from the finite-log and Wolstenholme identities. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → 5 ≤ p →
    (p : ℤ)^3 ∣
      ((p : ℚ) * (∑ k ∈ Finset.Icc 1 (p*m), ((2 : ℚ)^k - 2) / k) -
        (∑ k ∈ Finset.Icc 1 m, ((2 : ℚ)^k - 2) / k)).num

/-- For an odd number with two distinct prime factors, it suffices to find
one prime at least five whose cube does not divide the numerator at its p-free cofactor.
The condition at three covers the remaining small prime. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 < n → Odd n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    (3 ∣ n → (3 : ℤ) ∣ a n) →
    ∃ p e m : ℕ, p.Prime ∧ 5 ≤ p ∧ 0 < e ∧ ¬ p ∣ m ∧
      n = p^e*m ∧ ¬ ((p : ℤ)^3 ∣ a m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a330718.main := by
  intro hpowers hblocks hcof n hn hd
  by_contra hnp
  have h4 : 4 ≤ n := hn
  have hodd : Odd n := by
    apply (Nat.even_or_odd n).resolve_left
    intro he
    have h2d : (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast even_iff_two_dvd.mp he
    have hd' : (2 : ℤ) ∣ a n := (h2d.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))).trans hd
    exact numerator_not_even h4 hd'
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hp2 : p ≠ 2 := by
    intro he
    have hd2 : 2 ∣ n := he ▸ hpd
    obtain ⟨u, hu⟩ := hodd
    obtain ⟨v, hv⟩ := hd2
    omega
  obtain ⟨e, m, hpm, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have he : 0 < e := by
    by_contra! he0
    have hz : e = 0 := by omega
    rw [hz, pow_zero, one_mul] at heq
    exact hpm (heq ▸ hpd)
  by_cases hm : m = 1
  · rw [hm, mul_one] at heq
    have he2 : 2 ≤ e := by
      by_contra! hsmall
      have h1 : e = 1 := by omega
      rw [h1, pow_one] at heq
      exact hnp (heq.symm ▸ hp)
    rw [heq] at hd
    exact hpowers p e hp hp2 he2 hd
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    omega
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm
  have hqd : q ∣ m := Nat.minFac_dvd m
  have hpq : p ≠ q := fun he' ↦ hpm (he'.symm ▸ hqd)
  have hqn : q ∣ n := hqd.trans (heq ▸ dvd_mul_left m (p^e))
  have h3part (h : 3 ∣ n) : (3 : ℤ) ∣ a n := by
    have h' : (3 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h
    exact (h'.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))).trans hd
  obtain ⟨r, v, u, hr, hr5, hv, _, hnu, hu⟩ :=
    hcof n hn hodd ⟨p, q, hp, hq, hpq, hpd, hqn⟩ h3part
  let : Fact r.Prime := ⟨hr⟩
  have hrv : r ∣ n := by
    rw [hnu]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hv.ne') _
  have hrv' : (r : ℤ) ∣ (n : ℤ) := by exact_mod_cast hrv
  have htwo := (pow_dvd_pow_of_dvd hrv' 2).trans hd
  rw [hnu] at htwo
  exact hu (cubic_cofactor_obstruction (hblocks r · hr hr5) v u hv htwo)

end OMA.R_oeis_a330718_R1
