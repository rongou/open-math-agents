import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2_H2_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Adapted from @bennybuoy's proof of the single-order result.
-- https://github.com/lefttosolve2/open-math-agents/blob/1db8188518714ea0b494e7c6d94208e5e998a6ee/proofs/Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H3.R2.H1.lean
-- We apply the sixth cyclotomic factor at each level, then count distinct
-- orders in a single finite image. The base need not be prime.

namespace TernaryOrders

lemma factor_prime (t : ℕ) (ht : 3 ≤ t) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ t * (t - 1) + 1 := by
  let m := t * (t - 1) + 1
  have hl : 3 < m := by
    dsimp [m]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have h2 : ¬ 2 ∣ m := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp only [m, Nat.succ_sub_one]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.succ_eq_add_one, Nat.add_mod s]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
  have h9 : ¬ 9 ∣ m := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp only [m, Nat.succ_sub_one, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.add_mod, Nat.mul_mod]
    have hs := Nat.mod_lt s (by decide : 0 < 9)
    rw [Nat.succ_eq_add_one, Nat.add_mod s]
    interval_cases h : s % 9 <;> norm_num
  by_cases h3 : 3 ∣ m
  · obtain ⟨a, ha⟩ := h3
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    have hd' : q ∣ m := ha ▸ dvd_mul_of_dvd_right hd 3
    refine ⟨q, hq, fun h => h2 (h ▸ hd'), ?_, hd'⟩
    rintro rfl
    exact h9 (ha ▸ Nat.mul_dvd_mul_left 3 hd)
  · obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨q, hq, fun h => h2 (h ▸ hd), fun h => h3 (h ▸ hd), hd⟩

/-- Produce a prime at a specified level by taking a factor of t²−t+1. -/
theorem level (p d : ℕ) (ht : 3 ≤ p^(3^d)) :
    ∃ r : ℕ, r.Prime ∧ (-(p : ZMod r))^(3^(d+1)) = 1 ∧
      orderOf (p : ZMod r) = 2 * 3^(d+1) := by
  let t := p ^ (3 ^ d)
  obtain ⟨q, hq, hq2, hq3, hdiv⟩ := factor_prime t ht
  let : Fact q.Prime := ⟨hq⟩
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hf
  have hthree : (3 : ZMod q) ≠ 0 := by
    change ((3 : ℕ) : ZMod q) ≠ 0
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 3 q).mp hz
    exact hq3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left hq.ne_one)
  have hc : (t : ZMod q)^3 = -1 := by linear_combination ((t : ZMod q) + 1) * hf
  have oddpow (i : ℕ) : Odd (3 ^ i) := (by decide : Odd 3).pow
  have hsmall : (-(p : ZMod q)) ^ (3 ^ d) = -(t : ZMod q) := by simp [t, (oddpow d).neg_pow]
  have hlarge : (-(p : ZMod q)) ^ (3 ^ (d + 1)) = 1 := by
    rw [pow_succ, pow_mul, hsmall]
    linear_combination -hc
  have ho : orderOf (-(p : ZMod q)) = 3 ^ (d + 1) := by
    apply orderOf_eq_prime_pow _ hlarge
    rw [hsmall]
    intro h
    have h' : (t : ZMod q) = -1 := by linear_combination -h
    rw [h'] at hf
    exact hthree (by linear_combination hf)
  have hminus : orderOf (-1 : ZMod q) = 2 := by simp [orderOf_neg_one, ringChar.eq (ZMod q) q, hq2]
  refine ⟨q, hq, hlarge, ?_⟩
  calc
    _ = orderOf ((-1 : ZMod q) * -(p : ZMod q)) := by simp
    _ = _ := by
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, hminus, ho]
      simpa [hminus, ho] using (show Nat.Coprime 2 (3 ^ (d + 1)) from (by decide : Nat.Coprime 2 3).pow_right _)

/-- The levels in [lo,k) correspond to distinct prime divisors. -/
theorem countLevels {p e lo k : ℕ} (he : Odd e) (hk : 3^k ∣ e)
    (ht : 3 ≤ p^(3^lo)) :
    k ≤ ((p^e+1).primeFactors.filter (fun r => r % 3 = 1)).card + lo := by
  let S := (p^e+1).primeFactors.filter (fun r => r % 3 = 1)
  let ord (r : ℕ) := orderOf (p : ZMod r)
  let idx (d : ℕ) := 2 * 3^(d+1)
  have inc : StrictMono idx := by
    intro a b hab
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ))
      (Nat.succ_lt_succ hab)) (by decide)
  have sub : (Finset.Ico lo k).image idx ⊆ S.image ord := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hlo,hi⟩ := Finset.mem_Ico.mp hd
    have hp : 0 < p := by
      by_contra! h
      rw [show p = 0 by omega, zero_pow (by positivity : 3^lo ≠ 0)] at ht
      omega
    obtain ⟨r, hr, hneg, hord⟩ := level p d
      (ht.trans (Nat.pow_le_pow_right hp (Nat.pow_le_pow_right (by decide) hlo)))
    let : Fact r.Prime := ⟨hr⟩
    have dvd : r ∣ p^e + 1 := by
      obtain ⟨a, ha⟩ := (pow_dvd_pow 3 hi).trans hk
      have h : (-(p : ZMod r))^e = 1 := by rw [ha, pow_mul, hneg, one_pow]
      rw [he.neg_pow] at h
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination -h
    have hu : (p : ZMod r) ≠ 0 := by
      intro heq
      rw [heq, neg_zero, zero_pow (by positivity : 3^(d+1) ≠ 0)] at hneg
      exact zero_ne_one hneg
    have hcard := ZMod.orderOf_dvd_card_sub_one hu
    rw [hord] at hcard
    have h3 : 3 ∣ r - 1 :=
      (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : d+1 ≠ 0)) 2).trans hcard
    have hlarge := hr.two_le
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr, dvd, by omega⟩, by omega⟩, hord⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ inc.injective, Nat.card_Ico] at bound
  change k ≤ S.card + lo
  omega

end TernaryOrders

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2_H2_R1.H1 := by
  intro p e q k hp he hq hd ho
  have h : (p : ZMod q)^e = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hdiv : orderOf (p : ZMod q) ∣ 2*e := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h]
    simp
  rw [ho, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hdiv
  exact TernaryOrders.countLevels he hdiv
    (le_trans (by decide : 3 ≤ 2^(3^1)) (Nat.pow_le_pow_left hp.two_le _))
