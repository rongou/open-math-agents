import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2
-- Credit: @muhuuh
-- Every p ∈ S is an odd prime (2 divides 2^a·c), so 2 | 1 + p, and 8 | 1 + p when p ≡ 7 mod 8. Hence
-- 8^k · 2^m divides ∏ (1 + p), where k + m = |S| counts the two classes, i.e. 2^(2k + |S|) does.
-- By the balance ∏ (1 + p) divides 2^(a+1) · (c · ∏ p), whose odd part c · ∏ p is coprime to 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2.H2 := by
  intro c a S hc ha hS hbal
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    refine (hS s hs).1.odd_of_ne_two ?_
    rintro rfl
    exact (hS 2 hs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hk := Finset.card_filter_add_card_filter_not (s := S) (fun p => p % 8 = 7)
  have hdvd : 8 ^ (S.filter (fun p => p % 8 = 7)).card *
      2 ^ (S.filter (fun p => ¬ p % 8 = 7)).card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p % 8 = 7), ← Finset.prod_const,
      ← Finset.prod_const]
    apply mul_dvd_mul
    · apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨(1 + p) / 8, by omega⟩
    · apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨k, hk⟩ := hodd p hp.1
      exact ⟨k + 1, by omega⟩
  have e8 : 8 ^ (S.filter (fun p => p % 8 = 7)).card *
      2 ^ (S.filter (fun p => ¬ p % 8 = 7)).card =
      2 ^ (2 * (S.filter (fun p => p % 8 = 7)).card + S.card) := by
    rw [← hk]
    generalize (S.filter (fun p => p % 8 = 7)).card = x
    generalize (S.filter (fun p => ¬ p % 8 = 7)).card = y
    rw [show 2 * x + (x + y) = 3 * x + y by ring, pow_add, pow_mul]
    norm_num
  rw [e8] at hdvd
  have hPodd : Odd (∏ s ∈ S, s) :=
    Finset.prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) odd_one hodd
  have hdiv : 2 ^ (2 * (S.filter (fun p => p % 8 = 7)).card + S.card) ∣
      2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have h := hdvd.trans (dvd_mul_left (∏ p ∈ S, (1 + p))
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    rw [hbal] at h
    have e : 2 * (2 ^ a * c) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by ring
    rwa [e] at h
  have hcop : Nat.Coprime (2 ^ (2 * (S.filter (fun p => p % 8 = 7)).card + S.card))
      (c * ∏ s ∈ S, s) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (hc.mul hPodd))
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right hdiv)
