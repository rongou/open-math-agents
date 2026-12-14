import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2
-- Credit: @muhuuh
-- Each odd prime q of c contributes an even factor 1 + q^e to the first product, and each p ∈ S (an odd
-- prime) an even factor 1 + p to the second. So 2^(ω(c) + |S|) divides the left side of the balance,
-- which is 2^(a+1) times the odd number c · ∏ p.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2.H3 := by
  intro c a S hc ha hS hbal
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    refine (hS s hs).1.odd_of_ne_two ?_
    rintro rfl
    exact (hS 2 hs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hsub : c.primeFactors ⊆ (2 ^ a * c).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left c (2 ^ a)) (by positivity)
  have hU : 2 ^ c.primeFactors.card ∣
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have hqo : Odd q := Odd.of_dvd_nat hc (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨k, hk⟩ := (hqo.pow : Odd (q ^ (2 ^ a * c).factorization q))
    exact ⟨k + 1, by omega⟩
  have hS2 : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro s hs
    obtain ⟨k, hk⟩ := hodd s hs
    exact ⟨k + 1, by omega⟩
  have hPodd : Odd (∏ s ∈ S, s) :=
    Finset.prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) odd_one hodd
  have hdiv : 2 ^ (c.primeFactors.card + S.card) ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have h := mul_dvd_mul hU hS2
    rw [hbal, ← pow_add] at h
    have e : 2 * (2 ^ a * c) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by ring
    rwa [e] at h
  have hcop : Nat.Coprime (2 ^ (c.primeFactors.card + S.card)) (c * ∏ s ∈ S, s) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (hc.mul hPodd))
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right hdiv)
