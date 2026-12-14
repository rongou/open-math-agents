import OMAStatements.S_oeis_a182416
import Mathlib

open OMA.S_oeis_a182416

lemma F {π M a : ℕ} (hπ : π.Prime) (ha : a.Coprime π) (h : π - 1 ∣ M) : a ^ M ≡ 1 [MOD π] := by
  obtain ⟨c, rfl⟩ := h
  simpa [pow_mul] using (Nat.ModEq.pow_card_sub_one_eq_one hπ ha).pow c

lemma G {π M n a : ℕ} (hπ : π.Prime) (hc : n.Coprime π) (h : a ^ M ≡ 1 [MOD n])
    (ha : a.Coprime π) (hd : π - 1 ∣ M) : a ^ M ≡ 1 [MOD n * π] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨h, F hπ ha hd⟩

lemma A (k : ℕ) (hk : AllPrime k) : Carmichael (N k) := by
  obtain ⟨hp, hq, hr⟩ := hk
  have h : N k - 1 = 180*(5*k+1)*(3600*k^2+1532*k+163) := by
    have : N k = 180*(5*k+1)*(3600*k^2+1532*k+163) + 1 := by unfold N p q r; ring
    omega
  have : 0 < 180*(5*k+1)*(3600*k^2+1532*k+163) := by positivity
  refine ⟨by omega, Nat.not_prime_mul (by unfold p q; ring_nf; omega) (by unfold r; omega), fun a ha => ?_⟩
  rw [h]
  simp only [N, Nat.coprime_mul_iff_right] at ha
  exact G hr (Nat.coprime_mul_iff_left.2 ⟨(Nat.coprime_primes hp hr).2 (by unfold p r; omega),
    (Nat.coprime_primes hq hr).2 (by unfold q r; omega)⟩)
    (G hq ((Nat.coprime_primes hp hq).2 (by unfold p q; omega)) (F hp ha.1.1
      (⟨15*(3600*k^2+1532*k+163), by ring⟩ : 60*k+12 ∣ _)) ha.1.2
      (⟨5*(3600*k^2+1532*k+163), by ring⟩ : 180*k+36 ∣ _)) ha.2
    (⟨3*(3600*k^2+1532*k+163), by ring⟩ : 300*k+60 ∣ _)

lemma B : Carmichael (N 2) := by
  refine ⟨by norm_num [N, p, q, r], by norm_num [N, p, q, r], fun a ha => ?_⟩
  rw [show N 2 = 7 * 19 * 397 * 661 by rfl] at *
  simp only [Nat.coprime_mul_iff_right] at ha
  exact G (by norm_num) (by norm_num) (G (by norm_num) (by norm_num) (G (by norm_num) (by norm_num)
    (F (by norm_num) ha.1.1.1 (by norm_num)) ha.1.1.2 (by norm_num)) ha.1.2 (by norm_num)) ha.2 (by norm_num)

theorem OMA.solution : type_of% @OMA.S_oeis_a182416.main :=
  ⟨A, 2, B, fun h => absurd h.1 (by norm_num [p])⟩
