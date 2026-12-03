import OMAStatements.S_oeis_a258903
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

namespace OMA.P_oeis_a258903

open OMA.S_oeis_a258903

private lemma dvd_term {M n d e : ℕ} (hM : 0 < M) (hn : 2 * M + 4 ≤ n)
    (hde : d * e = n) (hd : 2 ≤ d) (he : 2 ≤ e) : M ∣ term 2 3 n (d, e) := by
  have hsum : 2 * (d + e) ≤ n + 4 := by
    have : 0 ≤ ((d : ℤ) - 2) * ((e : ℤ) - 2) := mul_nonneg (by omega) (by omega)
    zify [← hde]; nlinarith
  set j := ((d + e) / M + 1) * M
  have hlt : d + e < j := by
    have := Nat.div_add_mod (d + e) M; have := Nat.mod_lt (d + e) hM
    dsimp [j]; rw [add_mul, one_mul, mul_comm]; omega
  have hjn : j ≤ n := by
    have := Nat.div_mul_le_self (d + e) M
    dsimp [j]; rw [add_mul, one_mul]; omega
  have h1 : d.factorial * e.factorial ∣ (d + e).factorial :=
    ⟨(d + e).choose d, by
      have := Nat.choose_mul_factorial_mul_factorial (show d ≤ d + e by omega)
      rw [Nat.add_sub_cancel_left] at this; linarith⟩
  have h2 : (d + e).factorial * M ∣ n.factorial := by
    have ha : (d + e).factorial ∣ (j - 1).factorial := Nat.factorial_dvd_factorial (by omega)
    have hj : (j - 1).factorial * j = j.factorial := by
      rw [mul_comm, Nat.mul_factorial_pred (by omega)]
    exact (mul_dvd_mul ha (dvd_mul_left M _)).trans (hj ▸ Nat.factorial_dvd_factorial hjn)
  have h3 : (d.factorial * e.factorial) * M ∣ n.factorial := (mul_dvd_mul_right h1 M).trans h2
  rw [term, Nat.mul_div_assoc _ (dvd_of_mul_right_dvd h3)]
  exact dvd_mul_of_dvd_right (Nat.dvd_div_of_mul_dvd h3) _

private lemma seq_modEq {M n : ℕ} (hM : 0 < M) (hn : 2 * M + 4 ≤ n) :
    seq 2 3 n ≡ 2 * 3 ^ n + 3 * 2 ^ n [MOD M] := by
  have hn0 : n ≠ 0 := by omega
  have h1n : (1, n) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul n, hn0⟩
  have hn1 : (n, 1) ∈ n.divisorsAntidiagonal.erase (1, n) :=
    Finset.mem_erase.mpr ⟨fun h => by have := congrArg Prod.fst h; dsimp at this; omega,
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn0⟩⟩
  have hsum : seq 2 3 n = 2 * 3 ^ n + 3 * 2 ^ n +
      ∑ de ∈ (n.divisorsAntidiagonal.erase (1, n)).erase (n, 1), term 2 3 n de := by
    rw [seq, if_neg hn0, ← Finset.add_sum_erase _ _ h1n, ← Finset.add_sum_erase _ _ hn1]
    have ht1 : term 2 3 n (1, n) = 2 * 3 ^ n := by
      simp [term, Nat.mul_div_cancel _ (Nat.factorial_pos n)]
    have ht2 : term 2 3 n (n, 1) = 3 * 2 ^ n := by
      simp [term, Nat.mul_div_cancel_left _ (Nat.factorial_pos n), mul_comm]
    rw [ht1, ht2, add_assoc]
  have hdvd : M ∣ ∑ de ∈ (n.divisorsAntidiagonal.erase (1, n)).erase (n, 1), term 2 3 n de :=
    Finset.dvd_sum fun de hde => by
      simp only [Finset.mem_erase, Nat.mem_divisorsAntidiagonal] at hde
      obtain ⟨hne1, hne2, hmul, _⟩ := hde
      have hd2 : 2 ≤ de.1 := by
        by_contra h
        rcases (show de.1 = 0 ∨ de.1 = 1 by omega) with h0 | h1
        · rw [h0, zero_mul] at hmul; omega
        · exact hne2 (Prod.ext h1 (by rwa [h1, one_mul] at hmul))
      have he2 : 2 ≤ de.2 := by
        by_contra h
        rcases (show de.2 = 0 ∨ de.2 = 1 by omega) with h0 | h1
        · rw [h0, mul_zero] at hmul; omega
        · exact hne1 (Prod.ext (by rwa [h1, mul_one] at hmul) h1)
      exact dvd_term hM hn hmul hd2 he2
  rw [hsum]
  simpa using (Nat.ModEq.refl (2 * 3 ^ n + 3 * 2 ^ n)).add (Nat.modEq_zero_iff_dvd.mpr hdvd)

private lemma pow_totient_modEq (b M n : ℕ) (hM : 0 < M) (hb : 0 < b) (hn : M ≤ n) :
    b ^ (n + M.totient) ≡ b ^ n [MOD M] := by
  have hle : b ^ n ≤ b ^ (n + M.totient) := Nat.pow_le_pow_right hb (by omega)
  symm; rw [Nat.modEq_iff_dvd' hle]
  set d := b ^ (n + M.totient) - b ^ n
  by_cases hd : d = 0
  · rw [hd]; exact dvd_zero M
  · rw [← Nat.factorization_le_iff_dvd hM.ne' hd]
    intro p
    by_cases hp : p ∈ M.primeFactors
    · have hprime := Nat.prime_of_mem_primeFactors hp
      have hpe := Nat.ordProj_dvd M p
      have he : M.factorization p ≤ n :=
        (Nat.lt_pow_self hprime.one_lt).le.trans ((Nat.le_of_dvd hM hpe).trans hn)
      have hmod : b ^ (n + M.totient) ≡ b ^ n [MOD p ^ M.factorization p] := by
        by_cases hpb : p ∣ b
        · exact (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow_of_dvd hpb _).trans
            (pow_dvd_pow b (by omega)))).trans
            (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow_of_dvd hpb _).trans
            (pow_dvd_pow b he))).symm
        · obtain ⟨q, hq⟩ := Nat.totient_dvd_of_dvd hpe
          have hphi : b ^ M.totient ≡ 1 [MOD p ^ M.factorization p] := by
            rw [hq, pow_mul]
            simpa using (Nat.ModEq.pow_totient
              ((hprime.coprime_iff_not_dvd.mpr hpb).symm.pow_right _)).pow q
          rw [pow_add]
          simpa using (Nat.ModEq.refl (b ^ n)).mul hphi
      exact (hprime.pow_dvd_iff_le_factorization hd).mp ((Nat.modEq_iff_dvd' hle).mp hmod.symm)
    · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]; exact Nat.zero_le _

end OMA.P_oeis_a258903

theorem OMA.solution : type_of% @OMA.S_oeis_a258903.main := fun M hM =>
  ⟨2 * M + 4, fun n hn =>
    (OMA.P_oeis_a258903.seq_modEq hM (by omega)).trans
      ((((OMA.P_oeis_a258903.pow_totient_modEq 3 M n hM (by decide) (by omega)).mul_left 2).add
        ((OMA.P_oeis_a258903.pow_totient_modEq 2 M n hM (by decide) (by omega)).mul_left 3)).trans
        (OMA.P_oeis_a258903.seq_modEq hM hn).symm)⟩
