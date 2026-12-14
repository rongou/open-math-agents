import OMAReductions.R_oeis_a354516_R1
import Mathlib

/-! For `m ≥ 2` the greatest prime factor of `m` is a prime dividing `m`; a prime is its own
greatest prime factor. Hence for `k > 0` the solutions of `m - gpf m = k` correspond bijectively
(via `m = k + p`) to the primes `p ∣ k` with `gpf (k + p) = p`, while for `k = 0` every prime
is a solution. -/

namespace A354516
open OMA.S_oeis_a354516

lemma gpf_spec {m : ℕ} (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  have hne : m.primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]; omega
  obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup m.primeFactors hne id
  have : gpf m = q := by unfold gpf; simpa using hqe
  rw [this]
  exact ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq⟩

lemma gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  unfold gpf
  rw [Nat.Prime.primeFactors hp]
  simp

theorem sol : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  by_cases hk : k = 0
  · subst hk
    simp only [if_true]
    have hinf : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
    have hsub : {p : ℕ | p.Prime} ⊆ {m : ℕ | 2 ≤ m ∧ m - gpf m = 0} := by
      intro p hp
      refine ⟨hp.two_le, ?_⟩
      simp [gpf_prime hp]
    exact (hinf.mono hsub).encard_eq
  · simp only [hk, if_false]
    have himg : {m : ℕ | 2 ≤ m ∧ m - gpf m = k} =
        (fun p => k + p) '' {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p} := by
      ext m
      constructor
      · rintro ⟨h2, hmk⟩
        obtain ⟨hp, hd⟩ := gpf_spec h2
        have hle := Nat.le_of_dvd (by omega) hd
        have hm : m = k + gpf m := by omega
        refine ⟨gpf m, ⟨hp, ?_, ?_⟩, hm.symm⟩
        · have : gpf m ∣ k + gpf m := hm ▸ hd
          exact (Nat.dvd_add_left (dvd_refl _)).mp this
        · rw [← hm]
      · rintro ⟨p, ⟨hp, hd, hg⟩, rfl⟩
        have := hp.two_le
        show 2 ≤ k + p ∧ k + p - gpf (k + p) = k
        refine ⟨by omega, ?_⟩
        rw [hg]; omega
    unfold OMA.S_oeis_a354516.numSol
    rw [himg]
    exact (add_right_injective k).injOn.encard_image

end A354516

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := A354516.sol
