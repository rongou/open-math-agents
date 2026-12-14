import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2
import Mathlib

open MaximalPrimeGap

namespace OMA.Sol_mpg_r2
open OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2

theorem gaps_unbounded (M : ℕ) : ∃ n, M < primeGap n := by
  let B := (M + 2).factorial
  have hB : 0 < B := Nat.factorial_pos _
  have composite (q : ℕ) (hq₁ : B + 2 ≤ q) (hq₂ : q ≤ B + (M + 2)) :
      ¬ Nat.Prime q := by
    intro hq
    let d := q - B
    have hd₁ : 2 ≤ d := by dsimp [d]; omega
    have hd₂ : d ≤ M + 2 := by dsimp [d]; omega
    have hq' : B + d = q := by dsimp [d]; omega
    have hdiv : d ∣ q :=
      hq' ▸ dvd_add (Nat.dvd_factorial (by omega) hd₂) (dvd_refl d)
    rcases hq.eq_one_or_self_of_dvd d hdiv with hd | hd <;> omega
  have e : ∃ n, B + 2 ≤ Nat.nth Nat.Prime n :=
    ⟨_, Nat.le_nth_count Nat.infinite_setOfPred_prime _⟩
  have hmin := Nat.find_spec e
  cases hj : Nat.find e with
  | zero =>
      rw [hj, Nat.nth_prime_zero_eq_two] at hmin
      omega
  | succ n =>
      rw [hj] at hmin
      have hbefore : Nat.nth Nat.Prime n < B + 2 :=
        lt_of_not_ge (Nat.find_min e (by rw [hj]; omega))
      have hafter : B + (M + 2) < Nat.nth Nat.Prime (n + 1) :=
        lt_of_not_ge (fun h => composite _ hmin h (Nat.prime_nth_prime _))
      exact ⟨n, by unfold primeGap; omega⟩

theorem records_cofinal : H3 := by
  intro N
  let B := (Finset.range (N + 1)).sup primeGap
  have e : ∃ n, B < primeGap n := gaps_unbounded B
  have hmin := Nat.find_spec e
  refine ⟨Nat.find e, ?_, ?_⟩
  · by_contra! h
    have hmem : Nat.find e ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact hmin.not_ge (Finset.le_sup (f := primeGap) hmem)
  · intro m hm
    exact (le_of_not_gt (Nat.find_min e hm)).trans_lt hmin

end OMA.Sol_mpg_r2

theorem OMA.solution : OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2.H3 := OMA.Sol_mpg_r2.records_cofinal
