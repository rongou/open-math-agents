import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1

/-! Counting smooth windows by a distinguished prime factor. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R2

open Finset Nat
open scoped Classical

/-- Count a window once for each prime in the indicated band dividing the
last entry with smooth quotient. -/
def H1 : Prop :=
  ∀ M j s : ℕ, 0 < M → 2 ≤ s → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ T ≥ N,
    let y := nthRoot s T
    let n := fun t i : ℕ => M * (t + 1) - 1 - i
    let A := (range T).filter fun t => ∀ i ≤ j, ∀ p : ℕ,
      p.Prime → p ∣ n t i → p ≤ y
    c * T ≤ ((∑ t ∈ A, ((range (y+1)).filter fun q =>
      q.Prime ∧ nthRoot (2*s) T < q ∧ q ∣ n t (j+1) ∧
      0 < n t (j+1) ∧ ∀ p : ℕ, p.Prime → p ∣ n t (j+1) / q → p ≤ y).card : ℕ) : ℝ)

/-- A positive integer of size at most M times the scale has only boundedly
many distinct prime divisors above the indicated root. -/
def H2 : Prop :=
  ∀ M s : ℕ, 0 < M → 2 ≤ s → ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ, ∀ T ≥ N,
    ∀ n : ℕ, 0 < n → n ≤ M*T →
      ((range (nthRoot s T + 1)).filter fun q =>
        q.Prime ∧ nthRoot (2*s) T < q ∧ q ∣ n).card ≤ K

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1.H2 := by
  classical
  intro count bound M j s hM hs
  obtain ⟨c,hc,N,hN⟩ := count M j s hM hs
  obtain ⟨K,hK,B,hB⟩ := bound M s hM hs
  refine ⟨c / K, by positivity, max N B, fun T hT => ?_⟩
  let y := nthRoot s T
  let n := fun t i : ℕ => M * (t+1) - 1 - i
  let S := fun i => (range T).filter fun t => ∀ p : ℕ, p.Prime → p ∣ n t i → p ≤ y
  let A := (range T).filter fun t => ∀ i ≤ j, t ∈ S i
  let D := fun t => (range (y+1)).filter fun q =>
    q.Prime ∧ nthRoot (2*s) T < q ∧ q ∣ n t (j+1) ∧
    0 < n t (j+1) ∧ ∀ p : ℕ, p.Prime → p ∣ n t (j+1) / q → p ≤ y
  have hcount := hN T (by omega)
  have heq : ((range T).filter fun t => ∀ i ≤ j, ∀ p : ℕ,
      p.Prime → p ∣ n t i → p ≤ y) = A := by
    ext t
    simp only [A, S, mem_filter]
    exact ⟨fun ⟨ht,h⟩ => ⟨ht,fun i hi => ⟨ht,h i hi⟩⟩,
      fun ⟨ht,h⟩ => ⟨ht,fun i hi => (h i hi).2⟩⟩
  change c * T ≤ ((∑ t ∈ _, (D t).card : ℕ) : ℝ) at hcount
  rw [heq] at hcount
  have sumBound : ∑ t ∈ A, (D t).card ≤ (A ∩ S (j+1)).card * K := by
    calc
      _ ≤ ∑ t ∈ A, (if t ∈ S (j+1) then K else 0) := by
        apply sum_le_sum
        intro t ht
        have htR := (mem_filter.mp ht).1
        change t ∈ range T at htR
        by_cases hd : (D t).Nonempty
        · obtain ⟨q,hq⟩ := hd
          obtain ⟨hqR,hprime,_,hdiv,hpos,hquot⟩ := mem_filter.mp hq
          have hS : t ∈ S (j+1) := by
            refine mem_filter.mpr ⟨htR, fun p hp hpd => ?_⟩
            rw [← Nat.div_mul_cancel hdiv] at hpd
            rcases hp.dvd_mul.mp hpd with h | h
            · exact hquot p hp h
            · have := Nat.le_of_dvd hprime.pos h
              exact this.trans (Nat.le_of_lt_succ (mem_range.mp hqR))
          rw [if_pos hS]
          have hn : n t (j+1) ≤ M*T := by
            exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans
              (Nat.mul_le_mul_left M (mem_range.mp htR)))
          apply le_trans _ (hB T (by omega) _ hpos hn)
          apply card_le_card
          intro r hr
          obtain ⟨hrR,hrp,hrl,hrd,_⟩ := mem_filter.mp hr
          exact mem_filter.mpr ⟨hrR,hrp,hrl,hrd⟩
        · simp [Finset.not_nonempty_iff_eq_empty.mp hd]
      _ = _ := by simp [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have hdens := hcount.trans (Nat.cast_le.mpr sumBound)
  push_cast at hdens
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hdens' : c / K * T ≤ ((A ∩ S (j+1)).card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    exact hdens
  have hA : A.card ≤ T := (card_filter_le ..).trans_eq (card_range T)
  have hS : (S (j+1)).card ≤ T := (card_filter_le ..).trans_eq (card_range T)
  change c / K * (A.card : ℝ) * ((S (j+1)).card : ℝ) ≤ _
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hA) (by positivity))
    (Nat.cast_le.mpr hS) (by positivity) (by positivity)).trans
    (mul_le_mul_of_nonneg_right hdens' (Nat.cast_nonneg _))

end OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R2
