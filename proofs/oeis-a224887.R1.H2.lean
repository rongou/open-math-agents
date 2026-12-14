import OMAReductions.R_oeis_a224887_R1

-- Step oeis-a224887.R1.H2: hypothesis H2 of reduction oeis-a224887.R1
-- Credit: @MatEE404
-- H2 := the primes 2, 3, 61 divide q r + 1 for the next two primes q, r.
-- Proof: evaluate nextPrime at 2, 3, 5, 61, 67 (prime value, no prime in the gap) and compute
-- 3 * 5 + 1 = 16, 5 * 7 + 1 = 36, 67 * 71 + 1 = 4758 = 61 * 78.

namespace OMA.A224887Witness

open OMA.S_oeis_a224887

theorem nextPrime_eq {p q : ℕ} (hpq : p < q) (hq : q.Prime)
    (hgap : ∀ m, p < m → m < q → ¬ m.Prime) : nextPrime p = q := by
  have hne : ({q | p < q ∧ q.Prime} : Set ℕ).Nonempty := ⟨q, hpq, hq⟩
  have hmem := Nat.sInf_mem hne
  have hle : nextPrime p ≤ q := Nat.sInf_le ⟨hpq, hq⟩
  unfold nextPrime at hle ⊢
  rcases Nat.lt_or_ge (sInf {q | p < q ∧ q.Prime}) q with h | h
  · exact absurd hmem.2 (hgap _ hmem.1 h)
  · omega

theorem np2 : nextPrime 2 = 3 :=
  nextPrime_eq (by norm_num) (by norm_num) (fun m h1 h2 => by omega)

theorem np3 : nextPrime 3 = 5 :=
  nextPrime_eq (by norm_num) (by norm_num) (fun m h1 h2 => by
    interval_cases m; norm_num)

theorem np5 : nextPrime 5 = 7 :=
  nextPrime_eq (by norm_num) (by norm_num) (fun m h1 h2 => by
    interval_cases m; norm_num)

theorem np61 : nextPrime 61 = 67 :=
  nextPrime_eq (by norm_num) (by norm_num) (fun m h1 h2 => by
    interval_cases m <;> norm_num)

theorem np67 : nextPrime 67 = 71 :=
  nextPrime_eq (by norm_num) (by norm_num) (fun m h1 h2 => by
    interval_cases m <;> norm_num)

end OMA.A224887Witness

open OMA.A224887Witness in
theorem OMA.solution : OMA.R_oeis_a224887_R1.H2 := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    rw [np2, np3]
    norm_num
  · refine ⟨by norm_num, ?_⟩
    rw [np3, np5]
    norm_num
  · refine ⟨by norm_num, ?_⟩
    rw [np61, np67]
    norm_num
