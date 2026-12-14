import OMAReductions.R_oeis_a076213_R1_H2_R1

-- Step oeis-a076213.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a076213.R1.H2.R1
-- Credit: @MatEE404
-- H2 := after a rise at step j+1, the next step rises iff R j - 1 was visited before time j,
-- and then R (j+2) = R i + 2 (j+2).
-- Proof: history n lists exactly R 0, ..., R n, and R j >= 1 for j >= 1 (0 is always visited).
-- After the rise R (j+1) = R j + j + 1, the candidate R (j+1) - (j+2) = R j - 1 is admissible
-- unless it equals some R i with i <= j+1; i = j and i = j+1 are impossible.

namespace OMA.A076213H2

open OMA.S_oeis_a076213

def R (n : ℕ) : ℕ := (history n).headD 0

lemma hist_cons (n : ℕ) : history (n + 1) = R (n + 1) :: history n := by
  simp only [R, history, List.headD_cons]

lemma R_succ (n : ℕ) : R (n + 1) =
    if n + 1 ≤ R n ∧ R n - (n + 1) ∉ history n then R n - (n + 1) else R n + (n + 1) := by
  unfold R
  simp only [history, List.headD_cons]

lemma R_zero : R 0 = 0 := by
  simp [R, history]

lemma mem_hist (n x : ℕ) : x ∈ history n ↔ ∃ i ≤ n, R i = x := by
  induction n with
  | zero =>
    simp only [history, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl
      exact ⟨0, le_rfl, R_zero⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 := by omega
      subst this
      exact R_zero
  | succ k ih =>
    rw [hist_cons, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨k + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (k + 1) with hlt | hge
      · exact Or.inr ⟨i, by omega, h⟩
      · have : i = k + 1 := by omega
        subst this
        exact Or.inl h.symm

lemma R_pos (n : ℕ) (hn : 0 < n) : 1 ≤ R n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [R_succ]
  split_ifs with h
  · by_contra h0
    have hz : R k - (k + 1) = 0 := by omega
    apply h.2
    rw [hz, mem_hist]
    exact ⟨0, by omega, R_zero⟩
  · omega

end OMA.A076213H2

open OMA.A076213H2 OMA.S_oeis_a076213 in
theorem OMA.solution : OMA.R_oeis_a076213_R1_H2_R1.H2 := by
  intro j hj hup
  change R j < R (j + 1) at hup
  change (R (j + 1) < R (j + 2) ↔ ∃ i < j, R i + 1 = R j) ∧
    ∀ i < j, R i + 1 = R j → R (j + 2) = R i + 2 * (j + 2)
  have hRj := R_pos j hj
  have hj1 : R (j + 1) = R j + (j + 1) := by
    have e := R_succ j
    split_ifs at e with h
    · omega
    · exact e
  have e2 := R_succ (j + 1)
  have e3 : R (j + 2) = R (j + 1 + 1) := rfl
  rw [hj1] at e2
  have hsub : R j + (j + 1) - (j + 1 + 1) = R j - 1 := by omega
  rw [hsub] at e2
  have hmem : R j - 1 ∈ history (j + 1) ↔ ∃ i < j, R i + 1 = R j := by
    rw [mem_hist]
    constructor
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i j with hlt | hge
      · exact ⟨i, hlt, by omega⟩
      · rcases Nat.eq_or_lt_of_le hge with h1 | h1
        · subst h1
          omega
        · have : i = j + 1 := by omega
          subst this
          omega
    · rintro ⟨i, hi, h⟩
      exact ⟨i, by omega, by omega⟩
  by_cases hex : ∃ i < j, R i + 1 = R j
  · have hc : ¬ (j + 1 + 1 ≤ R j + (j + 1) ∧ R j - 1 ∉ history (j + 1)) := by
      rintro ⟨_, hn⟩
      exact hn (hmem.mpr hex)
    rw [if_neg hc] at e2
    refine ⟨⟨fun _ => hex, fun _ => by omega⟩, ?_⟩
    intro i _ hi
    omega
  · have hc : j + 1 + 1 ≤ R j + (j + 1) ∧ R j - 1 ∉ history (j + 1) :=
      ⟨by omega, fun h => hex (hmem.mp h)⟩
    rw [if_pos hc] at e2
    refine ⟨⟨fun h => by omega, fun h => absurd h hex⟩, ?_⟩
    intro i hi h
    exact absurd ⟨i, hi, h⟩ hex
