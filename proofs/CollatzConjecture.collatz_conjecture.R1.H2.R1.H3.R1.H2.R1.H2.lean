import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1

/-! Check only the quotient and registered residue blocks, using the original
Collatz map. Earlier certified interval proof by @Twalways. -/

open CollatzConjecture

private def search (b : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < b)
  | k + 1, x => decide (x < b) || search b k (collatzStep x)

private lemma sound (b : ℕ) : ∀ k x, search b k x = true → ∃ i, collatzStep^[i] x < b
  | 0, _, h => ⟨0, of_decide_eq_true h⟩
  | k + 1, x, h => by
    simp only [search, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := sound b k (collatzStep x) h
      exact ⟨i + 1, hi⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro n hlo hhi hr
  have useCert {L : List ℕ} (hr : n % 1024 ∈ L)
      (h : (List.range' 0 98).all (fun q => L.all fun r =>
          let m := 1024 * q + r
          if 1000 ≤ m ∧ m < 100000 then search m 225 m else true) = true) :=
    List.all_eq_true.mp (List.all_eq_true.mp h (n / 1024) (List.mem_range'_1.mpr (by omega)))
      (n % 1024) hr
  have h := useCert hr (by decide +kernel)
  dsimp only at h
  rw [Nat.div_add_mod] at h
  exact sound _ _ _ (by simpa [hlo, hhi] using h)
