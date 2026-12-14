import OMAReductions.R_oeis_a202996_R1

-- Credit: @asher-lanzone

private def witnesses : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 73, 83, 89, 113, 149, 151, 173]

section

local instance (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem witnesses_cover : ∀ p : Fin 542, 17 ≤ p.val → p.val.Prime →
    ∃ q ∈ witnesses, q.Prime ∧ (p.val ^ 2 - q ^ 2 - 1).Prime ∧
      (p.val ^ 2 - q ^ 2 + 1).Prime := by
  decide +kernel

end

set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a202996_R1.H1 := by
  intro n hn hn'
  have h₇ : Nat.nth Nat.Prime 6 = 17 :=
    Nat.nth_count (by decide : Nat.Prime 17)
  have h₁₀₀ : Nat.nth Nat.Prime 99 = 541 :=
    Nat.nth_count (by decide : Nat.Prime 541)
  let p := Nat.nth Nat.Prime (n - 1)
  have hm := Nat.nth_monotone Nat.infinite_setOfPred_prime
  have hlo : 17 ≤ p := h₇ ▸ hm (show 6 ≤ n - 1 by omega)
  have hhi : p ≤ 541 := h₁₀₀ ▸ hm (show n - 1 ≤ 99 by omega)
  obtain ⟨q, _, hq⟩ := witnesses_cover ⟨p, by omega⟩ hlo
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)
  exact ⟨q, hq⟩
