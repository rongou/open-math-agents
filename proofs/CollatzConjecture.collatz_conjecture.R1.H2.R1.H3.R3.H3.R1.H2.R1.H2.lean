import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H2
-- Credit: @Twalways

open CollatzConjecture

private def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem step_eq (n : ℕ) : ∃ i, collatzStep^[i] n = step n := by
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp [step, collatzStep, Nat.even_iff, h]
  · refine ⟨2, ?_⟩
    rw [show 2 = 1 + 1 by rfl, Function.iterate_succ_apply,
      Function.iterate_one]
    have he : (3 * n + 1) % 2 = 0 := by omega
    simp [step, collatzStep, Nat.even_iff, h, he]

private def drops (bound : ℕ) : ℕ → ℕ → Bool
  | 0, n => Nat.blt n bound
  | k + 1, n => Nat.blt n bound || drops bound k (step n)

private theorem drops_sound (bound : ℕ) :
    ∀ k n, drops bound k n = true → ∃ i, collatzStep^[i] n < bound
  | 0, _, h => ⟨0, Nat.blt_eq.mp h⟩
  | k + 1, n, h => by
    simp only [drops, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := drops_sound bound k (step n) h
      obtain ⟨j, hj⟩ := step_eq n
      exact ⟨i + j, by rwa [Function.iterate_add_apply, hj]⟩

private def test (q r : ℕ) : Bool :=
  let n := 1024 * q + r
  decide (n < 350000 ∨ 600000 ≤ n) || drops n 290 n

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem certificate : (List.range' 341 256).all
    (fun q => ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ).all (test q)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1.H2 := by
  intro n hlo hhi hrs _
  have hq : n / 1024 ∈ List.range' 341 256 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp certificate _ hq) _ hrs
  have outside : ¬ (n < 350000 ∨ 600000 ≤ n) := by omega
  exact drops_sound n 290 n (by simpa [test, Nat.div_add_mod, outside] using h)
