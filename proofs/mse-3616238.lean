import OMAStatements.S_mse_3616238
import Mathlib

open OMA.S_mse_3616238

theorem OMA.solution : type_of% @OMA.S_mse_3616238.main := by
  intro h N
  let b : Fin 2 → ℕ := ![0, 2]
  have hadm : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin 2, ¬ p ∣ 1 * n + b i := by
    intro p hp
    by_cases he : p = 3
    · subst p
      refine ⟨2, ?_⟩
      intro i
      fin_cases i <;> decide
    · refine ⟨1, ?_⟩
      intro i
      fin_cases i
      · simpa [b] using hp.not_dvd_one
      · change ¬ p ∣ 3
        intro hd
        exact he ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left hp.ne_one)
  obtain ⟨n, hn, hall⟩ := h 2 (fun _ => 1) b (by simp) hadm N
  exact ⟨n, hn, by simpa [b] using hall 0, by simpa [b] using hall 1⟩
