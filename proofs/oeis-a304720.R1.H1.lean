import OMAReductions.R_oeis_a304720_R1

-- Step oeis-a304720.R1.H1: hypothesis H1 of reduction oeis-a304720.R1
-- Credit: @MMace31
-- H1 := ∀ n ≤ 300, 1 < n → ∃ k, 4 ^ k - k < n ∧ Squarefree (n - (4 ^ k - k))
-- For every 1 < n ≤ 300 some k ≤ 3 works (checked numerically); the kernel checks it with a Bool
-- squarefree test, proved sound by sqfB_spec.

namespace OMA.A304720H1

/-- No square of an integer d ≥ 2 divides m, and m > 0. -/
def sqfB (m : ℕ) : Bool :=
  0 < m && (List.range (m + 1)).all (fun d => d < 2 || m % (d * d) != 0)

theorem sqfB_spec {m : ℕ} (h : sqfB m = true) : Squarefree m := by
  simp only [sqfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  intro x hx
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · interval_cases x
    · rw [zero_mul, Nat.zero_dvd] at hx
      omega
    · exact isUnit_one
  · exfalso
    have hle : x * x ≤ m := Nat.le_of_dvd h.1 hx
    have hxm : x < m + 1 := by nlinarith
    rcases h.2 x hxm with h0 | h0
    · omega
    · exact h0 (Nat.mod_eq_zero_of_dvd hx)

theorem witnesses : ∀ n, n < 301 → 1 < n →
    ∃ k, k < 4 ∧ 4 ^ k - k < n ∧ sqfB (n - (4 ^ k - k)) = true := by
  decide +kernel

end OMA.A304720H1

theorem OMA.solution : OMA.R_oeis_a304720_R1.H1 := by
  intro n hn h1
  obtain ⟨k, -, hk, hs⟩ := OMA.A304720H1.witnesses n (by omega) h1
  exact ⟨k, hk, OMA.A304720H1.sqfB_spec hs⟩
