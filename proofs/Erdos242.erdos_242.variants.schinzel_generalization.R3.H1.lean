import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R3

/-!
Step H1 of the reduction of Schinzel's generalisation of Erdős 242: the cases `a ∈ {1, 2, 3}`.
Credit: @bigdegenenergy.

Identities used (n ≥ 3):
* `1/n = 1/(2n) + 1/(3n) + 1/(6n)`
* `2/n = 1/n + 1/(n+1) + 1/(n(n+1))`
* `3/(2k) = 1/k + 1/(2k+1) + 1/(2k(2k+1))`
* `3/(2k+1) = 1/(k+1) + 1/(2k+1) + 1/((2k+1)(k+1))`
-/

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3.H1 := by
  intro a ha ha3
  rw [Filter.eventually_atTop]
  refine ⟨3, fun n hn => ?_⟩
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  interval_cases a
  · refine ⟨2 * n, 3 * n, 6 * n, by omega, by omega, by omega, ?_⟩
    push_cast
    field_simp
    ring
  · refine ⟨n, n + 1, n * (n + 1), by omega, by omega, by nlinarith, ?_⟩
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · refine ⟨k, 2 * k + 1, 2 * k * (2 * k + 1), by omega, by omega, by nlinarith, ?_⟩
      have hk : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have h1 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · refine ⟨k + 1, 2 * k + 1, (2 * k + 1) * (k + 1), by omega, by omega, by nlinarith, ?_⟩
      have h1 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
