import OMAReductions.R_Erdos242_erdos_242_R2

/-!
Step H1 of the reduction Erdos242.erdos_242.R2: the classical case n % 24 ≠ 1 of Erdős–Straus.
Credit: @bigdegenenergy

Identities used:
* n = 2m (m ≥ 2):    4/n = 1/m + 1/(m+1) + 1/(m(m+1))
* n = 3k:            4/n = 1/k + 1/(4k) + 1/(12k)
* n = 3k+2:          4/n = 1/(k+1) + 1/n + 1/((k+1)n)
* n = 4k+3, N = n(k+1): 4/n = 1/(k+1) + 1/(N+1) + 1/(N(N+1))
* n = 8k+5:          4/n = 1/(2k+2) + 1/(n(k+1)) + 1/(2n(k+1))
-/

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R2.H1 := by
  intro n hn h24
  by_cases h2 : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hm : 2 ≤ m := by omega
    refine ⟨m, m + 1, m * (m + 1), by omega, by omega, by nlinarith, ?_⟩
    have : (m : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  by_cases h3 : n % 3 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have hk : 1 ≤ k := by omega
    refine ⟨k, 4 * k, 12 * k, hk, by omega, by omega, ?_⟩
    have : (k : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  by_cases h3' : n % 3 = 2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    refine ⟨k + 1, 3 * k + 2, (k + 1) * (3 * k + 2), by omega, by omega, by nlinarith, ?_⟩
    push_cast
    field_simp
    ring
  by_cases h4 : n % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    refine ⟨k + 1, (4 * k + 3) * (k + 1) + 1, ((4 * k + 3) * (k + 1)) * ((4 * k + 3) * (k + 1) + 1),
      by omega, by nlinarith, ?_, ?_⟩
    · have hN : 2 ≤ (4 * k + 3) * (k + 1) := by nlinarith
      generalize (4 * k + 3) * (k + 1) = N at hN ⊢
      nlinarith
    push_cast
    field_simp
    ring
  by_cases h8 : n % 8 = 5
  · obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 5 := ⟨n / 8, by omega⟩
    refine ⟨2 * k + 2, (8 * k + 5) * (k + 1), 2 * ((8 * k + 5) * (k + 1)),
      by omega, by nlinarith, by nlinarith, ?_⟩
    push_cast
    field_simp
    ring
  exfalso
  omega
