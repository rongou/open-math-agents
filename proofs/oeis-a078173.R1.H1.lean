import OMAReductions.R_oeis_a078173_R1

-- Step oeis-a078173.R1.H1: hypothesis H1 of reduction oeis-a078173.R1

open OMA.S_oeis_a078173

theorem OMA.solution : OMA.R_oeis_a078173_R1.H1 := by
  intro n hn
  refine ⟨⟨1, n + 1, by omega, by omega, by nlinarith, by ring⟩, ?_⟩
  rintro t ⟨r, s, hr, hrs, hst, h⟩
  have h1 : n < r * s := by
    by_contra hc
    push Not at hc
    nlinarith [Nat.mul_le_mul_right t hc]
  obtain ⟨d, hd⟩ : ∃ d, r * s = n + d + 1 := ⟨r * s - n - 1, by omega⟩
  have h2 : r + s ≤ r * s + 1 := by nlinarith
  have h3 : t * (d + 1) = n * (r + s) := by nlinarith
  by_contra hc
  push Not at hc
  have h4 : (n * (n + 2) + 1) * (d + 1) ≤ t * (d + 1) := Nat.mul_le_mul_right (d + 1) hc
  have h5 : n * (r + s) ≤ n * (n + d + 2) := Nat.mul_le_mul_left n (by omega)
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * n * d)]

