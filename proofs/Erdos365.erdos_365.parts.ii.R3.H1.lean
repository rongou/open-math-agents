import OMAReductions.R_Erdos365_erdos_365_parts_ii_R3

-- Step Erdos365.erdos_365.parts.ii.R3.H1: hypothesis H1 of reduction Erdos365.erdos_365.parts.ii.R3
-- Credit: @lennyRug
-- H1 := ∀ n m : ℕ, 0 < n → n < m → m ≤ 5*n → ∀ z : ℕ, n*(n+1)*m*(m+1) ≠ z^2

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R3.H1 := by
  intro n m hn hnm hm z hz
  -- With A = 2nm+n+m we have 4 n(n+1)m(m+1) = A^2 - (m-n)^2, strictly between (A-1)^2 and A^2.
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hnm' : (n : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hnm
  have hm' : (m : ℤ) ≤ 5 * (n : ℤ) := by exact_mod_cast hm
  have hz' : (n : ℤ) * (n + 1) * m * (m + 1) = (z : ℤ) ^ 2 := by exact_mod_cast hz
  have hz0 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg z
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (m : ℤ) - n := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = 2 * (n : ℤ) * m + n + m := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by rw [hd]; linarith
  have hd4 : d ≤ 4 * (n : ℤ) := by rw [hd]; linarith
  have hnmpos : (n : ℤ) + 1 ≤ (n : ℤ) * m := by nlinarith
  have hA1 : 2 ≤ A := by rw [hA]; nlinarith
  have key : (2 * (z : ℤ)) ^ 2 = A ^ 2 - d ^ 2 := by
    rw [hA, hd]; linear_combination (-4 : ℤ) * hz'
  -- d^2 < 2A - 1
  have hgap : d ^ 2 < 2 * A - 1 := by
    have h1 : d ^ 2 ≤ 4 * (n : ℤ) * d := by nlinarith
    have h2 : 4 * (n : ℤ) * d = 4 * (n : ℤ) * m - 4 * (n : ℤ) * n := by rw [hd]; ring
    have h3 : 2 * A - 1 = 4 * (n : ℤ) * m + 2 * n + 2 * m - 1 := by rw [hA]; ring
    nlinarith
  have hlt : 2 * (z : ℤ) < A := by nlinarith
  have hgt : A - 1 < 2 * (z : ℤ) := by nlinarith
  omega
