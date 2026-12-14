import OMAStatements.S_arxiv_2201_02019

open OMA.S_arxiv_2201_02019

-- Lemmas 3 and 4 of arXiv:2201.02019 (exponent part). With d = (2 j2 - i2) - (2 j1 - i1) the
-- equality reads i1 - i2 = (2k+1) d; the bounds on i1, i2 force d = 0, or d = 1 in the even case.

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02019.main := by
  intro k hk
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6
    unfold p
    constructor
    · intro h
      have a1 : (j₁ : ℤ) ≤ k := by exact_mod_cast h2
      have a2 : (j₂ : ℤ) ≤ k := by exact_mod_cast h4
      have a3 : (i₁ : ℤ) ≤ 2 * j₁ := by exact_mod_cast h5
      have a4 : (i₂ : ℤ) ≤ 2 * j₂ := by exact_mod_cast h6
      have b1 : (0 : ℤ) ≤ i₁ := by positivity
      have b2 : (0 : ℤ) ≤ i₂ := by positivity
      set d : ℤ := (2 * (j₂ : ℤ) - i₂) - (2 * (j₁ : ℤ) - i₁) with hd
      have e : (i₁ : ℤ) - i₂ = (2 * (k : ℤ) + 1) * d := by rw [hd]; linarith
      have d0 : d = 0 := by
        rcases lt_trichotomy d 0 with hd0 | hd0 | hd0
        · nlinarith
        · exact hd0
        · nlinarith
      rw [d0] at e
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 h7
    unfold p
    constructor
    · intro h
      have a1 : (j₁ : ℤ) ≤ k + 1 := by exact_mod_cast h2
      have a2 : (j₂ : ℤ) ≤ k + 1 := by exact_mod_cast h4
      have a3 : (i₁ : ℤ) ≤ 2 * j₁ := by exact_mod_cast h5
      have a4 : (i₂ : ℤ) ≤ 2 * j₂ := by exact_mod_cast h6
      have a5 : (i₂ : ℤ) ≤ i₁ := by exact_mod_cast h7
      have b2 : (0 : ℤ) ≤ i₂ := by positivity
      set d : ℤ := (2 * (j₂ : ℤ) - i₂) - (2 * (j₁ : ℤ) - i₁) with hd
      have e : (i₁ : ℤ) - i₂ = (2 * (k : ℤ) + 1) * d := by rw [hd]; linarith
      have d0 : d = 0 ∨ d = 1 := by
        have : 0 ≤ d := by nlinarith
        have : d < 2 := by nlinarith
        omega
      rcases d0 with d0 | d0 <;> rw [d0] at e <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · rfl
      · push_cast; ring
      · push_cast; ring

