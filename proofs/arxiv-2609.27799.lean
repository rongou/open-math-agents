import OMAStatements.S_arxiv_2609_27799

open OMA.S_arxiv_2609_27799

lemma OMA.combination_coordinates_2609_27799 (a b c d e : ℤ) :
    combination a b c d e = (-b - c + d + e, a + b - c - d, b + 3 * c + d) := by
  simp [combination, q₁, q₂, q₃, q₄, q₅]
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    simp only [OMA.combination_coordinates_2609_27799, Prod.mk.injEq]
    omega
  · rfl
  · rfl
  · intro a b c d e
    simp only [OMA.combination_coordinates_2609_27799, Prod.mk_eq_zero]
    constructor
    · rintro ⟨hx, hy, hz⟩
      refine ⟨(c, c + d), ?_, ?_⟩
      · dsimp
        omega
      · rintro coeff ⟨_, _, hc, hd, _⟩
        apply Prod.ext hc.symm
        change coeff.2 = c + d
        omega
    · rintro ⟨coeff, ⟨ha, hb, hc, hd, he⟩, _⟩
      rw [ha, hb, hc, hd, he]
      omega
