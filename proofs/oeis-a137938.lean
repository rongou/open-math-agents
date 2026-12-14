import OMAStatements.S_oeis_a137938

open OMA.S_oeis_a137938

private lemma oppositeVertex (i : ℕ) (hi : i < 15) :
    vert 30 ⟨i + 15, by omega⟩ = -vert 30 ⟨i, by omega⟩ := by
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i + 15 : ℕ) : ℂ) / 30) =
    -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) / 30)
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((i : ℂ) + 15) / 30 =
    2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) / 30 + (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- The sorted quadruple uses opposite parallel sides, so the zero denominator
in the crossing formula gives the first vertex. -/
private lemma vertexInPts : vert 30 0 ∈ pts 30 := by
  classical
  simp only [pts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨((0, 1), (15, 16)), ?_, ?_⟩
  · change (0 : ℕ) < 1 ∧ (1 : ℕ) < 15 ∧ (15 : ℕ) < 16
    decide
  have h15 : vert 30 15 = -vert 30 0 := oppositeVertex 0 (by decide)
  have h16 : vert 30 16 = -vert 30 1 := oppositeVertex 1 (by decide)
  have hd : vert 30 15 - vert 30 16 = vert 30 1 - vert 30 0 := by
    rw [h15, h16]
    ring
  change chordMeet (vert 30 0) (vert 30 16) (vert 30 1) (vert 30 15) = vert 30 0
  have hz : ((vert 30 1 - vert 30 0) * star (vert 30 15 - vert 30 16)).im = 0 := by
    rw [hd, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  unfold chordMeet
  rw [hz, div_zero, neg_zero, Complex.ofReal_zero, zero_mul, add_zero]

private lemma eightDiagonals : 8 ≤ mult 30 (vert 30 0) := by
  let ds : Finset (Fin 30 × Fin 30) := (Finset.Icc (2 : Fin 30) 9).image (fun j => (0, j))
  have hcard : ds.card = 8 := by decide
  classical
  rw [← hcard]
  apply Finset.card_le_card
  intro d hd
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  have hj' := Finset.mem_Icc.mp hj
  change 2 ≤ j.val ∧ j.val ≤ 9 at hj'
  apply Finset.mem_filter.mpr
  refine ⟨by simp, ?_⟩
  unfold OnDiag
  refine ⟨?_, ?_, by simp⟩
  · change 0 + 1 < j.val
    omega
  · change ¬ (0 = 0 ∧ j.val + 1 = 30)
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a137938.main) := by
  rintro ⟨_, _, _, hbound⟩
  have hn : vert 30 0 ≠ 0 := Complex.exp_ne_zero _
  specialize hbound 1 (by decide)
  simp only [Nat.mul_one] at hbound
  have hb : mult 30 (vert 30 0) ≤ 7 := by
    apply hbound
    · with_reducible exact vertexInPts
    · exact hn
  have hge := eightDiagonals
  omega
