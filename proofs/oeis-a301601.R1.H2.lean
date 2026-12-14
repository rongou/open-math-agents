import OMAReductions.R_oeis_a301601_R1

theorem OMA.a301601_mk {k : ℕ} (a b c d e f g h i j l : ℕ)
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧ 0 < i ∧
      0 < j ∧ 0 < l)
    (hs : a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 + g ^ 6 + h ^ 6 + i ^ 6 + j ^ 6 +
      l ^ 6 = k ^ 6) :
    OMA.S_oeis_a301601.IsTerm k := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hl⟩ := hpos
  refine ⟨![a, b, c, d, e, f, g, h, i, j, l], ?_, ?_⟩
  · intro t
    fin_cases t <;> first
      | assumption
      | simp [ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hl]
  · rw [← hs]
    first
      | (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
          Matrix.cons_val_succ]; ring1)
      | (simp [Fin.sum_univ_succ]; ring1)
      | (simp [Fin.sum_univ_succ, add_assoc])

theorem OMA.solution : OMA.R_oeis_a301601_R1.H2 := by
  intro k h1 h2
  interval_cases k
  · exact OMA.a301601_mk 35 25 20 17 12 12 7 7 5 5 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 35 26 25 23 15 13 13 13 8 7 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 35 30 25 20 19 19 17 14 13 13 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 35 29 28 26 25 19 11 11 7 3 3 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 35 34 25 23 23 23 17 8 7 7 6 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 35 34 29 29 21 19 17 16 11 11 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 39 31 31 23 17 14 14 13 12 7 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 42 28 22 22 22 14 11 10 2 2 2 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 41 32 31 27 19 19 17 17 14 14 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 44 26 25 25 23 21 15 13 7 7 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 44 35 25 19 19 17 14 13 13 7 6 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 43 39 28 26 23 7 7 5 5 1 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 46 35 31 15 14 14 11 11 9 1 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 41 35 35 35 35 31 29 25 15 8 2 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 49 31 26 26 23 21 17 16 11 11 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 49 38 25 25 25 15 7 7 5 3 2 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 49 41 31 24 20 17 14 13 7 1 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 51 35 35 29 23 19 19 19 14 5 2 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 53 35 29 21 21 17 11 5 4 2 2 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 51 37 37 35 35 32 23 19 14 5 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 53 37 35 35 35 28 22 9 8 5 5 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 56 34 32 30 20 18 14 10 10 8 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 57 35 35 20 17 14 5 5 5 2 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 53 47 41 37 35 19 16 15 14 7 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 59 38 33 23 17 9 7 7 7 4 2 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 60 35 34 28 28 22 22 22 22 20 4 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 61 35 35 31 29 22 14 6 5 5 5 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 61 43 35 31 31 30 24 23 7 7 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 63 37 35 31 28 25 22 17 17 16 5 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 62 49 35 35 31 23 19 15 13 11 8 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 64 48 28 28 28 24 16 16 16 16 2 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 64 44 44 42 29 28 28 22 20 10 8 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 67 41 35 34 25 17 14 7 3 2 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 68 42 34 32 28 27 20 14 10 10 8 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 68 50 35 33 16 13 13 7 7 7 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 70 46 28 25 22 20 20 14 10 10 6 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 71 42 41 31 21 10 8 7 1 1 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 71 50 37 37 35 27 25 14 7 5 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 71 55 39 35 35 28 26 25 23 19 8 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 73 53 37 35 19 17 12 10 9 7 7 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 75 47 35 35 22 20 20 17 7 5 5 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 76 50 19 16 14 14 14 14 12 8 8 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 77 49 33 31 26 26 21 17 17 13 8 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 77 56 35 34 27 17 17 11 11 11 5 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 78 53 46 37 35 31 14 13 11 7 1 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 80 50 36 34 28 24 22 22 17 14 14 (by norm_num) (by norm_num)
  · exact OMA.a301601_mk 80 55 49 25 19 17 17 10 7 7 6 (by norm_num) (by norm_num)
