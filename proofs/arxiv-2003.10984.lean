import OMAStatements.S_arxiv_2003_10984

open OMA.S_arxiv_2003_10984

namespace OMA.P_arxiv_2003_10984

theorem key (n : ℕ) : ∀ X Y : ℤ, 0 ≤ X → 0 ≤ Y → Y < n → X^2 - 148*Y^2 = -3 → False := by
  induction n with
  | zero => intro X Y _ hY hYn _; push_cast at hYn; omega
  | succ n ih =>
    intro X Y hX hY hYn h
    have hY1 : 1 ≤ Y := by
      by_contra hc
      have : Y = 0 := by omega
      subst this
      nlinarith [sq_nonneg X]
    have h1 : 12*Y < X := by nlinarith
    have h2 : 3*X < 37*Y := by nlinarith
    apply ih |73*X - 888*Y| |73*Y - 6*X| (abs_nonneg _) (abs_nonneg _)
    · push_cast at hYn
      rw [abs_lt]; constructor <;> omega
    · rw [sq_abs, sq_abs]; linear_combination h

end OMA.P_arxiv_2003_10984

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10984.main := by
  refine ⟨?_, ⟨42, ?_, ?_, ?_⟩, ⟨42, ?_, ?_, ?_⟩, ⟨74, ?_, ?_, ?_⟩⟩
  · rintro d - ⟨n, a, -, h⟩
    exact ⟨-3*n^2, ⟨a^2*(3*n^2-3*n+1), by linear_combination (-(3*n^2-3*n+1)) * h⟩⟩
  · unfold admissible; norm_num
  · exact ⟨4, by norm_num⟩
  · rintro ⟨n, a, -, h⟩
    have : (6:ℤ) ∣ 2 := ⟨7*a^2-n^2-n, by linear_combination -h⟩
    omega
  · unfold admissible; norm_num
  · exact ⟨4, 1, by norm_num, by norm_num⟩
  · rintro ⟨n, a, -, h⟩
    have : (6:ℤ) ∣ 2 := ⟨7*a^2-n^2-n, by linear_combination -h⟩
    omega
  · unfold admissible; norm_num
  · exact ⟨3, 1, by norm_num, by norm_num⟩
  · rintro ⟨n, a, -, h⟩
    have ha := Int.abs_eq_natAbs a
    exact OMA.P_arxiv_2003_10984.key (a.natAbs + 1) |2*n+1| |a| (abs_nonneg _) (abs_nonneg _)
      (by push_cast; omega) (by rw [sq_abs, sq_abs]; linear_combination (-2) * h)
