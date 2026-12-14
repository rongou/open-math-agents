import OMAStatements.S_mo_182268

open OMA.S_mo_182268

theorem OMA.solution : type_of% @OMA.S_mo_182268.main := by
  intro d a Q N K hQ hN hK hKQ
  dsimp only
  generalize hM : (N + 1) * Q = M
  have hMpos : 0 < M := by rw [← hM]; positivity
  have hNM : N < M := by rw [← hM]; nlinarith
  have hNQM : N * Q < M := by rw [← hM]; nlinarith
  have hT : 2 * K - 1 < Q := by omega
  constructor
  · rintro ⟨w, hw1, hwN, h⟩
    refine ⟨M + w, by omega, by omega, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      refine ⟨1, ?_⟩
      simp only [Fin.cons_zero]
      have h1 : Q * w ≤ Q * N := mul_le_mul_of_nonneg_left hwN hQ.le
      have h2 : 0 < Q * w := mul_pos hQ (by omega)
      have h3 : M + w ≤ (M + w) * (2 * K - 1) := by
        nlinarith
      rw [abs_lt]
      constructor <;> nlinarith
    | succ i =>
      obtain ⟨n, hn⟩ := h i
      refine ⟨(N + 1) * a i + n, ?_⟩
      simp only [Fin.cons_succ]
      have e : (M + w) * (2 * M * a i) - 2 * Q * M * ((N + 1) * a i + n)
          = 2 * M * (w * a i - Q * n) := by rw [← hM]; ring
      rw [e, abs_mul, abs_of_pos (by omega : (0:ℤ) < 2 * M)]
      have hy : |w * a i - Q * n| + 1 ≤ K := Int.lt_iff_add_one_le.mp hn
      have h4 : 2 * M * |w * a i - Q * n| ≤ 2 * M * (K - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by omega)
      have h5 : M * (2 * K - 1) ≤ (M + w) * (2 * K - 1) := by nlinarith
      nlinarith
  · rintro ⟨w', hw1, hwN, h⟩
    obtain ⟨n0, hn0⟩ := h 0
    simp only [Fin.cons_zero] at hn0
    rw [abs_lt] at hn0
    obtain ⟨hl, hr⟩ := hn0
    have h1 : 0 < w' - M * n0 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_left hc hQ.le
      nlinarith
    have h2 : 1 ≤ n0 := by
      by_contra hc
      push_neg at hc
      have hMn : M * n0 ≤ 0 := by nlinarith
      have := mul_lt_mul_of_pos_left hT (show 0 < w' by omega)
      have := mul_le_mul_of_nonneg_left hMn hQ.le
      nlinarith
    have h3 : n0 ≤ 1 := by
      by_contra hc
      push_neg at hc
      have : 2 * M ≤ M * n0 := by nlinarith
      linarith
    have hn0eq : n0 = 1 := by omega
    subst hn0eq
    refine ⟨w' - M, by omega, by omega, ?_⟩
    intro i
    obtain ⟨n, hn⟩ := h i.succ
    simp only [Fin.cons_succ] at hn
    refine ⟨n - (N + 1) * a i, ?_⟩
    have e : w' * (2 * M * a i) - 2 * Q * M * n
        = 2 * M * ((w' - M) * a i - Q * (n - (N + 1) * a i)) := by rw [← hM]; ring
    rw [e, abs_mul, abs_of_pos (by omega : (0:ℤ) < 2 * M)] at hn
    by_contra hc
    push_neg at hc
    have h4 := mul_le_mul_of_nonneg_left hc (by omega : (0:ℤ) ≤ 2 * M)
    have h5 : (w' - M) * (2 * K - 1) ≤ N * (2 * K - 1) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h6 : N * (2 * K - 1) ≤ N * Q := mul_le_mul_of_nonneg_left hT.le hN
    nlinarith
