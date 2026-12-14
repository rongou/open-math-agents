import OMAStatements.S_mo_327534

open OMA.S_mo_327534

theorem OMA.solution : type_of% @OMA.S_mo_327534.main := by
  intro x y hx0 hx1 hy0 hxy
  have hD : 0 < x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg x, sq_pos_of_pos hy0]
  have hE : 0 < (x - 1) ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (x - 1), sq_pos_of_pos hy0]
  have hF : 0 < x ^ 2 + y ^ 2 - x := by
    linarith
  have hb0 : 0 < x / (x ^ 2 + y ^ 2) := div_pos hx0 hD
  have hb1 : x / (x ^ 2 + y ^ 2) < 1 := (div_lt_one hD).2 hxy
  have hc0 : 0 < (1 - x) / ((x - 1) ^ 2 + y ^ 2) :=
    div_pos (sub_pos.mpr hx1) hE
  have hc1 : (1 - x) / ((x - 1) ^ 2 + y ^ 2) < 1 :=
    (div_lt_one hE).2 (by nlinarith)
  have ht1 : 0 < (1 - x) / ((x - 1) ^ 2 + y ^ 2) := hc0
  have ht3 : 0 < (x ^ 2 + y ^ 2 - x) /
      ((x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2)) :=
    div_pos hF (mul_pos hD hE)
  refine ⟨x, x / (x ^ 2 + y ^ 2), (1 - x) / ((x - 1) ^ 2 + y ^ 2),
    hx0, hx1, hb0, hb1, hc0, hc1, ?_⟩
  dsimp only
  refine ⟨(-(x ^ 2 + y ^ 2 - x), -y),
    (-(x ^ 2 + y ^ 2 - x), y),
    (y ^ 2 + x - x ^ 2, (1 - 2 * x) * y),
    (1 - x) / ((x - 1) ^ 2 + y ^ 2),
    x / (x ^ 2 + y ^ 2),
    (x ^ 2 + y ^ 2 - x) / ((x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2)),
    ht1, hb0, ht3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [travel]
    constructor <;> field_simp [hD.ne', hE.ne'] <;> ring
  · dsimp [travel]
    constructor <;> field_simp [hD.ne', hE.ne'] <;> ring
  · dsimp [travel]
    constructor <;> field_simp [hD.ne', hE.ne'] <;> ring
  · dsimp [bounce]
    constructor <;> ring
  · dsimp [bounce]
    constructor <;> ring
  · dsimp [bounce]
    constructor <;> ring
