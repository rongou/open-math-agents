import OMAStatements.S_mo_264550
import Mathlib


open OMA.S_mo_264550

/-- `h1 = 2X^2 + XY + 6Y^2`, discriminant `-47`. -/
def h1 : BQF := ⟨2, 1, 6⟩
/-- `h2 = 3X^2 + XY + 4Y^2`, discriminant `-47`. -/
def h2 : BQF := ⟨3, 1, 4⟩
/-- `u1 = x^2 + xy + 3y^2`. -/
def u1 : BQF := ⟨1, 1, 3⟩
/-- `v1 = 2x^2 + 2xy - y^2`. -/
def v1 : BQF := ⟨2, 2, -1⟩
/-- `u2 = 3x^2 + 3xy - y^2`. -/
def u2 : BQF := ⟨3, 3, -1⟩
/-- `v2 = -x^2 - xy - 2y^2`. -/
def v2 : BQF := ⟨-1, -1, -2⟩

/-- `h1` never takes the value `3`: `8 h1(x, y) = (4x + y)^2 + 47 y^2`. -/
lemma h1_ne_three (x y : ℤ) : h1.eval x y ≠ 3 := by
  intro h
  simp only [BQF.eval, h1] at h
  have key : (4 * x + y) ^ 2 + 47 * y ^ 2 = 24 := by nlinarith
  have hy : y = 0 := by
    by_contra hy
    have : 1 ≤ y ^ 2 := by
      have := pow_pos (abs_pos.mpr hy) 2
      rw [sq_abs] at this
      omega
    nlinarith [sq_nonneg (4 * x + y)]
  subst hy
  have : (4 * x) ^ 2 = 24 := by nlinarith
  have hx : x ^ 2 * 16 = 24 := by nlinarith
  omega


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264550.main) := by
  intro h
  have hd : h1.disc = h2.disc := by
    simp [BQF.disc, h1, h2]
  have hF : GL2Equiv (compose h1 u1 v1)
      (compose h2 u2 v2) := by
    refine ⟨1, 0, 0, 1, Or.inl (by norm_num), ?_⟩
    intro x y
    simp only [compose, BQF.eval, h1, h2, u1,
      v1, u2, v2]
    ring
  obtain ⟨t1, t2, t3, t4, -, hT⟩ := h h1 h2 u1 v1 u2 v2 hd hF
    (by simp [Proportional, u1, v1])
    (by simp [Proportional, u1, u2])
    (by simp [Proportional, u1, v2])
    (by simp [Proportional, v1, u2])
    (by simp [Proportional, v1, v2])
    (by simp [Proportional, u2, v2])
  have h10 := hT 1 0
  have : h2.eval 1 0 = 3 := by simp [BQF.eval, h2]
  exact h1_ne_three _ _ (h10.trans this)

