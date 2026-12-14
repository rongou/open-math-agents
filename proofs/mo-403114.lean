import OMAStatements.S_mo_403114

-- Problem: mo-403114 (statement written in this run, statements/mo-403114.lean)
-- Credit: @julianibarz

open Filter Topology
open scoped ContDiff

private noncomputable def coneBump (z : ℝ × ℝ) : ℝ :=
  expNegInvGlue ((2 * z.1 - z.2) * (2 * z.2 - z.1))

private lemma coneBump_smooth : ContDiff ℝ ∞ coneBump := by
  unfold coneBump
  apply expNegInvGlue.contDiff.comp
  fun_prop

private lemma coneBump_diag {x : ℝ} (hx : 0 < x) : coneBump (x, x) ≠ 0 := by
  apply ne_of_gt
  apply expNegInvGlue.pos_of_pos
  exact mul_pos (by linarith) (by linarith)

private lemma coneBump_off {x y : ℝ} (hx : 0 < x) (h : 2 * y ≤ x) :
    coneBump (x, y) = 0 ∧ coneBump (y, x) = 0 := by
  have hp : 0 ≤ 2 * x - y := by linarith
  have hn : 2 * y - x ≤ 0 := sub_nonpos.mpr h
  exact ⟨expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp hn),
    expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hn hp)⟩

-- An invertible diagonal product forces the inner dimension to be large enough.
private lemma diagonal_size_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ)
    (hw : ∀ i, w i ≠ 0) (hAB : A * B = Matrix.diagonal w) : m ≤ n := by
  have hB : Function.Injective B.mulVecLin := by
    intro u v h
    have h' : (A * B).mulVec u = (A * B).mulVec v := by
      simp only [Matrix.mulVecLin_apply] at h
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
    rw [hAB] at h'
    funext i
    exact mul_left_cancel₀ (hw i) (by
      simpa only [Matrix.mulVec_diagonal] using congrFun h' i)
  simpa using LinearMap.finrank_le_finrank_of_injective hB

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403114.main) := by
  classical
  intro h
  obtain ⟨p, q, a, b, c, d, _, _, hc, hd, h0, heq⟩ := h coneBump coneBump_smooth
  let D : ℝ × ℝ → ℝ := fun z => ∑ i, c i z.1 * d i z.2
  have hD : Continuous D := by
    unfold D
    fun_prop (disch := aesop (add safe ContDiff.continuous))
  have hnear : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ),
      coneBump z * D z = ∑ i, a i z.1 * b i z.2 ∧ D z ≠ 0 :=
    heq.and (hD.continuousAt.eventually_ne h0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  -- Halving the coordinates makes every off-diagonal sample vanish.
  let x (i : Fin (p + 1)) : ℝ := (r / 2) * (1 / 2 : ℝ) ^ i.val
  have hx (i) : 0 < x i := by
    dsimp [x]
    positivity
  have hxlt (i) : x i < r := by
    have hb : (1 / 2 : ℝ) ^ i.val ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    calc
      x i ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ < r := by linarith
  have hstep {i j : Fin (p + 1)} (hij : i < j) : 2 * x j ≤ x i := by
    have hij' : i.val + 1 ≤ j.val := hij
    have hp : (1 / 2 : ℝ) ^ j.val ≤ (1 / 2 : ℝ) ^ (i.val + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij'
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ r / 2 by positivity)
    rw [pow_succ] at hh
    dsimp [x]
    linarith
  have hgrid (i j : Fin (p + 1)) :
      coneBump (x i, x j) * D (x i, x j) = ∑ k, a k (x i) * b k (x j) ∧
        D (x i, x j) ≠ 0 := by
    apply hball
    change dist (x i, x j) ((0, 0) : ℝ × ℝ) < r
    simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos (hx i), abs_of_pos (hx j)] using
      (max_lt (hxlt i) (hxlt j))
  let A : Matrix (Fin (p + 1)) (Fin p) ℝ := Matrix.of fun i k => a k (x i)
  let B : Matrix (Fin p) (Fin (p + 1)) ℝ := Matrix.of fun k j => b k (x j)
  let w (i : Fin (p + 1)) := coneBump (x i, x i) * D (x i, x i)
  have hAB : A * B = Matrix.diagonal w := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, A, B, ← (hgrid i j).1]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Matrix.diagonal_apply_ne w hij.ne,
        (coneBump_off (hx i) (hstep hij)).1, zero_mul]
    · exact (Matrix.diagonal_apply_eq w i).symm
    · rw [Matrix.diagonal_apply_ne w hji.ne.symm,
        (coneBump_off (hx j) (hstep hji)).2, zero_mul]
  have hsize := diagonal_size_le A B w
    (fun i => mul_ne_zero (coneBump_diag (hx i)) (hgrid i i).2) hAB
  omega
