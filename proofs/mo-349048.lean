import OMAStatements.S_mo_349048

open OMA.S_mo_349048

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := by
  exact Real.sq_sqrt (by norm_num)

private lemma tri_pairwise_dist (i j : Fin 3) (hij : i ≠ j) :
    distSq3 (triCenter i) (triCenter j) = 4 := by
  fin_cases i <;> fin_cases j <;> simp_all [triCenter, distSq3]
  all_goals nlinarith [sq_sqrt_three]

private lemma cauchy_schwarz_3 (x0 x1 x2 y0 y1 y2 : ℝ) :
    (x0 * y0 + x1 * y1 + x2 * y2) ^ 2 ≤
      (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
  have h : (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) -
      (x0 * y0 + x1 * y1 + x2 * y2) ^ 2 =
      (x0 * y1 - x1 * y0) ^ 2 + (x0 * y2 - x2 * y0) ^ 2 + (x1 * y2 - x2 * y1) ^ 2 := by
    ring
  nlinarith [sq_nonneg (x0 * y1 - x1 * y0),
             sq_nonneg (x0 * y2 - x2 * y0),
             sq_nonneg (x1 * y2 - x2 * y1)]

private lemma distSq3_step (p r q : Fin 3 → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpr : distSq3 p r ≤ a ^ 2) (hrq : distSq3 r q ≤ b ^ 2) :
    distSq3 p q ≤ (a + b) ^ 2 := by
  unfold distSq3 at *
  set x0 := p 0 - r 0
  set x1 := p 1 - r 1
  set x2 := p 2 - r 2
  set y0 := r 0 - q 0
  set y1 := r 1 - q 1
  set y2 := r 2 - q 2
  have hsum : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 =
      (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + 2 * (x0 * y0 + x1 * y1 + x2 * y2) +
      (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
    simp only [x0, x1, x2, y0, y1, y2]
    ring
  rw [hsum]
  have hcs := cauchy_schwarz_3 x0 x1 x2 y0 y1 y2
  have hx0 : 0 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by positivity
  have hy0 : 0 ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 := by positivity
  have hprod : (x0 * y0 + x1 * y1 + x2 * y2) ^ 2 ≤ (a * b) ^ 2 := by
    calc (x0 * y0 + x1 * y1 + x2 * y2) ^ 2
        ≤ (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := hcs
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hpr hrq hy0 (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  have hdot : x0 * y0 + x1 * y1 + x2 * y2 ≤ a * b := by
    nlinarith [mul_nonneg ha hb]
  nlinarith

private lemma distSq3_symm (p q : Fin 3 → ℝ) : distSq3 p q = distSq3 q p := by
  unfold distSq3
  ring

private lemma tri_diam_le (p : Fin 3 → ℝ) (hp : p ∈ triBalls)
    (q : Fin 3 → ℝ) (hq : q ∈ triBalls) :
    distSq3 p q ≤ 16 := by
  simp only [triBalls, Set.mem_iUnion, unitBall] at hp hq
  rcases hp with ⟨i, hi⟩
  rcases hq with ⟨j, hj⟩
  have hcij : distSq3 (triCenter i) (triCenter j) ≤ (2 : ℝ) ^ 2 := by
    by_cases hij : i = j
    · subst hij
      simp [distSq3]
    · rw [tri_pairwise_dist i j hij]
      norm_num
  have hpcj : distSq3 p (triCenter j) ≤ (1 + 2 : ℝ) ^ 2 :=
    distSq3_step p (triCenter i) (triCenter j) (by norm_num) (by norm_num)
      (by simpa using hi) hcij
  have hjq : distSq3 (triCenter j) q ≤ (1 : ℝ) ^ 2 := by
    rw [distSq3_symm]
    simpa using hj
  have hres := distSq3_step p (triCenter j) q (by norm_num) (by norm_num) hpcj hjq
  linarith

private lemma lin_wrap_lower_bound (s : ℝ) (h : WrapsBySquare s linBalls) :
    18 ≤ s ^ 2 := by
  rcases h with ⟨hs, f, hlip, hcov⟩
  let pL : Fin 3 → ℝ := ![-3, 0, 0]
  let pR : Fin 3 → ℝ := ![3, 0, 0]
  have hpL : pL ∈ linBalls := by
    simp only [linBalls, Set.mem_iUnion, unitBall]
    refine ⟨⟨0, by decide⟩, ?_⟩
    simp [pL, linCenter, distSq3]
    norm_num
  have hpR : pR ∈ linBalls := by
    simp only [linBalls, Set.mem_iUnion, unitBall]
    refine ⟨⟨2, by decide⟩, ?_⟩
    simp [pR, linCenter, distSq3]
    norm_num
  rcases hcov pL hpL with ⟨u, hu, hfu⟩
  rcases hcov pR hpR with ⟨v, hv, hfv⟩
  have hd : distSq3 (f u) (f v) ≤ distSq2 u v := hlip u v hu hv
  rw [hfu, hfv] at hd
  have h36 : distSq3 pL pR = 36 := by
    simp [pL, pR, distSq3]
    norm_num
  have hsq : distSq2 u v ≤ 2 * s ^ 2 := by
    unfold distSq2
    have hu0 := hu 0
    have hu1 := hu 1
    have hv0 := hv 0
    have hv1 := hv 1
    nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  linarith

private lemma area_comparison :
    10 * Real.pi + 2 * Real.sqrt 3 < 12 * Real.pi := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_349048.main := by
  exact ⟨tri_pairwise_dist, tri_diam_le, lin_wrap_lower_bound, area_comparison⟩
