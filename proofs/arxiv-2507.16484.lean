import OMAStatements.S_arxiv_2507_16484

namespace OMA.S_arxiv_2507_16484

lemma rE (x : ℚ) : roundEven x = (let a := ⌊x⌋
  let r := x - a
  if r < 1/2 then a else if 1/2 < r then a+1 else if a % 2 = 0 then a else a+1) := by
  simp only [roundEven, Rat.floor_def']

lemma dO4 : diagonalOffset 4 = 3 := by
  simp only [diagonalOffset, List.foldl, rE]
  norm_num
lemma dO3 : diagonalOffset 3 = 2 := by
  simp only [diagonalOffset, List.foldl, rE]
  norm_num


lemma dv {a y B c : ℝ} (hc : 0 < c) (ha : c ≤ |a|) (h : |a*y| ≤ B) : |y| ≤ B/c := by
  rw [abs_mul] at h; rw [le_div_iff₀ hc]; nlinarith [abs_nonneg y]

lemma key (t l x0 x1 x2 x3 : ℝ) (ht0 : 0 < t) (ht : t ≤ 1/16384)
    (hn : x0^2 + x1^2 + x2^2 + x3^2 = 1)
    (e0 : 2 * (x1 + x2) = l * x0)
    (e1 : 2 * x0 + (1 + 3 * t) * x1 + t * x3 = l * x1)
    (e2 : 2 * x0 - x2 = l * x2)
    (e3 : t * x1 + (1 + 2 * t) * x3 = l * x3)
    (h0 : |x0| < 1/100) : |x1| ≤ 1/10 ∧ |x2| ≤ 1/10 := by
  have b3 : |x3| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have b1 : |x1| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have q2 : |(l+1)*x2| ≤ 2*|x0| := by
    rw [show (l+1)*x2 = 2*x0 by linarith, abs_mul]; norm_num
  have q1 : |(l-1-3*t)*x1| ≤ 2*|x0| + t := by
    rw [show (l-1-3*t)*x1 = 2*x0 + t*x3 by linarith]
    calc _ ≤ |2*x0| + |t*x3| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_pos ht0]; norm_num; nlinarith [abs_nonneg x3]
  have q3 : |(l-1-2*t)*x3| ≤ t := by
    rw [show (l-1-2*t)*x3 = t*x1 by linarith, abs_mul, abs_of_pos ht0]; nlinarith [abs_nonneg x1]
  have qs : |x1 + x2| = |l| * |x0| / 2 := by
    rw [show x1 + x2 = l*x0/2 by linarith, abs_div, abs_mul]; norm_num
  have hl : |l| ≤ 11 := by
    by_contra hl
    push Not at hl
    have c1 : (9:ℝ) ≤ |l+1| := by
      rcases le_or_gt 0 l with h | h
      · rw [abs_of_nonneg h] at hl; rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg h] at hl; rw [abs_of_neg (by linarith)]; linarith
    have c2 : (9:ℝ) ≤ |l-1-3*t| := by
      rcases le_or_gt 0 l with h | h
      · rw [abs_of_nonneg h] at hl; rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg h] at hl; rw [abs_of_neg (by linarith)]; linarith
    have c3 : (9:ℝ) ≤ |l-1-2*t| := by
      rcases le_or_gt 0 l with h | h
      · rw [abs_of_nonneg h] at hl; rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg h] at hl; rw [abs_of_neg (by linarith)]; linarith
    have y2 := dv (by norm_num) c1 q2
    have y1 := dv (by norm_num) c2 q1
    have y3 := dv (by norm_num) c3 q3
    have z1 : |x1| ≤ 1/100 := le_trans y1 (by rw [div_le_iff₀ (by norm_num)]; linarith)
    have z2 : |x2| ≤ 1/100 := le_trans y2 (by rw [div_le_iff₀ (by norm_num)]; linarith)
    have z3 : |x3| ≤ 1/100 := le_trans y3 (by rw [div_le_iff₀ (by norm_num)]; linarith)
    have a0 : x0^2 ≤ (1/100)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0.le 2
    have a1 : x1^2 ≤ (1/100)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z1 2
    have a2 : x2^2 ≤ (1/100)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z2 2
    have a3 : x3^2 ≤ (1/100)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z3 2
    linarith
  have hs : |x1 + x2| ≤ 11/200 := by
    rw [qs]; nlinarith [abs_nonneg l, abs_nonneg x0]
  rcases le_or_gt 1 |l+1| with h | h
  · have y2 := dv (by norm_num) h q2
    have : |x1| ≤ |x1 + x2| + |x2| := by
      calc |x1| = |(x1+x2) + (-x2)| := by ring_nf
        _ ≤ _ := by rw [← abs_neg x2]; exact abs_add_le _ _
    constructor <;> linarith
  · have hl1 : l < 0 := by
      have := (abs_lt.mp h); linarith
    have c2 : (1:ℝ) ≤ |l-1-3*t| := by rw [abs_of_neg (by linarith)]; linarith
    have y1 := dv (by norm_num) c2 q1
    have : |x2| ≤ |x1 + x2| + |x1| := by
      calc |x2| = |(x1+x2) + (-x1)| := by ring_nf
        _ ≤ _ := by rw [← abs_neg x1]; exact abs_add_le _ _
    constructor <;> linarith


lemma sqb {x B : ℝ} (h : |x| ≤ B) : x^2 ≤ B^2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

lemma caseA (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1/16384) (x : Vec)
    (hn : (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 = 1) (h0 : 1/100 ≤ |x 0|)
    (h : dot (tail t) (lift x) ^ 2 ≤ (1/10000)^2 * dot (lift x) (lift x)) : False := by
  simp [dot, lift, tail, Fin.sum_univ_four, dO4, dO3] at h
  have hx0 : (1/100:ℝ)^2 ≤ (x 0)^2 := by
    rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (by norm_num) h0 2
  have hy : (x 1 + x 3)^2 ≤ 2 := by nlinarith [sq_nonneg (x 1 - x 3)]
  have hy' : (t * (x 1 + x 3))^2 ≤ 2 * t^2 := by rw [mul_pow]; nlinarith [sq_nonneg t]
  have ht2 : t^2 ≤ (1/16384)^2 := pow_le_pow_left₀ ht0.le ht 2
  have hl : 2 * (x 0)^2 - (t * (x 1 + x 3))^2 ≤ (2 * x 0 + t * (x 1 + x 3))^2 := by
    nlinarith [sq_nonneg (x 0 + 2 * (t * (x 1 + x 3)))]
  have hr : (x 0)^2 + (x 1 + x 3)^2 + (x 2)^2 ≤ 3 := by nlinarith [sq_nonneg (x 2)]
  nlinarith

lemma pairB (x y : Vec) (hx : (97:ℝ)/100 ≤ (x 3)^2) (hy : (97:ℝ)/100 ≤ (y 3)^2)
    (x0 : |x 0| < 1/100) (y0 : |y 0| < 1/100) (x1 : |x 1| ≤ 1/10) (y1 : |y 1| ≤ 1/10)
    (x2 : |x 2| ≤ 1/10) (y2 : |y 2| ≤ 1/10)
    (hd0 : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 = 0) : False := by
  have p0 : |x 0 * y 0| ≤ 1/10000 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (y 0)]
  have p1 : |x 1 * y 1| ≤ 1/100 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 1), abs_nonneg (y 1)]
  have p2 : |x 2 * y 2| ≤ 1/100 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 2), abs_nonneg (y 2)]
  have p3 : |x 3 * y 3| ≤ 3/100 := by
    rw [show x 3 * y 3 = -(x 0 * y 0 + x 1 * y 1 + x 2 * y 2) by linarith, abs_neg]
    calc _ ≤ |x 0 * y 0 + x 1 * y 1| + |x 2 * y 2| := abs_add_le _ _
      _ ≤ |x 0 * y 0| + |x 1 * y 1| + |x 2 * y 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have q := sqb p3
  rw [mul_pow] at q
  nlinarith [mul_le_mul hx hy (by norm_num) (sq_nonneg _)]

lemma lastB (w : Vec) (c : ℝ) (hw1 : (2:ℝ)/5 ≤ (w 1)^2) (hw2 : (w 2)^2 ≤ 1/100) (hw3 : w 3 = 0)
    (hd : dot (c • w - current) (c • w - current) ≤ (1/10000)^2) : False := by
  simp [dot, current, Fin.sum_univ_four, hw3] at hd
  have h1 : c^2 * (w 1)^2 ≤ 1/10000^2 := by
    nlinarith [sq_nonneg (c * w 0), sq_nonneg (c * w 2 - 1)]
  have hc : c^2 ≤ 5/2 * (1/10000^2) := by nlinarith
  have h2 : (c * w 2 - 1)^2 ≤ 1/10000^2 := by
    nlinarith [sq_nonneg (c * w 0), sq_nonneg (c * w 1)]
  have h3 : (c * w 2)^2 ≤ 1/100 := by rw [mul_pow]; nlinarith [sq_nonneg c]
  nlinarith [sq_nonneg (c * w 2)]

lemma wB (x : Vec) (h1 : |x 1| ≤ 1/10) (h2 : |x 2| ≤ 1/10) (h3 : (97:ℝ)/100 ≤ (x 3)^2) :
    (2:ℝ)/5 ≤ (lift x 1)^2 ∧ (lift x 2)^2 ≤ 1/100 ∧ lift x 3 = 0 := by
  have a1 := sqb h1
  have a2 := sqb h2
  simp [lift]
  refine ⟨?_, by linarith⟩
  nlinarith [sq_nonneg (x 1 + 2 * x 3)]

end OMA.S_arxiv_2507_16484

open OMA.S_arxiv_2507_16484 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  rintro ⟨m₀, h⟩
  have H := h (max 14 m₀) le_rfl
  simp only at H
  set t : ℝ := (1/2:ℝ)^(max 14 m₀) with ht_def
  have ht0 : 0 < t := by positivity
  have ht : t ≤ 1/16384 := by
    have : t ≤ (1/2:ℝ)^14 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    linarith [show (1/2:ℝ)^14 = 1/16384 by norm_num]
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![0,2,2,0; 2,1+3*t,0,t; 2,0,-1,0; 0,t,0,1+2*t]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  let s : Fin 4 → Vec := fun i => ⇑(hA.eigenvectorBasis i)
  have heig : ∀ i, eig t (s i) (hA.eigenvalues i) := by
    intro i
    have e := hA.mulVec_eigenvectorBasis i
    have f := fun k => congrFun e k
    have f0 := f 0
    have f1 := f 1
    have f2 := f 2
    have f3 := f 3
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at f0 f1 f2 f3
    simp only [eig, dO4, dO3, s]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have horth : ∀ i j, dot (s i) (s j) = if i = j then 1 else 0 := by
    intro i j
    have := hA.eigenvectorBasis.inner_eq_ite i j
    rw [← this]
    simp [dot, s, PiLp.inner_apply, mul_comm]
  obtain ⟨I, ha, v, hv, hd⟩ := H s _ heig horth
  have hn : ∀ i, (s i 0)^2 + (s i 1)^2 + (s i 2)^2 + (s i 3)^2 = 1 := by
    intro i; have := horth i i; simp [dot, Fin.sum_univ_four] at this; nlinarith [this]
  have hE : ∀ i, eig t (s i) (hA.eigenvalues i) := heig
  have hk : ∀ i, |s i 0| < 1/100 → |s i 1| ≤ 1/10 ∧ |s i 2| ≤ 1/10 := by
    intro i h0
    have e := hE i
    simp only [eig, dO4, dO3] at e
    push_cast at e
    obtain ⟨e0, e1, e2, e3⟩ := e
    exact key t (hA.eigenvalues i) _ _ _ _ ht0 ht (hn i) e0 (by linarith) e2 (by linarith) h0
  have mem : ∀ i ∈ I, lift (s i) ∈ Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))) :=
    fun i hi => Submodule.subset_span ⟨s i, ⟨i, hi, rfl⟩, rfl⟩
  by_cases hA' : ∃ i ∈ I, ¬ |s i 0| < 1/100
  · obtain ⟨i, hi, h0⟩ := hA'
    push Not at h0
    exact caseA t ht0 ht (s i) (hn i) h0 (ha _ (mem i hi))
  · push Not at hA'
    have b3 : ∀ i ∈ I, (97:ℝ)/100 ≤ (s i 3)^2 := by
      intro i hi
      obtain ⟨h1, h2⟩ := hk i (hA' i hi)
      have a0 := sqb (hA' i hi).le
      have a1 := sqb h1
      have a2 := sqb h2
      linarith [hn i]
    have uniq : ∀ i ∈ I, ∀ j ∈ I, i = j := by
      intro i hi j hj
      by_contra hij
      have hd0 := horth i j
      rw [if_neg hij] at hd0
      simp only [dot, Fin.sum_univ_four] at hd0
      obtain ⟨i1, i2⟩ := hk i (hA' i hi)
      obtain ⟨j1, j2⟩ := hk j (hA' j hj)
      exact pairB (s i) (s j) (b3 i hi) (b3 j hj) (hA' i hi) (hA' j hj) i1 j1 i2 j2 hd0
    obtain ⟨w, hw1, hw2, hw3, hW⟩ : ∃ w : Vec, (2:ℝ)/5 ≤ (w 1)^2 ∧ (w 2)^2 ≤ 1/100 ∧ w 3 = 0 ∧
        Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))) ≤ Submodule.span ℝ {w} := by
      by_cases hne : ∃ i0, i0 ∈ I
      · obtain ⟨i0, hi0⟩ := hne
        obtain ⟨h1, h2⟩ := hk i0 (hA' i0 hi0)
        obtain ⟨q1, q2, q3⟩ := wB (s i0) h1 h2 (b3 i0 hi0)
        refine ⟨lift (s i0), q1, q2, q3, ?_⟩
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        rw [uniq j hj i0 hi0]
        exact Submodule.subset_span rfl
      · push Not at hne
        refine ⟨![0,1,0,0], by simp; norm_num, by simp, by simp, ?_⟩
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact absurd hj (hne j)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hW hv)
    exact lastB w c hw1 hw2 hw3 hd
