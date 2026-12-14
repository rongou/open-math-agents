import OMAStatements.S_mo_84465

open MeasureTheory

namespace OMAH

lemma branch_val (h : ℝ) (hh : 0 < h) :
    (h : ℂ) ^ (1/2 : ℂ) = ((Real.sqrt h : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hh.le]
  push_cast; rfl

lemma diffOn : DifferentiableOn ℂ (fun z : ℂ => z ^ (1/2 : ℂ)) {z : ℂ | 0 < z.re} := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  exact differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.2 (Or.inl hz))

lemma eig (h : ℝ) (hh : 0 < h) :
    OMA.S_mo_84465.IsEigenvalue (volume : Measure ℝ) (fun x => x ^ 2) h (Real.sqrt h) := by
  set s := Real.sqrt h with hs
  have spos : 0 < s := Real.sqrt_pos.mpr hh
  have ss : s ^ 2 = h := Real.sq_sqrt hh.le
  set b : ℝ := 1 / (2 * s) with hb
  have bpos : 0 < b := by positivity
  have d1 : ∀ x, HasDerivAt (fun x : ℝ => Real.exp (-b * x ^ 2))
      (-2 * b * x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).const_mul (-b)).exp
    convert this using 1; push_cast; ring
  have hd1 : deriv (fun x : ℝ => Real.exp (-b * x ^ 2)) =
      fun x => -2 * b * x * Real.exp (-b * x ^ 2) := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (fun x : ℝ => -2 * b * x * Real.exp (-b * x ^ 2))
      ((-2 * b + 4 * b ^ 2 * x ^ 2) * Real.exp (-b * x ^ 2)) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul (-2 * b)).mul (d1 x)
    convert this using 1
    all_goals first | rfl | (simp only [id, mul_one]; ring)
  have hd2 : deriv (fun x : ℝ => -2 * b * x * Real.exp (-b * x ^ 2)) =
      fun x => (-2 * b + 4 * b ^ 2 * x ^ 2) * Real.exp (-b * x ^ 2) :=
    funext fun x => (d2 x).deriv
  refine ⟨fun x => Real.exp (-b * x ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro H
    have := congrFun H 0
    simp at this
  · fun_prop
  · have := integrable_exp_neg_mul_sq (b := 2 * b) (by positivity)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · have := integrable_rpow_mul_exp_neg_mul_sq (b := 2 * b) (by positivity) (s := 4) (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_pow, ← Real.exp_nat_mul]
    congr 1
    · ring
    · congr 1; push_cast; ring
  · intro x
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
      hd1, hd2]
    have hb2 : 2 * b * s = 1 := by rw [hb]; field_simp
    have e1 : h * (2 * b) = s := by rw [← ss]; linear_combination s * hb2
    have e2 : h * (4 * b ^ 2) = 1 := by rw [← ss]; linear_combination (2 * b * s + 1) * hb2
    linear_combination (Real.exp (-b * x ^ 2)) * (e1 - x ^ 2 * e2)

end OMAH

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84465.main) := by
  intro H
  obtain ⟨a, hA⟩ := H ℝ volume (fun x => x ^ 2) {z : ℂ | 0 < z.re} (fun z : ℂ => z ^ (1/2 : ℂ))
    (by fun_prop)
    (by
      intro R
      refine ⟨|R| + 1, fun x hx => ?_⟩
      have : |R| + 1 ≤ |x| := by simpa using hx
      have h1 : R ≤ |R| := le_abs_self R
      nlinarith [abs_nonneg R, sq_abs x, abs_nonneg x])
    (isOpen_lt continuous_const Complex.continuous_re)
    (by simp)
    (fun h hh => by simpa using hh)
    OMAH.diffOn
    (fun h hh => ⟨Real.sqrt h, OMAH.branch_val h hh, OMAH.eig h hh⟩)
  obtain ⟨C, δ, hC, hδ, hb⟩ := hA 0
  have key : ∀ t : ℝ, 0 < t → t ^ 2 < δ → |t - a 0| ≤ C * t ^ 2 := by
    intro t ht htd
    have := hb (t ^ 2) (by positivity) htd
    have hv := OMAH.branch_val (t ^ 2) (by positivity)
    rw [hv] at this
    simpa [Real.sqrt_sq ht.le] using this
  set t : ℝ := min (1 / (5 * C + 1)) (min (1/2) δ) with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / (5 * C + 1) := min_le_left _ _
  have ht2 : t ≤ 1/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht3 : t ≤ δ := le_trans (min_le_right _ _) (min_le_right _ _)
  have k1 := key t ht0 (by nlinarith)
  have k2 := key (t/2) (by positivity) (by nlinarith)
  have h5 : t * (5 * C + 1) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht1; linarith
  rw [abs_le] at k1 k2
  nlinarith [k1.1, k1.2, k2.1, k2.2]
