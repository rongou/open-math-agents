import OMAStatements.S_mo_403485

open OMA.S_mo_403485
open scoped Real Topology Pointwise Classical

namespace OMA.P_mo_403485

-- Section 1: Basic Plane Helpers and Counterexample Triangle q36

noncomputable def q0 (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp] lemma mkP_zero (x y : ℝ) : (q0 x y) 0 = x := rfl

@[simp] lemma mkP_one (x y : ℝ) : (q0 x y) 1 = y := rfl

lemma q4 {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma q5 (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial]
  ring

lemma q6 (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, q5]
  ring

noncomputable def q7 (θ : ℝ) : Plane := q0 (Real.cos θ) (Real.sin θ)

noncomputable def q8 (θ : ℝ) : Plane := q0 (-Real.sin θ) (Real.cos θ)

lemma q9 (θ : ℝ) : HasDerivAt q7 (q8 θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos t • q0 1 0 + Real.sin t • q0 0 1)
      ((-Real.sin θ) • q0 1 0 + Real.cos θ • q0 0 1) θ :=
    ((Real.hasDerivAt_cos θ).smul_const (q0 1 0)).add ((Real.hasDerivAt_sin θ).smul_const (q0 0 1))
  have hfun : (fun t : ℝ => Real.cos t • q0 1 0 + Real.sin t • q0 0 1) = q7 := by
    funext t
    apply q4 <;> simp [q7]
  have hval : (-Real.sin θ) • q0 1 0 + Real.cos θ • q0 0 1 = q8 θ := by
    apply q4 <;> simp [q8]
  rwa [hfun, hval] at h1

lemma q10 (θ : ℝ) : HasDerivAt q8 (-q7 θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (-Real.sin t) • q0 1 0 + Real.cos t • q0 0 1)
      ((-Real.cos θ) • q0 1 0 + (-Real.sin θ) • q0 0 1) θ :=
    (((Real.hasDerivAt_sin θ).neg).smul_const (q0 1 0)).add ((Real.hasDerivAt_cos θ).smul_const (q0 0 1))
  have hfun : (fun t : ℝ => (-Real.sin t) • q0 1 0 + Real.cos t • q0 0 1) = q8 := by
    funext t
    apply q4 <;> simp [q8]
  have hval : (-Real.cos θ) • q0 1 0 + (-Real.sin θ) • q0 0 1 = -q7 θ := by
    apply q4 <;> simp [q7]
  rwa [hfun, hval] at h1

lemma q11 : Continuous q7 :=
  continuous_iff_continuousAt.mpr fun θ => (q9 θ).continuousAt

lemma q12 : Continuous q8 :=
  continuous_iff_continuousAt.mpr fun θ => (q10 θ).continuousAt

lemma q13 (θ : ℝ) : ‖q7 θ‖ = 1 := by
  have hsq : ‖q7 θ‖ ^ 2 = 1 := by
    rw [q6, q7, mkP_zero, mkP_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (q7 θ)]

lemma q14 (θ : ℝ) : ‖q8 θ‖ = 1 := by
  have hsq : ‖q8 θ‖ ^ 2 = 1 := by
    rw [q6, q8, mkP_zero, mkP_one]
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (q8 θ)]

lemma q15 (θ : ℝ) : q7 (θ + Real.pi) = -q7 θ := by
  apply q4
  · simp [q7, Real.cos_add_pi]
  · simp [q7, Real.sin_add_pi]

lemma q16 (θ : ℝ) : q7 (θ + 2 * Real.pi) = q7 θ := by
  apply q4
  · simp [q7, Real.cos_add_two_pi]
  · simp [q7, Real.sin_add_two_pi]

lemma q17 (θ : ℝ) : q8 (θ + 2 * Real.pi) = q8 θ := by
  apply q4
  · simp [q8, Real.sin_add_two_pi]
  · simp [q8, Real.cos_add_two_pi]

lemma q18 (θ φ : ℝ) : inner ℝ (q7 θ) (q7 φ) = Real.cos (θ - φ) := by
  simp only [q5, q7, mkP_zero, mkP_one, Real.cos_sub]

lemma q19 (θ φ : ℝ) : inner ℝ (q7 θ) (q8 φ) = Real.sin (θ - φ) := by
  simp only [q5, q7, q8, mkP_zero, mkP_one, Real.sin_sub]
  ring

lemma q20 (θ : ℝ) : inner ℝ (q7 θ) (q8 θ) = 0 := by
  rw [q19, sub_self, Real.sin_zero]

lemma q21 (θ : ℝ) (x : Plane) :
    x = inner ℝ (q7 θ) x • q7 θ + inner ℝ (q8 θ) x • q8 θ := by
  apply q4
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q5, q7, q8,
      mkP_zero, mkP_one]
    calc x 0 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      _ = (Real.cos θ * x 0 + Real.sin θ * x 1) * Real.cos θ +
          (-Real.sin θ * x 0 + Real.cos θ * x 1) * -Real.sin θ := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q5, q7, q8,
      mkP_zero, mkP_one]
    calc x 1 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      _ = (Real.cos θ * x 0 + Real.sin θ * x 1) * Real.sin θ +
          (-Real.sin θ * x 0 + Real.cos θ * x 1) * Real.cos θ := by ring

lemma q22 {u : Plane} (hu : ‖u‖ = 1) : ∃ θ : ℝ, u = q7 θ := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← q6, hu, one_pow]
  have hle : -1 ≤ u 0 := by nlinarith [sq_nonneg (u 1)]
  have hge : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
  by_cases h1 : 0 ≤ u 1
  · refine ⟨Real.arccos (u 0), q4 ?_ ?_⟩
    · rw [q7, mkP_zero, Real.cos_arccos hle hge]
    · rw [q7, mkP_one, Real.sin_arccos]
      have : 1 - u 0 ^ 2 = u 1 ^ 2 := by linarith
      rw [this, Real.sqrt_sq h1]
  · push Not at h1
    refine ⟨-Real.arccos (u 0), q4 ?_ ?_⟩
    · rw [q7, mkP_zero, Real.cos_neg, Real.cos_arccos hle hge]
    · rw [q7, mkP_one, Real.sin_neg, Real.sin_arccos]
      have : 1 - u 0 ^ 2 = (-u 1) ^ 2 := by linarith
      rw [this, Real.sqrt_sq (by linarith)]
      ring

-- Concrete thin isosceles triangle q36

noncomputable def q23 : ℝ := Real.arcsin (200 / 10001)

lemma q24 : Real.sin q23 = 200 / 10001 := by
  rw [q23, Real.sin_arcsin] <;> norm_num

lemma q25 : Real.cos q23 = 9999 / 10001 := by
  rw [q23, Real.cos_arcsin]
  have : (1 : ℝ) - (200 / 10001) ^ 2 = (9999 / 10001) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

lemma q26 : 0 < q23 := by
  rw [q23]
  exact Real.arcsin_pos.mpr (by norm_num)

lemma q27 : q23 < 1 / 40 := by
  have h1 : Real.sin q23 < Real.sin (1 / 40) := by
    rw [q24]
    have hlb := Real.sin_gt_sub_cube (x := (1 : ℝ) / 40) (by norm_num)
    linarith
  have he1 : q23 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_contra h
  push Not at h
  have hmono : Real.sin (1 / 40) ≤ Real.sin q23 :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) he1 h
  linarith

noncomputable def q28 : Plane := q0 1 0
noncomputable def q29 : Plane := q0 (-9999 / 10001) (200 / 10001)
noncomputable def q30 : Plane := q0 (-9999 / 10001) (-200 / 10001)

lemma q31 : q28 = q7 0 := by
  apply q4 <;> simp [q28, q7]

lemma q32 : q29 = q7 (Real.pi - q23) := by
  apply q4
  · simp [q29, q7, Real.cos_pi_sub, q25]
    ring
  · simp [q29, q7, Real.sin_pi_sub, q24]

lemma q33 : q30 = q7 (Real.pi + q23) := by
  rw [add_comm Real.pi q23]
  apply q4
  · simp [q30, q7, Real.cos_add_pi, q25]
    ring
  · simp [q30, q7, Real.sin_add_pi, q24]
    ring

noncomputable def q34 : Fin 3 → Plane :=
  ![q0 1 100, q0 1 (-100), q0 (-10001 / 9999) 0]

lemma q35 : AffineIndependent ℝ q34 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ q34 (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hcard : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢
  rw [hcard, Finset.sum_pair (by decide)] at hg
  have h0 := congr_arg (fun p : Plane => p 0) hg
  have h1 := congr_arg (fun p : Plane => p 1) hg
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply,
    PiLp.zero_apply] at h0 h1
  change g ⟨1, by decide⟩ * ((1 : ℝ) - 1) + g ⟨2, by decide⟩ * (-10001 / 9999 - 1) = 0 at h0
  change g ⟨1, by decide⟩ * ((-100 : ℝ) - 100) + g ⟨2, by decide⟩ * (0 - 100) = 0 at h1
  have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact hg1
  · exact hg2

noncomputable def q36 : Affine.Triangle ℝ Plane :=
  ⟨q34, q35⟩

lemma q37 (x : Plane) :
    x ∈ q36.closedInterior ↔
      inner ℝ q28 x ≤ 1 ∧ inner ℝ q29 x ≤ 1 ∧ inner ℝ q30 x ≤ 1 := by
  let w : Fin 3 → ℝ :=
    ![10001 / 40000 * (1 - inner ℝ q30 x),
      10001 / 40000 * (1 - inner ℝ q29 x),
      9999 / 20000 * (1 - inner ℝ q28 x)]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, q5, q28, q29,
      q30, mkP_zero, mkP_one]
    ring
  have hx_comb : Finset.univ.affineCombination ℝ q36.points w = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    apply q4
    · simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q36, q34,
        w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, q5, q28, q29, q30, mkP_zero, mkP_one]
      ring
    · simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q36, q34,
        w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, q5, q28, q29, q30, mkP_zero, mkP_one]
      ring
  have hmem_iff : x ∈ q36.closedInterior ↔ ∀ i : Fin 3, w i ∈ Set.Icc 0 1 := by
    have h1 := q36.affineCombination_mem_closedInterior_iff (w := w) hw_sum
    rwa [hx_comb] at h1
  rw [hmem_iff]
  have hsum3 : w 0 + w 1 + w 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact hw_sum
  constructor
  · intro h
    have hw0 : 0 ≤ 10001 / 40000 * (1 - inner ℝ q30 x) := (h 0).1
    have hw1 : 0 ≤ 10001 / 40000 * (1 - inner ℝ q29 x) := (h 1).1
    have hw2 : 0 ≤ 9999 / 20000 * (1 - inner ℝ q28 x) := (h 2).1
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    have hw0 : 0 ≤ w 0 := by change 0 ≤ 10001 / 40000 * (1 - inner ℝ q30 x); linarith
    have hw1 : 0 ≤ w 1 := by change 0 ≤ 10001 / 40000 * (1 - inner ℝ q29 x); linarith
    have hw2 : 0 ≤ w 2 := by change 0 ≤ 9999 / 20000 * (1 - inner ℝ q28 x); linarith
    intro i
    fin_cases i
    · change 0 ≤ w 0 ∧ w 0 ≤ 1; exact ⟨hw0, by linarith⟩
    · change 0 ≤ w 1 ∧ w 1 ≤ 1; exact ⟨hw1, by linarith⟩
    · change 0 ≤ w 2 ∧ w 2 ≤ 1; exact ⟨hw2, by linarith⟩

-- Section 2: Support Function, Support Point, and Reuleaux Partition

lemma q38 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) : ‖x - y‖ ≤ w := by
  by_cases hxy : x = y
  · subst hxy; simp [hK.1.le]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : Plane := (‖x - y‖⁻¹) • (x - y)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    obtain ⟨a, ha⟩ := hK.2.2.2.2 u hu
    have hx_mem : inner ℝ u x ∈ Set.Icc a (a + w) := by
      rw [← ha]; exact ⟨x, hx, rfl⟩
    have hy_mem : inner ℝ u y ∈ Set.Icc a (a + w) := by
      rw [← ha]; exact ⟨y, hy, rfl⟩
    have hdiff : inner ℝ u x - inner ℝ u y = ‖x - y‖ := by
      rw [← inner_sub_right]
      dsimp only [u]
      rw [inner_smul_left]
      simp only [conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    linarith [hx_mem.2, hy_mem.1]

noncomputable def q39 (K : Set Plane) (θ : ℝ) : ℝ :=
  sSup ((fun x : Plane => inner ℝ (q7 θ) x) '' K)

lemma q40 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    (fun x : Plane => inner ℝ (q7 θ) x) '' K =
      Set.Icc (q39 K θ - w) (q39 K θ) := by
  obtain ⟨a, ha⟩ := hK.2.2.2.2 (q7 θ) (q13 θ)
  have hs : q39 K θ = a + w := by
    rw [q39, ha, csSup_Icc (by linarith [hK.1])]
  rw [ha, hs]
  congr 1; ring

lemma q41 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    q39 K θ + q39 K (θ + Real.pi) = w := by
  have h1 := q40 hK θ
  have h2 := q40 hK (θ + Real.pi)
  have hne : q39 K θ - w ∈ Set.Icc (q39 K θ - w) (q39 K θ) :=
    Set.left_mem_Icc.mpr (by linarith [hK.1])
  rw [← h1] at hne
  obtain ⟨y, hy, hy_eq⟩ := hne
  dsimp only at hy_eq
  have hle1 : -(q39 K θ - w) ≤ q39 K (θ + Real.pi) := by
    have : inner ℝ (q7 (θ + Real.pi)) y ∈ Set.Icc (q39 K (θ + Real.pi) - w)
        (q39 K (θ + Real.pi)) := by
      rw [← h2]; exact ⟨y, hy, rfl⟩
    rw [q15, inner_neg_left, hy_eq] at this
    exact this.2
  have hne2 : q39 K (θ + Real.pi) ∈
      Set.Icc (q39 K (θ + Real.pi) - w) (q39 K (θ + Real.pi)) :=
    Set.right_mem_Icc.mpr (by linarith [hK.1])
  rw [← h2] at hne2
  obtain ⟨z, hz, hz_eq⟩ := hne2
  dsimp only at hz_eq
  have hle2 : q39 K θ - w ≤ -q39 K (θ + Real.pi) := by
    have : inner ℝ (q7 θ) z ∈ Set.Icc (q39 K θ - w) (q39 K θ) := by
      rw [← h1]; exact ⟨z, hz, rfl⟩
    have hz' : inner ℝ (q7 θ) z = -q39 K (θ + Real.pi) := by
      rw [← hz_eq, q15, inner_neg_left, neg_neg]
    rw [hz'] at this
    exact this.1
  linarith

lemma q42 (K : Set Plane) (θ : ℝ) :
    q39 K (θ + 2 * Real.pi) = q39 K θ := by
  simp [q39, q16]

lemma q43 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {x : Plane} (hx : x ∈ K) (θ : ℝ) :
    inner ℝ (q7 θ) x ≤ q39 K θ := by
  have h : inner ℝ (q7 θ) x ∈ Set.Icc (q39 K θ - w) (q39 K θ) := by
    rw [← q40 hK θ]; exact ⟨x, hx, rfl⟩
  exact h.2

lemma q44 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    ∃! x : Plane, x ∈ K ∧ inner ℝ (q7 θ) x = q39 K θ := by
  have h1 := q40 hK θ
  have hx_ex : q39 K θ ∈ (fun x : Plane => inner ℝ (q7 θ) x) '' K := by
    rw [h1]; exact Set.right_mem_Icc.mpr (by linarith [hK.1])
  have hy_ex : q39 K θ - w ∈ (fun x : Plane => inner ℝ (q7 θ) x) '' K := by
    rw [h1]; exact Set.left_mem_Icc.mpr (by linarith [hK.1])
  obtain ⟨x0, hx0, hx0_eq⟩ := hx_ex
  obtain ⟨y0, hy0, hy0_eq⟩ := hy_ex
  dsimp only at hx0_eq hy0_eq
  refine ⟨x0, ⟨hx0, hx0_eq⟩, ?_⟩
  intro x ⟨hx, hx_eq⟩
  have hEq : ∀ z ∈ K, inner ℝ (q7 θ) z = q39 K θ → z - y0 = w • q7 θ := by
    intro z hz hz_eq
    have hnorm : ‖z - y0‖ ≤ w := q38 hK hz hy0
    have hin : inner ℝ (q7 θ) (z - y0) = w := by
      rw [inner_sub_right, hz_eq, hy0_eq]; ring
    have hsq : ‖(z - y0) - w • q7 θ‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hK.1, q13, mul_one,
        inner_smul_right, real_inner_comm, hin]
      nlinarith [norm_nonneg (z - y0)]
    have hzero : (z - y0) - w • q7 θ = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg ((z - y0) - w • q7 θ)])
    exact sub_eq_zero.mp hzero
  have h1' := hEq x hx hx_eq
  have h2' := hEq x0 hx0 hx0_eq
  calc x = (x - y0) + y0 := by abel
    _ = (x0 - y0) + y0 := by rw [h1', h2']
    _ = x0 := by abel

noncomputable def q45 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) : Plane :=
  (q44 hK θ).choose

lemma q46 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    q45 hK θ ∈ K :=
  (q44 hK θ).choose_spec.1.1

lemma q47 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    inner ℝ (q7 θ) (q45 hK θ) = q39 K θ :=
  (q44 hK θ).choose_spec.1.2

lemma q48 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) {θ : ℝ} {x : Plane}
    (hx : x ∈ K) (hinner : inner ℝ (q7 θ) x = q39 K θ) :
    x = q45 hK θ :=
  (q44 hK θ).choose_spec.2 x ⟨hx, hinner⟩

lemma q49 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    q45 hK θ - q45 hK (θ + Real.pi) = w • q7 θ := by
  have hnorm : ‖q45 hK θ - q45 hK (θ + Real.pi)‖ ≤ w :=
    q38 hK (q46 hK θ) (q46 hK (θ + Real.pi))
  have hin : inner ℝ (q7 θ) (q45 hK θ - q45 hK (θ + Real.pi)) = w := by
    rw [inner_sub_right, q47 hK θ]
    have hpi : inner ℝ (q7 θ) (q45 hK (θ + Real.pi)) = -q39 K (θ + Real.pi) := by
      have := q47 hK (θ + Real.pi)
      rw [q15, inner_neg_left] at this
      linarith
    rw [hpi]
    linarith [q41 hK θ]
  have hsq : ‖(q45 hK θ - q45 hK (θ + Real.pi)) - w • q7 θ‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hK.1, q13, mul_one,
      inner_smul_right, real_inner_comm, hin]
    nlinarith [norm_nonneg (q45 hK θ - q45 hK (θ + Real.pi))]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg ((q45 hK θ - q45 hK (θ + Real.pi)) - w • q7 θ)]))

lemma q50 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    q45 hK (θ + 2 * Real.pi) = q45 hK θ := by
  apply q48 hK (q46 hK (θ + 2 * Real.pi))
  have := q47 hK (θ + 2 * Real.pi)
  rw [q16, q42] at this
  exact this

lemma q51 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ φ : ℝ, |q39 K θ - q39 K φ| ≤ M * |θ - φ| := by
  obtain ⟨R, hR⟩ := hK.2.1.isBounded.subset_closedBall (0 : Plane)
  refine ⟨max R 0, le_max_right _ _, fun θ φ => ?_⟩
  have hbound : ∀ x ∈ K, ‖x‖ ≤ max R 0 := fun x hx => by
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have he : ‖q7 θ - q7 φ‖ ≤ |θ - φ| := by
    have hsq : ‖q7 θ - q7 φ‖ ^ 2 = 2 - 2 * Real.cos (θ - φ) := by
      rw [norm_sub_sq_real, q13, q13, q18]; ring
    have hcos : 1 - (θ - φ) ^ 2 / 2 ≤ Real.cos (θ - φ) :=
      Real.one_sub_sq_div_two_le_cos
    have hsq2 : ‖q7 θ - q7 φ‖ ^ 2 ≤ |θ - φ| ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [norm_nonneg (q7 θ - q7 φ), abs_nonneg (θ - φ)]
  have h1 : q39 K θ - q39 K φ ≤ max R 0 * |θ - φ| := by
    have hle := q43 hK (q46 hK θ) φ
    have heq := q47 hK θ
    calc q39 K θ - q39 K φ
        ≤ inner ℝ (q7 θ) (q45 hK θ) - inner ℝ (q7 φ) (q45 hK θ) := by linarith
      _ = inner ℝ (q7 θ - q7 φ) (q45 hK θ) := by rw [inner_sub_left]
      _ ≤ ‖q7 θ - q7 φ‖ * ‖q45 hK θ‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ |θ - φ| * max R 0 := mul_le_mul he (hbound _ (q46 hK θ)) (norm_nonneg _) (abs_nonneg _)
      _ = max R 0 * |θ - φ| := mul_comm _ _
  have h2 : q39 K φ - q39 K θ ≤ max R 0 * |θ - φ| := by
    have hle := q43 hK (q46 hK φ) θ
    have heq := q47 hK φ
    have he' : ‖q7 φ - q7 θ‖ ≤ |θ - φ| := by
      rw [norm_sub_rev]; exact he
    calc q39 K φ - q39 K θ
        ≤ inner ℝ (q7 φ) (q45 hK φ) - inner ℝ (q7 θ) (q45 hK φ) := by linarith
      _ = inner ℝ (q7 φ - q7 θ) (q45 hK φ) := by rw [inner_sub_left]
      _ ≤ ‖q7 φ - q7 θ‖ * ‖q45 hK φ‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ |θ - φ| * max R 0 := mul_le_mul he' (hbound _ (q46 hK φ)) (norm_nonneg _) (abs_nonneg _)
      _ = max R 0 * |θ - φ| := mul_comm _ _
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma q52 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) :
    Continuous (q39 K) := by
  obtain ⟨M, hM, hlip⟩ := q51 hK
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun φ hφ => ?_⟩
  rw [Real.dist_eq] at hφ ⊢
  calc |q39 K φ - q39 K θ|
      ≤ M * |φ - θ| := hlip φ θ
    _ ≤ (M + 1) * |φ - θ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hφ (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma q53 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) :
    Continuous (q45 hK) := by
  rw [continuous_iff_seqContinuous]
  intro u θ hu
  by_contra hnot
  have hmem : ∀ n, q45 hK (u n) ∈ K := fun n => q46 hK (u n)
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hinf⟩ := hnot
  have hex : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, δ ≤ dist (q45 hK (u (φ n))) (q45 hK θ) := by
    have hstep : ∀ N : ℕ, ∃ k ≥ N, δ ≤ dist (q45 hK (u k)) (q45 hK θ) := hinf
    let build : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev => (hstep (prev + 1)).choose)
    refine ⟨build, strictMono_nat_of_lt_succ fun n => ?_, fun n => ?_⟩
    · have := (hstep (build n + 1)).choose_spec.1
      change build n < (hstep (build n + 1)).choose
      omega
    · cases n with
      | zero => exact (hstep 0).choose_spec.2
      | succ m => exact (hstep (build m + 1)).choose_spec.2
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := hex
  obtain ⟨y, hyK, ψ, hψ_mono, hy_lim⟩ :=
    hK.2.1.tendsto_subseq (fun n => hmem (φ n))
  have hinner_lim : Filter.Tendsto (fun n => inner ℝ (q7 (u (φ (ψ n)))) (q45 hK (u (φ (ψ n)))))
      Filter.atTop (𝓝 (inner ℝ (q7 θ) y)) :=
    (q11.tendsto θ |>.comp (hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop)).inner hy_lim
  have hsupp_lim : Filter.Tendsto (fun n => q39 K (u (φ (ψ n))))
      Filter.atTop (𝓝 (q39 K θ)) :=
    (q52 hK).tendsto θ |>.comp (hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
  have heq : inner ℝ (q7 θ) y = q39 K θ := by
    apply tendsto_nhds_unique hinner_lim
    have hfun : (fun n => q39 K (u (φ (ψ n)))) =
        (fun n => inner ℝ (q7 (u (φ (ψ n)))) (q45 hK (u (φ (ψ n))))) := by
      ext n; exact (q47 hK _).symm
    rwa [hfun] at hsupp_lim
  have hy_eq : y = q45 hK θ := q48 hK hyK heq
  rw [hy_eq] at hy_lim
  have hdist_lim : Filter.Tendsto (fun n => dist (q45 hK (u (φ (ψ n)))) (q45 hK θ))
      Filter.atTop (𝓝 0) := by
    have hd := hy_lim.dist (tendsto_const_nhds (x := q45 hK θ))
    rwa [dist_self] at hd
  have hle : δ ≤ 0 := ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun n => hφ_dist (ψ n))
  linarith

lemma q54 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    HasDerivAt (q39 K) (inner ℝ (q8 θ) (q45 hK θ)) θ := by
  have he_deriv : HasDerivAt q7 (q8 θ) θ := q9 θ
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont := (q53 hK).continuousAt (x := θ)
  have h_lower : Filter.Tendsto (slope (fun t => inner ℝ (q7 t) (q45 hK θ)) θ)
      (𝓝[≠] θ) (𝓝 (inner ℝ (q8 θ) (q45 hK θ))) := by
    have hd : HasDerivAt (fun t => inner ℝ (q7 t) (q45 hK θ))
        (inner ℝ (q8 θ) (q45 hK θ)) θ := by
      simpa using HasDerivAt.inner ℝ he_deriv (hasDerivAt_const θ (q45 hK θ))
    simpa [hasDerivAt_iff_tendsto_slope] using hd
  have h_upper : Filter.Tendsto (fun φ => inner ℝ (slope q7 θ φ) (q45 hK φ))
      (𝓝[≠] θ) (𝓝 (inner ℝ (q8 θ) (q45 hK θ))) := by
    have hs : Filter.Tendsto (slope q7 θ) (𝓝[≠] θ) (𝓝 (q8 θ)) := by
      simpa [hasDerivAt_iff_tendsto_slope] using he_deriv
    exact hs.inner (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hright : Filter.Tendsto (slope (q39 K) θ) (𝓝[>] θ)
      (𝓝 (inner ℝ (q8 θ) (q45 hK θ))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h_lower.mono_left (nhdsWithin_mono θ fun x hx => ne_of_gt hx))
      (h_upper.mono_left (nhdsWithin_mono θ fun x hx => ne_of_gt hx))
    · filter_upwards [self_mem_nhdsWithin] with φ hφ
      have hpos : 0 < φ - θ := sub_pos.mpr hφ
      rw [slope_def_field, slope_def_field]
      exact div_le_div_of_nonneg_right
        (by linarith [q43 hK (q46 hK θ) φ, q47 hK θ]) hpos.le
    · filter_upwards [self_mem_nhdsWithin] with φ hφ
      have hpos : 0 < φ - θ := sub_pos.mpr hφ
      rw [slope_def_field, slope_def_module, inner_smul_left, conj_trivial, inner_sub_left,
        q47 hK φ]
      have hle := q43 hK (q46 hK φ) θ
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
  have hleft : Filter.Tendsto (slope (q39 K) θ) (𝓝[<] θ)
      (𝓝 (inner ℝ (q8 θ) (q45 hK θ))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h_upper.mono_left (nhdsWithin_mono θ fun x hx => ne_of_lt hx))
      (h_lower.mono_left (nhdsWithin_mono θ fun x hx => ne_of_lt hx))
    · filter_upwards [self_mem_nhdsWithin] with φ hφ
      have hneg : φ - θ < 0 := sub_neg.mpr hφ
      rw [slope_def_field, slope_def_module, inner_smul_left, conj_trivial, inner_sub_left,
        q47 hK φ, div_eq_inv_mul]
      have hle := q43 hK (q46 hK φ) θ
      exact mul_le_mul_of_nonpos_left (by linarith) (inv_nonpos.mpr hneg.le)
    · filter_upwards [self_mem_nhdsWithin] with φ hφ
      have hneg : φ - θ < 0 := sub_neg.mpr hφ
      rw [slope_def_field, slope_def_field]
      exact div_le_div_of_nonpos_of_le hneg.le
        (by linarith [q43 hK (q46 hK θ) φ, q47 hK θ])
  rw [← nhdsLT_sup_nhdsGT]
  exact hleft.sup hright

lemma q55 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (θ : ℝ) :
    q45 hK θ = q39 K θ • q7 θ + deriv (q39 K) θ • q8 θ := by
  rw [(q54 hK θ).deriv, ← q47 hK θ]
  exact q21 θ (q45 hK θ)

-- Finite intersection of circles and Reuleaux partition

lemma q56 {c1 c2 : Plane} (hne : c1 ≠ c2) (w : ℝ) :
    ({x : Plane | dist x c1 = w ∧ dist x c2 = w}).Finite := by
  let d : Plane := c2 - c1
  have hd : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  obtain ⟨θ, hθ⟩ := q22 (u := (‖d‖⁻¹) • d) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd])
  have hd_eq : d = ‖d‖ • q7 θ := by
    rw [← hθ, smul_smul, mul_inv_cancel₀ hd, one_smul]
  have hsub : {x : Plane | dist x c1 = w ∧ dist x c2 = w} ⊆
      {c1 + (‖d‖ / 2) • q7 θ + Real.sqrt (w ^ 2 - (‖d‖ / 2) ^ 2) • q8 θ,
       c1 + (‖d‖ / 2) • q7 θ + (-Real.sqrt (w ^ 2 - (‖d‖ / 2) ^ 2)) • q8 θ} := by
    intro x ⟨h1, h2⟩
    rw [dist_eq_norm] at h1 h2
    let y : Plane := x - c1
    have hy1 : ‖y‖ ^ 2 = w ^ 2 := by dsimp only [y]; rw [h1]
    have hy2 : ‖y - d‖ ^ 2 = w ^ 2 := by
      have : y - d = x - c2 := by simp [y, d]
      rw [this, h2]
    have hin : inner ℝ (q7 θ) y = ‖d‖ / 2 := by
      have hsub_sq : ‖y - d‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y d + ‖d‖ ^ 2 := norm_sub_sq_real y d
      have hdot : inner ℝ y d = ‖d‖ ^ 2 / 2 := by linarith
      have hinner_d : inner ℝ y d = ‖d‖ * inner ℝ (q7 θ) y :=
        (congr_arg (inner ℝ y) hd_eq).trans (by rw [inner_smul_right, real_inner_comm])
      rw [hinner_d] at hdot
      exact mul_left_cancel₀ hd (by linarith : ‖d‖ * inner ℝ (q7 θ) y = ‖d‖ * (‖d‖ / 2))
    have hperp_sq : inner ℝ (q8 θ) y ^ 2 = w ^ 2 - (‖d‖ / 2) ^ 2 := by
      have hdec := q21 θ y
      have hnorm : ‖y‖ ^ 2 = inner ℝ (q7 θ) y ^ 2 + inner ℝ (q8 θ) y ^ 2 := by
        conv_lhs => rw [hdec]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          q13, q14, mul_one, mul_one, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, q20]
        ring
      rw [hy1, hin] at hnorm
      linarith
    have hpm : inner ℝ (q8 θ) y = Real.sqrt (w ^ 2 - (‖d‖ / 2) ^ 2) ∨
        inner ℝ (q8 θ) y = -Real.sqrt (w ^ 2 - (‖d‖ / 2) ^ 2) := by
      have hnn : 0 ≤ w ^ 2 - (‖d‖ / 2) ^ 2 := by nlinarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hperp_sq, Real.sq_sqrt hnn])
    have hx_eq : x = c1 + inner ℝ (q7 θ) y • q7 θ + inner ℝ (q8 θ) y • q8 θ := by
      have := q21 θ y
      simp only [y] at this
      calc x = c1 + (x - c1) := by abel
        _ = c1 + (inner ℝ (q7 θ) (x - c1) • q7 θ + inner ℝ (q8 θ) (x - c1) • q8 θ) := by
            rw [← this]
        _ = _ := by abel
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hpm with hpos | hneg
    · left; rw [hx_eq, hin, hpos]
    · right; rw [hx_eq, hin, hneg]
  exact (Set.toFinite _).subset hsub

-- Partition of an interval of length < pi into alternating Type 0 / Type w intervals

lemma q57 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a < Real.pi) {p : Plane}
    (ha : q45 hK a = p) (hb : q45 hK b = p) :
    ∀ θ ∈ Set.Icc a b, q45 hK θ = p := by
  intro θ ⟨h1, h2⟩
  by_cases hθa : θ = a
  · rw [hθa, ha]
  by_cases hθb : θ = b
  · rw [hθb, hb]
  have h1' : a < θ := lt_of_le_of_ne h1 (Ne.symm hθa)
  have h2' : θ < b := lt_of_le_of_ne h2 hθb
  have hsin_ba : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlen
  have hsin_bθ : 0 < Real.sin (b - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_θa : 0 < Real.sin (θ - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcomb : q7 θ = (Real.sin (b - θ) / Real.sin (b - a)) • q7 a +
      (Real.sin (θ - a) / Real.sin (b - a)) • q7 b := by
    apply q4
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q7, mkP_zero]
      field_simp [hsin_ba.ne']
      have htrig : Real.sin (b - θ) * Real.cos a + Real.sin (θ - a) * Real.cos b =
          Real.sin (b - a) * Real.cos θ := by
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
        ring
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q7, mkP_one]
      field_simp [hsin_ba.ne']
      have htrig : Real.sin (b - θ) * Real.sin a + Real.sin (θ - a) * Real.sin b =
          Real.sin (b - a) * Real.sin θ := by
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
        ring
      linarith
  symm
  apply q48 hK (ha ▸ q46 hK a)
  have hle : inner ℝ (q7 θ) p ≤ q39 K θ := q43 hK (ha ▸ q46 hK a) θ
  have hge : ∀ z ∈ K, inner ℝ (q7 θ) z ≤ inner ℝ (q7 θ) p := by
    intro z hz
    rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have hza : inner ℝ (q7 a) z ≤ inner ℝ (q7 a) p := by
      rw [← ha, q47 hK a]; exact q43 hK hz a
    have hzb : inner ℝ (q7 b) z ≤ inner ℝ (q7 b) p := by
      rw [← hb, q47 hK b]; exact q43 hK hz b
    have hc1 : 0 ≤ Real.sin (b - θ) / Real.sin (b - a) := div_nonneg hsin_bθ.le hsin_ba.le
    have hc2 : 0 ≤ Real.sin (θ - a) / Real.sin (b - a) := div_nonneg hsin_θa.le hsin_ba.le
    nlinarith
  have hsupp_le := hge (q45 hK θ) (q46 hK θ)
  rw [q47 hK θ] at hsupp_le
  linarith

lemma q58 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a < Real.pi) {q : Plane}
    (ha : q45 hK (a + Real.pi) = q) (hb : q45 hK (b + Real.pi) = q) :
    ∀ θ ∈ Set.Icc a b, q45 hK (θ + Real.pi) = q := by
  intro θ hθ
  exact q57 hK (by linarith) (by linarith) ha hb (θ + Real.pi)
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

set_option maxHeartbeats 4000000 in
lemma q59 {K : Set Plane} {w : ℝ} {C S : Finset Plane}
    (hK : BodyOfWidth K w)
    (hdich : ∀ θ : ℝ, q45 hK θ ∈ S ∨ q45 hK (θ + Real.pi) ∈ C)
    {a b : ℝ} (hab : a < b) (hlen : b - a < Real.pi) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (ty : Fin n → Bool),
      t 0 = a ∧ t ⟨n, Nat.lt_succ_self n⟩ = b ∧ StrictMono t ∧
      (∀ i : Fin n,
        if ty i = false then ∃ p : Plane, ∀ θ ∈ Set.Icc (t i.castSucc) (t i.succ), q45 hK θ = p
        else ∃ q : Plane, ∀ θ ∈ Set.Icc (t i.castSucc) (t i.succ), q45 hK (θ + Real.pi) = q) := by
  let E : Plane → Set ℝ := fun s => {θ ∈ Set.Icc a b | q45 hK θ = s}
  let F : Plane → Set ℝ := fun c => {θ ∈ Set.Icc a b | q45 hK (θ + Real.pi) = c}
  have hE_closed : ∀ s, IsClosed (E s) := fun s =>
    isClosed_Icc.inter (isClosed_eq (q53 hK) continuous_const)
  have hF_closed : ∀ c, IsClosed (F c) := fun c =>
    isClosed_Icc.inter (isClosed_eq ((q53 hK).comp (continuous_add_right Real.pi))
      continuous_const)
  let pts : Finset ℝ :=
    {a, b} ∪
    (S.image fun s => sInf (E s)) ∪ (S.image fun s => sSup (E s)) ∪
    (C.image fun c => sInf (F c)) ∪ (C.image fun c => sSup (F c))
  let ptsIn : Finset ℝ := pts.filter (fun x => a ≤ x ∧ x ≤ b)
  have ha_mem : a ∈ ptsIn := by
    simp [ptsIn, pts, hab.le]
  have hb_mem : b ∈ ptsIn := by
    simp [ptsIn, pts, hab.le]
  have hcard : 2 ≤ ptsIn.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ ptsIn := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
      _ ≤ ptsIn.card := Finset.card_le_card hsub
  let n : ℕ := ptsIn.card - 1
  have hn_eq : ptsIn.card = n + 1 := by simp only [n]; omega
  let e := (ptsIn.orderIsoOfFin hn_eq)
  let t : Fin (n + 1) → ℝ := fun i => (e i).val
  have ht_mono : StrictMono t := fun i j hij => e.strictMono hij
  have ht0 : t 0 = a := by
    have hle : t 0 ≤ a := by
      obtain ⟨j, hj⟩ := e.surjective ⟨a, ha_mem⟩
      have h0j : t 0 ≤ t j := ht_mono.monotone (Fin.zero_le j)
      have hj_eq : t j = a := congr_arg Subtype.val hj
      rwa [hj_eq] at h0j
    have hge : a ≤ t 0 := (Finset.mem_filter.mp (e 0).prop).2.1
    linarith
  have htn : t ⟨n, Nat.lt_succ_self n⟩ = b := by
    have hge : b ≤ t ⟨n, Nat.lt_succ_self n⟩ := by
      obtain ⟨j, hj⟩ := e.surjective ⟨b, hb_mem⟩
      have hjn : j ≤ ⟨n, Nat.lt_succ_self n⟩ := Fin.le_last j
      have hlast : t j ≤ t ⟨n, Nat.lt_succ_self n⟩ := ht_mono.monotone hjn
      have hj_eq : t j = b := congr_arg Subtype.val hj
      rwa [hj_eq] at hlast
    have hle : t ⟨n, Nat.lt_succ_self n⟩ ≤ b := (Finset.mem_filter.mp (e ⟨n, _⟩).prop).2.2
    linarith
  have hseg : ∀ i : Fin n,
      (∃ s ∈ S, ∀ θ ∈ Set.Icc (t i.castSucc) (t i.succ), q45 hK θ = s) ∨
      (∃ c ∈ C, ∀ θ ∈ Set.Icc (t i.castSucc) (t i.succ), q45 hK (θ + Real.pi) = c) := by
    intro i
    have hti_lt : t i.castSucc < t i.succ := ht_mono (Fin.castSucc_lt_succ (i := i))
    let m := (t i.castSucc + t i.succ) / 2
    have hm_gt : t i.castSucc < m := by dsimp only [m]; linarith
    have hm_lt : m < t i.succ := by dsimp only [m]; linarith
    have hm_Icc : m ∈ Set.Icc a b := by
      have ha_le : a ≤ t i.castSucc := (Finset.mem_filter.mp (e i.castSucc).prop).2.1
      have hb_ge : t i.succ ≤ b := (Finset.mem_filter.mp (e i.succ).prop).2.2
      exact ⟨by linarith, by linarith⟩
    have hno_pts : ∀ x ∈ ptsIn, x ≤ t i.castSucc ∨ t i.succ ≤ x := by
      intro x hx
      obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
      have hx_eq : x = t j := by simpa [t] using congr_arg Subtype.val hj.symm
      rw [hx_eq]
      by_cases hj1 : j ≤ i.castSucc
      · left; exact ht_mono.monotone hj1
      · right
        have : i.succ ≤ j := by
          rw [Fin.le_iff_val_le_val]
          have : i.castSucc.val < j.val := not_le.mp (by simpa [Fin.le_iff_val_le_val] using hj1)
          simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢
          omega
        exact ht_mono.monotone this
    rcases hdich m with hs | hc
    · left
      let s := q45 hK m
      have hne : (E s).Nonempty := ⟨m, hm_Icc, rfl⟩
      have hbddL : BddBelow (E s) := ⟨a, fun x hx => hx.1.1⟩
      have hbddU : BddAbove (E s) := ⟨b, fun x hx => hx.1.2⟩
      have hinf_mem : sInf (E s) ∈ E s := (hE_closed s).csInf_mem hne hbddL
      have hsup_mem : sSup (E s) ∈ E s := (hE_closed s).csSup_mem hne hbddU
      have hinf_in : sInf (E s) ∈ ptsIn := by
        rw [Finset.mem_filter]
        refine ⟨?_, hinf_mem.1.1, hinf_mem.1.2⟩
        simp only [pts, Finset.mem_union, Finset.mem_image]
        left; left; left; right; exact ⟨s, hs, rfl⟩
      have hsup_in : sSup (E s) ∈ ptsIn := by
        rw [Finset.mem_filter]
        refine ⟨?_, hsup_mem.1.1, hsup_mem.1.2⟩
        simp only [pts, Finset.mem_union, Finset.mem_image]
        left; left; right; exact ⟨s, hs, rfl⟩
      have hinf_le : sInf (E s) ≤ m := csInf_le hbddL ⟨hm_Icc, rfl⟩
      have hsup_ge : m ≤ sSup (E s) := le_csSup hbddU ⟨hm_Icc, rfl⟩
      have hinf_le_ti : sInf (E s) ≤ t i.castSucc := by
        rcases hno_pts _ hinf_in with h | h
        · exact h
        · linarith
      have hti_le_sup : t i.succ ≤ sSup (E s) := by
        rcases hno_pts _ hsup_in with h | h
        · linarith
        · exact h
      refine ⟨s, hs, fun θ hθ => ?_⟩
      exact q57 hK (by linarith [hinf_le, hsup_ge])
        (by linarith [hinf_mem.1.1, hsup_mem.1.2]) hinf_mem.2 hsup_mem.2 θ
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · right
      let c := q45 hK (m + Real.pi)
      have hne : (F c).Nonempty := ⟨m, hm_Icc, rfl⟩
      have hbddL : BddBelow (F c) := ⟨a, fun x hx => hx.1.1⟩
      have hbddU : BddAbove (F c) := ⟨b, fun x hx => hx.1.2⟩
      have hinf_mem : sInf (F c) ∈ F c := (hF_closed c).csInf_mem hne hbddL
      have hsup_mem : sSup (F c) ∈ F c := (hF_closed c).csSup_mem hne hbddU
      have hinf_in : sInf (F c) ∈ ptsIn := by
        rw [Finset.mem_filter]
        refine ⟨?_, hinf_mem.1.1, hinf_mem.1.2⟩
        simp only [pts, Finset.mem_union, Finset.mem_image]
        left; right; exact ⟨c, hc, rfl⟩
      have hsup_in : sSup (F c) ∈ ptsIn := by
        rw [Finset.mem_filter]
        refine ⟨?_, hsup_mem.1.1, hsup_mem.1.2⟩
        simp only [pts, Finset.mem_union, Finset.mem_image]
        right; exact ⟨c, hc, rfl⟩
      have hinf_le : sInf (F c) ≤ m := csInf_le hbddL ⟨hm_Icc, rfl⟩
      have hsup_ge : m ≤ sSup (F c) := le_csSup hbddU ⟨hm_Icc, rfl⟩
      have hinf_le_ti : sInf (F c) ≤ t i.castSucc := by
        rcases hno_pts _ hinf_in with h | h
        · exact h
        · linarith
      have hti_le_sup : t i.succ ≤ sSup (F c) := by
        rcases hno_pts _ hsup_in with h | h
        · linarith
        · exact h
      refine ⟨c, hc, fun θ hθ => ?_⟩
      exact q58 hK (by linarith [hinf_le, hsup_ge])
        (by linarith [hinf_mem.1.1, hsup_mem.1.2]) hinf_mem.2 hsup_mem.2 θ
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  classical
  let ty : Fin n → Bool := fun i =>
    if ∃ p : Plane, ∀ θ ∈ Set.Icc (t i.castSucc) (t i.succ), q45 hK θ = p then false else true
  refine ⟨n, t, ty, ht0, htn, ht_mono, fun i => ?_⟩
  by_cases h : ∃ p : Plane, ∀ θ ∈ Set.Icc (t i.castSucc) (t i.succ), q45 hK θ = p
  · have hty : ty i = false := if_pos h
    rw [hty, if_pos rfl]
    exact h
  · have hty : ty i = true := if_neg h
    rw [hty]
    simp only [Bool.true_eq_false, ↓reduceIte]
    rcases hseg i with ⟨s, _, hs⟩ | ⟨c, _, hc⟩
    · exact absurd ⟨s, hs⟩ h
    · exact ⟨c, hc⟩

-- Merging adjacent same-type intervals and ruling out at-most-one-switch

lemma q60 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {p1 p2 : Plane}
    (h1 : ∀ θ ∈ Set.Icc a b, q45 hK θ = p1)
    (h2 : ∀ θ ∈ Set.Icc b c, q45 hK θ = p2) :
    ∀ θ ∈ Set.Icc a c, q45 hK θ = p1 := by
  have hp : p1 = p2 := by
    rw [← h1 b ⟨hab, le_rfl⟩, h2 b ⟨le_rfl, hbc⟩]
  intro θ ⟨hθ1, hθ2⟩
  by_cases hθ : θ ≤ b
  · exact h1 θ ⟨hθ1, hθ⟩
  · rw [hp]; exact h2 θ ⟨le_of_not_ge hθ, hθ2⟩

lemma q61 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {q1 q2 : Plane}
    (h1 : ∀ θ ∈ Set.Icc a b, q45 hK (θ + Real.pi) = q1)
    (h2 : ∀ θ ∈ Set.Icc b c, q45 hK (θ + Real.pi) = q2) :
    ∀ θ ∈ Set.Icc a c, q45 hK (θ + Real.pi) = q1 := by
  have hq : q1 = q2 := by
    rw [← h1 b ⟨hab, le_rfl⟩, h2 b ⟨le_rfl, hbc⟩]
  intro θ ⟨hθ1, hθ2⟩
  by_cases hθ : θ ≤ b
  · exact h1 θ ⟨hθ1, hθ⟩
  · rw [hq]; exact h2 θ ⟨le_of_not_ge hθ, hθ2⟩

set_option maxHeartbeats 4000000 in
lemma q62 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {a b : ℝ} (hab : a < b)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (ty : Fin n → Bool)
    (ht0 : t 0 = a) (htn : t ⟨n, Nat.lt_succ_self n⟩ = b) (hmono : StrictMono t)
    (hseg : ∀ i : Fin n,
      if ty i = false then ∃ p : Plane, ∀ θ ∈ Set.Icc (t i.castSucc) (t i.succ), q45 hK θ = p
      else ∃ q : Plane, ∀ θ ∈ Set.Icc (t i.castSucc) (t i.succ), q45 hK (θ + Real.pi) = q) :
    (∃ θ0 ∈ Set.Icc a b,
      ((∃ p, ∀ θ ∈ Set.Icc a θ0, q45 hK θ = p) ∧
       (∃ q, ∀ θ ∈ Set.Icc θ0 b, q45 hK (θ + Real.pi) = q)) ∨
      ((∃ q, ∀ θ ∈ Set.Icc a θ0, q45 hK (θ + Real.pi) = q) ∧
       (∃ p, ∀ θ ∈ Set.Icc θ0 b, q45 hK θ = p))) ∨
    (∃ α0 α1 α2 α3 : ℝ, a ≤ α0 ∧ α0 < α1 ∧ α1 < α2 ∧ α2 < α3 ∧ α3 ≤ b ∧
      (((∃ q1, ∀ θ ∈ Set.Icc α0 α1, q45 hK (θ + Real.pi) = q1) ∧
        (∃ p2, ∀ θ ∈ Set.Icc α1 α2, q45 hK θ = p2) ∧
        (∃ q3, ∀ θ ∈ Set.Icc α2 α3, q45 hK (θ + Real.pi) = q3)) ∨
       ((∃ p1, ∀ θ ∈ Set.Icc α0 α1, q45 hK θ = p1) ∧
        (∃ q2, ∀ θ ∈ Set.Icc α1 α2, q45 hK (θ + Real.pi) = q2) ∧
        (∃ p3, ∀ θ ∈ Set.Icc α2 α3, q45 hK θ = p3)))) := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    have : a = b := by rw [← ht0, ← htn]; exact congr_arg t (Fin.ext rfl)
    linarith
  have hconst_false : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n),
      (∀ k : Fin n, i ≤ k.val → k.val < j → ty k = false) →
      ∃ p, ∀ θ ∈ Set.Icc (t ⟨i, by omega⟩) (t ⟨j, by omega⟩), q45 hK θ = p := by
    intro i j hij hj hall
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨q45 hK (t 0), fun θ hθ => by
        have : θ = t 0 := le_antisymm hθ.2 hθ.1
        rw [this]⟩
    | succ m ih =>
      by_cases him : i = m + 1
      · have hfin : (⟨i, by omega⟩ : Fin (n + 1)) = ⟨m + 1, Nat.lt_succ_of_le hj⟩ := Fin.ext him
        exact ⟨q45 hK (t ⟨m + 1, Nat.lt_succ_of_le hj⟩), fun θ hθ => by
          rw [hfin] at hθ
          have : θ = t ⟨m + 1, Nat.lt_succ_of_le hj⟩ := le_antisymm hθ.2 hθ.1
          rw [this]⟩
      · have him' : i ≤ m := by omega
        obtain ⟨p1, hp1⟩ := ih him' (by omega) (fun k hk1 hk2 => hall k hk1 (by omega))
        have hkm : ty ⟨m, by omega⟩ = false := hall ⟨m, by omega⟩ him' (Nat.lt_succ_self m)
        have hsegm := hseg ⟨m, by omega⟩
        rw [if_pos hkm] at hsegm
        obtain ⟨p2, hp2⟩ := hsegm
        refine ⟨p1, q60 hK (hmono.monotone (Fin.le_iff_val_le_val.mpr him'))
          (hmono.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ m))) hp1 hp2⟩
  have hconst_true : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n),
      (∀ k : Fin n, i ≤ k.val → k.val < j → ty k = true) →
      ∃ q, ∀ θ ∈ Set.Icc (t ⟨i, by omega⟩) (t ⟨j, by omega⟩), q45 hK (θ + Real.pi) = q := by
    intro i j hij hj hall
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨q45 hK (t 0 + Real.pi), fun θ hθ => by
        have : θ = t 0 := le_antisymm hθ.2 hθ.1
        rw [this]⟩
    | succ m ih =>
      by_cases him : i = m + 1
      · have hfin : (⟨i, by omega⟩ : Fin (n + 1)) = ⟨m + 1, Nat.lt_succ_of_le hj⟩ := Fin.ext him
        exact ⟨q45 hK (t ⟨m + 1, Nat.lt_succ_of_le hj⟩ + Real.pi), fun θ hθ => by
          rw [hfin] at hθ
          have : θ = t ⟨m + 1, Nat.lt_succ_of_le hj⟩ := le_antisymm hθ.2 hθ.1
          rw [this]⟩
      · have him' : i ≤ m := by omega
        obtain ⟨q1, hq1⟩ := ih him' (by omega) (fun k hk1 hk2 => hall k hk1 (by omega))
        have hkm : ty ⟨m, by omega⟩ = true := hall ⟨m, by omega⟩ him' (Nat.lt_succ_self m)
        have hsegm := hseg ⟨m, by omega⟩
        simp only [hkm, Bool.true_eq_false, ↓reduceIte] at hsegm
        obtain ⟨q2, hq2⟩ := hsegm
        refine ⟨q1, q61 hK (hmono.monotone (Fin.le_iff_val_le_val.mpr him'))
          (hmono.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ m))) hq1 hq2⟩
  let c0 : Bool := ty ⟨0, hn⟩
  by_cases h1 : ∃ k : Fin n, ty k ≠ c0
  · let S1 : Finset (Fin n) := Finset.univ.filter (fun k => ty k ≠ c0)
    have hS1 : S1.Nonempty := by
      obtain ⟨k, hk⟩ := h1
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let j1 : Fin n := S1.min' hS1
    have hj1_ne : ty j1 ≠ c0 := (Finset.mem_filter.mp (S1.min'_mem hS1)).2
    have hj1_pos : 0 < j1.val := by
      by_contra h
      have : j1 = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_not_pos h)
      exact hj1_ne (by rw [this])
    have hpre1 : ∀ k : Fin n, k.val < j1.val → ty k = c0 := by
      intro k hk
      by_contra hne
      have hle : j1 ≤ k := S1.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      exact absurd hle (not_le.mpr (Fin.lt_def.mpr hk))
    by_cases h2 : ∃ k : Fin n, j1.val < k.val ∧ ty k = c0
    · let S2 : Finset (Fin n) := Finset.univ.filter (fun k => j1.val < k.val ∧ ty k = c0)
      have hS2 : S2.Nonempty := by
        obtain ⟨k, hk⟩ := h2
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let j2 : Fin n := S2.min' hS2
      have hj2_prop := (Finset.mem_filter.mp (S2.min'_mem hS2)).2
      have hmid : ∀ k : Fin n, j1.val ≤ k.val → k.val < j2.val → ty k ≠ c0 := by
        intro k hk1 hk2 hEq
        by_cases hkj1 : k.val = j1.val
        · exact hj1_ne (by rw [← Fin.ext hkj1]; exact hEq)
        · have hle : j2 ≤ k := S2.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega, hEq⟩)
          exact absurd hle (not_le.mpr (Fin.lt_def.mpr hk2))
      right
      refine ⟨t 0, t j1.castSucc, t j2.castSucc, t j2.succ, ht0.ge,
        hmono (by rw [Fin.lt_def, Fin.val_zero, Fin.val_castSucc]; exact hj1_pos),
        hmono (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc]; exact hj2_prop.1),
        hmono (Fin.castSucc_lt_succ (i := j2)),
        by rw [← htn]; exact hmono.monotone (Fin.le_last _), ?_⟩
      cases hc0 : c0
      · right
        refine ⟨?_, ?_, ?_⟩
        · exact hconst_false 0 j1.val (Nat.zero_le _) j1.isLt.le
            (fun k _ hk2 => by rw [hpre1 k hk2, hc0])
        · exact hconst_true j1.val j2.val hj2_prop.1.le j2.isLt.le
            (fun k hk1 hk2 => by
              have := hmid k hk1 hk2
              rw [hc0] at this
              cases hty : ty k <;> simp_all)
        · have hs := hseg j2
          rw [hj2_prop.2, hc0] at hs
          simpa using hs
      · left
        refine ⟨?_, ?_, ?_⟩
        · exact hconst_true 0 j1.val (Nat.zero_le _) j1.isLt.le
            (fun k _ hk2 => by rw [hpre1 k hk2, hc0])
        · exact hconst_false j1.val j2.val hj2_prop.1.le j2.isLt.le
            (fun k hk1 hk2 => by
              have := hmid k hk1 hk2
              rw [hc0] at this
              cases hty : ty k <;> simp_all)
        · have hs := hseg j2
          rw [hj2_prop.2, hc0] at hs
          simpa using hs
    · push Not at h2
      left
      refine ⟨t j1.castSucc, ⟨by rw [← ht0]; exact hmono.monotone (Fin.zero_le _),
        by rw [← htn]; exact hmono.monotone (Fin.le_last _)⟩, ?_⟩
      cases hc0 : c0
      · left
        refine ⟨?_, ?_⟩
        · rw [← ht0]
          exact hconst_false 0 j1.val (Nat.zero_le _) j1.isLt.le
            (fun k _ hk2 => by rw [hpre1 k hk2, hc0])
        · rw [← htn]
          exact hconst_true j1.val n j1.isLt.le le_rfl (fun k hk1 _ => by
            by_cases hkj1 : k.val = j1.val
            · have : k = j1 := Fin.ext hkj1
              rw [this]; cases hty : ty j1 <;> simp_all
            · have := h2 k (by omega)
              rw [hc0] at this
              cases hty : ty k <;> simp_all)
      · right
        refine ⟨?_, ?_⟩
        · rw [← ht0]
          exact hconst_true 0 j1.val (Nat.zero_le _) j1.isLt.le
            (fun k _ hk2 => by rw [hpre1 k hk2, hc0])
        · rw [← htn]
          exact hconst_false j1.val n j1.isLt.le le_rfl (fun k hk1 _ => by
            by_cases hkj1 : k.val = j1.val
            · have : k = j1 := Fin.ext hkj1
              rw [this]; cases hty : ty j1 <;> simp_all
            · have := h2 k (by omega)
              rw [hc0] at this
              cases hty : ty k <;> simp_all)
  · push Not at h1
    left
    cases hc0 : c0
    · refine ⟨b, ⟨hab.le, le_rfl⟩, Or.inl ⟨?_, ?_⟩⟩
      · rw [← ht0, ← htn]
        exact hconst_false 0 n (Nat.zero_le _) le_rfl (fun k _ _ => by rw [h1 k, hc0])
      · exact ⟨q45 hK (b + Real.pi), fun θ hθ => by
          have : θ = b := le_antisymm hθ.2 hθ.1
          rw [this]⟩
    · refine ⟨a, ⟨le_rfl, hab.le⟩, Or.inl ⟨?_, ?_⟩⟩
      · exact ⟨q45 hK a, fun θ hθ => by
          have : θ = a := le_antisymm hθ.2 hθ.1
          rw [this]⟩
      · rw [← ht0, ← htn]
        exact hconst_true 0 n (Nat.zero_le _) le_rfl (fun k _ _ => by rw [h1 k, hc0])

lemma q63 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a < Real.pi)
    (hp : ∃ p : Plane, ∀ θ ∈ Set.Icc a b, q45 hK θ = p) :
    b - a ≤ Real.pi / 3 := by
  obtain ⟨p, hp⟩ := hp
  have hpa : q45 hK a = p := hp a ⟨le_rfl, hab⟩
  have hpb : q45 hK b = p := hp b ⟨hab, le_rfl⟩
  have hsub_a := q49 hK a
  have hsub_b := q49 hK b
  have hdiff : q45 hK (a + Real.pi) - q45 hK (b + Real.pi) = w • (q7 b - q7 a) := by
    rw [smul_sub, ← hsub_a, ← hsub_b, hpa, hpb]
    abel
  have hdiam : ‖q45 hK (a + Real.pi) - q45 hK (b + Real.pi)‖ ≤ w :=
    q38 hK (q46 hK (a + Real.pi)) (q46 hK (b + Real.pi))
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hK.1] at hdiam
  have hle1 : ‖q7 b - q7 a‖ ≤ 1 := by nlinarith [hK.1]
  have hsq : ‖q7 b - q7 a‖ ^ 2 = 2 - 2 * Real.cos (b - a) := by
    rw [norm_sub_sq_real, q13, q13, q18]
    ring
  have hcos : 1 / 2 ≤ Real.cos (b - a) := by
    nlinarith [norm_nonneg (q7 b - q7 a)]
  by_contra hgt
  push Not at hgt
  have hlt_cos : Real.cos (b - a) < Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith, hlen.le⟩ hgt
  rw [Real.cos_pi_div_three] at hlt_cos
  linarith

lemma q64 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a < Real.pi)
    (hq : ∃ q : Plane, ∀ θ ∈ Set.Icc a b, q45 hK (θ + Real.pi) = q) :
    b - a ≤ Real.pi / 3 := by
  obtain ⟨q, hq⟩ := hq
  have h := q63 hK (a := a + Real.pi) (b := b + Real.pi)
    (by linarith) (by linarith) ⟨q, fun θ hθ => by
      have : θ = (θ - Real.pi) + Real.pi := by ring
      rw [this]
      exact hq (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
  linarith

-- Section 3: Area Formula for Piecewise-C2 Constant-Width Bodies

structure PiecewiseCW (M : Set Plane) (w : ℝ) where
  hK : BodyOfWidth M w
  h0 : (0 : Plane) ∈ interior M
  m : ℕ
  hm : 0 < m
  τ : Fin (m + 1) → ℝ
  hτ0 : τ 0 = 0
  hτm : τ ⟨m, Nat.lt_succ_self m⟩ = 2 * Real.pi
  hτ_mono : StrictMono τ
  ρ : Fin m → ℝ
  hρ_nn : ∀ j : Fin m, 0 ≤ ρ j
  hρ_eq : ∀ j : Fin m, ∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ),
    HasDerivAt (deriv (q39 M)) (ρ j - q39 M θ) θ

lemma q65 {M : Set Plane} {w : ℝ}
    (hM : BodyOfWidth M w) (h0 : (0 : Plane) ∈ interior M) (θ : ℝ) :
    0 < q39 M θ := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  obtain ⟨r, hr, hball⟩ := h0
  have hmem : (r / 2) • q7 θ ∈ M := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
      q13, mul_one]
    linarith
  have hle := q43 hM hmem θ
  rw [inner_smul_right, real_inner_self_eq_norm_sq, q13, one_pow, mul_one] at hle
  linarith

lemma q66 {M : Set Plane} {w : ℝ} (P : PiecewiseCW M w)
    (j : Fin P.m) {θ : ℝ} (hθ : θ ∈ Set.Ioo (P.τ j.castSucc) (P.τ j.succ)) :
    HasDerivAt (q45 P.hK) (P.ρ j • q8 θ) θ := by
  have h1 : HasDerivAt (q39 M) (deriv (q39 M) θ) θ := by
    have hd := q54 P.hK θ
    rwa [hd.deriv]
  have h2 : HasDerivAt (deriv (q39 M)) (P.ρ j - q39 M θ) θ := P.hρ_eq j θ hθ
  have he1 : HasDerivAt q7 (q8 θ) θ := q9 θ
  have he2 : HasDerivAt q8 (-q7 θ) θ := q10 θ
  have hcomb : HasDerivAt (fun t => q39 M t • q7 t + deriv (q39 M) t • q8 t)
      (P.ρ j • q8 θ) θ :=
    ((h1.smul he1).add (h2.smul he2)).congr_deriv (by rw [sub_smul, smul_neg]; abel)
  exact hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall (q55 P.hK))

lemma q67 {M : Set Plane} {w : ℝ} (hM : BodyOfWidth M w) (θ : ℝ) :
    q45 hM θ ∈ frontier M := by
  refine ⟨subset_closure (q46 hM θ), ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨r, hr, hball⟩ := hint
  have hmem : q45 hM θ + (r / 2) • q7 θ ∈ M := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), q13, mul_one]
    linarith
  have hle := q43 hM hmem θ
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, q13, one_pow,
    mul_one, q47 hM θ] at hle
  linarith

lemma q68 {M : Set Plane} {w : ℝ}
    (hM : BodyOfWidth M w) (h0 : (0 : Plane) ∈ interior M)
    {x : Plane} (hx : x ∈ M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • x ∈ interior M := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0 ⊢
  obtain ⟨r, hr, hball⟩ := h0
  refine ⟨(1 - t) * r, mul_pos (by linarith) hr, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let z : Plane := (1 - t)⁻¹ • (y - t • x)
  have hz : z ∈ M := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by linarith))]
    exact (inv_mul_lt_iff₀ (by linarith)).mpr hy
  have hy_eq : y = t • x + (1 - t) • z := by
    simp only [z, smul_smul, mul_inv_cancel₀ (by linarith : 1 - t ≠ 0), one_smul]
    abel
  rw [hy_eq]
  exact hM.2.2.1 hx hz ht0 (by linarith) (by ring)

lemma q69 {M : Set Plane} {w : ℝ}
    (hM : BodyOfWidth M w) (h0 : (0 : Plane) ∈ interior M) :
    MeasureTheory.volume M = MeasureTheory.volume (interior M) := by
  apply le_antisymm _ (MeasureTheory.measure_mono interior_subset)
  have hfin : MeasureTheory.volume M ≠ ⊤ := hM.2.1.measure_lt_top.ne
  by_contra hlt
  push Not at hlt
  have hle : ∀ t : ℝ, 0 < t → t < 1 →
      ENNReal.ofReal (t ^ 2) * MeasureTheory.volume M ≤ MeasureTheory.volume (interior M) := by
    intro t ht0 ht1
    have hsub : t • M ⊆ interior M := by
      rintro _ ⟨x, hx, rfl⟩
      exact q68 hM h0 hx ht0.le ht1
    have hsc := MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume ht0.le M
    simp only [finrank_euclideanSpace_fin] at hsc
    calc ENNReal.ofReal (t ^ 2) * MeasureTheory.volume M
        = MeasureTheory.volume (t • M) := hsc.symm
      _ ≤ MeasureTheory.volume (interior M) := MeasureTheory.measure_mono hsub
  have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ 2) *
      MeasureTheory.volume M) Filter.atTop (𝓝 (1 * MeasureTheory.volume M)) := by
    apply ENNReal.Tendsto.mul_const _ (Or.inr hfin)
    have h1 : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) ^ 2) Filter.atTop (𝓝 (1 : ℝ)) := by
      have h0' : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hsub' := (tendsto_const_nhds (x := (1 : ℝ))).sub h0'
      simpa using hsub'.pow 2
    have h2 := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp h1
    simpa [Function.comp_def] using h2
  rw [one_mul] at htend
  have hle_lim : MeasureTheory.volume M ≤ MeasureTheory.volume (interior M) :=
    le_of_tendsto htend (Filter.Eventually.of_forall fun n => hle _ (by
      have hdiv : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith))
  exact not_lt.mpr hle_lim hlt

lemma q70 {M : Set Plane} {w : ℝ}
    (hM : BodyOfWidth M w) {z : Plane} (hz : z ∈ frontier M) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), z = q45 hM θ := by
  have hzM : z ∈ M := by rw [← hM.2.1.isClosed.closure_eq]; exact hz.1
  obtain ⟨f, hf1⟩ := geometric_hahn_banach_open_point hM.2.2.1.interior isOpen_interior hz.2
  let c : ℝ := f z
  let u0 : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    obtain ⟨p, hp⟩ := hM.2.2.2.1
    have hlt := hf1 p hp
    have hf0 : f = 0 := by
      dsimp only [u0] at h0
      rw [← (InnerProductSpace.toDual ℝ Plane).apply_symm_apply f, h0, map_zero]
    have hfp : f p = 0 := by rw [hf0]; rfl
    have hfz : f z = 0 := by rw [hf0]; rfl
    linarith
  let u : Plane := (‖u0‖⁻¹) • u0
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu0_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0_ne)]
  obtain ⟨θ', hθ'⟩ := q22 hu
  let k : ℤ := ⌊θ' / (2 * Real.pi)⌋
  let θ : ℝ := θ' - k * (2 * Real.pi)
  have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := Int.floor_le (θ' / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (θ' / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := by positivity
    dsimp only [θ, k]
    constructor
    · have := (le_div_iff₀ h2pi).mp h1; linarith
    · have := (div_lt_iff₀ h2pi).mp h2; linarith
  have he_eq : q7 θ = u := by
    rw [hθ']
    apply q4
    · simp only [q7, mkP_zero, θ]
      rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
      exact Real.cos_add_int_mul_two_pi θ' (-k)
    · simp only [q7, mkP_one, θ]
      rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
      exact Real.sin_add_int_mul_two_pi θ' (-k)
  refine ⟨θ, hθ_Icc, q48 hM hzM ?_⟩
  have hle : inner ℝ (q7 θ) z ≤ q39 M θ := q43 hM hzM θ
  have hge : ∀ x ∈ M, inner ℝ (q7 θ) x ≤ inner ℝ (q7 θ) z := by
    intro x hx
    have hcl : x ∈ closure (interior M) := by
      have := hM.2.2.1.closure_interior_eq_closure_of_nonempty_interior hM.2.2.2.1
      rw [this, hM.2.1.isClosed.closure_eq]; exact hx
    have hfx : f x ≤ f z := by
      have hcont : Continuous f := f.continuous
      have hmem : f x ∈ closure (f '' interior M) :=
        image_closure_subset_closure_image hcont ⟨x, hcl, rfl⟩
      have hsub : f '' interior M ⊆ Set.Iic c := by
        rintro _ ⟨y, hy, rfl⟩; exact (hf1 y hy).le
      exact isClosed_Iic.closure_subset_iff.mpr hsub hmem
    have hf_inner : ∀ y : Plane, f y = inner ℝ u0 y := fun y =>
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Plane) (x := y) (y := f)).symm
    rw [hf_inner, hf_inner] at hfx
    rw [he_eq]
    dsimp only [u]
    rw [inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    exact mul_le_mul_of_nonneg_left hfx (inv_nonneg.mpr (norm_nonneg u0))
  have hsupp_le := hge (q45 hM θ) (q46 hM θ)
  rw [q47 hM θ] at hsupp_le
  linarith

noncomputable def q71 (z : Plane) : ℝ × ℝ := (z 0, z 1)

lemma q72 :
    MeasureTheory.MeasurePreserving q71 MeasureTheory.volume MeasureTheory.volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma q73 : Function.Bijective q71 := by
  refine ⟨fun x y h => q4 (congr_arg Prod.fst h) (congr_arg Prod.snd h),
    fun p => ⟨q0 p.1 p.2, rfl⟩⟩

lemma q74 : Continuous q71 :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2))

lemma q75 (v : Plane) :
    MeasureTheory.volume (Submodule.span ℝ ({v} : Set Plane) : Set Plane) = 0 := by
  apply MeasureTheory.Measure.addHaar_submodule
  intro htop
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set Plane)) = 2 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  by_cases hv : v = 0
  · subst hv
    have h0 : Module.finrank ℝ (Submodule.span ℝ ({(0 : Plane)} : Set Plane)) = 0 := by
      simp
    omega
  · have h1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set Plane)) = 1 :=
      finrank_span_singleton hv
    omega

lemma q76 {M : Set Plane} {w : ℝ}
    (hM : BodyOfWidth M w)
    {x : Plane} (hx : x ∈ interior M) (hne : x ≠ 0) :
    ∃ s : ℝ, 1 < s ∧ s • x ∈ frontier M := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ r • x ∈ M}
  have h1 : (1 : ℝ) ∈ S := ⟨by norm_num, by simpa using interior_subset hx⟩
  have hneS : S.Nonempty := ⟨1, h1⟩
  obtain ⟨R, hR⟩ := hM.2.1.isBounded.subset_closedBall (0 : Plane)
  have hbdd : BddAbove S := by
    refine ⟨max R 0 / ‖x‖, fun r hr => ?_⟩
    have hmem := hR hr.2
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1] at hmem
    rw [le_div_iff₀ (norm_pos_iff.mpr hne)]
    exact hmem.trans (le_max_left _ _)
  let s := sSup S
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hM.2.1.isClosed.preimage (continuous_id.smul continuous_const))
  have hs_mem : s ∈ S := hS_closed.csSup_mem hneS hbdd
  have hs_gt : 1 < s := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    let ε := r / (2 * ‖x‖)
    have hε : 0 < ε := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hne))
    have hmem : (1 + ε) • x ∈ M := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      simp only [ε]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hne)]
      linarith
    have hle : 1 + ε ≤ s := le_csSup hbdd ⟨by linarith, hmem⟩
    linarith
  refine ⟨s, hs_gt, subset_closure hs_mem.2, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨r, hr, hball⟩ := hint
  let ε := r / (2 * ‖x‖)
  have hε : 0 < ε := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hne))
  have hmem : (s + ε) • x ∈ M := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    simp only [ε]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hne)]
    linarith
  have hle : s + ε ≤ s := le_csSup hbdd ⟨by linarith, hmem⟩
  linarith

lemma q77 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) (heq : f' = g') : HasFDerivAt f g' x :=
  heq ▸ h

lemma q78 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {s : Set E} {x : E}
    (h : HasFDerivWithinAt f f' s x) (heq : f' = g') : HasFDerivWithinAt f g' s x :=
  heq ▸ h

set_option maxHeartbeats 4000000 in
lemma q79 {M : Set Plane} {w : ℝ} (P : PiecewiseCW M w) :
    MeasureTheory.volume M =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        ∑ j : Fin P.m, ∫ θ in P.τ j.castSucc..P.τ j.succ, q39 M θ * P.ρ j) := by
  rw [q69 P.hK P.h0]
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => q71 (p.1 • q45 P.hK p.2)
  let S : Fin P.m → Set (ℝ × ℝ) := fun j =>
    Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (P.τ j.castSucc) (P.τ j.succ)
  let posIdx : Finset (Fin P.m) := Finset.univ.filter (fun j => 0 < P.ρ j)
  have hconst_zero : ∀ j : Fin P.m, P.ρ j = 0 →
      ∀ θ ∈ Set.Icc (P.τ j.castSucc) (P.τ j.succ), q45 P.hK θ = q45 P.hK (P.τ j.castSucc) := by
    intro j hρ0 θ hθ
    have hcoord : ∀ idx : Fin 2, (q45 P.hK θ) idx = (q45 P.hK (P.τ j.castSucc)) idx := by
      intro idx
      have hcont : ContinuousOn (fun t => (q45 P.hK t) idx) (Set.Icc (P.τ j.castSucc) (P.τ j.succ)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) idx).comp (q53 P.hK)).continuousOn
      have hderiv0 : ∀ x ∈ Set.Ioo (P.τ j.castSucc) (P.τ j.succ),
          HasDerivAt (fun t => (q45 P.hK t) idx) 0 x := by
        intro x hx
        have hd := q66 P j hx
        rw [hρ0, zero_smul] at hd
        let Lidx : Plane →L[ℝ] ℝ :=
          { toLinearMap :=
              { toFun := fun z => z idx
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            cont := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) idx }
        have hc : HasDerivAt (fun t => (q45 P.hK t) idx) (Lidx 0) x :=
          Lidx.hasFDerivAt.comp_hasDerivAt x hd
        rwa [map_zero] at hc
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (P.τ j.castSucc) (P.τ j.succ)) hcont
        (fun x hx => (hderiv0 x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hderiv0 x (by rwa [interior_Icc] at hx)).deriv])
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (P.τ j.castSucc) (P.τ j.succ)) hcont
        (fun x hx => (hderiv0 x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hderiv0 x (by rwa [interior_Icc] at hx)).deriv])
      have hleft : P.τ j.castSucc ∈ Set.Icc (P.τ j.castSucc) (P.τ j.succ) :=
        ⟨le_rfl, (P.hτ_mono (Fin.castSucc_lt_succ (i := j))).le⟩
      exact le_antisymm (hanti hleft hθ hθ.1) (hmono hleft hθ hθ.1)
    exact q4 (hcoord 0) (hcoord 1)
  have hΨ_inj : ∀ j1 ∈ posIdx, ∀ j2 ∈ posIdx, ∀ p1 ∈ S j1, ∀ p2 ∈ S j2,
      Ψ p1 = Ψ p2 → j1 = j2 ∧ p1 = p2 := by
    intro j1 hj1 j2 hj2 p1 hp1 p2 hp2 heq
    have hρ1 : 0 < P.ρ j1 := (Finset.mem_filter.mp hj1).2
    have hρ2 : 0 < P.ρ j2 := (Finset.mem_filter.mp hj2).2
    have hvec : p1.1 • q45 P.hK p1.2 = p2.1 • q45 P.hK p2.2 := q73.1 heq
    have ht_eq : p1.1 = p2.1 := by
      rcases lt_trichotomy p1.1 p2.1 with hlt | heq' | hgt
      · have hfr := q67 P.hK p2.2
        have hmem : q45 P.hK p2.2 = (p1.1 / p2.1) • q45 P.hK p1.2 := by
          rw [div_eq_inv_mul, mul_smul, hvec, smul_smul, inv_mul_cancel₀ hp2.1.1.ne', one_smul]
        have hint : q45 P.hK p2.2 ∈ interior M := by
          rw [hmem]
          exact q68 P.hK P.h0 (q46 P.hK p1.2)
            (div_nonneg hp1.1.1.le hp2.1.1.le) ((div_lt_one hp2.1.1).mpr hlt)
        exact absurd hint hfr.2
      · exact heq'
      · have hfr := q67 P.hK p1.2
        have hmem : q45 P.hK p1.2 = (p2.1 / p1.1) • q45 P.hK p2.2 := by
          rw [div_eq_inv_mul, mul_smul, ← hvec, smul_smul, inv_mul_cancel₀ hp1.1.1.ne', one_smul]
        have hint : q45 P.hK p1.2 ∈ interior M := by
          rw [hmem]
          exact q68 P.hK P.h0 (q46 P.hK p2.2)
            (div_nonneg hp2.1.1.le hp1.1.1.le) ((div_lt_one hp1.1.1).mpr hgt)
        exact absurd hint hfr.2
    have hpt_eq : q45 P.hK p1.2 = q45 P.hK p2.2 := by
      rw [ht_eq] at hvec
      exact smul_right_injective Plane hp2.1.1.ne' hvec
    have hno_const : ∀ (j : Fin P.m), 0 < P.ρ j → ∀ {a b : ℝ},
        P.τ j.castSucc < a → a < b → b < P.τ j.succ →
        (∀ θ ∈ Set.Icc a b, q45 P.hK θ = q45 P.hK a) → False := by
      intro j hρj a b ha hab hb hconst
      let mid := (a + b) / 2
      have hmid : mid ∈ Set.Ioo (P.τ j.castSucc) (P.τ j.succ) :=
        ⟨by simp only [mid]; linarith, by simp only [mid]; linarith⟩
      have hd1 := q66 P j hmid
      have hd2 : HasDerivAt (q45 P.hK) 0 mid := by
        have hev : q45 P.hK =ᶠ[𝓝 mid] fun _ => q45 P.hK a := by
          filter_upwards [Ioo_mem_nhds (by simp only [mid]; linarith : a < mid)
            (by simp only [mid]; linarith : mid < b)] with x hx
          exact hconst x ⟨hx.1.le, hx.2.le⟩
        exact (hasDerivAt_const mid (q45 P.hK a)).congr_of_eventuallyEq hev
      have h0 : P.ρ j • q8 mid = 0 := hd1.unique hd2
      have hnorm := congr_arg norm h0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρj, q14, mul_one, norm_zero] at hnorm
      linarith
    have hθ_eq : p1.2 = p2.2 := by
      have h1_bounds : 0 < p1.2 ∧ p1.2 < 2 * Real.pi := by
        have h0le : 0 ≤ P.τ j1.castSucc := by rw [← P.hτ0]; exact P.hτ_mono.monotone (Fin.zero_le _)
        have hle2 : P.τ j1.succ ≤ 2 * Real.pi := by rw [← P.hτm]; exact P.hτ_mono.monotone (Fin.le_last _)
        exact ⟨by linarith [hp1.2.1], by linarith [hp1.2.2]⟩
      have h2_bounds : 0 < p2.2 ∧ p2.2 < 2 * Real.pi := by
        have h0le : 0 ≤ P.τ j2.castSucc := by rw [← P.hτ0]; exact P.hτ_mono.monotone (Fin.zero_le _)
        have hle2 : P.τ j2.succ ≤ 2 * Real.pi := by rw [← P.hτm]; exact P.hτ_mono.monotone (Fin.le_last _)
        exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
      rcases lt_trichotomy p1.2 p2.2 with hlt | heq' | hgt
      · exfalso
        rcases lt_trichotomy (p2.2 - p1.2) Real.pi with hpi | hpi | hpi
        · have hc := q57 P.hK hlt.le hpi rfl hpt_eq.symm
          exact hno_const j1 hρ1 (a := p1.2) (b := (p1.2 + min (P.τ j1.succ) p2.2) / 2)
            hp1.2.1
            (by linarith [lt_min hp1.2.2 hlt])
            (by linarith [min_le_left (P.τ j1.succ) p2.2, hp1.2.2])
            (fun θ hθ => hc θ ⟨hθ.1, hθ.2.trans (by linarith [min_le_right (P.τ j1.succ) p2.2])⟩)
        · have hsub := q49 P.hK p1.2
          have : p1.2 + Real.pi = p2.2 := by linarith
          rw [this, hpt_eq, sub_self] at hsub
          have hnorm := congr_arg norm hsub.symm
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.hK.1, q13, mul_one, norm_zero] at hnorm
          linarith [P.hK.1]
        · have hpt2 : q45 P.hK (p1.2 + 2 * Real.pi) = q45 P.hK p2.2 := by
            rw [q50, hpt_eq]
          have hc := q57 P.hK (by linarith) (by linarith) rfl hpt2
          have hle2 : P.τ j2.succ ≤ 2 * Real.pi := by rw [← P.hτm]; exact P.hτ_mono.monotone (Fin.le_last _)
          exact hno_const j2 hρ2 (a := p2.2) (b := (p2.2 + P.τ j2.succ) / 2)
            hp2.2.1 (by linarith [hp2.2.2]) (by linarith [hp2.2.2])
            (fun θ hθ => hc θ ⟨hθ.1, hθ.2.trans (by linarith)⟩)
      · exact heq'
      · exfalso
        rcases lt_trichotomy (p1.2 - p2.2) Real.pi with hpi | hpi | hpi
        · have hc := q57 P.hK hgt.le hpi rfl hpt_eq
          exact hno_const j2 hρ2 (a := p2.2) (b := (p2.2 + min (P.τ j2.succ) p1.2) / 2)
            hp2.2.1
            (by linarith [lt_min hp2.2.2 hgt])
            (by linarith [min_le_left (P.τ j2.succ) p1.2, hp2.2.2])
            (fun θ hθ => hc θ ⟨hθ.1, hθ.2.trans (by linarith [min_le_right (P.τ j2.succ) p1.2])⟩)
        · have hsub := q49 P.hK p2.2
          have : p2.2 + Real.pi = p1.2 := by linarith
          rw [this, ← hpt_eq, sub_self] at hsub
          have hnorm := congr_arg norm hsub.symm
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.hK.1, q13, mul_one, norm_zero] at hnorm
          linarith [P.hK.1]
        · have hpt1 : q45 P.hK (p2.2 + 2 * Real.pi) = q45 P.hK p1.2 := by
            rw [q50, ← hpt_eq]
          have hc := q57 P.hK (by linarith) (by linarith) rfl hpt1
          have hle1 : P.τ j1.succ ≤ 2 * Real.pi := by rw [← P.hτm]; exact P.hτ_mono.monotone (Fin.le_last _)
          exact hno_const j1 hρ1 (a := p1.2) (b := (p1.2 + P.τ j1.succ) / 2)
            hp1.2.1 (by linarith [hp1.2.2]) (by linarith [hp1.2.2])
            (fun θ hθ => hc θ ⟨hθ.1, hθ.2.trans (by linarith)⟩)
    have hj_eq : j1 = j2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : j1.succ ≤ j2.castSucc := by
          rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]
          exact Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
        have := P.hτ_mono.monotone hle
        linarith [hp1.2.2, hp2.2.1, hθ_eq]
      · have hle : j2.succ ≤ j1.castSucc := by
          rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]
          exact Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
        have := P.hτ_mono.monotone hle
        linarith [hp2.2.2, hp1.2.1, hθ_eq]
    exact ⟨hj_eq, Prod.ext ht_eq hθ_eq⟩
  have hvol_j : ∀ j ∈ posIdx,
      MeasureTheory.volume (Ψ '' S j) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ θ in P.τ j.castSucc..P.τ j.succ, q39 M θ * P.ρ j) := by
    intro j hj
    have hρj : 0 < P.ρ j := (Finset.mem_filter.mp hj).2
    let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q71 (q45 P.hK p.2)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (q71 ((p.1 * P.ρ j) • q8 p.2))
    have hf' : ∀ p ∈ S j, HasFDerivWithinAt Ψ (f' p) (S j) p := by
      intro p hp
      have hd_pt := q66 P j hp.2
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q45 P.hK q.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.ρ j • q8 p.2)) p := by
        refine q77 (hd_pt.hasFDerivAt.comp p hasFDerivAt_snd) ?_
        ext v <;> simp
      have hsmul : HasFDerivAt (fun q : ℝ × ℝ => q.1 • q45 P.hK q.2)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q45 P.hK p.2) +
           p.1 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.ρ j • q8 p.2))) p :=
        q77 (h1.smul h2) (add_comm _ _)
      let LtoP : Plane →L[ℝ] (ℝ × ℝ) :=
        { toLinearMap :=
            { toFun := q71
              map_add' := fun x y => by simp [q71]
              map_smul' := fun r x => by simp [q71] }
          cont := q74 }
      have hLtoP : ∀ z, LtoP z = q71 z := fun _ => rfl
      have hcomp := (LtoP.hasFDerivAt.comp p hsmul).hasFDerivWithinAt (s := S j)
      refine q78 hcomp ?_
      dsimp only [f']
      ext v <;> simp [hLtoP, q71] <;> ring
    have hdet : ∀ p : ℝ × ℝ, (f' p).det = p.1 * P.ρ j * q39 M p.2 := by
      intro p
      let Mmat : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(q45 P.hK p.2) 0, -(p.1 * P.ρ j * Real.sin p.2);
           (q45 P.hK p.2) 1, p.1 * P.ρ j * Real.cos p.2]
      have hf'_eq : f' p = (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) Mmat).toContinuousLinearMap := by
        dsimp only [Mmat]
        rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
        ext v <;> simp [f', q71, q8, mkP_zero, mkP_one] <;> ring
      rw [hf'_eq, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin]
      dsimp only [Mmat]
      rw [Matrix.det_fin_two_of]
      have hin := q47 P.hK p.2
      rw [q5, q7, mkP_zero, mkP_one] at hin
      rw [← hin]; ring
    have hS_meas : MeasurableSet (S j) := measurableSet_Ioo.prod measurableSet_Ioo
    have hinj_j : Set.InjOn Ψ (S j) := fun p1 hp1 p2 hp2 heq => (hΨ_inj j hj j hj p1 hp1 p2 hp2 heq).2
    have hlint := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul MeasureTheory.volume
      hS_meas hf' hinj_j (fun _ => 1)
    simp only [MeasureTheory.setLIntegral_one, mul_one] at hlint
    rw [hlint]
    have hcongr : ∀ p ∈ S j, ENNReal.ofReal |(f' p).det| =
        ENNReal.ofReal p.1 * ENNReal.ofReal (q39 M p.2 * P.ρ j) := by
      intro p hp
      rw [hdet p]
      have hspos := q65 P.hK P.h0 p.2
      rw [abs_of_pos (mul_pos (mul_pos hp.1.1 hρj) hspos), ← ENNReal.ofReal_mul hp.1.1.le]
      congr 1; ring
    rw [MeasureTheory.setLIntegral_congr_fun hS_meas hcongr, MeasureTheory.Measure.volume_eq_prod]
    rw [← MeasureTheory.Measure.prod_restrict]
    have hf_m : AEMeasurable (fun t : ℝ => ENNReal.ofReal t)
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by fun_prop
    have hg_m : AEMeasurable (fun θ : ℝ => ENNReal.ofReal (q39 M θ * P.ρ j))
        (MeasureTheory.volume.restrict (Set.Ioo (P.τ j.castSucc) (P.τ j.succ))) :=
      ((q52 P.hK).mul continuous_const).measurable.ennreal_ofReal.aemeasurable
    rw [MeasureTheory.lintegral_prod_mul (f := fun t : ℝ => ENNReal.ofReal t)
      (g := fun θ : ℝ => ENNReal.ofReal (q39 M θ * P.ρ j)) hf_m hg_m]
    have hI1 : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal t = ENNReal.ofReal (1 / 2 : ℝ) := by
      have hint_I1 : MeasureTheory.IntegrableOn (fun t : ℝ => t) (Set.Ioo (0 : ℝ) 1)
          MeasureTheory.volume :=
        continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hae_I1 : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ t :=
        MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ht.1.le
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_I1 hae_I1,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_id]
      norm_num
    have hI2 : ∫⁻ θ in Set.Ioo (P.τ j.castSucc) (P.τ j.succ), ENNReal.ofReal (q39 M θ * P.ρ j) =
        ENNReal.ofReal (∫ θ in P.τ j.castSucc..P.τ j.succ, q39 M θ * P.ρ j) := by
      have hle := (P.hτ_mono (Fin.castSucc_lt_succ (i := j))).le
      have hint_I2 : MeasureTheory.IntegrableOn (fun θ : ℝ => q39 M θ * P.ρ j)
          (Set.Ioo (P.τ j.castSucc) (P.τ j.succ)) MeasureTheory.volume :=
        (((q52 P.hK).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (f := fun θ : ℝ => q39 M θ * P.ρ j)
        hint_I2
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ =>
          mul_nonneg (q65 P.hK P.h0 θ).le hρj.le)]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
    rw [hI1, hI2, ← ENNReal.ofReal_mul (by norm_num)]
  have hsub_int : ∀ j ∈ posIdx, Ψ '' S j ⊆ q71 '' interior M := by
    rintro j _ _ ⟨p, hp, rfl⟩
    exact ⟨p.1 • q45 P.hK p.2, q68 P.hK P.h0 (q46 P.hK p.2)
      hp.1.1.le hp.1.2, rfl⟩
  have hvol_int : MeasureTheory.volume (interior M) = MeasureTheory.volume (q71 '' interior M) := by
    have hpre : q71 ⁻¹' (q71 '' interior M) = interior M := Set.preimage_image_eq _ q73.1
    have hmeas : MeasurableSet (q71 '' interior M) := by
      have hopen : IsOpen (q71 '' interior M) := by
        let homeo : Plane ≃ₜ (ℝ × ℝ) :=
          { toFun := q71
            invFun := fun p => q0 p.1 p.2
            left_inv := fun z => q4 rfl rfl
            right_inv := fun _ => rfl
            continuous_toFun := q74
            continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
              (continuous_pi fun i => by fin_cases i; exacts [continuous_fst, continuous_snd]) }
        exact homeo.isOpenMap _ isOpen_interior
      exact hopen.measurableSet
    conv_lhs => rw [← hpre]
    rw [q72.measure_preimage hmeas.nullMeasurableSet]
  rw [hvol_int]
  let U : Set (ℝ × ℝ) := ⋃ j ∈ posIdx, Ψ '' S j
  have hU_sub : U ⊆ q71 '' interior M := Set.iUnion₂_subset hsub_int
  have hdiff_zero : MeasureTheory.volume ((q71 '' interior M) \ U) = 0 := by
    let bad : Set Plane := ⋃ k : Fin (P.m + 1), (Submodule.span ℝ ({q45 P.hK (P.τ k)} : Set Plane) : Set Plane)
    have hsub_bad : (q71 '' interior M) \ U ⊆ q71 '' bad := by
      rintro y ⟨⟨x, hx, rfl⟩, hyU⟩
      refine ⟨x, ?_, rfl⟩
      by_cases hx0 : x = 0
      · subst hx0
        exact Set.mem_iUnion.mpr ⟨0, Submodule.zero_mem _⟩
      · obtain ⟨s, hs1, hsfr⟩ := q76 P.hK hx hx0
        obtain ⟨θ, hθ_Icc, hθ_eq⟩ := q70 P.hK hsfr
        have hex_j : ∃ j : Fin P.m, θ ∈ Set.Icc (P.τ j.castSucc) (P.τ j.succ) := by
          have hS : (Finset.univ.filter (fun k : Fin (P.m + 1) => P.τ k ≤ θ)).Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [P.hτ0]; exact hθ_Icc.1⟩⟩
          let k := (Finset.univ.filter (fun k : Fin (P.m + 1) => P.τ k ≤ θ)).max' hS
          have hk_le : P.τ k ≤ θ := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
          by_cases hkm : k.val = P.m
          · have hk_eq : k = ⟨P.m, Nat.lt_succ_self P.m⟩ := Fin.ext hkm
            have hθ_eq_2pi : θ = 2 * Real.pi := by
              have : 2 * Real.pi ≤ θ := by rwa [← P.hτm, ← hk_eq]
              linarith [hθ_Icc.2]
            refine ⟨⟨P.m - 1, Nat.sub_lt P.hm zero_lt_one⟩, ?_, ?_⟩
            · have : P.τ (⟨P.m - 1, Nat.sub_lt P.hm zero_lt_one⟩ : Fin P.m).castSucc ≤
                  P.τ ⟨P.m, Nat.lt_succ_self P.m⟩ :=
                P.hτ_mono.monotone (by simp [Fin.le_iff_val_le_val])
              rw [P.hτm] at this; linarith
            · have hpm := P.hm
              have : (⟨P.m - 1, Nat.sub_lt P.hm zero_lt_one⟩ : Fin P.m).succ =
                  ⟨P.m, Nat.lt_succ_self P.m⟩ := Fin.ext (by simp; omega)
              rw [this, P.hτm, hθ_eq_2pi]
          · have hk_lt : k.val < P.m := by omega
            let j : Fin P.m := ⟨k.val, hk_lt⟩
            refine ⟨j, hk_le, ?_⟩
            by_contra hgt
            push Not at hgt
            have hmem : j.succ ∈ Finset.univ.filter (fun k : Fin (P.m + 1) => P.τ k ≤ θ) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
            have hle_max : j.succ ≤ k := Finset.le_max' _ _ hmem
            have hval_le : k.val + 1 ≤ k.val := Fin.le_iff_val_le_val.mp hle_max
            omega
        obtain ⟨j, hj1, hj2⟩ := hex_j
        have hx_eq : x = s⁻¹ • q45 P.hK θ := by
          rw [← hθ_eq, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        by_cases hθ_end : θ = P.τ j.castSucc ∨ θ = P.τ j.succ
        · rcases hθ_end with rfl | rfl
          · exact Set.mem_iUnion.mpr ⟨j.castSucc, hx_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
          · exact Set.mem_iUnion.mpr ⟨j.succ, hx_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
        · push Not at hθ_end
          have hθ_oo : θ ∈ Set.Ioo (P.τ j.castSucc) (P.τ j.succ) :=
            ⟨lt_of_le_of_ne hj1 hθ_end.1.symm, lt_of_le_of_ne hj2 hθ_end.2⟩
          by_cases hρ0 : P.ρ j = 0
          · have hpt := hconst_zero j hρ0 θ ⟨hj1, hj2⟩
            rw [hpt] at hx_eq
            exact Set.mem_iUnion.mpr ⟨j.castSucc, hx_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
          · exfalso
            have hj_pos : j ∈ posIdx :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (P.hρ_nn j) (Ne.symm hρ0)⟩
            apply hyU
            refine Set.mem_iUnion₂.mpr ⟨j, hj_pos, (s⁻¹, θ), ⟨⟨inv_pos.mpr (by linarith),
              inv_lt_one_of_one_lt₀ hs1⟩, hθ_oo⟩, ?_⟩
            simp [Ψ, hx_eq]
    have hbad_zero : MeasureTheory.volume (q71 '' bad) = 0 := by
      have hbad_meas : MeasurableSet bad := by
        apply MeasurableSet.iUnion
        intro k
        exact (Submodule.closed_of_finiteDimensional _).measurableSet
      have hpre : q71 ⁻¹' (q71 '' bad) = bad := Set.preimage_image_eq _ q73.1
      have hmeas_img : MeasurableSet (q71 '' bad) := by
        let homeo : Plane ≃ₜ (ℝ × ℝ) :=
          { toFun := q71
            invFun := fun p => q0 p.1 p.2
            left_inv := fun z => q4 rfl rfl
            right_inv := fun _ => rfl
            continuous_toFun := q74
            continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
              (continuous_pi fun i => by fin_cases i; exacts [continuous_fst, continuous_snd]) }
        exact homeo.measurableEmbedding.measurableSet_image.mpr hbad_meas
      rw [← q72.measure_preimage hmeas_img.nullMeasurableSet, hpre]
      exact MeasureTheory.measure_iUnion_null fun k => q75 _
    exact MeasureTheory.measure_mono_null hsub_bad hbad_zero
  have hvol_U : MeasureTheory.volume (q71 '' interior M) = MeasureTheory.volume U := by
    apply le_antisymm _ (MeasureTheory.measure_mono hU_sub)
    calc MeasureTheory.volume (q71 '' interior M)
        ≤ MeasureTheory.volume (U ∪ ((q71 '' interior M) \ U)) :=
          MeasureTheory.measure_mono (fun x hx => by by_cases hxU : x ∈ U <;> simp [hx, hxU])
      _ ≤ MeasureTheory.volume U + MeasureTheory.volume ((q71 '' interior M) \ U) :=
          MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume U := by rw [hdiff_zero, add_zero]
  rw [hvol_U]
  have hdisj : Set.PairwiseDisjoint (posIdx : Set (Fin P.m)) (fun j => Ψ '' S j) := by
    intro j1 hj1 j2 hj2 hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro y ⟨p1, hp1, rfl⟩ ⟨p2, hp2, heq⟩
    exact hne (hΨ_inj j1 hj1 j2 hj2 p1 hp1 p2 hp2 heq.symm).1
  have hmeas_j : ∀ j ∈ posIdx, MeasurableSet (Ψ '' S j) := by
    intro j hj
    let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q71 (q45 P.hK p.2)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (q71 ((p.1 * P.ρ j) • q8 p.2))
    have hf' : ∀ p ∈ S j, HasFDerivWithinAt Ψ (f' p) (S j) p := by
      intro p hp
      have hd_pt := q66 P j hp.2
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q45 P.hK q.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.ρ j • q8 p.2)) p := by
        refine q77 (hd_pt.hasFDerivAt.comp p hasFDerivAt_snd) ?_
        ext v <;> simp
      have hsmul : HasFDerivAt (fun q : ℝ × ℝ => q.1 • q45 P.hK q.2)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (q45 P.hK p.2) +
           p.1 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.ρ j • q8 p.2))) p :=
        q77 (h1.smul h2) (add_comm _ _)
      let LtoP : Plane →L[ℝ] (ℝ × ℝ) :=
        { toLinearMap :=
            { toFun := q71
              map_add' := fun x y => by simp [q71]
              map_smul' := fun r x => by simp [q71] }
          cont := q74 }
      have hLtoP : ∀ z, LtoP z = q71 z := fun _ => rfl
      have hcomp := (LtoP.hasFDerivAt.comp p hsmul).hasFDerivWithinAt (s := S j)
      refine q78 hcomp ?_
      dsimp only [f']
      ext v <;> simp [hLtoP, q71] <;> ring
    exact MeasureTheory.measurable_image_of_fderivWithin
      (measurableSet_Ioo.prod measurableSet_Ioo) hf'
      (fun p1 hp1 p2 hp2 heq => (hΨ_inj j hj j hj p1 hp1 p2 hp2 heq).2)
  dsimp only [U]
  rw [MeasureTheory.measure_biUnion_finset hdisj hmeas_j]
  rw [Finset.sum_congr rfl hvol_j]
  have hnn : ∀ j : Fin P.m, 0 ≤ (1 / 2 : ℝ) * ∫ θ in P.τ j.castSucc..P.τ j.succ, q39 M θ * P.ρ j := by
    intro j
    apply mul_nonneg (by norm_num)
    apply intervalIntegral.integral_nonneg (P.hτ_mono (Fin.castSucc_lt_succ (i := j))).le
    intro θ _
    exact mul_nonneg (q65 P.hK P.h0 θ).le (P.hρ_nn j)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j), ← Finset.mul_sum]
  congr 1; congr 1
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj_not
  have hρ0 : P.ρ j = 0 := by
    have hnot : ¬ (0 < P.ρ j) := fun h => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    exact le_antisymm (le_of_not_gt hnot) (P.hρ_nn j)
  simp [hρ0]

-- Section 4: Perturbation Function, Body Reconstruction, and Global Partition

noncomputable def q80 (L δ : ℝ) : ℝ :=
  Real.sin (L / 2) / (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2))

noncomputable def q81 (α1 α2 δ : ℝ) (θ : ℝ) : ℝ :=
  if θ ≤ α1 - δ then 0
  else if θ ≤ α1 then -q80 (α2 - α1) δ * (1 - Real.cos (θ - (α1 - δ)))
  else if θ ≤ α2 then -q80 (α2 - α1) δ * (Real.cos (θ - α1) - Real.cos (θ - α1 + δ)) + (1 - Real.cos (θ - α1))
  else if θ ≤ α2 + δ then -q80 (α2 - α1) δ * (1 - Real.cos (α2 + δ - θ))
  else 0

noncomputable def q82 (α1 α2 δ : ℝ) (θ : ℝ) : ℝ :=
  if θ ≤ α1 - δ then 0
  else if θ ≤ α1 then -q80 (α2 - α1) δ * Real.sin (θ - (α1 - δ))
  else if θ ≤ α2 then q80 (α2 - α1) δ * (Real.sin (θ - α1) - Real.sin (θ - α1 + δ)) + Real.sin (θ - α1)
  else if θ ≤ α2 + δ then q80 (α2 - α1) δ * Real.sin (α2 + δ - θ)
  else 0

lemma q83 (α1 α2 δ : ℝ) (hL : 0 < α2 - α1) (hδ : 0 < δ)
    (hsum : (α2 - α1) + δ < Real.pi) :
    let L := α2 - α1; let c := q80 L δ;
    (-c * (Real.cos L - Real.cos (L + δ)) + (1 - Real.cos L) = -c * (1 - Real.cos δ) ∧
    c * (Real.sin L - Real.sin (L + δ)) + Real.sin L = c * Real.sin δ) := by
  intro L c
  have hL' : 0 < L := hL
  have hsum' : L + δ < Real.pi := hsum
  have hsin_d : Real.sin (δ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_ld : Real.cos ((L + δ) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hc_mul : c * (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2)) = Real.sin (L / 2) :=
    div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hsin_d) hcos_ld)
  constructor
  · have htrig : Real.cos L - Real.cos (L + δ) - 1 + Real.cos δ =
        2 * Real.sin (L / 2) * (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2)) := by
      have h1 : Real.cos L = 1 - 2 * Real.sin (L / 2) ^ 2 := by
        have ha := Real.cos_two_mul' (L / 2); have hb := Real.sin_sq_add_cos_sq (L / 2); ring_nf at ha hb ⊢; linarith
      have h2 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
        have ha := Real.cos_two_mul' (δ / 2); have hb := Real.sin_sq_add_cos_sq (δ / 2); ring_nf at ha hb ⊢; linarith
      have h3 : Real.cos (L + δ) = Real.cos L * Real.cos δ - Real.sin L * Real.sin δ :=
        Real.cos_add L δ
      have h4 : Real.sin L = 2 * Real.sin (L / 2) * Real.cos (L / 2) := by
        have := Real.sin_two_mul (L / 2); ring_nf at this ⊢; linarith
      have h5 : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
        have := Real.sin_two_mul (δ / 2); ring_nf at this ⊢; linarith
      have h6 : Real.cos ((L + δ) / 2) =
          Real.cos (L / 2) * Real.cos (δ / 2) - Real.sin (L / 2) * Real.sin (δ / 2) := by
        rw [add_div, Real.cos_add]
      rw [h3, h1, h2, h4, h5, h6]
      ring
    have h1L : 1 - Real.cos L = 2 * Real.sin (L / 2) ^ 2 := by
      have ha := Real.cos_two_mul' (L / 2); have hb := Real.sin_sq_add_cos_sq (L / 2); ring_nf at ha hb ⊢; linarith
    have hkey : c * (Real.cos L - Real.cos (L + δ) - 1 + Real.cos δ) = 1 - Real.cos L := by
      rw [htrig, h1L]
      calc c * (2 * Real.sin (L / 2) * (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2)))
          = 2 * Real.sin (L / 2) * (c * (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2))) := by ring
        _ = 2 * Real.sin (L / 2) * Real.sin (L / 2) := by rw [hc_mul]
        _ = 2 * Real.sin (L / 2) ^ 2 := by ring
    linarith
  · have htrig : Real.sin (L + δ) - Real.sin L + Real.sin δ =
        2 * Real.cos (L / 2) * (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2)) := by
      have h1 : Real.cos L = 2 * Real.cos (L / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (L / 2); ring_nf at this ⊢; linarith
      have h2 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
        have ha := Real.cos_two_mul' (δ / 2); have hb := Real.sin_sq_add_cos_sq (δ / 2); ring_nf at ha hb ⊢; linarith
      have h3 : Real.sin (L + δ) = Real.sin L * Real.cos δ + Real.cos L * Real.sin δ :=
        Real.sin_add L δ
      have h4 : Real.sin L = 2 * Real.sin (L / 2) * Real.cos (L / 2) := by
        have := Real.sin_two_mul (L / 2); ring_nf at this ⊢; linarith
      have h5 : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
        have := Real.sin_two_mul (δ / 2); ring_nf at this ⊢; linarith
      have h6 : Real.cos ((L + δ) / 2) =
          Real.cos (L / 2) * Real.cos (δ / 2) - Real.sin (L / 2) * Real.sin (δ / 2) := by
        rw [add_div, Real.cos_add]
      rw [h3, h1, h2, h4, h5, h6]
      ring
    have hsL : Real.sin L = 2 * Real.sin (L / 2) * Real.cos (L / 2) := by
      have := Real.sin_two_mul (L / 2); ring_nf at this ⊢; linarith
    have hkey : c * (Real.sin (L + δ) - Real.sin L + Real.sin δ) = Real.sin L := by
      rw [htrig, hsL]
      calc c * (2 * Real.cos (L / 2) * (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2)))
          = 2 * Real.cos (L / 2) * (c * (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2))) := by ring
        _ = 2 * Real.cos (L / 2) * Real.sin (L / 2) := by rw [hc_mul]
        _ = 2 * Real.sin (L / 2) * Real.cos (L / 2) := by ring
    linarith

lemma q84 {f : ℝ → ℝ} {x : ℝ}
    (h1 : ContinuousWithinAt f (Set.Iic x) x)
    (h2 : ContinuousWithinAt f (Set.Ici x) x) : ContinuousAt f x := by
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
  exact h1.union h2

lemma q85 {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (f j.succ - f j.castSucc) = f ⟨m, Nat.lt_succ_self m⟩ - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [ih (fun i => f i.castSucc)]
    have h1 : (Fin.last k).succ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext rfl
    have h2 : (Fin.last k).castSucc = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
    rw [h1, h2, Fin.castSucc_zero]
    ring

lemma q86 {α : Type*} {f : ℝ → α} {T : ℝ}
    (hper : ∀ x, f (x + T) = f x) (n : ℤ) (y : ℝ) :
    f (y + n * T) = f y := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : y + (((k : ℤ) + 1 : ℤ) : ℝ) * T = (y + ((k : ℤ) : ℝ) * T) + T := by
      push_cast; ring
    rw [h1, hper, ih]
  | pred k ih =>
    have h1 : y + ((-(k : ℤ) - 1 : ℤ) : ℝ) * T = (y + ((-(k : ℤ) : ℤ) : ℝ) * T - T) := by
      push_cast; ring
    rw [h1, ← hper (y + ((-(k : ℤ) : ℤ) : ℝ) * T - T), sub_add_cancel, ih]

lemma q87 {f : ℝ → ℝ} {T : ℝ}
    (hanti : ∀ x, f (x + T) = -f x) (n : ℤ) (y : ℝ) :
    f (y + n * T) = (if Even n then (1 : ℝ) else -1) * f y := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : y + (((k : ℤ) + 1 : ℤ) : ℝ) * T = (y + ((k : ℤ) : ℝ) * T) + T := by
      push_cast; ring
    rw [h1, hanti, ih]
    by_cases hev : Even (k : ℤ)
    · have hodd : ¬Even ((k : ℤ) + 1) := by rw [Int.even_add_one]; exact not_not.mpr hev
      simp [hev, hodd]
    · have hev' : Even ((k : ℤ) + 1) := by rw [Int.even_add_one]; exact hev
      simp [hev, hev']
  | pred k ih =>
    have h1 : y + ((-(k : ℤ) - 1 : ℤ) : ℝ) * T = (y + ((-(k : ℤ) : ℤ) : ℝ) * T - T) := by
      push_cast; ring
    have h2 : f (y + ((-(k : ℤ) : ℤ) : ℝ) * T - T) = -f (y + ((-(k : ℤ) : ℤ) : ℝ) * T) := by
      have h3 := hanti (y + ((-(k : ℤ) : ℤ) : ℝ) * T - T)
      rw [sub_add_cancel] at h3
      linarith
    rw [h1, h2, ih]
    by_cases hev : Even (-(k : ℤ))
    · have hodd : ¬Even (-(k : ℤ) - 1) := by
        intro h
        have h4 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
        have := Int.even_add_one.mp (h4 ▸ hev)
        exact this h
      simp [hev, hodd]
    · have hev' : Even (-(k : ℤ) - 1) := by
        have h4 : -(k : ℤ) = (-(k : ℤ) - 1) + 1 := by ring
        rw [h4, Int.even_add_one] at hev
        exact of_not_not hev
      simp [hev, hev']

lemma q88 {α1 α2 δ : ℝ} (_hL : 0 < α2 - α1) (_hδ : 0 < δ) (x : ℝ) (hx : x ≤ α1 - δ) :
    q81 α1 α2 δ x = 0 := by
  unfold q81; rw [if_pos hx]

lemma q89 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ) (x : ℝ)
    (h1 : α1 - δ ≤ x) (h2 : x ≤ α1) :
    q81 α1 α2 δ x = -q80 (α2 - α1) δ * (1 - Real.cos (x - (α1 - δ))) := by
  by_cases heq : x = α1 - δ
  · subst heq; rw [q88 hL hδ _ le_rfl]; simp
  · unfold q81
    rw [if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))), if_pos h2]

lemma q90 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ) (x : ℝ)
    (h1 : α1 ≤ x) (h2 : x ≤ α2) :
    q81 α1 α2 δ x =
      -q80 (α2 - α1) δ * (Real.cos (x - α1) - Real.cos (x - α1 + δ)) + (1 - Real.cos (x - α1)) := by
  by_cases heq : x = α1
  · rw [heq, q89 hL hδ α1 (by linarith) le_rfl]
    simp [show α1 - (α1 - δ) = δ by ring]
  · unfold q81
    rw [if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))), if_pos h2]

lemma q91 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ)
    (hsum : (α2 - α1) + δ < Real.pi) (x : ℝ) (h1 : α2 ≤ x) (h2 : x ≤ α2 + δ) :
    q81 α1 α2 δ x = -q80 (α2 - α1) δ * (1 - Real.cos (α2 + δ - x)) := by
  by_cases heq : x = α2
  · rw [heq, q90 hL hδ α2 (by linarith) le_rfl, show α2 + δ - α2 = δ by ring]
    exact (q83 α1 α2 δ hL hδ hsum).1
  · unfold q81
    rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))), if_pos h2]

lemma q92 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ) (x : ℝ) (h1 : α2 + δ ≤ x) :
    q81 α1 α2 δ x = 0 := by
  by_cases heq : x = α2 + δ
  · subst heq
    unfold q81
    rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (by linarith)), if_pos le_rfl]
    simp
  · unfold q81
    rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq)))]

lemma q93 {α1 α2 δ : ℝ} (_hL : 0 < α2 - α1) (_hδ : 0 < δ) (x : ℝ) (hx : x ≤ α1 - δ) :
    q82 α1 α2 δ x = 0 := by
  unfold q82; rw [if_pos hx]

lemma q94 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ) (x : ℝ)
    (h1 : α1 - δ ≤ x) (h2 : x ≤ α1) :
    q82 α1 α2 δ x = -q80 (α2 - α1) δ * Real.sin (x - (α1 - δ)) := by
  by_cases heq : x = α1 - δ
  · subst heq; rw [q93 hL hδ _ le_rfl]; simp
  · unfold q82
    rw [if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))), if_pos h2]

lemma q95 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ) (x : ℝ)
    (h1 : α1 ≤ x) (h2 : x ≤ α2) :
    q82 α1 α2 δ x =
      q80 (α2 - α1) δ * (Real.sin (x - α1) - Real.sin (x - α1 + δ)) + Real.sin (x - α1) := by
  by_cases heq : x = α1
  · rw [heq, q94 hL hδ α1 (by linarith) le_rfl, show α1 - (α1 - δ) = δ by ring]
    simp
  · unfold q82
    rw [if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))), if_pos h2]

lemma q96 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ)
    (hsum : (α2 - α1) + δ < Real.pi) (x : ℝ) (h1 : α2 ≤ x) (h2 : x ≤ α2 + δ) :
    q82 α1 α2 δ x = q80 (α2 - α1) δ * Real.sin (α2 + δ - x) := by
  by_cases heq : x = α2
  · rw [heq, q95 hL hδ α2 (by linarith) le_rfl, show α2 + δ - α2 = δ by ring]
    exact (q83 α1 α2 δ hL hδ hsum).2
  · unfold q82
    rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))), if_pos h2]

lemma q97 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ) (x : ℝ) (h1 : α2 + δ ≤ x) :
    q82 α1 α2 δ x = 0 := by
  by_cases heq : x = α2 + δ
  · subst heq
    unfold q82
    rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (by linarith)), if_pos le_rfl]
    simp
  · unfold q82
    rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (by linarith)),
      if_neg (not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq)))]

lemma q98 {f : ℝ → ℝ} {d x : ℝ}
    (h1 : HasDerivWithinAt f d (Set.Iic x) x)
    (h2 : HasDerivWithinAt f d (Set.Ici x) x) : HasDerivAt f d x := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
  exact h1.union h2

set_option maxHeartbeats 4000000 in
lemma q99 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ)
    (hsum : (α2 - α1) + δ < Real.pi) (θ : ℝ) :
    HasDerivAt (q81 α1 α2 δ) (q82 α1 α2 δ θ) θ := by
  let c := q80 (α2 - α1) δ
  let f0 : ℝ → ℝ := fun _ => 0
  let f1 : ℝ → ℝ := fun x => -c * (1 - Real.cos (x - (α1 - δ)))
  let f2 : ℝ → ℝ := fun x => -c * (Real.cos (x - α1) - Real.cos (x - α1 + δ)) + (1 - Real.cos (x - α1))
  let f3 : ℝ → ℝ := fun x => -c * (1 - Real.cos (α2 + δ - x))
  have hf0 : ∀ x, HasDerivAt f0 0 x := fun x => hasDerivAt_const x 0
  have hf1 : ∀ x, HasDerivAt f1 (-c * Real.sin (x - (α1 - δ))) x := fun x => by
    have hd : HasDerivAt (fun y => y - (α1 - δ)) 1 x := (hasDerivAt_id x).sub_const _
    simpa [f1] using (((Real.hasDerivAt_cos _).comp x hd).const_sub 1).const_mul (-c)
  have hf2 : ∀ x, HasDerivAt f2 (c * (Real.sin (x - α1) - Real.sin (x - α1 + δ)) + Real.sin (x - α1)) x := fun x => by
    have hd1 : HasDerivAt (fun y => y - α1) 1 x := (hasDerivAt_id x).sub_const _
    have hd2 : HasDerivAt (fun y => y - α1 + δ) 1 x := hd1.add_const _
    have hA := ((Real.hasDerivAt_cos _).comp x hd1).sub ((Real.hasDerivAt_cos _).comp x hd2)
    have hB := ((Real.hasDerivAt_cos _).comp x hd1).const_sub 1
    have hAB := (hA.const_mul (-c)).add hB
    have hval : -c * (-Real.sin (x - α1) * 1 - -Real.sin (x - α1 + δ) * 1) + -(-Real.sin (x - α1) * 1) =
        c * (Real.sin (x - α1) - Real.sin (x - α1 + δ)) + Real.sin (x - α1) := by ring
    rwa [hval] at hAB
  have hf3 : ∀ x, HasDerivAt f3 (c * Real.sin (α2 + δ - x)) x := fun x => by
    have hd : HasDerivAt (fun y => α2 + δ - y) (-1) x := (hasDerivAt_id x).const_sub _
    have hC := (((Real.hasDerivAt_cos _).comp x hd).const_sub 1).const_mul (-c)
    have hval : -c * -(-Real.sin (α2 + δ - x) * -1) = c * Real.sin (α2 + δ - x) := by ring
    rwa [hval] at hC
  by_cases h1 : θ < α1 - δ
  · rw [q93 hL hδ θ h1.le]
    apply (hf0 θ).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h1] with x hx
    exact q88 hL hδ x (Set.mem_Iio.mp hx).le
  · by_cases h1e : θ = α1 - δ
    · rw [h1e, q93 hL hδ (α1 - δ) le_rfl]
      apply q98
      · exact (hf0 (α1 - δ)).hasDerivWithinAt.congr
          (fun x hx => q88 hL hδ x hx) (q88 hL hδ (α1 - δ) le_rfl)
      · have hgr : HasDerivWithinAt f1 0 (Set.Ici (α1 - δ)) (α1 - δ) := by
          have h := (hf1 (α1 - δ)).hasDerivWithinAt (s := Set.Ici (α1 - δ))
          simpa using h
        apply hgr.congr_of_eventuallyEq
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : α1 - δ < α1)),
            self_mem_nhdsWithin] with x hx1 hx2
          exact q89 hL hδ x hx2 (Set.mem_Iio.mp hx1).le
        · exact q89 hL hδ (α1 - δ) le_rfl (by linarith)
    · have h1gt : α1 - δ < θ := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h1e)
      by_cases h2 : θ < α1
      · rw [q94 hL hδ θ h1gt.le h2.le]
        apply (hf1 θ).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds h1gt h2] with x hx
        exact q89 hL hδ x hx.1.le hx.2.le
      · by_cases h2e : θ = α1
        · rw [h2e, q94 hL hδ α1 (by linarith) le_rfl, show α1 - (α1 - δ) = δ by ring]
          apply q98
          · have hgr : HasDerivWithinAt f1 (-c * Real.sin δ) (Set.Iic α1) α1 := by
              have h := (hf1 α1).hasDerivWithinAt (s := Set.Iic α1)
              rwa [show α1 - (α1 - δ) = δ by ring] at h
            apply hgr.congr_of_eventuallyEq
            · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : α1 - δ < α1)),
                self_mem_nhdsWithin] with x hx1 hx2
              exact q89 hL hδ x (Set.mem_Ioi.mp hx1).le hx2
            · exact q89 hL hδ α1 (by linarith) le_rfl
          · have hgr : HasDerivWithinAt f2 (-c * Real.sin δ) (Set.Ici α1) α1 := by
              have h := (hf2 α1).hasDerivWithinAt (s := Set.Ici α1)
              simpa using h
            apply hgr.congr_of_eventuallyEq
            · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : α1 < α2)),
                self_mem_nhdsWithin] with x hx1 hx2
              exact q90 hL hδ x hx2 (Set.mem_Iio.mp hx1).le
            · exact q90 hL hδ α1 le_rfl (by linarith)
        · have h2gt : α1 < θ := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h2e)
          by_cases h3 : θ < α2
          · rw [q95 hL hδ θ h2gt.le h3.le]
            apply (hf2 θ).congr_of_eventuallyEq
            filter_upwards [Ioo_mem_nhds h2gt h3] with x hx
            exact q90 hL hδ x hx.1.le hx.2.le
          · by_cases h3e : θ = α2
            · rw [h3e, q96 hL hδ hsum α2 le_rfl (by linarith), show α2 + δ - α2 = δ by ring]
              apply q98
              · have hgr : HasDerivWithinAt f2 (c * Real.sin δ) (Set.Iic α2) α2 := by
                  have h := (hf2 α2).hasDerivWithinAt (s := Set.Iic α2)
                  rwa [(q83 α1 α2 δ hL hδ hsum).2] at h
                apply hgr.congr_of_eventuallyEq
                · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : α1 < α2)),
                    self_mem_nhdsWithin] with x hx1 hx2
                  exact q90 hL hδ x (Set.mem_Ioi.mp hx1).le hx2
                · exact q90 hL hδ α2 (by linarith) le_rfl
              · have hgr : HasDerivWithinAt f3 (c * Real.sin δ) (Set.Ici α2) α2 := by
                  have h := (hf3 α2).hasDerivWithinAt (s := Set.Ici α2)
                  rwa [show α2 + δ - α2 = δ by ring] at h
                apply hgr.congr_of_eventuallyEq
                · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : α2 < α2 + δ)),
                    self_mem_nhdsWithin] with x hx1 hx2
                  exact q91 hL hδ hsum x hx2 (Set.mem_Iio.mp hx1).le
                · exact q91 hL hδ hsum α2 le_rfl (by linarith)
            · have h3gt : α2 < θ := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm h3e)
              by_cases h4 : θ < α2 + δ
              · rw [q96 hL hδ hsum θ h3gt.le h4.le]
                apply (hf3 θ).congr_of_eventuallyEq
                filter_upwards [Ioo_mem_nhds h3gt h4] with x hx
                exact q91 hL hδ hsum x hx.1.le hx.2.le
              · by_cases h4e : θ = α2 + δ
                · rw [h4e, q97 hL hδ (α2 + δ) le_rfl]
                  apply q98
                  · have hgr : HasDerivWithinAt f3 0 (Set.Iic (α2 + δ)) (α2 + δ) := by
                      have h := (hf3 (α2 + δ)).hasDerivWithinAt (s := Set.Iic (α2 + δ))
                      simpa using h
                    apply hgr.congr_of_eventuallyEq
                    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : α2 < α2 + δ)),
                        self_mem_nhdsWithin] with x hx1 hx2
                      exact q91 hL hδ hsum x (Set.mem_Ioi.mp hx1).le hx2
                    · exact q91 hL hδ hsum (α2 + δ) (by linarith) le_rfl
                  · exact (hf0 (α2 + δ)).hasDerivWithinAt.congr
                      (fun x hx => q92 hL hδ x hx) (q92 hL hδ (α2 + δ) le_rfl)
                · have h4gt : α2 + δ < θ := lt_of_le_of_ne (le_of_not_gt h4) (Ne.symm h4e)
                  rw [q97 hL hδ θ h4gt.le]
                  apply (hf0 θ).congr_of_eventuallyEq
                  filter_upwards [Ioi_mem_nhds h4gt] with x hx
                  exact q92 hL hδ x (Set.mem_Ioi.mp hx).le

lemma q100 {L δmax : ℝ} (hL0 : 0 < L) (hLpi : L < Real.pi) (hδmax : 0 < δmax) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (min δmax (Real.pi - L)),
      0 < -2 * q80 L δ * (δ - Real.sin δ) +
          q80 L δ * (Real.sin L - Real.sin (L + δ) + Real.sin δ) - (L - Real.sin L) := by
  let g : ℝ → ℝ := fun δ =>
    -2 * q80 L δ * (δ - Real.sin δ) +
    q80 L δ * (Real.sin L - Real.sin (L + δ) + Real.sin δ) - (L - Real.sin L)
  have hL2_pos : 0 < L / 2 := by linarith
  have hL2_lt : L / 2 < Real.pi / 2 := by linarith
  have hcos_pos : 0 < Real.cos (L / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hL2_lt⟩
  have hlim_val : 0 < 2 * (Real.sin (L / 2) / Real.cos (L / 2)) - L := by
    have htan_gt : L / 2 < Real.tan (L / 2) := by
      have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (L / 2),
          0 < deriv (fun y => Real.tan y - y) x := by
        intro x hx
        have hcx : Real.cos x ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
        have hd : HasDerivAt (fun y => Real.tan y - y) (1 / Real.cos x ^ 2 - 1) x :=
          (Real.hasDerivAt_tan hcx).sub (hasDerivAt_id x)
        rw [hd.deriv]
        have hsinx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
        have hsq : Real.cos x ^ 2 < 1 := by
          have := Real.sin_sq_add_cos_sq x; nlinarith
        rw [sub_pos, one_lt_div (sq_pos_of_ne_zero hcx)]
        exact hsq
      have hcont : ContinuousOn (fun y => Real.tan y - y) (Set.Icc 0 (L / 2)) := by
        refine ContinuousOn.sub ?_ continuous_id.continuousOn
        intro x hx
        exact (Real.continuousAt_tan.mpr
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne').continuousWithinAt
      have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 (L / 2)) hcont (by
        intro x hx
        rw [interior_Icc] at hx
        exact hderiv x hx)
      have := hmono (Set.left_mem_Icc.mpr hL2_pos.le) (Set.right_mem_Icc.mpr hL2_pos.le) hL2_pos
      simp only [Real.tan_zero, sub_zero] at this
      linarith
    rw [Real.tan_eq_sin_div_cos] at htan_gt
    linarith
  have ht1 : Filter.Tendsto (fun δ : ℝ => 2 * Real.sin (δ / 2) / δ) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ => 2 * Real.sin (x / 2)) 1 0 := by
      have h0 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
      have h1 := ((Real.hasDerivAt_sin (0 / 2)).comp 0 h0).const_mul 2
      simpa using h1
    have := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  have ht2 : Filter.Tendsto (fun δ : ℝ => Real.cos ((L + δ) / 2)) (𝓝[>] 0) (𝓝 (Real.cos (L / 2))) := by
    have hcont : Continuous (fun δ : ℝ => Real.cos ((L + δ) / 2)) :=
      Real.continuous_cos.comp ((continuous_const.add continuous_id).div_const 2)
    have h0 := hcont.continuousAt (x := 0)
    rw [ContinuousAt, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have ht_cd : Filter.Tendsto (fun δ : ℝ => q80 L δ * δ) (𝓝[>] 0)
      (𝓝 (Real.sin (L / 2) / Real.cos (L / 2))) := by
    have hprod : Filter.Tendsto (fun δ : ℝ => (2 * Real.sin (δ / 2) / δ) * Real.cos ((L + δ) / 2))
        (𝓝[>] 0) (𝓝 (1 * Real.cos (L / 2))) := ht1.mul ht2
    rw [one_mul] at hprod
    have hdiv := (tendsto_const_nhds (x := Real.sin (L / 2))).div hprod hcos_pos.ne'
    apply hdiv.congr'
    filter_upwards [self_mem_nhdsWithin] with δ _hδ
    change Real.sin (L / 2) / ((2 * Real.sin (δ / 2) / δ) * Real.cos ((L + δ) / 2)) =
      Real.sin (L / 2) / (2 * Real.sin (δ / 2) * Real.cos ((L + δ) / 2)) * δ
    rw [div_mul_eq_mul_div (2 * Real.sin (δ / 2)) δ (Real.cos ((L + δ) / 2)),
      div_div_eq_mul_div, div_mul_eq_mul_div]
  have ht3 : Filter.Tendsto (fun δ : ℝ => (δ - Real.sin δ) / δ) (𝓝[>] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos 0) 0 :=
      (hasDerivAt_id 0).sub (Real.hasDerivAt_sin 0)
    rw [Real.cos_zero, sub_self] at hd
    have := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  have ht4 : Filter.Tendsto (fun δ : ℝ => (Real.sin L - Real.sin (L + δ) + Real.sin δ) / δ)
      (𝓝[>] 0) (𝓝 (1 - Real.cos L)) := by
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (L + x)) (Real.cos (L + 0) * 1) 0 :=
      (Real.hasDerivAt_sin (L + 0)).comp 0 ((hasDerivAt_id 0).const_add L)
    have hd : HasDerivAt (fun x : ℝ => Real.sin L - Real.sin (L + x) + Real.sin x)
        (0 - Real.cos (L + 0) * 1 + Real.cos 0) 0 :=
      ((hasDerivAt_const 0 (Real.sin L)).sub h1).add (Real.hasDerivAt_sin 0)
    have hval : 0 - Real.cos (L + 0) * 1 + Real.cos 0 = 1 - Real.cos L := by
      simp [Real.cos_zero]; ring
    rw [hval] at hd
    have := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  have hgt : Filter.Tendsto g (𝓝[>] 0) (𝓝 (2 * (Real.sin (L / 2) / Real.cos (L / 2)) - L)) := by
    have hcomb := (((tendsto_const_nhds (x := (-2 : ℝ))).mul ht_cd).mul ht3).add
      (ht_cd.mul ht4) |>.sub (tendsto_const_nhds (x := L - Real.sin L))
    have htarget : -2 * (Real.sin (L / 2) / Real.cos (L / 2)) * 0 +
        (Real.sin (L / 2) / Real.cos (L / 2)) * (1 - Real.cos L) - (L - Real.sin L) =
        2 * (Real.sin (L / 2) / Real.cos (L / 2)) - L := by
      have h1L : 1 - Real.cos L = 2 * Real.sin (L / 2) ^ 2 := by
        have ha := Real.cos_two_mul' (L / 2); have hb := Real.sin_sq_add_cos_sq (L / 2); ring_nf at ha hb ⊢; linarith
      have hsL : Real.sin L = 2 * Real.sin (L / 2) * Real.cos (L / 2) := by
        have := Real.sin_two_mul (L / 2); ring_nf at this ⊢; linarith
      have hsin_sq : Real.sin (L / 2) ^ 2 = 1 - Real.cos (L / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (L / 2)]
      rw [h1L, hsL]
      field_simp [hcos_pos.ne']
      rw [hsin_sq]
      ring
    rw [htarget] at hcomb
    apply hcomb.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := Set.mem_Ioi.mp hδ
    simp only [g]
    field_simp [hδ'.ne']
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < g δ := hgt.eventually (Ioi_mem_nhds hlim_val)
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min δmax (Real.pi - L) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδmax (by linarith)))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev2.and hev1)
  have hmem_ball : ε / 2 ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, Set.mem_Ioi.mpr (by linarith)⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hδ_lt, hg_pos⟩ := hε_sub hmem_ball
  exact ⟨ε / 2, ⟨by linarith, hδ_lt⟩, hg_pos⟩

set_option maxHeartbeats 4000000 in
lemma q101 {h : ℝ → ℝ} {w : ℝ}
    (hw : 0 < w)
    (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hodd : ∀ θ, h θ + h (θ + Real.pi) = w)
    (hdiff : Differentiable ℝ h)
    (hcont' : Continuous (deriv h))
    (m : ℕ) (_hm : 0 < m) (τ : Fin (m + 1) → ℝ)
    (hτ0 : τ 0 = 0) (hτm : τ ⟨m, Nat.lt_succ_self m⟩ = 2 * Real.pi) (hτ_mono : StrictMono τ)
    (ρ : Fin m → ℝ) (hρ_nn : ∀ j : Fin m, 0 ≤ ρ j)
    (hρ_eq : ∀ j : Fin m, ∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ),
      HasDerivAt (deriv h) (ρ j - h θ) θ)
    (hint_ne : (interior {x : Plane | ∀ θ, inner ℝ (q7 θ) x ≤ h θ}).Nonempty) :
    let L : Set Plane := {x : Plane | ∀ θ, inner ℝ (q7 θ) x ≤ h θ};
    (BodyOfWidth L w ∧ ∀ θ, q39 L θ = h θ) := by
  intro L
  let γ : ℝ → Plane := fun θ => h θ • q7 θ + deriv h θ • q8 θ
  have hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := by
    intro θ
    have hd_per : deriv h (θ + 2 * Real.pi) = deriv h θ := by
      have h1 := ((hdiff (θ + 2 * Real.pi)).hasDerivAt.comp θ
        ((hasDerivAt_id θ).add_const (2 * Real.pi))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => (hper x).symm)
      simpa using h1.deriv.symm
    simp [γ, hper, hd_per, q16, q17]
  have hγ_deriv : ∀ j : Fin m, ∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ),
      HasDerivAt γ (ρ j • q8 θ) θ := by
    intro j θ hθ
    have h1 := (hdiff θ).hasDerivAt
    have h2 := hρ_eq j θ hθ
    have he1 : HasDerivAt q7 (q8 θ) θ := q9 θ
    have he2 : HasDerivAt q8 (-q7 θ) θ := q10 θ
    have hcomb := (h1.smul he1).add (h2.smul he2)
    have hsimp : h θ • q8 θ + deriv h θ • q7 θ +
        (deriv h θ • -q7 θ + (ρ j - h θ) • q8 θ) = ρ j • q8 θ := by
      rw [sub_smul, smul_neg]; abel
    rw [hsimp] at hcomb
    exact hcomb
  have hγ_mem : ∀ θ, γ θ ∈ L := by
    intro θ φ
    let g : ℝ → ℝ := fun t => inner ℝ (q7 φ) (γ t)
    have hg_cont : Continuous g := by
      apply continuous_const.inner
      exact (hdiff.continuous.smul q11).add (hcont'.smul q12)
    have hg_per : ∀ t, g (t + 2 * Real.pi) = g t := fun t => by simp [g, hγ_per]
    have hg_deriv_all : ∀ t, (∀ (k : ℤ) (j : Fin (m + 1)), t ≠ τ j + k * (2 * Real.pi)) →
        ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt g (r * Real.sin (φ - t)) t := by
      intro t ht
      let k : ℤ := ⌊t / (2 * Real.pi)⌋
      let t0 : ℝ := t - k * (2 * Real.pi)
      have ht0_Icc : t0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h2pi : 0 < 2 * Real.pi := by positivity
        dsimp only [t0, k]
        exact ⟨by have := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi))); linarith,
               by have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi))); linarith⟩
      have hS : (Finset.univ.filter (fun i : Fin (m + 1) => τ i ≤ t0)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hτ0]; exact ht0_Icc.1⟩⟩
      let i := (Finset.univ.filter (fun i : Fin (m + 1) => τ i ≤ t0)).max' hS
      have hi_le : τ i ≤ t0 := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
      have hi_lt_t0 : τ i < t0 := lt_of_le_of_ne hi_le (fun heq => ht k i (by dsimp only [t0] at heq; linarith))
      have hi_lt_m : i.val < m := by
        by_contra h
        have hi_ge : m ≤ i.val := not_lt.mp h
        have hi_lt : i.val < m + 1 := i.isLt
        have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hi_lt) hi_ge)
        rw [him, hτm] at hi_lt_t0
        linarith [ht0_Icc.2]
      let j : Fin m := ⟨i.val, hi_lt_m⟩
      have ht0_lt : t0 < τ j.succ := by
        by_contra h
        push Not at h
        have hmem : j.succ ∈ Finset.univ.filter (fun i : Fin (m + 1) => τ i ≤ t0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have hle_max : j.succ ≤ i := Finset.le_max' _ _ hmem
        have hval_le : i.val + 1 ≤ i.val := Fin.le_iff_val_le_val.mp hle_max
        omega
      have hd0 := hγ_deriv j t0 ⟨hi_lt_t0, ht0_lt⟩
      have hshift : ∀ x, γ x = γ (x - k * (2 * Real.pi)) := fun x => by
        have := q86 hγ_per (-k) x
        simpa [sub_eq_add_neg, neg_mul] using this.symm
      have hd_t : HasDerivAt γ (ρ j • q8 t) t := by
        have h1 := (hd0.scomp t ((hasDerivAt_id t).sub_const (k * (2 * Real.pi)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hshift)
        have he_eq : q8 t0 = q8 t := by
          apply q4
          · simp only [q8, mkP_zero, t0, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
            rw [Real.sin_add_int_mul_two_pi]
          · simp only [q8, mkP_one, t0, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
            rw [Real.cos_add_int_mul_two_pi]
        simpa [he_eq] using h1
      refine ⟨ρ j, hρ_nn j, ?_⟩
      have hdg := HasDerivAt.inner ℝ (hasDerivAt_const t (q7 φ)) hd_t
      simp only [inner_zero_left, add_zero, inner_smul_right, q19] at hdg
      exact hdg
    have hmono_piecewise : ∀ {a b : ℝ}, a ≤ b →
        (∀ t ∈ Set.Ioo a b, (∀ (k : ℤ) (j : Fin (m + 1)), t ≠ τ j + k * (2 * Real.pi)) →
          0 ≤ Real.sin (φ - t)) → g a ≤ g b := by
      intro a b hab hsin
      let kmin : ℤ := ⌊a / (2 * Real.pi)⌋ - 1
      let kmax : ℤ := ⌈b / (2 * Real.pi)⌉ + 1
      let bad : Finset ℝ :=
        (Finset.Icc kmin kmax).biUnion fun k =>
          Finset.univ.image fun j : Fin (m + 1) => τ j + k * (2 * Real.pi)
      have hbad_cover : ∀ t ∈ Set.Ioo a b, ∀ (k : ℤ) (j : Fin (m + 1)),
          t = τ j + k * (2 * Real.pi) → t ∈ bad := by
        intro t ht k j htk
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hτ0' : 0 ≤ τ j := by rw [← hτ0]; exact hτ_mono.monotone (Fin.zero_le j)
        have hτm' : τ j ≤ 2 * Real.pi := by rw [← hτm]; exact hτ_mono.monotone (Fin.le_last j)
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, htk.symm⟩⟩
        · have h1 : a / (2 * Real.pi) - 1 < k := by
            rw [sub_lt_iff_lt_add, div_lt_iff₀ h2pi]; linarith [ht.1]
          have h2 : (⌊a / (2 * Real.pi)⌋ : ℝ) - 1 ≤ a / (2 * Real.pi) - 1 := by
            linarith [Int.floor_le (a / (2 * Real.pi))]
          exact_mod_cast (by push_cast [kmin]; linarith : (kmin : ℝ) ≤ k)
        · have h1 : (k : ℝ) < b / (2 * Real.pi) := by
            rw [lt_div_iff₀ h2pi]; linarith [ht.2]
          have h2 : b / (2 * Real.pi) ≤ (⌈b / (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
          exact_mod_cast (by push_cast [kmax]; linarith : (k : ℝ) ≤ kmax)
      suffices ∀ n : ℕ, ∀ x y : ℝ, x ≤ y → a ≤ x → y ≤ b →
          (bad.filter fun z => x < z ∧ z < y).card = n → g x ≤ g y by
        exact this _ a b hab le_rfl le_rfl rfl
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y hxy hax hyb hcard
        by_cases hn0 : n = 0
        · rw [hn0, Finset.card_eq_zero] at hcard
          apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hg_cont.continuousOn
          · intro t ht
            rw [interior_Icc] at ht
            have hnot : ∀ (k : ℤ) (j : Fin (m + 1)), t ≠ τ j + k * (2 * Real.pi) := by
              intro k j htk
              have hmem : t ∈ bad.filter fun z => x < z ∧ z < y :=
                Finset.mem_filter.mpr ⟨hbad_cover t ⟨by linarith [ht.1], by linarith [ht.2]⟩ k j htk, ht⟩
              rw [hcard] at hmem; exact Finset.notMem_empty t hmem
            obtain ⟨r, _, hdr⟩ := hg_deriv_all t hnot
            exact hdr.differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have hnot : ∀ (k : ℤ) (j : Fin (m + 1)), t ≠ τ j + k * (2 * Real.pi) := by
              intro k j htk
              have hmem : t ∈ bad.filter fun z => x < z ∧ z < y :=
                Finset.mem_filter.mpr ⟨hbad_cover t ⟨by linarith [ht.1], by linarith [ht.2]⟩ k j htk, ht⟩
              rw [hcard] at hmem; exact Finset.notMem_empty t hmem
            obtain ⟨r, hr, hdr⟩ := hg_deriv_all t hnot
            rw [hdr.deriv]
            exact mul_nonneg hr (hsin t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hnot)
          · exact Set.left_mem_Icc.mpr hxy
          · exact Set.right_mem_Icc.mpr hxy
          · exact hxy
        · have hne : (bad.filter fun z => x < z ∧ z < y).Nonempty :=
            Finset.card_pos.mp (by omega)
          let z := (bad.filter fun z => x < z ∧ z < y).min' hne
          have hz_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          have hleft_card : (bad.filter fun u => x < u ∧ u < z).card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun u hu => ?_, fun heq => ?_⟩
            · have := Finset.mem_filter.mp hu
              exact Finset.mem_filter.mpr ⟨this.1, this.2.1, this.2.2.trans hz_mem.2.2⟩
            · have : z ∈ bad.filter fun u => x < u ∧ u < z := by
                rw [heq]; exact Finset.min'_mem _ hne
              exact lt_irrefl z (Finset.mem_filter.mp this).2.2
          have hright_card : (bad.filter fun u => z < u ∧ u < y).card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun u hu => ?_, fun heq => ?_⟩
            · have := Finset.mem_filter.mp hu
              exact Finset.mem_filter.mpr ⟨this.1, hz_mem.2.1.trans this.2.1, this.2.2⟩
            · have : z ∈ bad.filter fun u => z < u ∧ u < y := by
                rw [heq]; exact Finset.min'_mem _ hne
              exact lt_irrefl z (Finset.mem_filter.mp this).2.1
          exact (ih _ hleft_card x z hz_mem.2.1.le hax (hz_mem.2.2.le.trans hyb) rfl).trans
            (ih _ hright_card z y hz_mem.2.2.le (hax.trans hz_mem.2.1.le) hyb rfl)
    have hanti_piecewise : ∀ {a b : ℝ}, a ≤ b →
        (∀ t ∈ Set.Ioo a b, (∀ (k : ℤ) (j : Fin (m + 1)), t ≠ τ j + k * (2 * Real.pi)) →
          Real.sin (φ - t) ≤ 0) → g b ≤ g a := by
      intro a b hab hsin
      let kmin : ℤ := ⌊a / (2 * Real.pi)⌋ - 1
      let kmax : ℤ := ⌈b / (2 * Real.pi)⌉ + 1
      let bad : Finset ℝ :=
        (Finset.Icc kmin kmax).biUnion fun k =>
          Finset.univ.image fun j : Fin (m + 1) => τ j + k * (2 * Real.pi)
      have hbad_cover : ∀ t ∈ Set.Ioo a b, ∀ (k : ℤ) (j : Fin (m + 1)),
          t = τ j + k * (2 * Real.pi) → t ∈ bad := by
        intro t ht k j htk
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hτ0' : 0 ≤ τ j := by rw [← hτ0]; exact hτ_mono.monotone (Fin.zero_le j)
        have hτm' : τ j ≤ 2 * Real.pi := by rw [← hτm]; exact hτ_mono.monotone (Fin.le_last j)
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, htk.symm⟩⟩
        · have h1 : a / (2 * Real.pi) - 1 < k := by
            rw [sub_lt_iff_lt_add, div_lt_iff₀ h2pi]; linarith [ht.1]
          have h2 : (⌊a / (2 * Real.pi)⌋ : ℝ) - 1 ≤ a / (2 * Real.pi) - 1 := by
            linarith [Int.floor_le (a / (2 * Real.pi))]
          exact_mod_cast (by push_cast [kmin]; linarith : (kmin : ℝ) ≤ k)
        · have h1 : (k : ℝ) < b / (2 * Real.pi) := by
            rw [lt_div_iff₀ h2pi]; linarith [ht.2]
          have h2 : b / (2 * Real.pi) ≤ (⌈b / (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
          exact_mod_cast (by push_cast [kmax]; linarith : (k : ℝ) ≤ kmax)
      suffices ∀ n : ℕ, ∀ x y : ℝ, x ≤ y → a ≤ x → y ≤ b →
          (bad.filter fun z => x < z ∧ z < y).card = n → g y ≤ g x by
        exact this _ a b hab le_rfl le_rfl rfl
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y hxy hax hyb hcard
        by_cases hn0 : n = 0
        · rw [hn0, Finset.card_eq_zero] at hcard
          apply antitoneOn_of_deriv_nonpos (convex_Icc x y) hg_cont.continuousOn
          · intro t ht
            rw [interior_Icc] at ht
            have hnot : ∀ (k : ℤ) (j : Fin (m + 1)), t ≠ τ j + k * (2 * Real.pi) := by
              intro k j htk
              have hmem : t ∈ bad.filter fun z => x < z ∧ z < y :=
                Finset.mem_filter.mpr ⟨hbad_cover t ⟨by linarith [ht.1], by linarith [ht.2]⟩ k j htk, ht⟩
              rw [hcard] at hmem; exact Finset.notMem_empty t hmem
            obtain ⟨r, _, hdr⟩ := hg_deriv_all t hnot
            exact hdr.differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have hnot : ∀ (k : ℤ) (j : Fin (m + 1)), t ≠ τ j + k * (2 * Real.pi) := by
              intro k j htk
              have hmem : t ∈ bad.filter fun z => x < z ∧ z < y :=
                Finset.mem_filter.mpr ⟨hbad_cover t ⟨by linarith [ht.1], by linarith [ht.2]⟩ k j htk, ht⟩
              rw [hcard] at hmem; exact Finset.notMem_empty t hmem
            obtain ⟨r, hr, hdr⟩ := hg_deriv_all t hnot
            rw [hdr.deriv]
            exact mul_nonpos_of_nonneg_of_nonpos hr (hsin t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hnot)
          · exact Set.left_mem_Icc.mpr hxy
          · exact Set.right_mem_Icc.mpr hxy
          · exact hxy
        · have hne : (bad.filter fun z => x < z ∧ z < y).Nonempty := Finset.card_pos.mp (by omega)
          let z := (bad.filter fun z => x < z ∧ z < y).min' hne
          have hz_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          have hleft_card : (bad.filter fun u => x < u ∧ u < z).card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun u hu => ?_, fun heq => ?_⟩
            · have := Finset.mem_filter.mp hu
              exact Finset.mem_filter.mpr ⟨this.1, this.2.1, this.2.2.trans hz_mem.2.2⟩
            · have : z ∈ bad.filter fun u => x < u ∧ u < z := by
                rw [heq]; exact Finset.min'_mem _ hne
              exact lt_irrefl z (Finset.mem_filter.mp this).2.2
          have hright_card : (bad.filter fun u => z < u ∧ u < y).card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun u hu => ?_, fun heq => ?_⟩
            · have := Finset.mem_filter.mp hu
              exact Finset.mem_filter.mpr ⟨this.1, hz_mem.2.1.trans this.2.1, this.2.2⟩
            · have : z ∈ bad.filter fun u => z < u ∧ u < y := by
                rw [heq]; exact Finset.min'_mem _ hne
              exact lt_irrefl z (Finset.mem_filter.mp this).2.1
          exact (ih _ hright_card z y hz_mem.2.2.le (hax.trans hz_mem.2.1.le) hyb rfl).trans
            (ih _ hleft_card x z hz_mem.2.1.le hax (hz_mem.2.2.le.trans hyb) rfl)
    let k : ℤ := ⌊(θ - (φ - Real.pi)) / (2 * Real.pi)⌋
    let θ' : ℝ := θ - k * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hθ'_ge : φ - Real.pi ≤ θ' := by
      have := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ - (φ - Real.pi)) / (2 * Real.pi)))
      dsimp only [θ', k]; linarith
    have hθ'_le : θ' ≤ φ + Real.pi := by
      have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ - (φ - Real.pi)) / (2 * Real.pi)))
      dsimp only [θ', k]; linarith
    have hg_eq : g θ = g θ' := by
      have := q86 hg_per (-k) θ
      simpa [θ', sub_eq_add_neg, neg_mul] using this.symm
    have hgφ : g φ = h φ := by
      simp [g, γ, inner_add_right, inner_smul_right, q13,
        q20]
    rw [← hgφ]
    change g θ ≤ g φ
    rw [hg_eq]
    by_cases hle : θ' ≤ φ
    · exact hmono_piecewise hle fun t ht _ =>
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
    · push Not at hle
      exact hanti_piecewise hle.le fun t ht _ => by
        have : Real.sin (φ - t) = -Real.sin (t - φ) := by rw [← Real.sin_neg]; congr 1; ring
        rw [this, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hL_convex : Convex ℝ L := by
    intro x hx y hy a b ha hb hab θ
    have hxθ : inner ℝ (q7 θ) x ≤ h θ := hx θ
    have hyθ : inner ℝ (q7 θ) y ≤ h θ := hy θ
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ (q7 θ) x + b * inner ℝ (q7 θ) y
        ≤ a * h θ + b * h θ :=
          add_le_add (mul_le_mul_of_nonneg_left hxθ ha) (mul_le_mul_of_nonneg_left hyθ hb)
      _ = (a + b) * h θ := by ring
      _ = h θ := by rw [hab, one_mul]
  have hL_closed : IsClosed L := by
    have : L = ⋂ θ : ℝ, {x : Plane | inner ℝ (q7 θ) x ≤ h θ} := by ext x; simp [L]
    rw [this]
    exact isClosed_iInter fun θ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hL_compact : IsCompact L := by
    let M : ℝ := max (max |h 0| |h Real.pi|) (max |h (Real.pi / 2)| |h (3 * Real.pi / 2)|)
    refine (isCompact_closedBall (0 : Plane) (2 * M)).of_isClosed_subset hL_closed (fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0_le : x 0 ≤ h 0 := by
      have := hx 0; simp [q5, q7, mkP_zero, mkP_one] at this; linarith
    have hx0_ge : -h Real.pi ≤ x 0 := by
      have := hx Real.pi; simp [q5, q7, mkP_zero, mkP_one] at this; linarith
    have hx1_le : x 1 ≤ h (Real.pi / 2) := by
      have := hx (Real.pi / 2); simp [q5, q7, mkP_zero, mkP_one] at this; linarith
    have hx1_ge : -h (3 * Real.pi / 2) ≤ x 1 := by
      have := hx (3 * Real.pi / 2)
      have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
        have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
        have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
      simp [q5, q7, mkP_zero, mkP_one, hcos, hsin] at this; linarith
    have hM0 : |x 0| ≤ M := abs_le.mpr ⟨by dsimp only [M]; linarith [le_abs_self (h Real.pi), le_max_right |h 0| |h Real.pi|, le_max_left (max |h 0| |h Real.pi|) (max |h (Real.pi / 2)| |h (3 * Real.pi / 2)|)],
      by dsimp only [M]; linarith [le_abs_self (h 0), le_max_left |h 0| |h Real.pi|, le_max_left (max |h 0| |h Real.pi|) (max |h (Real.pi / 2)| |h (3 * Real.pi / 2)|)]⟩
    have hM1 : |x 1| ≤ M := abs_le.mpr ⟨by dsimp only [M]; linarith [le_abs_self (h (3 * Real.pi / 2)), le_max_right |h (Real.pi / 2)| |h (3 * Real.pi / 2)|, le_max_right (max |h 0| |h Real.pi|) (max |h (Real.pi / 2)| |h (3 * Real.pi / 2)|)],
      by dsimp only [M]; linarith [le_abs_self (h (Real.pi / 2)), le_max_left |h (Real.pi / 2)| |h (3 * Real.pi / 2)|, le_max_right (max |h 0| |h Real.pi|) (max |h (Real.pi / 2)| |h (3 * Real.pi / 2)|)]⟩
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg (h 0)) ((le_max_left _ _).trans (le_max_left _ _))
    have hsq : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by
      rw [q6]
      have h0sq : x 0 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hM0]
      have h1sq : x 1 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hM1]
      nlinarith
    nlinarith [norm_nonneg x]
  have hproj_e : ∀ θ : ℝ, (fun x : Plane => inner ℝ (q7 θ) x) '' L = Set.Icc (h θ - w) (h θ) := by
    intro θ
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, hx θ⟩
      have := hx (θ + Real.pi)
      rw [q15, inner_neg_left] at this
      linarith [hodd θ]
    · rintro ⟨h1, h2⟩
      have hγ1 : inner ℝ (q7 θ) (γ θ) = h θ := by
        simp [γ, inner_add_right, inner_smul_right, q13,
          q20]
      have hγ2 : inner ℝ (q7 θ) (γ (θ + Real.pi)) = h θ - w := by
        have := (by simp [γ, inner_add_right, inner_smul_right,
          q13, q20] : inner ℝ (q7 (θ + Real.pi)) (γ (θ + Real.pi)) = h (θ + Real.pi))
        rw [q15, inner_neg_left] at this
        linarith [hodd θ]
      let s := (t - (h θ - w)) / w
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hw.le
      have hs1 : s ≤ 1 := (div_le_one hw).mpr (by linarith)
      refine ⟨(1 - s) • γ (θ + Real.pi) + s • γ θ,
        hL_convex (hγ_mem (θ + Real.pi)) (hγ_mem θ) (by linarith) hs0 (by ring), ?_⟩
      dsimp only
      rw [inner_add_right, inner_smul_right, inner_smul_right, hγ1, hγ2]
      simp only [s]
      field_simp [hw.ne']
      ring
  have hBW : BodyOfWidth L w := by
    refine ⟨hw, hL_compact, hL_convex, hint_ne, fun u hu => ?_⟩
    obtain ⟨θ, rfl⟩ := q22 hu
    refine ⟨h θ - w, ?_⟩
    rw [hproj_e θ]
    congr 1; ring
  refine ⟨hBW, fun θ => ?_⟩
  rw [q39, hproj_e θ, csSup_Icc (by linarith)]

lemma q102 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (p0 : Plane) :
    BodyOfWidth ((fun x => x - p0) '' K) w := by
  refine ⟨hK.1, hK.2.1.image (continuous_id.sub continuous_const), ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK.2.2.1 hx hy ha hb hab, ?_⟩
    calc a • x + b • y - p0 = a • x + b • y - (a + b) • p0 := by rw [hab, one_smul]
      _ = a • (x - p0) + b • (y - p0) := by rw [add_smul, smul_sub, smul_sub]; abel
  · obtain ⟨p, hp⟩ := hK.2.2.2.1
    refine ⟨p - p0, ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp ⊢
    obtain ⟨r, hr, hball⟩ := hp
    refine ⟨r, hr, fun y hy => ⟨y + p0, hball ?_, by abel⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have h_eq : y + p0 - p = y - (p - p0) := by abel
    rwa [h_eq]
  · intro u hu
    obtain ⟨a, ha⟩ := hK.2.2.2.2 u hu
    refine ⟨a - inner ℝ u p0, ?_⟩
    ext t
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : inner ℝ u x ∈ Set.Icc a (a + w) := by rw [← ha]; exact ⟨x, hx, rfl⟩
      rw [inner_sub_right]
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · rintro ⟨h1, h2⟩
      have ht' : t + inner ℝ u p0 ∈ (fun x => inner ℝ u x) '' K := by
        rw [ha]; exact ⟨by linarith, by linarith⟩
      obtain ⟨x, hx, hxeq⟩ := ht'
      dsimp only at hxeq
      refine ⟨x - p0, ⟨x, hx, rfl⟩, ?_⟩
      rw [inner_sub_right, hxeq]; ring

lemma q103 {K : Set Plane} {w : ℝ} (hK : BodyOfWidth K w) (p0 : Plane) (θ : ℝ) :
    q39 ((fun x => x - p0) '' K) θ = q39 K θ - inner ℝ (q7 θ) p0 := by
  have h1 := q40 (q102 hK p0) θ
  have h2 := q40 hK θ
  have heq : (fun x : Plane => inner ℝ (q7 θ) x) '' ((fun x => x - p0) '' K) =
      Set.Icc (q39 K θ - inner ℝ (q7 θ) p0 - w) (q39 K θ - inner ℝ (q7 θ) p0) := by
    ext t
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : inner ℝ (q7 θ) x ∈ Set.Icc (q39 K θ - w) (q39 K θ) := by
        rw [← h2]; exact ⟨x, hx, rfl⟩
      rw [inner_sub_right]
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · rintro ⟨ha, hb⟩
      have ht' : t + inner ℝ (q7 θ) p0 ∈ (fun x => inner ℝ (q7 θ) x) '' K := by
        rw [h2]; exact ⟨by linarith, by linarith⟩
      obtain ⟨x, hx, hxeq⟩ := ht'
      dsimp only at hxeq
      refine ⟨x - p0, ⟨x, hx, rfl⟩, ?_⟩
      rw [inner_sub_right, hxeq]; ring
  rw [heq] at h1
  have hmax := congr_arg sSup h1
  rw [csSup_Icc (by linarith [hK.1]), csSup_Icc (by linarith [hK.1])] at hmax
  exact hmax.symm

lemma q104 (K : Set Plane) (p0 : Plane) :
    MeasureTheory.volume ((fun x : Plane => x - p0) '' K) = MeasureTheory.volume K := by
  have heq : (fun x : Plane => x - p0) '' K = (fun x : Plane => x + p0) ⁻¹' K := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨y + p0, hy, by abel⟩
  rw [heq]
  exact (MeasureTheory.measurePreserving_add_right MeasureTheory.volume p0).measure_preimage_emb
    (MeasurableEquiv.addRight p0).measurableEmbedding K

set_option maxHeartbeats 4000000 in
lemma q105 {K : Set Plane} {w : ℝ} {C S : Finset Plane}
    (hK : BodyOfWidth K w)
    (hdich : ∀ θ : ℝ, q45 hK θ ∈ S ∨ q45 hK (θ + Real.pi) ∈ C)
    (extraPts : Finset ℝ) (hextra : ∀ x ∈ extraPts, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    ∃ (m : ℕ) (_hm : 0 < m) (τ : Fin (m + 1) → ℝ) (ρ : Fin m → ℝ),
      τ 0 = 0 ∧ τ ⟨m, Nat.lt_succ_self m⟩ = 2 * Real.pi ∧ StrictMono τ ∧
      (∀ x ∈ extraPts, ∃ k : Fin (m + 1), τ k = x) ∧
      (∀ j : Fin m, ρ j = 0 ∨ ρ j = w) ∧
      (∀ j : Fin m, ∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ),
        HasDerivAt (deriv (q39 K)) (ρ j - q39 K θ) θ) := by
  have hq1 := q59 hK hdich (a := 0) (b := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
  have hq2 := q59 hK hdich (a := Real.pi / 2) (b := Real.pi)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hq3 := q59 hK hdich (a := Real.pi) (b := 3 * Real.pi / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hq4 := q59 hK hdich (a := 3 * Real.pi / 2) (b := 2 * Real.pi)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  obtain ⟨n1, t1, ty1, ht10, ht1n, hm1, hs1⟩ := hq1
  obtain ⟨n2, t2, ty2, ht20, ht2n, hm2, hs2⟩ := hq2
  obtain ⟨n3, t3, ty3, ht30, ht3n, hm3, hs3⟩ := hq3
  obtain ⟨n4, t4, ty4, ht40, ht4n, hm4, hs4⟩ := hq4
  let allPts : Finset ℝ :=
    extraPts ∪
    (Finset.univ.image t1) ∪ (Finset.univ.image t2) ∪
    (Finset.univ.image t3) ∪ (Finset.univ.image t4)
  have h0_mem : (0 : ℝ) ∈ allPts := by
    simp only [allPts, Finset.mem_union, Finset.mem_image]
    left; left; left; right; exact ⟨0, Finset.mem_univ 0, ht10⟩
  have h2pi_mem : 2 * Real.pi ∈ allPts := by
    simp only [allPts, Finset.mem_union, Finset.mem_image]
    right; exact ⟨⟨n4, Nat.lt_succ_self n4⟩, Finset.mem_univ _, ht4n⟩
  have hall_Icc : ∀ x ∈ allPts, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro x hx
    simp only [allPts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hextra x hx
    · exact ⟨by rw [← ht10]; exact hm1.monotone (Fin.zero_le i),
        by linarith [ht1n ▸ hm1.monotone (Fin.le_last i), Real.pi_pos]⟩
    · exact ⟨by linarith [ht20 ▸ hm2.monotone (Fin.zero_le i), Real.pi_pos],
        by linarith [ht2n ▸ hm2.monotone (Fin.le_last i), Real.pi_pos]⟩
    · exact ⟨by linarith [ht30 ▸ hm3.monotone (Fin.zero_le i), Real.pi_pos],
        by linarith [ht3n ▸ hm3.monotone (Fin.le_last i), Real.pi_pos]⟩
    · exact ⟨by linarith [ht40 ▸ hm4.monotone (Fin.zero_le i), Real.pi_pos],
        by rw [← ht4n]; exact hm4.monotone (Fin.le_last i)⟩
  have hcard : 2 ≤ allPts.card := by
    have hsub : ({(0 : ℝ), 2 * Real.pi} : Finset ℝ) ⊆ allPts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({(0 : ℝ), 2 * Real.pi} : Finset ℝ).card := (Finset.card_pair (by positivity)).symm
      _ ≤ allPts.card := Finset.card_le_card hsub
  let m : ℕ := allPts.card - 1
  have hm : 0 < m := by simp only [m]; omega
  have hm_eq : allPts.card = m + 1 := by simp only [m]; omega
  let e := allPts.orderIsoOfFin hm_eq
  let τ : Fin (m + 1) → ℝ := fun k => (e k).val
  have hτ_mono : StrictMono τ := fun i j hij => e.strictMono hij
  have hτ0 : τ 0 = 0 := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := e.surjective ⟨0, h0_mem⟩
      have h0j : τ 0 ≤ τ j := hτ_mono.monotone (Fin.zero_le j)
      have hj_eq : τ j = 0 := congr_arg Subtype.val hj
      rwa [hj_eq] at h0j
    · exact (hall_Icc _ (e 0).prop).1
  have hτm : τ ⟨m, Nat.lt_succ_self m⟩ = 2 * Real.pi := by
    apply le_antisymm (hall_Icc _ (e ⟨m, _⟩).prop).2
    obtain ⟨j, hj⟩ := e.surjective ⟨2 * Real.pi, h2pi_mem⟩
    have hjn : j ≤ ⟨m, Nat.lt_succ_self m⟩ := Fin.le_last j
    have hlast : τ j ≤ τ ⟨m, Nat.lt_succ_self m⟩ := hτ_mono.monotone hjn
    have hj_eq : τ j = 2 * Real.pi := congr_arg Subtype.val hj
    rwa [hj_eq] at hlast
  have hextra_hit : ∀ x ∈ extraPts, ∃ k : Fin (m + 1), τ k = x := by
    intro x hx
    have hx_all : x ∈ allPts := by simp [allPts, hx]
    obtain ⟨k, hk⟩ := e.surjective ⟨x, hx_all⟩
    exact ⟨k, by simpa [τ] using congr_arg Subtype.val hk⟩
  have hderiv_const : ∀ {a b : ℝ} {p : Plane},
      (∀ θ ∈ Set.Icc a b, q45 hK θ = p) →
      ∀ θ ∈ Set.Ioo a b, HasDerivAt (deriv (q39 K)) (0 - q39 K θ) θ := by
    intro a b p hp θ hθ
    have hev : deriv (q39 K) =ᶠ[𝓝 θ] fun t => inner ℝ (q8 t) p := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      rw [(q54 hK t).deriv, hp t ⟨ht.1.le, ht.2.le⟩]
    have hd : HasDerivAt (fun t => inner ℝ (q8 t) p) (inner ℝ (-q7 θ) p) θ := by
      have he2 : HasDerivAt q8 (-q7 θ) θ := q10 θ
      simpa using HasDerivAt.inner ℝ he2 (hasDerivAt_const θ p)
    have hval : inner ℝ (-q7 θ) p = 0 - q39 K θ := by
      rw [inner_neg_left, ← hp θ ⟨hθ.1.le, hθ.2.le⟩, q47 hK θ]; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  have hderiv_anti : ∀ {a b : ℝ} {q : Plane},
      (∀ θ ∈ Set.Icc a b, q45 hK (θ + Real.pi) = q) →
      ∀ θ ∈ Set.Ioo a b, HasDerivAt (deriv (q39 K)) (w - q39 K θ) θ := by
    intro a b q hq θ hθ
    have hev : deriv (q39 K) =ᶠ[𝓝 θ] fun t => inner ℝ (q8 t) q := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      rw [(q54 hK t).deriv]
      have hsub := q49 hK t
      have hpt : q45 hK t = q + w • q7 t := by
        rw [← hq t ⟨ht.1.le, ht.2.le⟩]
        calc q45 hK t = q45 hK (t + Real.pi) + (q45 hK t - q45 hK (t + Real.pi)) := by abel
          _ = _ := by rw [hsub]
      rw [hpt, inner_add_right, inner_smul_right, real_inner_comm (q7 t) (q8 t), q20,
        mul_zero, add_zero]
    have hd : HasDerivAt (fun t => inner ℝ (q8 t) q) (inner ℝ (-q7 θ) q) θ := by
      have he2 : HasDerivAt q8 (-q7 θ) θ := q10 θ
      simpa using HasDerivAt.inner ℝ he2 (hasDerivAt_const θ q)
    have hval : inner ℝ (-q7 θ) q = w - q39 K θ := by
      rw [inner_neg_left, ← hq θ ⟨hθ.1.le, hθ.2.le⟩]
      have := q47 hK (θ + Real.pi)
      rw [q15, inner_neg_left] at this
      linarith [q41 hK θ]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  have hj_prop : ∀ j : Fin m,
      (∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ), HasDerivAt (deriv (q39 K)) (0 - q39 K θ) θ) ∨
      (∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ), HasDerivAt (deriv (q39 K)) (w - q39 K θ) θ) := by
    intro j
    have hlt : τ j.castSucc < τ j.succ := hτ_mono (Fin.castSucc_lt_succ (i := j))
    have hquarter : ∀ (nq : ℕ) (tq : Fin (nq + 1) → ℝ) (tyq : Fin nq → Bool),
        StrictMono tq →
        (∀ i : Fin (nq + 1), tq i ∈ allPts) →
        tq 0 ≤ τ j.castSucc → τ j.succ ≤ tq ⟨nq, Nat.lt_succ_self nq⟩ →
        (∀ i : Fin nq,
          if tyq i = false then ∃ p, ∀ θ ∈ Set.Icc (tq i.castSucc) (tq i.succ), q45 hK θ = p
          else ∃ q, ∀ θ ∈ Set.Icc (tq i.castSucc) (tq i.succ), q45 hK (θ + Real.pi) = q) →
        (∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ), HasDerivAt (deriv (q39 K)) (0 - q39 K θ) θ) ∨
        (∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ), HasDerivAt (deriv (q39 K)) (w - q39 K θ) θ) := by
      intro nq tq tyq _hmq hmemq hle0 hlen hsq
      have hS : (Finset.univ.filter (fun k : Fin (nq + 1) => tq k ≤ τ j.castSucc)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hle0⟩⟩
      let k := (Finset.univ.filter (fun k : Fin (nq + 1) => tq k ≤ τ j.castSucc)).max' hS
      have hk_le : tq k ≤ τ j.castSucc := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
      have hk_lt : k.val < nq := by
        by_contra h
        have hkeq : k = ⟨nq, Nat.lt_succ_self nq⟩ :=
          Fin.ext (le_antisymm (Nat.lt_succ_iff.mp k.isLt) (not_lt.mp h))
        rw [hkeq] at hk_le
        linarith
      let i : Fin nq := ⟨k.val, hk_lt⟩
      have hsucc_gt : τ j.castSucc < tq i.succ := by
        by_contra h
        push Not at h
        have hmem_succ : i.succ ∈ Finset.univ.filter (fun k : Fin (nq + 1) => tq k ≤ τ j.castSucc) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i.succ, h⟩
        have hle_max : i.succ ≤ k := Finset.le_max' _ _ hmem_succ
        have hval_le : k.val + 1 ≤ k.val := Fin.le_iff_val_le_val.mp hle_max
        omega
      have hsucc_ge : τ j.succ ≤ tq i.succ := by
        obtain ⟨idx, hidx⟩ := e.surjective ⟨tq i.succ, hmemq i.succ⟩
        have hval : tq i.succ = τ idx := by simpa [τ] using congr_arg Subtype.val hidx.symm
        rw [hval] at hsucc_gt ⊢
        have : j.castSucc < idx := hτ_mono.lt_iff_lt.mp hsucc_gt
        have : j.succ ≤ idx := by
          rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ]
          exact Nat.succ_le_of_lt (Fin.lt_def.mp this)
        exact hτ_mono.monotone this
      have hsi := hsq i
      cases hty : tyq i
      · rw [hty, if_pos rfl] at hsi
        obtain ⟨p, hp⟩ := hsi
        left
        exact hderiv_const (fun θ hθ => hp θ ⟨hk_le.trans hθ.1, hθ.2.trans hsucc_ge⟩)
      · rw [hty] at hsi; simp only [Bool.true_eq_false, ↓reduceIte] at hsi
        obtain ⟨q, hq⟩ := hsi
        right
        exact hderiv_anti (fun θ hθ => hq θ ⟨hk_le.trans hθ.1, hθ.2.trans hsucc_ge⟩)
    have hno_inner : ∀ x ∈ allPts, x ≤ τ j.castSucc ∨ τ j.succ ≤ x := by
      intro x hx
      obtain ⟨idx, hidx⟩ := e.surjective ⟨x, hx⟩
      have hval : x = τ idx := by simpa [τ] using congr_arg Subtype.val hidx.symm
      rw [hval]
      by_cases hle : idx ≤ j.castSucc
      · left; exact hτ_mono.monotone hle
      · right
        have : j.succ ≤ idx := by
          rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ]
          have : j.castSucc.val < idx.val := not_le.mp (by simpa [Fin.le_iff_val_le_val] using hle)
          simp only [Fin.val_castSucc] at this; omega
        exact hτ_mono.monotone this
    have hpi2_mem : Real.pi / 2 ∈ allPts := by
      simp only [allPts, Finset.mem_union, Finset.mem_image]
      left; left; right; exact ⟨0, Finset.mem_univ 0, ht20⟩
    have hpi_mem : Real.pi ∈ allPts := by
      simp only [allPts, Finset.mem_union, Finset.mem_image]
      left; right; exact ⟨0, Finset.mem_univ 0, ht30⟩
    have h3pi2_mem : 3 * Real.pi / 2 ∈ allPts := by
      simp only [allPts, Finset.mem_union, Finset.mem_image]
      right; exact ⟨0, Finset.mem_univ 0, ht40⟩
    rcases hno_inner (Real.pi / 2) hpi2_mem with h1 | h1
    · rcases hno_inner Real.pi hpi_mem with h2 | h2
      · rcases hno_inner (3 * Real.pi / 2) h3pi2_mem with h3 | h3
        · exact hquarter n4 t4 ty4 hm4 (fun i => by simp [allPts])
            (by rw [ht40]; exact h3) (by rw [ht4n, ← hτm]; exact hτ_mono.monotone (Fin.le_last _)) hs4
        · exact hquarter n3 t3 ty3 hm3 (fun i => by simp [allPts])
            (by rw [ht30]; exact h2) (by rw [ht3n]; exact h3) hs3
      · exact hquarter n2 t2 ty2 hm2 (fun i => by simp [allPts])
          (by rw [ht20]; exact h1) (by rw [ht2n]; exact h2) hs2
    · exact hquarter n1 t1 ty1 hm1 (fun i => by simp [allPts])
        (by rw [ht10, ← hτ0]; exact hτ_mono.monotone (Fin.zero_le _)) (by rw [ht1n]; exact h1) hs1
  classical
  let ρ : Fin m → ℝ := fun j =>
    if ∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ), HasDerivAt (deriv (q39 K)) (0 - q39 K θ) θ
    then 0 else w
  refine ⟨m, hm, τ, ρ, hτ0, hτm, hτ_mono, hextra_hit, fun j => ?_, fun j => ?_⟩
  · simp only [ρ]; split_ifs <;> simp
  · simp only [ρ]
    split_ifs with h
    · exact h
    · exact (hj_prop j).resolve_left h

noncomputable def q106 (α1 α2 δ : ℝ) (θ : ℝ) : ℝ :=
  let k : ℤ := ⌊(θ - (α1 - δ)) / Real.pi⌋
  let r : ℝ := θ - k * Real.pi
  (if Even k then (1 : ℝ) else -1) * q81 α1 α2 δ r

lemma q107 {α1 α2 δ : ℝ} (_hL : 0 < α2 - α1) (_hδ : 0 < δ)
    (_hlen : (α2 + δ) - (α1 - δ) < Real.pi) (θ : ℝ) :
    q106 α1 α2 δ (θ + Real.pi) = -q106 α1 α2 δ θ := by
  simp only [q106]
  have hk : ⌊(θ + Real.pi - (α1 - δ)) / Real.pi⌋ = ⌊(θ - (α1 - δ)) / Real.pi⌋ + 1 := by
    have : (θ + Real.pi - (α1 - δ)) / Real.pi = (θ - (α1 - δ)) / Real.pi + 1 := by
      field_simp [Real.pi_pos.ne']; ring
    rw [this, Int.floor_add_one]
  rw [hk]
  have hr : θ + Real.pi - (↑(⌊(θ - (α1 - δ)) / Real.pi⌋ + 1)) * Real.pi =
      θ - ↑⌊(θ - (α1 - δ)) / Real.pi⌋ * Real.pi := by
    push_cast; ring
  rw [hr]
  by_cases hev : Even ⌊(θ - (α1 - δ)) / Real.pi⌋
  · have hodd : ¬Even (⌊(θ - (α1 - δ)) / Real.pi⌋ + 1) := by
      rw [Int.even_add_one]; exact not_not.mpr hev
    simp [hev, hodd]
  · have hev' : Even (⌊(θ - (α1 - δ)) / Real.pi⌋ + 1) := by
      rw [Int.even_add_one]; exact hev
    simp [hev, hev']

lemma q108 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ)
    (hlen : (α2 + δ) - (α1 - δ) < Real.pi) (θ : ℝ) :
    q106 α1 α2 δ (θ + 2 * Real.pi) = q106 α1 α2 δ θ := by
  have : θ + 2 * Real.pi = (θ + Real.pi) + Real.pi := by ring
  rw [this, q107 hL hδ hlen, q107 hL hδ hlen, neg_neg]

lemma q109 {α1 α2 δ : ℝ} (_hL : 0 < α2 - α1) (_hδ : 0 < δ)
    (_hlen : (α2 + δ) - (α1 - δ) < Real.pi) (θ : ℝ)
    (h1 : α1 - δ ≤ θ) (h2 : θ < α1 - δ + Real.pi) :
    q106 α1 α2 δ θ = q81 α1 α2 δ θ := by
  have hk : ⌊(θ - (α1 - δ)) / Real.pi⌋ = 0 := by
    rw [Int.floor_eq_iff]
    push_cast; norm_num
    exact ⟨div_nonneg (by linarith) Real.pi_pos.le, (div_lt_one Real.pi_pos).mpr (by linarith)⟩
  simp [q106, hk]

lemma q110 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ)
    (hlen : (α2 + δ) - (α1 - δ) < Real.pi) (θ : ℝ)
    (h1 : α2 + δ ≤ θ) (h2 : θ ≤ α1 - δ + Real.pi) :
    q106 α1 α2 δ θ = 0 := by
  by_cases hlt : θ < α1 - δ + Real.pi
  · rw [q109 hL hδ hlen θ (by linarith) hlt]
    exact q92 hL hδ θ h1
  · have heq : θ = (α1 - δ) + Real.pi := by linarith
    rw [heq, q107 hL hδ hlen, q109 hL hδ hlen (α1 - δ) le_rfl (by linarith [Real.pi_pos])]
    rw [q88 hL hδ (α1 - δ) le_rfl, neg_zero]

lemma q111 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ)
    (hlen : (α2 + δ) - (α1 - δ) < Real.pi) (θ : ℝ) :
    ∃ d : ℝ, HasDerivAt (q106 α1 α2 δ) d θ := by
  have hsum : (α2 - α1) + δ < Real.pi := by linarith
  let k : ℤ := ⌊(θ - (α1 - δ)) / Real.pi⌋
  let r : ℝ := θ - k * Real.pi
  have hr1 : α1 - δ ≤ θ - (k : ℝ) * Real.pi := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((θ - (α1 - δ)) / Real.pi))
    dsimp only [k]; linarith
  have hr2 : θ - (k : ℝ) * Real.pi < α1 - δ + Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((θ - (α1 - δ)) / Real.pi))
    dsimp only [k]; linarith
  have hper_int : ∀ (n : ℤ) (y : ℝ),
      q106 α1 α2 δ (y + n * Real.pi) = (if Even n then (1 : ℝ) else -1) * q106 α1 α2 δ y :=
    q87 (q107 hL hδ hlen)
  let s : ℝ := if Even k then 1 else -1
  have hev : q106 α1 α2 δ =ᶠ[𝓝 θ] fun x => s * q81 α1 α2 δ (x - k * Real.pi) := by
    let gap := (α1 - δ + Real.pi) - (α2 + δ)
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    filter_upwards [Ioo_mem_nhds (by linarith [hr1, hgap] : (k : ℝ) * Real.pi + (α1 - δ) - gap < θ)
      (by linarith [hr2] : θ < (k : ℝ) * Real.pi + (α1 - δ + Real.pi))] with x hx
    by_cases hxge : (k : ℝ) * Real.pi + (α1 - δ) ≤ x
    · have h1 := hper_int k (x - (k : ℝ) * Real.pi)
      rw [sub_add_cancel] at h1
      rw [h1, q109 hL hδ hlen (x - (k : ℝ) * Real.pi) (by linarith) (by linarith [hx.2])]
    · push Not at hxge
      have hbase0 : q81 α1 α2 δ (x - (k : ℝ) * Real.pi) = 0 :=
        q88 hL hδ (x - (k : ℝ) * Real.pi) (by linarith)
      let y1 : ℝ := x - ((k - 1 : ℤ) : ℝ) * Real.pi
      have h1 := hper_int (k - 1) y1
      have hy1_add : y1 + ((k - 1 : ℤ) : ℝ) * Real.pi = x := sub_add_cancel _ _
      rw [hy1_add] at h1
      have hper0 : q106 α1 α2 δ y1 = 0 := by
        apply q110 hL hδ hlen y1
        · simp only [y1, gap] at hx ⊢; push_cast; linarith [hx.1]
        · simp only [y1]; push_cast; linarith
      rw [h1, hper0, mul_zero, hbase0, mul_zero]
  have hd := ((q99 hL hδ hsum r).comp θ ((hasDerivAt_id θ).sub_const _)).const_mul s
  exact ⟨_, hd.congr_of_eventuallyEq hev⟩

set_option maxHeartbeats 4000000 in
lemma q112 {α1 α2 δ : ℝ} (hL : 0 < α2 - α1) (hδ : 0 < δ)
    (hlen : (α2 + δ) - (α1 - δ) < Real.pi) :
    Continuous (deriv (q106 α1 α2 δ)) := by
  have hsum : (α2 - α1) + δ < Real.pi := by linarith
  have hcont_base : Continuous (q82 α1 α2 δ) := by
    let g0 : ℝ → ℝ := fun _ => 0
    let g1 : ℝ → ℝ := fun y => -q80 (α2 - α1) δ * Real.sin (y - (α1 - δ))
    let g2 : ℝ → ℝ := fun y => q80 (α2 - α1) δ * (Real.sin (y - α1) - Real.sin (y - α1 + δ)) + Real.sin (y - α1)
    let g3 : ℝ → ℝ := fun y => q80 (α2 - α1) δ * Real.sin (α2 + δ - y)
    have hg0 : Continuous g0 := continuous_const
    have hg1 : Continuous g1 := by fun_prop
    have hg2 : Continuous g2 := by fun_prop
    have hg3 : Continuous g3 := by fun_prop
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h1 : x < α1 - δ
    · apply (hg0.continuousAt (x := x)).congr
      filter_upwards [Iio_mem_nhds h1] with y hy
      exact (q93 hL hδ y (Set.mem_Iio.mp hy).le).symm
    · by_cases h1e : x = α1 - δ
      · rw [h1e]
        apply q84
        · exact hg0.continuousWithinAt.congr (fun y hy => q93 hL hδ y hy)
            (q93 hL hδ (α1 - δ) le_rfl)
        · apply hg1.continuousWithinAt.congr_of_eventuallyEq
          · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : α1 - δ < α1)),
              self_mem_nhdsWithin] with y hy1 hy2
            exact q94 hL hδ y hy2 (Set.mem_Iio.mp hy1).le
          · exact q94 hL hδ (α1 - δ) le_rfl (by linarith)
      · have h1gt : α1 - δ < x := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h1e)
        by_cases h2 : x < α1
        · apply (hg1.continuousAt (x := x)).congr
          filter_upwards [Ioo_mem_nhds h1gt h2] with y hy
          exact (q94 hL hδ y hy.1.le hy.2.le).symm
        · by_cases h2e : x = α1
          · rw [h2e]
            apply q84
            · apply hg1.continuousWithinAt.congr_of_eventuallyEq
              · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : α1 - δ < α1)),
                  self_mem_nhdsWithin] with y hy1 hy2
                exact q94 hL hδ y (Set.mem_Ioi.mp hy1).le hy2
              · exact q94 hL hδ α1 (by linarith) le_rfl
            · apply hg2.continuousWithinAt.congr_of_eventuallyEq
              · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : α1 < α2)),
                  self_mem_nhdsWithin] with y hy1 hy2
                exact q95 hL hδ y hy2 (Set.mem_Iio.mp hy1).le
              · exact q95 hL hδ α1 le_rfl (by linarith)
          · have h2gt : α1 < x := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h2e)
            by_cases h3 : x < α2
            · apply (hg2.continuousAt (x := x)).congr
              filter_upwards [Ioo_mem_nhds h2gt h3] with y hy
              exact (q95 hL hδ y hy.1.le hy.2.le).symm
            · by_cases h3e : x = α2
              · rw [h3e]
                apply q84
                · apply hg2.continuousWithinAt.congr_of_eventuallyEq
                  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : α1 < α2)),
                      self_mem_nhdsWithin] with y hy1 hy2
                    exact q95 hL hδ y (Set.mem_Ioi.mp hy1).le hy2
                  · exact q95 hL hδ α2 (by linarith) le_rfl
                · apply hg3.continuousWithinAt.congr_of_eventuallyEq
                  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : α2 < α2 + δ)),
                      self_mem_nhdsWithin] with y hy1 hy2
                    exact q96 hL hδ hsum y hy2 (Set.mem_Iio.mp hy1).le
                  · exact q96 hL hδ hsum α2 le_rfl (by linarith)
              · have h3gt : α2 < x := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm h3e)
                by_cases h4 : x < α2 + δ
                · apply (hg3.continuousAt (x := x)).congr
                  filter_upwards [Ioo_mem_nhds h3gt h4] with y hy
                  exact (q96 hL hδ hsum y hy.1.le hy.2.le).symm
                · by_cases h4e : x = α2 + δ
                  · rw [h4e]
                    apply q84
                    · apply hg3.continuousWithinAt.congr_of_eventuallyEq
                      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : α2 < α2 + δ)),
                          self_mem_nhdsWithin] with y hy1 hy2
                        exact q96 hL hδ hsum y (Set.mem_Ioi.mp hy1).le hy2
                      · exact q96 hL hδ hsum (α2 + δ) (by linarith) le_rfl
                    · exact hg0.continuousWithinAt.congr
                        (fun y hy => q97 hL hδ y hy)
                        (q97 hL hδ (α2 + δ) le_rfl)
                  · have h4gt : α2 + δ < x := lt_of_le_of_ne (le_of_not_gt h4) (Ne.symm h4e)
                    apply (hg0.continuousAt (x := x)).congr
                    filter_upwards [Ioi_mem_nhds h4gt] with y hy
                    exact (q97 hL hδ y (Set.mem_Ioi.mp hy).le).symm
  rw [continuous_iff_continuousAt]
  intro θ
  let k : ℤ := ⌊(θ - (α1 - δ)) / Real.pi⌋
  let r : ℝ := θ - k * Real.pi
  let s : ℝ := if Even k then 1 else -1
  have hr1 : α1 - δ ≤ θ - (k : ℝ) * Real.pi := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((θ - (α1 - δ)) / Real.pi))
    dsimp only [k]; linarith
  have hr2 : θ - (k : ℝ) * Real.pi < α1 - δ + Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((θ - (α1 - δ)) / Real.pi))
    dsimp only [k]; linarith
  have hper_int : ∀ (n : ℤ) (y : ℝ),
      q106 α1 α2 δ (y + n * Real.pi) = (if Even n then (1 : ℝ) else -1) * q106 α1 α2 δ y :=
    q87 (q107 hL hδ hlen)
  have hev_fun : q106 α1 α2 δ =ᶠ[𝓝 θ] fun x => s * q81 α1 α2 δ (x - k * Real.pi) := by
    let gap := (α1 - δ + Real.pi) - (α2 + δ)
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    filter_upwards [Ioo_mem_nhds (by linarith [hr1, hgap] : (k : ℝ) * Real.pi + (α1 - δ) - gap < θ)
      (by linarith [hr2] : θ < (k : ℝ) * Real.pi + (α1 - δ + Real.pi))] with x hx
    by_cases hxge : (k : ℝ) * Real.pi + (α1 - δ) ≤ x
    · have h1 := hper_int k (x - (k : ℝ) * Real.pi)
      rw [sub_add_cancel] at h1
      rw [h1, q109 hL hδ hlen (x - (k : ℝ) * Real.pi) (by linarith) (by linarith [hx.2])]
    · push Not at hxge
      have hbase0 : q81 α1 α2 δ (x - (k : ℝ) * Real.pi) = 0 :=
        q88 hL hδ (x - (k : ℝ) * Real.pi) (by linarith)
      let y1 : ℝ := x - ((k - 1 : ℤ) : ℝ) * Real.pi
      have h1 := hper_int (k - 1) y1
      have hy1_add : y1 + ((k - 1 : ℤ) : ℝ) * Real.pi = x := sub_add_cancel _ _
      rw [hy1_add] at h1
      have hper0 : q106 α1 α2 δ y1 = 0 := by
        apply q110 hL hδ hlen y1
        · simp only [y1, gap] at hx ⊢; push_cast; linarith [hx.1]
        · simp only [y1]; push_cast; linarith
      rw [h1, hper0, mul_zero, hbase0, mul_zero]
  have hev_deriv : deriv (q106 α1 α2 δ) =ᶠ[𝓝 θ] fun x => s * q82 α1 α2 δ (x - k * Real.pi) := by
    filter_upwards [hev_fun.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq]
    simpa using (((q99 hL hδ hsum (x - k * Real.pi)).comp x
      ((hasDerivAt_id x).sub_const _)).const_mul s).deriv
  exact ((continuous_const.mul (hcont_base.comp (continuous_id.sub continuous_const))).continuousAt).congr
    hev_deriv.symm

-- Section 5: Case 2 Perturbation and Main Disproof

set_option maxHeartbeats 10000000 in
lemma q113 {K : Set Plane} {w : ℝ} {C S : Finset Plane}
    (hK : BodyOfWidth K w) (hsubT : K ⊆ q36.closedInterior)
    (hdich : ∀ θ : ℝ, q45 hK θ ∈ S ∨ q45 hK (θ + Real.pi) ∈ C)
    {α0 α1 α2 α3 : ℝ} (h01 : α0 < α1) (h12 : α1 < α2) (h23 : α2 < α3)
    (hrange : (q23 ≤ α0 ∧ α3 ≤ Real.pi - q23) ∨
              (Real.pi + q23 ≤ α0 ∧ α3 ≤ 2 * Real.pi - q23))
    (hq1 : ∃ q1, ∀ θ ∈ Set.Icc α0 α1, q45 hK (θ + Real.pi) = q1)
    (hp2 : ∃ p2, ∀ θ ∈ Set.Icc α1 α2, q45 hK θ = p2)
    (hq3 : ∃ q3, ∀ θ ∈ Set.Icc α2 α3, q45 hK (θ + Real.pi) = q3) :
    ∃ L : Set Plane, BodyOfWidth L w ∧ L ⊆ q36.closedInterior ∧
      MeasureTheory.volume K < MeasureTheory.volume L := by
  have hL : 0 < α2 - α1 := by linarith
  have hLpi : α2 - α1 < Real.pi := by
    rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [q26]
  let δmax := min (min (α1 - α0) (α3 - α2)) (q23 / 2)
  have hδmax : 0 < δmax := lt_min (lt_min (by linarith) (by linarith)) (by linarith [q26])
  obtain ⟨δ, ⟨hδ0, hδ_lt⟩, hgain⟩ := q100 hL hLpi hδmax
  have hδ_left : α0 < α1 - δ := by
    have : δ < α1 - α0 :=
      ((hδ_lt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    linarith
  have hδ_right : α2 + δ < α3 := by
    have : δ < α3 - α2 :=
      ((hδ_lt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    linarith
  have hlen : (α2 + δ) - (α1 - δ) < Real.pi := by
    rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [q26]
  have hsum : (α2 - α1) + δ < Real.pi := by linarith
  let η : ℝ → ℝ := q106 α1 α2 δ
  have hη_pi : ∀ θ : ℝ, η (θ + Real.pi) = -η θ := q107 hL hδ0 hlen
  have hη_two_pi : ∀ θ : ℝ, η (θ + 2 * Real.pi) = η θ := q108 hL hδ0 hlen
  have hη_base : ∀ (θ : ℝ), α1 - δ ≤ θ → θ < α1 - δ + Real.pi → η θ = q81 α1 α2 δ θ :=
    q109 hL hδ0 hlen
  have hη_out : ∀ (θ : ℝ), α2 + δ ≤ θ → θ ≤ α1 - δ + Real.pi → η θ = 0 :=
    q110 hL hδ0 hlen
  let c : ℝ := q80 (α2 - α1) δ
  have hc_pos : 0 < c := by
    simp only [c, q80]
    apply div_pos
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · apply mul_pos
      · exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hη_zero_T0 : η 0 = 0 ∧ η (Real.pi - q23) = 0 ∧ η (Real.pi + q23) = 0 := by
    rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      · have hpi := hη_pi 0; rw [zero_add] at hpi
        have hout := hη_out Real.pi (by linarith [q26]) (by linarith [q26])
        linarith
      · exact hη_out (Real.pi - q23) (by linarith [q26]) (by linarith [q26])
      · rw [show Real.pi + q23 = q23 + Real.pi by ring]
        exact hη_out (q23 + Real.pi) (by linarith [q26]) (by linarith [q26])
    · refine ⟨?_, ?_, ?_⟩
      · have h2pi := hη_two_pi 0; rw [zero_add] at h2pi
        have hout := hη_out (2 * Real.pi) (by linarith [q26]) (by linarith [q26])
        linarith
      · have hpi := hη_pi (Real.pi - q23)
        rw [show Real.pi - q23 + Real.pi = 2 * Real.pi - q23 by ring] at hpi
        have hout := hη_out (2 * Real.pi - q23) (by linarith [q26]) (by linarith [q26])
        linarith
      · have hpi := hη_pi (Real.pi + q23)
        rw [show Real.pi + q23 + Real.pi = 2 * Real.pi + q23 by ring] at hpi
        have hout := hη_out (2 * Real.pi + q23) (by linarith [q26]) (by linarith [q26])
        linarith
  obtain ⟨p0, hp0⟩ := hK.2.2.2.1
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp0
  obtain ⟨r0, hr0, hball0⟩ := hp0
  let Mη : ℝ := 4 * c + 4
  have hc_pos' : 0 < q80 (α2 - α1) δ := hc_pos
  have hbase_bound : ∀ r : ℝ, |q81 α1 α2 δ r| ≤ Mη := by
    intro r
    have hcos_sub1 : ∀ x : ℝ, |1 - Real.cos x| ≤ 2 := fun x =>
      abs_le.mpr ⟨by linarith [Real.cos_le_one x], by linarith [Real.neg_one_le_cos x]⟩
    have hcos_sub2 : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ 2 := fun x y =>
      abs_le.mpr ⟨by linarith [Real.neg_one_le_cos x, Real.cos_le_one y],
                  by linarith [Real.cos_le_one x, Real.neg_one_le_cos y]⟩
    dsimp only [q81]
    split_ifs
    · rw [abs_zero]; simp only [Mη]; linarith
    · rw [abs_mul, abs_neg, abs_of_pos hc_pos']
      have := hcos_sub1 (r - (α1 - δ))
      simp only [Mη, c]; nlinarith
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_pos hc_pos']
      have h1 := hcos_sub2 (r - α1) (r - α1 + δ)
      have h2 := hcos_sub1 (r - α1)
      simp only [Mη, c]; nlinarith
    · rw [abs_mul, abs_neg, abs_of_pos hc_pos']
      have := hcos_sub1 (α2 + δ - r)
      simp only [Mη, c]; nlinarith
    · rw [abs_zero]; simp only [Mη]; linarith
  have hη_bound : ∀ θ, |η θ| ≤ Mη := by
    intro θ
    dsimp only [η, q106]
    have hpm : |if Even ⌊(θ - (α1 - δ)) / Real.pi⌋ then (1 : ℝ) else -1| = 1 := by
      split_ifs <;> norm_num
    rw [abs_mul, hpm, one_mul]
    exact hbase_bound _
  -- Unified antipodal shift s in {pi, -pi} as a free variable so subst/rfl works everywhere
  obtain ⟨s, hs_cases⟩ : ∃ s : ℝ,
      (s = Real.pi ∧ 0 < α1 - δ ∧ α2 + δ < Real.pi) ∨
      (s = -Real.pi ∧ Real.pi < α1 - δ ∧ α2 + δ < 2 * Real.pi) := by
    refine ⟨if α0 < Real.pi then Real.pi else -Real.pi, ?_⟩
    rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have ha : α0 < Real.pi := by linarith [q26]
      exact ⟨if_pos ha, by linarith [q26], by linarith [q26]⟩
    · right
      have ha : ¬(α0 < Real.pi) := not_lt.mpr (by linarith [q26])
      exact ⟨if_neg ha, by linarith [q26], by linarith [q26]⟩
  have h_in1 : ∀ x, α1 - δ ≤ x → x ≤ α2 + δ → x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro x hx1 hx2
    rcases hs_cases with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩ <;>
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h_in2 : ∀ x, (α1 - δ) + s ≤ x → x ≤ (α2 + δ) + s → x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro x hx1 hx2
    rcases hs_cases with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;>
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h_disj_s : α2 + δ < (α1 - δ) + s ∨ (α2 + δ) + s < α1 - δ := by
    rcases hs_cases with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
    · left; linarith
    · right; linarith
  have hη_sub_s : ∀ y, η (y - s) = -η y := fun y => by
    rcases hs_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · have h := hη_pi (y - Real.pi)
      rw [sub_add_cancel] at h
      linarith
    · rw [sub_neg_eq_add]
      exact hη_pi y
  have hη_add_s : ∀ y, η (y + s) = -η y := fun y => by
    have h := hη_sub_s (y + s)
    rw [add_sub_cancel_right] at h
    linarith
  have hsuppPt_shift1 : ∀ θ, q45 hK ((θ - s) + Real.pi) = q45 hK θ := fun θ => by
    rcases hs_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · congr 1; ring
    · have : (θ - -Real.pi) + Real.pi = θ + 2 * Real.pi := by ring
      rw [this, q50]
  have hsuppPt_shift2 : ∀ θ, q45 hK (θ + Real.pi) = q45 hK (θ - s) := fun θ => by
    rcases hs_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · have : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
      rw [this, q50]
    · congr 1; ring
  have hη_zero_of_not_in : ∀ y, 0 < y → y < 2 * Real.pi →
      ¬(α1 - δ < y ∧ y < α2 + δ) → ¬((α1 - δ) + s < y ∧ y < (α2 + δ) + s) → η y = 0 := by
    intro y hy0 hy2pi hout1 hout2
    rcases hs_cases with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
    · by_cases hle1 : y ≤ α1 - δ
      · have hpi := hη_pi y
        have h0' := hη_out (y + Real.pi) (by linarith) (by linarith)
        linarith
      · by_cases hle2 : y ≤ (α1 - δ) + Real.pi
        · exact hη_out y (by by_contra hlt'; push Not at hlt'; exact hout1 ⟨by linarith, hlt'⟩) hle2
        · have hpi := hη_pi (y - Real.pi)
          rw [sub_add_cancel] at hpi
          have h0' := hη_out (y - Real.pi)
            (by by_contra hlt'; push Not at hlt'; exact hout2 ⟨by linarith, by linarith⟩)
            (by linarith)
          linarith
    · by_cases hle1 : y ≤ (α1 - δ) + (-Real.pi)
      · have hpi2 := hη_two_pi y
        have h0' := hη_out (y + 2 * Real.pi) (by linarith) (by linarith)
        linarith
      · by_cases hle2 : y ≤ α1 - δ
        · have hpi := hη_pi y
          have h0' := hη_out (y + Real.pi)
            (by by_contra hlt'; push Not at hlt'; exact hout2 ⟨by linarith, by linarith⟩)
            (by linarith)
          linarith
        · exact hη_out y
            (by by_contra hlt'; push Not at hlt'; exact hout1 ⟨by linarith, hlt'⟩)
            (by linarith)
  let extra : Finset ℝ :=
    {α1 - δ, α1, α2, α2 + δ, (α1 - δ) + s, α1 + s, α2 + s, (α2 + δ) + s}
  have hextra : ∀ x ∈ extra, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro x hx
    simp only [extra, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h | h <;> rw [h]
    · exact h_in1 (α1 - δ) le_rfl (by linarith)
    · exact h_in1 α1 (by linarith) (by linarith)
    · exact h_in1 α2 (by linarith) (by linarith)
    · exact h_in1 (α2 + δ) (by linarith) le_rfl
    · exact h_in2 ((α1 - δ) + s) le_rfl (by linarith)
    · exact h_in2 (α1 + s) (by linarith) (by linarith)
    · exact h_in2 (α2 + s) (by linarith) (by linarith)
    · exact h_in2 ((α2 + δ) + s) (by linarith) le_rfl
  obtain ⟨m, hm, τ, ρK, hτ0, hτm, hτ_mono, hextra_hit, hρK_val, hρK_eq⟩ :=
    q105 hK hdich extra hextra
  let δρFun : ℝ → ℝ := fun θ =>
    if α1 - δ < θ ∧ θ < α1 then -c
    else if α1 < θ ∧ θ < α2 then 1
    else if α2 < θ ∧ θ < α2 + δ then -c
    else if (α1 - δ) + s < θ ∧ θ < α1 + s then c
    else if α1 + s < θ ∧ θ < α2 + s then -1
    else if α2 + s < θ ∧ θ < (α2 + δ) + s then c
    else 0
  let δρ : Fin m → ℝ := fun j => δρFun ((τ j.castSucc + τ j.succ) / 2)
  have hbase_on : ∀ y, α1 - δ < y → y < α2 + δ → η y = q81 α1 α2 δ y := fun y hy1 hy2 =>
    hη_base y hy1.le (by linarith)
  have hshift_on : ∀ y, (α1 - δ) + s < y → y < (α2 + δ) + s → η y = -q81 α1 α2 δ (y - s) := by
    intro y hy1 hy2
    have h1 := hη_sub_s y
    have h2 : η (y - s) = q81 α1 α2 δ (y - s) :=
      hbase_on (y - s) (by linarith) (by linarith)
    linarith
  have hδρ_eq : ∀ j : Fin m, ∀ θ ∈ Set.Ioo (τ j.castSucc) (τ j.succ),
      HasDerivAt (deriv η) (δρ j - η θ) θ := by
    intro j θ hθ
    have hno_bp : ∀ x ∈ extra, x ≤ τ j.castSucc ∨ τ j.succ ≤ x := by
      intro x hx
      obtain ⟨k, rfl⟩ := hextra_hit x hx
      by_cases hle : k ≤ j.castSucc
      · left; exact hτ_mono.monotone hle
      · right
        have : j.succ ≤ k := by
          rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ]
          have : j.castSucc.val < k.val := not_le.mp (by simpa [Fin.le_iff_val_le_val] using hle)
          simp only [Fin.val_castSucc] at this; omega
        exact hτ_mono.monotone this
    let mid := (τ j.castSucc + τ j.succ) / 2
    have hmid_oo : mid ∈ Set.Ioo (τ j.castSucc) (τ j.succ) := by
      dsimp only [mid]
      exact ⟨by linarith [hτ_mono (Fin.castSucc_lt_succ (i := j))],
             by linarith [hτ_mono (Fin.castSucc_lt_succ (i := j))]⟩
    have hsame_side : ∀ x ∈ extra, (x < θ ↔ x < mid) ∧ (θ < x ↔ mid < x) := by
      intro x hx
      rcases hno_bp x hx with hle | hge
      · exact ⟨⟨fun _ => hle.trans_lt hmid_oo.1, fun _ => hle.trans_lt hθ.1⟩,
          ⟨fun h => absurd (hle.trans_lt hθ.1) (not_lt.mpr h.le),
           fun h => absurd (hle.trans_lt hmid_oo.1) (not_lt.mpr h.le)⟩⟩
      · exact ⟨⟨fun h => absurd (hθ.2.trans_le hge) (not_lt.mpr h.le),
           fun h => absurd (hmid_oo.2.trans_le hge) (not_lt.mpr h.le)⟩,
          ⟨fun _ => hmid_oo.2.trans_le hge, fun _ => hθ.2.trans_le hge⟩⟩
    have hδρ_val : δρ j = δρFun θ := by
      simp only [δρ, δρFun]
      have hb1 := hsame_side (α1 - δ) (by simp [extra])
      have hb2 := hsame_side α1 (by simp [extra])
      have hb3 := hsame_side α2 (by simp [extra])
      have hb4 := hsame_side (α2 + δ) (by simp [extra])
      have hm1 := hsame_side ((α1 - δ) + s) (by simp [extra])
      have hm2 := hsame_side (α1 + s) (by simp [extra])
      have hm3 := hsame_side (α2 + s) (by simp [extra])
      have hm4 := hsame_side ((α2 + δ) + s) (by simp [extra])
      simp only [mid, hb1.1, hb2.1, hb2.2, hb3.1, hb3.2, hb4.2,
        hm1.1, hm2.1, hm2.2, hm3.1, hm3.2, hm4.2]
    rw [hδρ_val]
    simp only [δρFun]
    by_cases h1 : α1 - δ < θ ∧ θ < α1
    · rw [if_pos h1]
      have hev : deriv η =ᶠ[𝓝 θ] fun y => -c * Real.sin (y - (α1 - δ)) := by
        filter_upwards [Ioo_mem_nhds h1.1 h1.2] with y hy
        have hev_y : η =ᶠ[𝓝 y] q81 α1 α2 δ := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
          exact hbase_on z hz.1 (by linarith [hz.2])
        rw [hev_y.deriv_eq, (q99 hL hδ0 hsum y).deriv,
          q94 hL hδ0 y hy.1.le hy.2.le]
      have hd0 := ((Real.hasDerivAt_sin (θ - (α1 - δ))).comp θ ((hasDerivAt_id θ).sub_const (α1 - δ))).const_mul (-c)
      exact (hd0.congr_deriv (by
        rw [hbase_on θ h1.1 (by linarith [h1.2]), q89 hL hδ0 θ h1.1.le h1.2.le]
        simp only [c]; ring)).congr_of_eventuallyEq hev
    · rw [if_neg h1]
      by_cases h2 : α1 < θ ∧ θ < α2
      · rw [if_pos h2]
        have hev : deriv η =ᶠ[𝓝 θ] fun y => c * (Real.sin (y - α1) - Real.sin (y - α1 + δ)) + Real.sin (y - α1) := by
          filter_upwards [Ioo_mem_nhds h2.1 h2.2] with y hy
          have hev_y : η =ᶠ[𝓝 y] q81 α1 α2 δ := by
            filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
            exact hbase_on z (by linarith [hz.1]) (by linarith [hz.2])
          rw [hev_y.deriv_eq, (q99 hL hδ0 hsum y).deriv,
            q95 hL hδ0 y hy.1.le hy.2.le]
        have hd1 := (Real.hasDerivAt_sin (θ - α1)).comp θ ((hasDerivAt_id θ).sub_const α1)
        have hd2 := (Real.hasDerivAt_sin (θ - α1 + δ)).comp θ (((hasDerivAt_id θ).sub_const α1).add_const δ)
        have hd0 := ((hd1.sub hd2).const_mul c).add hd1
        exact (hd0.congr_deriv (by
          rw [hbase_on θ (by linarith [h2.1]) (by linarith [h2.2]), q90 hL hδ0 θ h2.1.le h2.2.le]
          simp only [c]; ring)).congr_of_eventuallyEq hev
      · rw [if_neg h2]
        by_cases h3 : α2 < θ ∧ θ < α2 + δ
        · rw [if_pos h3]
          have hev : deriv η =ᶠ[𝓝 θ] fun y => c * Real.sin (α2 + δ - y) := by
            filter_upwards [Ioo_mem_nhds h3.1 h3.2] with y hy
            have hev_y : η =ᶠ[𝓝 y] q81 α1 α2 δ := by
              filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
              exact hbase_on z (by linarith [hz.1]) hz.2
            rw [hev_y.deriv_eq, (q99 hL hδ0 hsum y).deriv,
              q96 hL hδ0 hsum y hy.1.le hy.2.le]
          have hd0 := ((Real.hasDerivAt_sin (α2 + δ - θ)).comp θ ((hasDerivAt_id θ).const_sub (α2 + δ))).const_mul c
          exact (hd0.congr_deriv (by
            rw [hbase_on θ (by linarith [h3.1]) h3.2, q91 hL hδ0 hsum θ h3.1.le h3.2.le]
            simp only [c]; ring)).congr_of_eventuallyEq hev
        · rw [if_neg h3]
          by_cases h4 : (α1 - δ) + s < θ ∧ θ < α1 + s
          · rw [if_pos h4]
            have hev : deriv η =ᶠ[𝓝 θ] fun y => c * Real.sin ((y - s) - (α1 - δ)) := by
              filter_upwards [Ioo_mem_nhds h4.1 h4.2] with y hy
              have hev_y : η =ᶠ[𝓝 y] fun z => (-1 : ℝ) * q81 α1 α2 δ (z - s) := by
                filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
                rw [hshift_on z hz.1 (by linarith [hz.2])]; ring
              have hd_y : deriv (fun z => (-1 : ℝ) * q81 α1 α2 δ (z - s)) y =
                  (-1 : ℝ) * (q82 α1 α2 δ (y - s) * 1) :=
                (((q99 hL hδ0 hsum (y - s)).comp y ((hasDerivAt_id y).sub_const s)).const_mul (-1 : ℝ)).deriv
              rw [hev_y.deriv_eq, hd_y, q94 hL hδ0 (y - s) (by linarith [hy.1]) (by linarith [hy.2])]
              simp only [c]; ring
            have hd0 := ((Real.hasDerivAt_sin ((θ - s) - (α1 - δ))).comp θ
              (((hasDerivAt_id θ).sub_const s).sub_const (α1 - δ))).const_mul c
            exact (hd0.congr_deriv (by
              rw [hshift_on θ h4.1 (by linarith [h4.2]), q89 hL hδ0 (θ - s) (by linarith [h4.1]) (by linarith [h4.2])]
              simp only [c]; ring)).congr_of_eventuallyEq hev
          · rw [if_neg h4]
            by_cases h5 : α1 + s < θ ∧ θ < α2 + s
            · rw [if_pos h5]
              have hev : deriv η =ᶠ[𝓝 θ] fun y =>
                  -(c * (Real.sin ((y - s) - α1) - Real.sin ((y - s) - α1 + δ)) + Real.sin ((y - s) - α1)) := by
                filter_upwards [Ioo_mem_nhds h5.1 h5.2] with y hy
                have hev_y : η =ᶠ[𝓝 y] fun z => (-1 : ℝ) * q81 α1 α2 δ (z - s) := by
                  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
                  rw [hshift_on z (by linarith [hz.1]) (by linarith [hz.2])]; ring
                have hd_y : deriv (fun z => (-1 : ℝ) * q81 α1 α2 δ (z - s)) y =
                    (-1 : ℝ) * (q82 α1 α2 δ (y - s) * 1) :=
                  (((q99 hL hδ0 hsum (y - s)).comp y ((hasDerivAt_id y).sub_const s)).const_mul (-1 : ℝ)).deriv
                rw [hev_y.deriv_eq, hd_y, q95 hL hδ0 (y - s) (by linarith [hy.1]) (by linarith [hy.2])]
                simp only [c]; ring
              have hd1 := (Real.hasDerivAt_sin ((θ - s) - α1)).comp θ (((hasDerivAt_id θ).sub_const s).sub_const α1)
              have hd2 := (Real.hasDerivAt_sin ((θ - s) - α1 + δ)).comp θ ((((hasDerivAt_id θ).sub_const s).sub_const α1).add_const δ)
              have hd0 := (((hd1.sub hd2).const_mul c).add hd1).neg
              exact (hd0.congr_deriv (by
                rw [hshift_on θ (by linarith [h5.1]) (by linarith [h5.2]),
                  q90 hL hδ0 (θ - s) (by linarith [h5.1]) (by linarith [h5.2])]
                simp only [c]; ring)).congr_of_eventuallyEq hev
            · rw [if_neg h5]
              by_cases h6 : α2 + s < θ ∧ θ < (α2 + δ) + s
              · rw [if_pos h6]
                have hev : deriv η =ᶠ[𝓝 θ] fun y => -c * Real.sin (α2 + δ - (y - s)) := by
                  filter_upwards [Ioo_mem_nhds h6.1 h6.2] with y hy
                  have hev_y : η =ᶠ[𝓝 y] fun z => (-1 : ℝ) * q81 α1 α2 δ (z - s) := by
                    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
                    rw [hshift_on z (by linarith [hz.1]) hz.2]; ring
                  have hd_y : deriv (fun z => (-1 : ℝ) * q81 α1 α2 δ (z - s)) y =
                      (-1 : ℝ) * (q82 α1 α2 δ (y - s) * 1) :=
                    (((q99 hL hδ0 hsum (y - s)).comp y ((hasDerivAt_id y).sub_const s)).const_mul (-1 : ℝ)).deriv
                  rw [hev_y.deriv_eq, hd_y, q96 hL hδ0 hsum (y - s) (by linarith [hy.1]) (by linarith [hy.2])]
                  simp only [c]; ring
                have hd0 := ((Real.hasDerivAt_sin (α2 + δ - (θ - s))).comp θ
                  (((hasDerivAt_id θ).sub_const s).const_sub (α2 + δ))).const_mul (-c)
                exact (hd0.congr_deriv (by
                  rw [hshift_on θ (by linarith [h6.1]) h6.2,
                    q91 hL hδ0 hsum (θ - s) (by linarith [h6.1]) (by linarith [h6.2])]
                  simp only [c]; ring)).congr_of_eventuallyEq hev
              · rw [if_neg h6]
                have hη_zero_open : ∀ y ∈ Set.Ioo (τ j.castSucc) (τ j.succ), η y = 0 := by
                  intro y hy
                  have hθ_not_bp : ∀ x ∈ extra, x ≠ θ := fun x hx heq => by
                    rcases hno_bp x hx with hle | hge <;> linarith [hθ.1, hθ.2]
                  have h1' : ¬(α1 - δ < θ ∧ θ < α2 + δ) := by
                    intro ⟨ha, hb⟩
                    by_cases hlt2 : θ < α1
                    · exact h1 ⟨ha, hlt2⟩
                    · have hgt2 : α1 < θ := lt_of_le_of_ne (le_of_not_gt hlt2) (hθ_not_bp α1 (by simp [extra]))
                      by_cases hlt3 : θ < α2
                      · exact h2 ⟨hgt2, hlt3⟩
                      · have hgt3 : α2 < θ := lt_of_le_of_ne (le_of_not_gt hlt3) (hθ_not_bp α2 (by simp [extra]))
                        exact h3 ⟨hgt3, hb⟩
                  have h2' : ¬((α1 - δ) + s < θ ∧ θ < (α2 + δ) + s) := by
                    intro ⟨ha, hb⟩
                    by_cases hlt2 : θ < α1 + s
                    · exact h4 ⟨ha, hlt2⟩
                    · have hgt2 : α1 + s < θ := lt_of_le_of_ne (le_of_not_gt hlt2)
                        (hθ_not_bp (α1 + s) (by simp [extra]))
                      by_cases hlt3 : θ < α2 + s
                      · exact h5 ⟨hgt2, hlt3⟩
                      · have hgt3 : α2 + s < θ := lt_of_le_of_ne (le_of_not_gt hlt3)
                          (hθ_not_bp (α2 + s) (by simp [extra]))
                        exact h6 ⟨hgt3, hb⟩
                  have hy0 : 0 < y := by
                    have : 0 ≤ τ j.castSucc := by rw [← hτ0]; exact hτ_mono.monotone (Fin.zero_le _)
                    linarith [hy.1]
                  have hy2pi : y < 2 * Real.pi := by
                    have : τ j.succ ≤ 2 * Real.pi := by rw [← hτm]; exact hτ_mono.monotone (Fin.le_last _)
                    linarith [hy.2]
                  apply hη_zero_of_not_in y hy0 hy2pi
                  · rintro ⟨ha, hb⟩
                    have h1a : α1 - δ < θ := by
                      rcases hno_bp (α1 - δ) (by simp [extra]) with hle | hge
                      · exact hle.trans_lt hθ.1
                      · linarith [hy.2]
                    have h1b : θ < α2 + δ := by
                      rcases hno_bp (α2 + δ) (by simp [extra]) with hle | hge
                      · linarith [hy.1]
                      · exact hθ.2.trans_le hge
                    exact h1' ⟨h1a, h1b⟩
                  · rintro ⟨ha, hb⟩
                    have h2a : (α1 - δ) + s < θ := by
                      rcases hno_bp ((α1 - δ) + s) (by simp [extra]) with hle | hge
                      · exact hle.trans_lt hθ.1
                      · linarith [hy.2]
                    have h2b : θ < (α2 + δ) + s := by
                      rcases hno_bp ((α2 + δ) + s) (by simp [extra]) with hle | hge
                      · linarith [hy.1]
                      · exact hθ.2.trans_le hge
                    exact h2' ⟨h2a, h2b⟩
                have hev : deriv η =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
                  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy
                  have hev_y : η =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
                    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
                    exact hη_zero_open z hz
                  rw [hev_y.deriv_eq, deriv_const]
                have hval : (0 : ℝ) = 0 - η θ := by rw [hη_zero_open θ hθ, sub_zero]
                rw [← hval]
                exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hev
  have hρK_on_supp : ∀ j : Fin m,
      (δρ j < 0 → ρK j = w) ∧ (0 < δρ j → ρK j = 0) := by
    intro j
    have hlt := hτ_mono (Fin.castSucc_lt_succ (i := j))
    let mid := (τ j.castSucc + τ j.succ) / 2
    have hmid_oo : mid ∈ Set.Ioo (τ j.castSucc) (τ j.succ) := by
      dsimp only [mid]; exact ⟨by linarith, by linarith⟩
    have hρ_zero_of_const : ∀ p : Plane, (∀ᶠ θ in 𝓝 mid, q45 hK θ = p) → ρK j = 0 := by
      intro p hev
      have hd1 := hρK_eq j mid hmid_oo
      have hev' : deriv (q39 K) =ᶠ[𝓝 mid] fun t => inner ℝ (q8 t) p := by
        filter_upwards [hev] with t ht
        rw [(q54 hK t).deriv, ht]
      have he2 : HasDerivAt q8 (-q7 mid) mid := q10 mid
      have h0 : HasDerivAt (fun t => inner ℝ (q8 t) p) (-q39 K mid) mid :=
        (HasDerivAt.inner ℝ he2 (hasDerivAt_const mid p)).congr_deriv (by
          rw [inner_zero_right, zero_add, inner_neg_left, ← hev.self_of_nhds, q47 hK mid])
      have heq := hd1.unique (h0.congr_of_eventuallyEq hev')
      linarith
    have hρ_w_of_anti : ∀ q : Plane, (∀ᶠ θ in 𝓝 mid, q45 hK (θ + Real.pi) = q) → ρK j = w := by
      intro q hev
      have hd1 := hρK_eq j mid hmid_oo
      have hev' : deriv (q39 K) =ᶠ[𝓝 mid] fun t => inner ℝ (q8 t) q := by
        filter_upwards [hev] with t ht
        rw [(q54 hK t).deriv]
        have hsub := q49 hK t
        have hpt : q45 hK t = q + w • q7 t := by
          rw [← ht]
          calc q45 hK t = q45 hK (t + Real.pi) + (q45 hK t - q45 hK (t + Real.pi)) := by abel
            _ = _ := by rw [hsub]
        rw [hpt, inner_add_right, inner_smul_right, real_inner_comm (q7 t) (q8 t), q20,
          mul_zero, add_zero]
      have he2 : HasDerivAt q8 (-q7 mid) mid := q10 mid
      have hpi := q47 hK (mid + Real.pi)
      rw [q15, inner_neg_left] at hpi
      have h0 : HasDerivAt (fun t => inner ℝ (q8 t) q) (w - q39 K mid) mid :=
        (HasDerivAt.inner ℝ he2 (hasDerivAt_const mid q)).congr_deriv (by
          rw [inner_zero_right, zero_add, inner_neg_left, ← hev.self_of_nhds]
          linarith [hpi, q41 hK mid])
      have heq := hd1.unique (h0.congr_of_eventuallyEq hev')
      linarith
    obtain ⟨q1, hq1'⟩ := hq1
    obtain ⟨p2, hp2'⟩ := hp2
    obtain ⟨q3, hq3'⟩ := hq3
    change (δρFun mid < 0 → ρK j = w) ∧ (0 < δρFun mid → ρK j = 0)
    dsimp only [δρFun]
    by_cases h1 : α1 - δ < mid ∧ mid < α1
    · rw [if_pos h1]
      exact ⟨fun _ => hρ_w_of_anti q1 (by
        filter_upwards [Ioo_mem_nhds h1.1 h1.2] with θ hθ
        exact hq1' θ ⟨by linarith [hθ.1], hθ.2.le⟩), fun h => absurd h (by linarith [hc_pos])⟩
    · rw [if_neg h1]
      by_cases h2 : α1 < mid ∧ mid < α2
      · rw [if_pos h2]
        exact ⟨fun h => absurd h (by norm_num), fun _ => hρ_zero_of_const p2 (by
          filter_upwards [Ioo_mem_nhds h2.1 h2.2] with θ hθ
          exact hp2' θ ⟨hθ.1.le, hθ.2.le⟩)⟩
      · rw [if_neg h2]
        by_cases h3 : α2 < mid ∧ mid < α2 + δ
        · rw [if_pos h3]
          exact ⟨fun _ => hρ_w_of_anti q3 (by
            filter_upwards [Ioo_mem_nhds h3.1 h3.2] with θ hθ
            exact hq3' θ ⟨hθ.1.le, by linarith [hθ.2]⟩), fun h => absurd h (by linarith [hc_pos])⟩
        · rw [if_neg h3]
          by_cases h4 : (α1 - δ) + s < mid ∧ mid < α1 + s
          · rw [if_pos h4]
            exact ⟨fun h => absurd h (by linarith [hc_pos]), fun _ => hρ_zero_of_const q1 (by
              filter_upwards [Ioo_mem_nhds h4.1 h4.2] with θ hθ
              rw [← hsuppPt_shift1 θ]
              exact hq1' (θ - s) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)⟩
          · rw [if_neg h4]
            by_cases h5 : α1 + s < mid ∧ mid < α2 + s
            · rw [if_pos h5]
              exact ⟨fun _ => hρ_w_of_anti p2 (by
                filter_upwards [Ioo_mem_nhds h5.1 h5.2] with θ hθ
                rw [hsuppPt_shift2 θ]
                exact hp2' (θ - s) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩), fun h => absurd h (by norm_num)⟩
            · rw [if_neg h5]
              by_cases h6 : α2 + s < mid ∧ mid < (α2 + δ) + s
              · rw [if_pos h6]
                exact ⟨fun h => absurd h (by linarith [hc_pos]), fun _ => hρ_zero_of_const q3 (by
                  filter_upwards [Ioo_mem_nhds h6.1 h6.2] with θ hθ
                  rw [← hsuppPt_shift1 θ]
                  exact hq3' (θ - s) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)⟩
              · rw [if_neg h6]
                exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
  let A1 : ℝ := ∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, ρK j * η θ
  have hη_diff : Differentiable ℝ η :=
    fun θ => (q111 hL hδ0 hlen θ).choose_spec.differentiableAt
  have hη_cont : Continuous η := hη_diff.continuous
  have hA1_pos : 0 < A1 := by
    have hInt1 : ∫ θ in (α1 - δ)..α1, η θ = -c * (δ - Real.sin δ) := by
      have hcongr : Set.EqOn η (fun θ => -c * (1 - Real.cos (θ - (α1 - δ)))) (Set.uIcc (α1 - δ) α1) := by
        intro θ hθ
        rw [Set.uIcc_of_le (by linarith : α1 - δ ≤ α1)] at hθ
        rw [hη_base θ hθ.1 (by linarith [hθ.2]), q89 hL hδ0 θ hθ.1 hθ.2]
      rw [intervalIntegral.integral_congr hcongr]
      have hd : ∀ θ ∈ Set.uIcc (α1 - δ) α1,
          HasDerivAt (fun x => -c * (x - (α1 - δ) - Real.sin (x - (α1 - δ)))) (-c * (1 - Real.cos (θ - (α1 - δ)))) θ := fun θ _ => by
        have h1 : HasDerivAt (fun x => x - (α1 - δ)) 1 θ := (hasDerivAt_id θ).sub_const (α1 - δ)
        have h2 := (Real.hasDerivAt_sin (θ - (α1 - δ))).comp θ h1
        exact ((h1.sub h2).const_mul (-c)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun x => -c * (1 - Real.cos (x - (α1 - δ))))).intervalIntegrable _ _)]
      rw [show α1 - (α1 - δ) = δ by ring, show (α1 - δ) - (α1 - δ) = 0 by ring, Real.sin_zero]
      ring
    have hInt3 : ∫ θ in α2..(α2 + δ), η θ = -c * (δ - Real.sin δ) := by
      have hcongr : Set.EqOn η (fun θ => -c * (1 - Real.cos (α2 + δ - θ))) (Set.uIcc α2 (α2 + δ)) := by
        intro θ hθ
        rw [Set.uIcc_of_le (by linarith : α2 ≤ α2 + δ)] at hθ
        rw [hη_base θ (by linarith [hθ.1]) (by linarith [hθ.2]),
          q91 hL hδ0 hsum θ hθ.1 hθ.2]
      rw [intervalIntegral.integral_congr hcongr]
      have hd : ∀ θ ∈ Set.uIcc α2 (α2 + δ),
          HasDerivAt (fun x => -c * (x - α2 + Real.sin (α2 + δ - x))) (-c * (1 - Real.cos (α2 + δ - θ))) θ := fun θ _ => by
        have h1 : HasDerivAt (fun x => x - α2) 1 θ := (hasDerivAt_id θ).sub_const α2
        have h2 := (Real.hasDerivAt_sin (α2 + δ - θ)).comp θ ((hasDerivAt_id θ).const_sub (α2 + δ))
        exact ((h1.add h2).const_mul (-c)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun x => -c * (1 - Real.cos (α2 + δ - x)))).intervalIntegrable _ _)]
      rw [show (α2 + δ) - (α2 + δ) = 0 by ring, show α2 - α2 = 0 by ring,
        show α2 + δ - α2 = δ by ring, Real.sin_zero]
      ring
    have hInt2 : ∫ θ in α1..α2, η θ =
        -c * (Real.sin (α2 - α1) - (Real.sin (α2 - α1 + δ) - Real.sin δ)) + ((α2 - α1) - Real.sin (α2 - α1)) := by
      have hcongr : Set.EqOn η (fun θ => -c * (Real.cos (θ - α1) - Real.cos (θ - α1 + δ)) + (1 - Real.cos (θ - α1)))
          (Set.uIcc α1 α2) := by
        intro θ hθ
        rw [Set.uIcc_of_le (by linarith : α1 ≤ α2)] at hθ
        rw [hη_base θ (by linarith [hθ.1]) (by linarith [hθ.2]),
          q90 hL hδ0 θ hθ.1 hθ.2]
      rw [intervalIntegral.integral_congr hcongr]
      have hd : ∀ θ ∈ Set.uIcc α1 α2,
          HasDerivAt (fun x => -c * (Real.sin (x - α1) - Real.sin (x - α1 + δ)) + (x - α1 - Real.sin (x - α1)))
            (-c * (Real.cos (θ - α1) - Real.cos (θ - α1 + δ)) + (1 - Real.cos (θ - α1))) θ := fun θ _ => by
        have h1 : HasDerivAt (fun x => x - α1) 1 θ := (hasDerivAt_id θ).sub_const α1
        have h2 : HasDerivAt (fun x => x - α1 + δ) 1 θ := h1.add_const δ
        have hs1 := (Real.hasDerivAt_sin (θ - α1)).comp θ h1
        have hs2 := (Real.hasDerivAt_sin (θ - α1 + δ)).comp θ h2
        exact (((hs1.sub hs2).const_mul (-c)).add (h1.sub hs1)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun x => -c * (Real.cos (x - α1) - Real.cos (x - α1 + δ)) + (1 - Real.cos (x - α1)))).intervalIntegrable _ _)]
      rw [show α1 - α1 = 0 by ring, show (0 : ℝ) + δ = δ by ring, Real.sin_zero]
      ring
    have hInt2_s : ∫ θ in (α1 + s)..(α2 + s), η θ = -(∫ θ in α1..α2, η θ) := by
      rw [← intervalIntegral.integral_comp_add_right (f := η) s]
      have heq : (fun θ => η (θ + s)) = fun θ => -η θ := funext hη_add_s
      rw [heq, intervalIntegral.integral_neg]
    have hsplit : ∀ j : Fin m,
        ∫ θ in τ j.castSucc..τ j.succ, ρK j * η θ =
        (if (α1 - δ ≤ τ j.castSucc ∧ τ j.succ ≤ α1) ∨
            (α2 ≤ τ j.castSucc ∧ τ j.succ ≤ α2 + δ) ∨
            (α1 + s ≤ τ j.castSucc ∧ τ j.succ ≤ α2 + s)
         then w * ∫ θ in τ j.castSucc..τ j.succ, η θ
         else 0) := by
      intro j
      have hlt := hτ_mono (Fin.castSucc_lt_succ (i := j))
      let mid := (τ j.castSucc + τ j.succ) / 2
      have hmid_oo : τ j.castSucc < mid ∧ mid < τ j.succ := by
        dsimp only [mid]; exact ⟨by linarith, by linarith⟩
      have hno_bp : ∀ x ∈ extra, x ≤ τ j.castSucc ∨ τ j.succ ≤ x := by
        intro x hx
        obtain ⟨k, rfl⟩ := hextra_hit x hx
        by_cases hle : k ≤ j.castSucc
        · left; exact hτ_mono.monotone hle
        · right
          have : j.succ ≤ k := by
            rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ]
            have : j.castSucc.val < k.val := not_le.mp (by simpa [Fin.le_iff_val_le_val] using hle)
            simp only [Fin.val_castSucc] at this; omega
          exact hτ_mono.monotone this
      have hbp_iff : ∀ x y : ℝ, x ∈ extra → y ∈ extra →
          ((x ≤ τ j.castSucc ∧ τ j.succ ≤ y) ↔ (x < mid ∧ mid < y)) := by
        intro x y hx hy
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by linarith [hmid_oo.1], by linarith [hmid_oo.2]⟩
        · rintro ⟨h1, h2⟩
          constructor
          · rcases hno_bp x hx with h | h
            · exact h
            · linarith [hmid_oo.2]
          · rcases hno_bp y hy with h | h
            · linarith [hmid_oo.1]
            · exact h
      rw [intervalIntegral.integral_const_mul]
      split_ifs with hcase
      · have hδneg : δρ j < 0 := by
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hm1 := (hbp_iff (α1 - δ) α1 (by simp [extra]) (by simp [extra])).mp ⟨h1, h2⟩
            have hval : δρ j = -c := by
              change δρFun mid = -c; dsimp only [δρFun]; rw [if_pos hm1]
            linarith [hc_pos]
          · have hm3 := (hbp_iff α2 (α2 + δ) (by simp [extra]) (by simp [extra])).mp ⟨h1, h2⟩
            have hn1 : ¬(α1 - δ < mid ∧ mid < α1) := by intro h; linarith [hm3.1, h.2]
            have hn2 : ¬(α1 < mid ∧ mid < α2) := by intro h; linarith [hm3.1, h.2]
            have hval : δρ j = -c := by
              change δρFun mid = -c; dsimp only [δρFun]; rw [if_neg hn1, if_neg hn2, if_pos hm3]
            linarith [hc_pos]
          · have hm5 := (hbp_iff (α1 + s) (α2 + s) (by simp [extra]) (by simp [extra])).mp ⟨h1, h2⟩
            have hdisj_mid : ¬(α1 - δ < mid ∧ mid < α2 + δ) := by
              intro h
              rcases h_disj_s with hd | hd <;> linarith [hm5.1, hm5.2, h.1, h.2]
            have hn1 : ¬(α1 - δ < mid ∧ mid < α1) := fun h => hdisj_mid ⟨h.1, by linarith [h.2]⟩
            have hn2 : ¬(α1 < mid ∧ mid < α2) := fun h => hdisj_mid ⟨by linarith [h.1], by linarith [h.2]⟩
            have hn3 : ¬(α2 < mid ∧ mid < α2 + δ) := fun h => hdisj_mid ⟨by linarith [h.1], h.2⟩
            have hn4 : ¬((α1 - δ) + s < mid ∧ mid < α1 + s) := fun h => by linarith [hm5.1, h.2]
            have hval : δρ j = -1 := by
              change δρFun mid = -1; dsimp only [δρFun]
              rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, if_pos hm5]
            linarith
        rw [(hρK_on_supp j).1 hδneg]
      · by_cases hδpos : 0 < δρ j
        · rw [(hρK_on_supp j).2 hδpos, zero_mul]
        · push Not at hδpos
          by_cases hδneg : δρ j < 0
          · exfalso
            apply hcase
            simp only [δρ, δρFun] at hδneg
            split_ifs at hδneg with h1 h2 h3 h4 h5 h6
            · left; exact (hbp_iff (α1 - δ) α1 (by simp [extra]) (by simp [extra])).mpr h1
            · linarith
            · right; left; exact (hbp_iff α2 (α2 + δ) (by simp [extra]) (by simp [extra])).mpr h3
            · linarith
            · right; right; exact (hbp_iff (α1 + s) (α2 + s) (by simp [extra]) (by simp [extra])).mpr h5
            · linarith
            · linarith
          · have hδ0' : δρ j = 0 := le_antisymm hδpos (le_of_not_gt hδneg)
            have hη0_int : ∫ θ in τ j.castSucc..τ j.succ, η θ = 0 := by
              rw [intervalIntegral.integral_of_le hlt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
              apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
              intro θ hθ
              have hmid_out : ¬(α1 - δ < mid ∧ mid < α1) ∧ ¬(α1 < mid ∧ mid < α2) ∧
                  ¬(α2 < mid ∧ mid < α2 + δ) ∧ ¬((α1 - δ) + s < mid ∧ mid < α1 + s) ∧
                  ¬(α1 + s < mid ∧ mid < α2 + s) ∧ ¬(α2 + s < mid ∧ mid < (α2 + δ) + s) := by
                simp only [δρ, δρFun] at hδ0'
                split_ifs at hδ0' with c1 c2 c3 c4 c5 c6
                · linarith
                · norm_num at hδ0'
                · linarith
                · linarith
                · norm_num at hδ0'
                · linarith
                · exact ⟨c1, c2, c3, c4, c5, c6⟩
              have hmid_not_bp : ∀ x ∈ extra, x ≠ mid := fun x hx heq => by
                rcases hno_bp x hx with h | h <;> linarith [hmid_oo.1, hmid_oo.2]
              have hθ0 : 0 < θ := by
                have : 0 ≤ τ j.castSucc := by rw [← hτ0]; exact hτ_mono.monotone (Fin.zero_le _)
                linarith [hθ.1]
              have hθ2pi : θ < 2 * Real.pi := by
                have : τ j.succ ≤ 2 * Real.pi := by rw [← hτm]; exact hτ_mono.monotone (Fin.le_last _)
                linarith [hθ.2]
              apply hη_zero_of_not_in θ hθ0 hθ2pi
              · rintro ⟨ha, hb⟩
                have ha' : α1 - δ < mid := by
                  rcases hno_bp (α1 - δ) (by simp [extra]) with h | h <;> linarith [hθ.2, hmid_oo.1]
                have hb' : mid < α2 + δ := by
                  rcases hno_bp (α2 + δ) (by simp [extra]) with h | h <;> linarith [hθ.1, hmid_oo.2]
                by_cases hlt2 : mid < α1
                · exact hmid_out.1 ⟨ha', hlt2⟩
                · have hgt2 : α1 < mid := lt_of_le_of_ne (le_of_not_gt hlt2) (hmid_not_bp α1 (by simp [extra]))
                  by_cases hlt3 : mid < α2
                  · exact hmid_out.2.1 ⟨hgt2, hlt3⟩
                  · have hgt3 : α2 < mid := lt_of_le_of_ne (le_of_not_gt hlt3) (hmid_not_bp α2 (by simp [extra]))
                    exact hmid_out.2.2.1 ⟨hgt3, hb'⟩
              · rintro ⟨ha, hb⟩
                have ha' : (α1 - δ) + s < mid := by
                  rcases hno_bp ((α1 - δ) + s) (by simp [extra]) with h | h <;> linarith [hθ.2, hmid_oo.1]
                have hb' : mid < (α2 + δ) + s := by
                  rcases hno_bp ((α2 + δ) + s) (by simp [extra]) with h | h <;> linarith [hθ.1, hmid_oo.2]
                by_cases hlt2 : mid < α1 + s
                · exact hmid_out.2.2.2.1 ⟨ha', hlt2⟩
                · have hgt2 : α1 + s < mid := lt_of_le_of_ne (le_of_not_gt hlt2)
                    (hmid_not_bp (α1 + s) (by simp [extra]))
                  by_cases hlt3 : mid < α2 + s
                  · exact hmid_out.2.2.2.2.1 ⟨hgt2, hlt3⟩
                  · have hgt3 : α2 + s < mid := lt_of_le_of_ne (le_of_not_gt hlt3)
                      (hmid_not_bp (α2 + s) (by simp [extra]))
                    exact hmid_out.2.2.2.2.2 ⟨hgt3, hb'⟩
            rw [hη0_int, mul_zero]
    have hsum_sub : ∀ x y : ℝ, x ∈ extra → y ∈ extra → x ≤ y →
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ≤ τ j.castSucc ∧ τ j.succ ≤ y),
          ∫ θ in τ j.castSucc..τ j.succ, η θ = ∫ θ in x..y, η θ := by
      intro x y hx hy hxy
      obtain ⟨kx, hkx⟩ := hextra_hit x hx
      obtain ⟨ky, hky⟩ := hextra_hit y hy
      have hkx_le : kx ≤ ky := hτ_mono.le_iff_le.mp (by rw [hkx, hky]; exact hxy)
      have hfilt : Finset.univ.filter (fun j : Fin m => x ≤ τ j.castSucc ∧ τ j.succ ≤ y) =
          Finset.univ.filter (fun j : Fin m => kx.val ≤ j.val ∧ j.val < ky.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hkx, ← hky,
          hτ_mono.le_iff_le, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hfilt]
      have htele : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b),
            ∫ θ in τ j.castSucc..τ j.succ, η θ =
          ∫ θ in τ ⟨a, by omega⟩..τ ⟨b, by omega⟩, η θ := by
        intro a b hab hb
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          simp
        | succ b' ih =>
          by_cases hab' : a = b' + 1
          · subst hab'
            have hemp : Finset.univ.filter (fun j : Fin m => b' + 1 ≤ j.val ∧ j.val < b' + 1) = ∅ := by
              ext j; simp
            rw [hemp, Finset.sum_empty, intervalIntegral.integral_same]
          · have hab'' : a ≤ b' := by omega
            let jb : Fin m := ⟨b', by omega⟩
            have hsplit_set : Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b' + 1) =
                insert jb (Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b')) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jb, Fin.ext_iff]
              omega
            have hnotmem : jb ∉ Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b') := by
              simp [jb]
            rw [hsplit_set, Finset.sum_insert hnotmem, ih hab'' (by omega), add_comm]
            exact intervalIntegral.integral_add_adjacent_intervals
              (hη_cont.intervalIntegrable _ _) (hη_cont.intervalIntegrable _ _)
      rw [htele kx.val ky.val (Fin.le_iff_val_le_val.mp hkx_le) (by omega), hkx, hky]
    let F1 := Finset.univ.filter (fun j : Fin m => α1 - δ ≤ τ j.castSucc ∧ τ j.succ ≤ α1)
    let F2 := Finset.univ.filter (fun j : Fin m => α2 ≤ τ j.castSucc ∧ τ j.succ ≤ α2 + δ)
    let F3 := Finset.univ.filter (fun j : Fin m => α1 + s ≤ τ j.castSucc ∧ τ j.succ ≤ α2 + s)
    have hdisj12 : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := hτ_mono (Fin.castSucc_lt_succ (i := j))
      linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.1]
    have hdisj13 : Disjoint F1 F3 := by
      rw [Finset.disjoint_left]; intro j h1 h3
      have := hτ_mono (Fin.castSucc_lt_succ (i := j))
      have h1' := (Finset.mem_filter.mp h1).2
      have h3' := (Finset.mem_filter.mp h3).2
      rcases h_disj_s with hd | hd <;> linarith
    have hdisj23 : Disjoint F2 F3 := by
      rw [Finset.disjoint_left]; intro j h2 h3
      have := hτ_mono (Fin.castSucc_lt_succ (i := j))
      have h2' := (Finset.mem_filter.mp h2).2
      have h3' := (Finset.mem_filter.mp h3).2
      rcases h_disj_s with hd | hd <;> linarith
    have hA1_eq : A1 = w * ((∫ θ in (α1 - δ)..α1, η θ) + (∫ θ in α2..(α2 + δ), η θ) +
        (∫ θ in (α1 + s)..(α2 + s), η θ)) := by
      simp only [A1]
      rw [Finset.sum_congr rfl (fun j _ => hsplit j)]
      rw [← Finset.sum_filter]
      have hunion : Finset.univ.filter (fun j : Fin m =>
          (α1 - δ ≤ τ j.castSucc ∧ τ j.succ ≤ α1) ∨
          (α2 ≤ τ j.castSucc ∧ τ j.succ ≤ α2 + δ) ∨
          (α1 + s ≤ τ j.castSucc ∧ τ j.succ ≤ α2 + s)) = F1 ∪ F2 ∪ F3 := by
        ext j; simp [F1, F2, F3]
      rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.sum_union hdisj12, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← mul_add, ← mul_add]
      rw [hsum_sub (α1 - δ) α1 (by simp [extra]) (by simp [extra]) (by linarith),
        hsum_sub α2 (α2 + δ) (by simp [extra]) (by simp [extra]) (by linarith),
        hsum_sub (α1 + s) (α2 + s) (by simp [extra]) (by simp [extra]) (by linarith)]
    rw [hA1_eq, hInt1, hInt3, hInt2_s, hInt2]
    apply mul_pos hK.1
    linarith [hgain]
  let Q2 : ℝ := ∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, η θ * δρ j
  let t : ℝ := min (min (w / (2 * max c 1)) (r0 / (4 * Mη))) (A1 / (|Q2| + 1))
  have ht_pos : 0 < t := by
    apply lt_min
    · apply lt_min
      · exact div_pos hK.1 (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_right c 1)))
      · exact div_pos hr0 (mul_pos (by norm_num) (by simp only [Mη]; linarith))
    · exact div_pos hA1_pos (by linarith [abs_nonneg Q2])
  let hL_fun : ℝ → ℝ := fun θ => q39 K θ + t * η θ
  let L : Set Plane := {x : Plane | ∀ θ, inner ℝ (q7 θ) x ≤ hL_fun θ}
  let ρL : Fin m → ℝ := fun j => ρK j + t * δρ j
  have hρL_nn : ∀ j : Fin m, 0 ≤ ρL j := by
    intro j
    simp only [ρL]
    by_cases hneg : δρ j < 0
    · rw [(hρK_on_supp j).1 hneg]
      have hδ_ge : -max c 1 ≤ δρ j := by
        simp only [δρ, δρFun]
        split_ifs
        · linarith [le_max_left c 1]
        · linarith [le_max_right c 1]
        · linarith [le_max_left c 1]
        · linarith [le_max_left c 1, hc_pos]
        · linarith [le_max_right c 1]
        · linarith [le_max_left c 1, hc_pos]
        · linarith [le_max_right c 1]
      have ht_le : t ≤ w / (2 * max c 1) := (min_le_left _ _).trans (min_le_left _ _)
      have hmc : 0 < max c 1 := lt_of_lt_of_le (by norm_num) (le_max_right c 1)
      have htm : t * max c 1 ≤ w / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * max c 1)).mp ht_le
        linarith
      nlinarith
    · push Not at hneg
      have hρK_nn : 0 ≤ ρK j := by rcases hρK_val j with h | h <;> linarith [hK.1]
      nlinarith
  have hL_diff : Differentiable ℝ hL_fun := fun θ =>
    ((q54 hK θ).differentiableAt).add ((hη_diff θ).const_mul t)
  have hL_deriv : ∀ θ, deriv hL_fun θ = deriv (q39 K) θ + t * deriv η θ := fun θ => by
    have h1 := (q54 hK θ).differentiableAt.hasDerivAt
    have h2 := (hη_diff θ).hasDerivAt
    exact (h1.add (h2.const_mul t)).deriv
  have hL_cont' : Continuous (deriv hL_fun) := by
    have heq : deriv hL_fun = fun θ => inner ℝ (q8 θ) (q45 hK θ) + t * deriv η θ := by
      ext θ; rw [hL_deriv θ, (q54 hK θ).deriv]
    rw [heq]
    exact (q12.inner (q53 hK)).add
      (continuous_const.mul (q112 hL hδ0 hlen))
  have hp0_intL : p0 ∈ interior L := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r0 / 2, by linarith, fun y hy θ => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hball_mem : y + (r0 / 4) • q7 θ ∈ K := by
      apply hball0
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖(y + (r0 / 4) • q7 θ) - p0‖
          = ‖(y - p0) + (r0 / 4) • q7 θ‖ := by congr 1; abel
        _ ≤ ‖y - p0‖ + ‖(r0 / 4) • q7 θ‖ := norm_add_le _ _
        _ = ‖y - p0‖ + r0 / 4 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), q13, mul_one]
        _ < r0 := by linarith
    have hle := q43 hK hball_mem θ
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, q13, one_pow, mul_one] at hle
    have ht_le : t ≤ r0 / (4 * Mη) := (min_le_left _ _).trans (min_le_right _ _)
    have hMη_pos : 0 < Mη := by simp only [Mη]; linarith
    have htM : t * Mη ≤ r0 / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * Mη)).mp ht_le
      linarith
    have hη_ge : -(t * Mη) ≤ t * η θ := by
      have := (abs_le.mp (hη_bound θ)).1
      nlinarith
    simp only [hL_fun]; linarith
  have hBW_L := q101 hK.1
    (fun θ => by simp [hL_fun, q42, hη_two_pi])
    (fun θ => by
      simp only [hL_fun, hη_pi]
      linarith [q41 hK θ])
    hL_diff hL_cont' m hm τ hτ0 hτm hτ_mono ρL hρL_nn
    (fun j θ hθ => by
      have heq : deriv hL_fun = fun x => deriv (q39 K) x + t * deriv η x := funext hL_deriv
      rw [heq]
      have h1 := hρK_eq j θ hθ
      have h2 := hδρ_eq j θ hθ
      exact (h1.add (h2.const_mul t)).congr_deriv (by simp only [ρL, hL_fun]; ring))
    ⟨p0, hp0_intL⟩
  obtain ⟨hL_BW, hL_supp⟩ := hBW_L
  have hL_subT : L ⊆ q36.closedInterior := by
    intro x hx
    rw [q37]
    have hT_supp : q39 K 0 ≤ 1 ∧ q39 K (Real.pi - q23) ≤ 1 ∧ q39 K (Real.pi + q23) ≤ 1 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← q47 hK 0, ← q31]; exact ((q37 _).mp (hsubT (q46 hK 0))).1
      · rw [← q47 hK (Real.pi - q23), ← q32]
        exact ((q37 _).mp (hsubT (q46 hK (Real.pi - q23)))).2.1
      · rw [← q47 hK (Real.pi + q23), ← q33]
        exact ((q37 _).mp (hsubT (q46 hK (Real.pi + q23)))).2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [q31]; have := hx 0; simp only [hL_fun, hη_zero_T0.1, mul_zero, add_zero] at this; linarith
    · rw [q32]; have := hx (Real.pi - q23); simp only [hL_fun, hη_zero_T0.2.1, mul_zero, add_zero] at this; linarith
    · rw [q33]; have := hx (Real.pi + q23); simp only [hL_fun, hη_zero_T0.2.2, mul_zero, add_zero] at this; linarith
  refine ⟨L, hL_BW, hL_subT, ?_⟩
  let K' := (fun x : Plane => x - p0) '' K
  let L' := (fun x : Plane => x - p0) '' L
  rw [← q104 K p0, ← q104 L p0]
  have h0_K' : (0 : Plane) ∈ interior K' := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r0, hr0, fun y hy => ⟨y + p0, hball0 ?_, by abel⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_eq_norm]; simpa using hy
  have h0_L' : (0 : Plane) ∈ interior L' := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp0_intL ⊢
    obtain ⟨r1, hr1, hb1⟩ := hp0_intL
    refine ⟨r1, hr1, fun y hy => ⟨y + p0, hb1 ?_, by abel⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_eq_norm]; simpa using hy
  have hderiv_shift : ∀ (f : ℝ → ℝ) (c0 : ℝ) (θ : ℝ),
      HasDerivAt (deriv f) (c0 - f θ) θ → Differentiable ℝ f →
      HasDerivAt (deriv (fun x => f x - inner ℝ (q7 x) p0))
        (c0 - (f θ - inner ℝ (q7 θ) p0)) θ := by
    intro f c0 θ hd hf
    have he1 : ∀ x, HasDerivAt (fun y => inner ℝ (q7 y) p0) (inner ℝ (q8 x) p0) x := fun x => by
      have he : HasDerivAt q7 (q8 x) x := q9 x
      simpa using HasDerivAt.inner ℝ he (hasDerivAt_const x p0)
    have hEq : deriv (fun x => f x - inner ℝ (q7 x) p0) =
        fun x => deriv f x - inner ℝ (q8 x) p0 := by
      ext x
      exact ((hf x).hasDerivAt.sub (he1 x)).deriv
    rw [hEq]
    have he2 : HasDerivAt (fun x => inner ℝ (q8 x) p0) (inner ℝ (-q7 θ) p0) θ := by
      have he : HasDerivAt q8 (-q7 θ) θ := q10 θ
      simpa using HasDerivAt.inner ℝ he (hasDerivAt_const θ p0)
    exact (hd.sub he2).congr_deriv (by rw [inner_neg_left]; ring)
  let PK : PiecewiseCW K' w :=
    { hK := q102 hK p0
      h0 := h0_K'
      m := m
      hm := hm
      τ := τ
      hτ0 := hτ0
      hτm := hτm
      hτ_mono := hτ_mono
      ρ := ρK
      hρ_nn := fun j => by rcases hρK_val j with h | h <;> linarith [hK.1]
      hρ_eq := fun j θ hθ => by
        have hEq : q39 K' = fun x => q39 K x - inner ℝ (q7 x) p0 :=
          funext (q103 hK p0)
        rw [hEq]
        exact hderiv_shift (q39 K) (ρK j) θ (hρK_eq j θ hθ)
          (fun x => (q54 hK x).differentiableAt) }
  let PL : PiecewiseCW L' w :=
    { hK := q102 hL_BW p0
      h0 := h0_L'
      m := m
      hm := hm
      τ := τ
      hτ0 := hτ0
      hτm := hτm
      hτ_mono := hτ_mono
      ρ := ρL
      hρ_nn := hρL_nn
      hρ_eq := fun j θ hθ => by
        have hEq : q39 L' = fun x => hL_fun x - inner ℝ (q7 x) p0 := by
          ext x; rw [q103 hL_BW p0 x, hL_supp x]
        rw [hEq]
        exact hderiv_shift hL_fun (ρL j) θ (by
          have heq' : deriv hL_fun = fun x => deriv (q39 K) x + t * deriv η x := funext hL_deriv
          rw [heq']
          exact ((hρK_eq j θ hθ).add ((hδρ_eq j θ hθ).const_mul t)).congr_deriv
            (by simp only [ρL, hL_fun]; ring)) hL_diff }
  rw [q79 PK, q79 PL]
  dsimp only [PK, PL]
  have hvol_lt : (∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * ρK j) <
      (∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, q39 L' θ * ρL j) := by
    have hK'_cont : Continuous (q39 K') := q52 PK.hK
    have hK'_cont' : Continuous (deriv (q39 K')) := by
      have : deriv (q39 K') = fun x => inner ℝ (q8 x) (q45 PK.hK x) :=
        funext fun x => (q54 PK.hK x).deriv
      rw [this]
      exact q12.inner (q53 PK.hK)
    let F : ℝ → ℝ := fun θ => q39 K' θ * deriv η θ - deriv (q39 K') θ * η θ
    have hF_cont : Continuous F :=
      (hK'_cont.mul (q112 hL hδ0 hlen)).sub (hK'_cont'.mul hη_cont)
    have hF_per : F (2 * Real.pi) = F 0 := by
      have hK'_per : q39 K' (2 * Real.pi) = q39 K' 0 := by simpa using q42 K' 0
      have hη_per : η (2 * Real.pi) = η 0 := by simpa using hη_two_pi 0
      have hK'_dper : deriv (q39 K') (2 * Real.pi) = deriv (q39 K') 0 := by
        rw [(q54 PK.hK (2 * Real.pi)).deriv, (q54 PK.hK 0).deriv]
        rw [show q8 (2 * Real.pi) = q8 0 by simpa using q17 0,
          show q45 PK.hK (2 * Real.pi) = q45 PK.hK 0 by simpa using q50 PK.hK 0]
      have hη_dper : deriv η (2 * Real.pi) = deriv η 0 := by
        have h1 := ((((hη_diff (0 + 2 * Real.pi)).hasDerivAt).comp 0
          ((hasDerivAt_id 0).add_const (2 * Real.pi))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => (hη_two_pi x).symm)).deriv
        rw [zero_add, mul_one] at h1
        exact h1.symm
      simp [F, hK'_per, hη_per, hK'_dper, hη_dper]
    have hIBP : ∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * δρ j = A1 := by
      have hstep : ∀ j : Fin m,
          (∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * δρ j) -
          (∫ θ in τ j.castSucc..τ j.succ, ρK j * η θ) =
          F (τ j.succ) - F (τ j.castSucc) := by
        intro j
        have hInt_sub :
            (∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * δρ j - ρK j * η θ) =
            (∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * δρ j) -
            (∫ θ in τ j.castSucc..τ j.succ, ρK j * η θ) :=
          intervalIntegral.integral_sub
            ((hK'_cont.mul continuous_const).intervalIntegrable (τ j.castSucc) (τ j.succ))
            ((continuous_const.mul hη_cont).intervalIntegrable (τ j.castSucc) (τ j.succ))
        rw [← hInt_sub]
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hτ_mono (Fin.castSucc_lt_succ (i := j))).le
          hF_cont.continuousOn
        · intro θ hθ
          exact (((q54 PK.hK θ).differentiableAt.hasDerivAt.mul (hδρ_eq j θ hθ)).sub
            ((PK.hρ_eq j θ hθ).mul (hη_diff θ).hasDerivAt)).congr_deriv (by dsimp only [PK]; ring)
        · exact ((hK'_cont.mul continuous_const).sub (continuous_const.mul hη_cont)).intervalIntegrable _ _
      have hsum_diff : (∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * δρ j) - A1 =
          F (2 * Real.pi) - F 0 := by
        simp only [A1]
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => hstep j)]
        rw [q85 (fun k => F (τ k)), hτm, hτ0]
      linarith [hF_per]
    have hexpand : ∀ j : Fin m,
        (∫ θ in τ j.castSucc..τ j.succ, q39 L' θ * ρL j) -
        (∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * ρK j) =
        t * (∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * δρ j) +
        t * (∫ θ in τ j.castSucc..τ j.succ, ρK j * η θ) +
        t ^ 2 * (∫ θ in τ j.castSucc..τ j.succ, η θ * δρ j) := by
      intro j
      have hL'_fun_eq : q39 L' = fun θ => q39 K' θ + t * η θ := by
        ext θ
        rw [q103 hL_BW p0 θ, q103 hK p0 θ, hL_supp θ]
        simp only [hL_fun]; ring
      have hInt_split :
          (∫ θ in τ j.castSucc..τ j.succ, q39 K' θ + t * η θ) =
          (∫ θ in τ j.castSucc..τ j.succ, q39 K' θ) +
          (∫ θ in τ j.castSucc..τ j.succ, t * η θ) :=
        intervalIntegral.integral_add
          (hK'_cont.intervalIntegrable (τ j.castSucc) (τ j.succ))
          ((continuous_const.mul hη_cont).intervalIntegrable (τ j.castSucc) (τ j.succ))
      simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      rw [hL'_fun_eq, hInt_split, intervalIntegral.integral_const_mul]
      simp only [ρL]
      ring
    have hdiff : (∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, q39 L' θ * ρL j) -
        (∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * ρK j) =
        2 * t * A1 + t ^ 2 * Q2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => hexpand j),
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hIBP]
      simp only [A1, Q2]; ring
    have hpos : 0 < 2 * t * A1 + t ^ 2 * Q2 := by
      have ht_le : t ≤ A1 / (|Q2| + 1) := min_le_right _ _
      have h1 : t * (|Q2| + 1) ≤ A1 := (le_div_iff₀ (by linarith [abs_nonneg Q2])).mp ht_le
      have h2 : -(t * |Q2|) ≤ t * Q2 := by
        have := (abs_le.mp (le_refl |Q2|)).1; nlinarith
      nlinarith [ht_pos, hA1_pos]
    linarith
  have hK_nn : 0 ≤ ∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, q39 K' θ * ρK j := by
    apply Finset.sum_nonneg; intro j _
    apply intervalIntegral.integral_nonneg (hτ_mono (Fin.castSucc_lt_succ (i := j))).le
    intro θ _
    exact mul_nonneg (q65 PK.hK h0_K' θ).le (PK.hρ_nn j)
  have hvolL_pos : 0 < (1 / 2 : ℝ) * ∑ j : Fin m, ∫ θ in τ j.castSucc..τ j.succ, q39 L' θ * ρL j := by
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hvolL_pos).mpr (by linarith)

set_option maxHeartbeats 4000000 in
lemma q114 {K : Set Plane} {w : ℝ} {C : Finset Plane}
    (hK : BodyOfWidth K w) (hC_ne : C.Nonempty)
    (hC_eq : K = {x | ∀ c ∈ C, x ∈ Metric.closedBall c w}) :
    ∃ S : Finset Plane, ∀ θ : ℝ, q45 hK θ ∈ S ∨ q45 hK (θ + Real.pi) ∈ C := by
  classical
  have hfin : (⋃ p ∈ (C.offDiag : Set (Plane × Plane)),
      {x : Plane | dist x p.1 = w ∧ dist x p.2 = w}).Finite := by
    apply Set.Finite.biUnion C.offDiag.finite_toSet
    intro p hp
    exact q56 (Finset.mem_offDiag.mp (Finset.mem_coe.mp hp)).2.2 w
  refine ⟨hfin.toFinset, fun θ => ?_⟩
  let x := q45 hK θ
  have hxK : x ∈ K := q46 hK θ
  have hx_in : inner ℝ (q7 θ) x = q39 K θ := q47 hK θ
  have hex_c : ∃ c ∈ C, dist x c = w := by
    by_contra hall
    push Not at hall
    have hlt : ∀ c ∈ C, dist x c < w := fun c hc => by
      have hle : dist x c ≤ w := by
        have hmem := hxK; rw [hC_eq] at hmem
        exact Metric.mem_closedBall.mp (hmem c hc)
      exact lt_of_le_of_ne hle (hall c hc)
    let fdist : Plane → ℝ := fun z => w - dist x z
    let δ : ℝ := (C.image fdist).min' (hC_ne.image fdist)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
      dsimp only [fdist]; linarith [hlt c hc]
    have hx_shift : x + (δ / 2) • q7 θ ∈ K := by
      rw [hC_eq]
      intro c hc
      rw [Metric.mem_closedBall]
      have hle_δ : δ ≤ w - dist x c :=
        Finset.min'_le (C.image fdist) (fdist c) (Finset.mem_image_of_mem fdist hc)
      calc dist (x + (δ / 2) • q7 θ) c
          ≤ dist (x + (δ / 2) • q7 θ) x + dist x c := dist_triangle _ _ _
        _ = ‖(δ / 2) • q7 θ‖ + dist x c := by rw [dist_eq_norm, add_sub_cancel_left]
        _ = δ / 2 + dist x c := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), q13, mul_one]
        _ ≤ w := by linarith
    have hle_supp := q43 hK hx_shift θ
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, q13, one_pow,
      mul_one, hx_in] at hle_supp
    linarith
  obtain ⟨c1, hc1, hdist1⟩ := hex_c
  by_cases htwo : ∃ c2 ∈ C, c1 ≠ c2 ∧ dist x c2 = w
  · obtain ⟨c2, hc2, hne, hdist2⟩ := htwo
    left
    dsimp only [x] at hdist1 hdist2 ⊢
    rw [Set.Finite.mem_toFinset]
    have hp_mem : (c1, c2) ∈ (C.offDiag : Set (Plane × Plane)) :=
      Finset.mem_coe.mpr ((Finset.mem_offDiag (s := C) (x := (c1, c2))).mpr ⟨hc1, hc2, hne⟩)
    exact Set.mem_biUnion hp_mem ⟨hdist1, hdist2⟩
  · push Not at htwo
    right
    have hother : ∀ c ∈ C, c ≠ c1 → dist x c < w := fun c hc hne => by
      have hle : dist x c ≤ w := by
        have hmem := hxK; rw [hC_eq] at hmem
        exact Metric.mem_closedBall.mp (hmem c hc)
      exact lt_of_le_of_ne hle (htwo c hc hne.symm)
    have hdir : x - c1 = w • q7 θ := by
      have hperp : inner ℝ (q8 θ) (x - c1) = 0 := by
        by_contra hne0
        let s : ℝ := if 0 < inner ℝ (q8 θ) (x - c1) then 1 else -1
        let v0 : Plane := s • q8 θ
        have hv0_pos : 0 < inner ℝ v0 (x - c1) := by
          simp only [v0, s, inner_smul_left, conj_trivial]
          split_ifs with h
          · linarith
          · have : inner ℝ (q8 θ) (x - c1) < 0 := lt_of_le_of_ne (le_of_not_gt h) hne0
            linarith
        let k : ℝ := (|inner ℝ (q7 θ) (x - c1)| + 1) / inner ℝ v0 (x - c1)
        let v : Plane := q7 θ - k • v0
        have hv_e : inner ℝ (q7 θ) v = 1 := by
          simp only [v, v0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            q13, one_pow, q20, mul_zero, sub_zero]
        have hv_xc : inner ℝ v (x - c1) < 0 := by
          simp only [v, inner_sub_left, inner_smul_left, conj_trivial, k]
          rw [div_mul_cancel₀ _ hv0_pos.ne']
          linarith [le_abs_self (inner ℝ (q7 θ) (x - c1))]
        have hball1 : ∃ t1 > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t1, dist (x + t • v) c1 ≤ w := by
          let t1 : ℝ := if ‖v‖ = 0 then 1 else (-2 * inner ℝ v (x - c1)) / ‖v‖ ^ 2
          have ht1 : 0 < t1 := by
            simp only [t1]
            split_ifs with hv0'
            · norm_num
            · exact div_pos (by linarith) (sq_pos_of_ne_zero hv0')
          refine ⟨t1, ht1, fun t ⟨ht0, htt1⟩ => ?_⟩
          rw [dist_eq_norm]
          have hsq : ‖(x + t • v) - c1‖ ^ 2 ≤ w ^ 2 := by
            have h_re : (x + t • v) - c1 = (x - c1) + t • v := by abel
            rw [h_re, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
              inner_smul_right, real_inner_comm]
            have hd1 : ‖x - c1‖ = w := by rw [← dist_eq_norm]; exact hdist1
            rw [hd1]
            by_cases hv0' : ‖v‖ = 0
            · rw [hv0']
              nlinarith
            · have htt1' : t < (-2 * inner ℝ v (x - c1)) / ‖v‖ ^ 2 := by
                simpa [t1, hv0'] using htt1
              have hmul : t * ‖v‖ ^ 2 < -2 * inner ℝ v (x - c1) :=
                (lt_div_iff₀ (sq_pos_of_ne_zero hv0')).mp htt1'
              nlinarith
          nlinarith [norm_nonneg ((x + t • v) - c1), hK.1]
        have hball_other : ∃ t2 > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t2, ∀ c ∈ C, c ≠ c1 →
            dist (x + t • v) c ≤ w := by
          let C' := C.erase c1
          by_cases hC' : C'.Nonempty
          · let fdist : Plane → ℝ := fun z => w - dist x z
            let δ : ℝ := (C'.image fdist).min' (hC'.image fdist)
            have hδ : 0 < δ := by
              dsimp only [δ]
              rw [Finset.lt_min'_iff]
              intro y hy
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
              have hc' := Finset.mem_erase.mp hc
              dsimp only [fdist]; linarith [hother c hc'.2 hc'.1]
            refine ⟨δ / (‖v‖ + 1), div_pos hδ (by linarith [norm_nonneg v]), fun t ⟨ht0, htt2⟩ c hc hne => ?_⟩
            have hle_δ : δ ≤ w - dist x c :=
              Finset.min'_le (C'.image fdist) (fdist c)
                (Finset.mem_image_of_mem fdist (Finset.mem_erase.mpr ⟨hne, hc⟩))
            calc dist (x + t • v) c
                ≤ dist (x + t • v) x + dist x c := dist_triangle _ _ _
              _ = t * ‖v‖ + dist x c := by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
              _ ≤ t * (‖v‖ + 1) + dist x c := by nlinarith
              _ ≤ δ + dist x c := by
                  have := (lt_div_iff₀ (by linarith [norm_nonneg v] : 0 < ‖v‖ + 1)).mp htt2
                  linarith
              _ ≤ w := by linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hC'
            refine ⟨1, by norm_num, fun t _ c hc hne => ?_⟩
            have hmemC' : c ∈ C' := Finset.mem_erase.mpr ⟨hne, hc⟩
            rw [hC'] at hmemC'
            exact absurd hmemC' (Finset.notMem_empty c)
        obtain ⟨t1, ht1, h1⟩ := hball1
        obtain ⟨t2, ht2, h2⟩ := hball_other
        have hmin_pos1 : 0 < min t1 t2 := lt_min ht1 ht2
        let t := min t1 t2 / 2
        have ht0 : 0 < t := div_pos hmin_pos1 (by norm_num)
        have ht_mem : x + t • v ∈ K := by
          rw [hC_eq]
          intro c hc
          rw [Metric.mem_closedBall]
          by_cases hcc : c = c1
          · subst hcc
            exact h1 t ⟨ht0, by dsimp only [t]; linarith [min_le_left t1 t2]⟩
          · exact h2 t ⟨ht0, by dsimp only [t]; linarith [min_le_right t1 t2]⟩ c hc hcc
        have hle_supp := q43 hK ht_mem θ
        rw [inner_add_right, inner_smul_right, hv_e, mul_one, hx_in] at hle_supp
        linarith
      have hdec := q21 θ (x - c1)
      rw [hperp, zero_smul, add_zero] at hdec
      have habs : |inner ℝ (q7 θ) (x - c1)| = w := by
        have hnorm_eq := congr_arg norm hdec
        rw [norm_smul, Real.norm_eq_abs, q13, mul_one] at hnorm_eq
        have hd1 : ‖x - c1‖ = w := by rw [← dist_eq_norm]; exact hdist1
        linarith
      have hpos_in : 0 ≤ inner ℝ (q7 θ) (x - c1) := by
        by_contra hneg
        push Not at hneg
        let C' := C.erase c1
        have hex_t : ∃ t : ℝ, 0 < t ∧ x + t • q7 θ ∈ K := by
          have h1 : ∃ t1 : ℝ, 0 < t1 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t1, dist (x + t • q7 θ) c1 ≤ w := by
            refine ⟨-2 * inner ℝ (q7 θ) (x - c1), by linarith, fun t ⟨ht0, htt1⟩ => ?_⟩
            rw [dist_eq_norm]
            have hsq : ‖(x + t • q7 θ) - c1‖ ^ 2 ≤ w ^ 2 := by
              have h_re : (x + t • q7 θ) - c1 = (x - c1) + t • q7 θ := by abel
              rw [h_re, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
                q13, mul_one, inner_smul_right, real_inner_comm]
              have hd1 : ‖x - c1‖ = w := by rw [← dist_eq_norm]; exact hdist1
              rw [hd1]
              nlinarith
            nlinarith [norm_nonneg ((x + t • q7 θ) - c1), hK.1]
          have h2 : ∃ t2 > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t2, ∀ c ∈ C, c ≠ c1 →
              dist (x + t • q7 θ) c ≤ w := by
            by_cases hC' : C'.Nonempty
            · let fdist : Plane → ℝ := fun z => w - dist x z
              let δ : ℝ := (C'.image fdist).min' (hC'.image fdist)
              have hδ : 0 < δ := by
                dsimp only [δ]
                rw [Finset.lt_min'_iff]
                intro y hy
                obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
                have hc' := Finset.mem_erase.mp hc
                dsimp only [fdist]; linarith [hother c hc'.2 hc'.1]
              refine ⟨δ, hδ, fun t ⟨ht0, htt2⟩ c hc hne => ?_⟩
              have hle_δ : δ ≤ w - dist x c :=
                Finset.min'_le (C'.image fdist) (fdist c)
                  (Finset.mem_image_of_mem fdist (Finset.mem_erase.mpr ⟨hne, hc⟩))
              calc dist (x + t • q7 θ) c
                  ≤ dist (x + t • q7 θ) x + dist x c := dist_triangle _ _ _
                _ = t + dist x c := by
                    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                      abs_of_pos ht0, q13, mul_one]
                _ ≤ w := by linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hC'
              refine ⟨1, by norm_num, fun t _ c hc hne => ?_⟩
              have hmemC' : c ∈ C' := Finset.mem_erase.mpr ⟨hne, hc⟩
              rw [hC'] at hmemC'
              exact absurd hmemC' (Finset.notMem_empty c)
          obtain ⟨t1, ht1, hb1⟩ := h1
          obtain ⟨t2, ht2, hb2⟩ := h2
          have hmin_pos : 0 < min t1 t2 := lt_min ht1 ht2
          refine ⟨min t1 t2 / 2, div_pos hmin_pos (by norm_num), ?_⟩
          rw [hC_eq]
          intro c hc
          rw [Metric.mem_closedBall]
          by_cases hcc : c = c1
          · subst hcc
            exact hb1 (min t1 t2 / 2) ⟨div_pos hmin_pos (by norm_num), by linarith [min_le_left t1 t2]⟩
          · exact hb2 (min t1 t2 / 2) ⟨div_pos hmin_pos (by norm_num), by linarith [min_le_right t1 t2]⟩ c hc hcc
        obtain ⟨t, ht0, htK⟩ := hex_t
        have hle := q43 hK htK θ
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, q13, one_pow,
          mul_one, hx_in] at hle
        linarith
      rw [abs_of_nonneg hpos_in] at habs
      rw [habs] at hdec
      exact hdec
    have hsub_eq := q49 hK θ
    have hc1_eq : q45 hK (θ + Real.pi) = c1 := by
      dsimp only [x] at hdir
      calc q45 hK (θ + Real.pi)
          = q45 hK θ - (q45 hK θ - q45 hK (θ + Real.pi)) := by abel
        _ = q45 hK θ - (q45 hK θ - c1) := by rw [hsub_eq, hdir]
        _ = c1 := by abel
    rw [hc1_eq]
    exact hc1

end OMA.P_mo_403485

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403485.main) := by
  intro hmain
  obtain ⟨K, w, hRP, hsubT, hmax⟩ := hmain OMA.P_mo_403485.q36
  obtain ⟨hK, C, hC_ne, hC_eq⟩ := hRP
  obtain ⟨S, hdich⟩ := OMA.P_mo_403485.q114 hK hC_ne hC_eq
  have heps_lt : OMA.P_mo_403485.q23 < Real.pi - OMA.P_mo_403485.q23 := by
    linarith [OMA.P_mo_403485.q27, Real.pi_gt_three]
  have hlen : (Real.pi - OMA.P_mo_403485.q23) - OMA.P_mo_403485.q23 < Real.pi := by
    linarith [OMA.P_mo_403485.q26]
  obtain ⟨n, t, ty, ht0, htn, hmono, hseg⟩ :=
    OMA.P_mo_403485.q59 hK hdich heps_lt hlen
  rcases OMA.P_mo_403485.q62 hK heps_lt n t ty ht0 htn hmono hseg with
    ⟨θ0, hθ0, hcase1a | hcase1b⟩ | ⟨α0, α1, α2, α3, ha0, h01, h12, h23, ha3, hcase2a | hcase2b⟩
  · have h1 := OMA.P_mo_403485.q63 hK hθ0.1 (by linarith [hθ0.2]) hcase1a.1
    have h2 := OMA.P_mo_403485.q64 hK hθ0.2 (by linarith [hθ0.1]) hcase1a.2
    linarith [OMA.P_mo_403485.q27, Real.pi_gt_three]
  · have h1 := OMA.P_mo_403485.q64 hK hθ0.1 (by linarith [hθ0.2]) hcase1b.1
    have h2 := OMA.P_mo_403485.q63 hK hθ0.2 (by linarith [hθ0.1]) hcase1b.2
    linarith [OMA.P_mo_403485.q27, Real.pi_gt_three]
  · obtain ⟨hq1, hp2, hq3⟩ := hcase2a
    obtain ⟨L, hL_BW, hL_subT, hlt⟩ := OMA.P_mo_403485.q113 hK hsubT hdich
      h01 h12 h23 (Or.inl ⟨ha0, ha3⟩) hq1 hp2 hq3
    exact not_lt.mpr (hmax L w hL_BW hL_subT) hlt
  · obtain ⟨⟨p1, hp1⟩, ⟨q2, hq2⟩, ⟨p3, hp3⟩⟩ := hcase2b
    obtain ⟨L, hL_BW, hL_subT, hlt⟩ := OMA.P_mo_403485.q113 hK hsubT hdich
      (α0 := α0 + Real.pi) (α1 := α1 + Real.pi) (α2 := α2 + Real.pi) (α3 := α3 + Real.pi)
      (by linarith) (by linarith) (by linarith)
      (Or.inr ⟨by linarith, by linarith⟩)
      ⟨p1, fun θ hθ => by
        have : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
        rw [this, OMA.P_mo_403485.q50]; exact hp1 (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
      ⟨q2, fun θ hθ => by
        have : θ = (θ - Real.pi) + Real.pi := by ring
        rw [this]; exact hq2 (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
      ⟨p3, fun θ hθ => by
        have : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
        rw [this, OMA.P_mo_403485.q50]; exact hp3 (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
    exact not_lt.mpr (hmax L w hL_BW hL_subT) hlt
