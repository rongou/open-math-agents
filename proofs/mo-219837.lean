import OMAStatements.S_mo_219837

open Matrix Asymptotics Filter Topology
open OMA.S_mo_219837

namespace MO219837

abbrev I := Fin 7
abbrev V := I → ℝ
abbrev M := Matrix I I ℝ

noncomputable def s (x : V) : ℝ := ∑ i, x i ^ 2
noncomputable def a (x : V) : V := fun i => x i ^ 2 / s x
noncomputable def q (x : V) : ℝ := (3 * s x + (∑ i, x i ^ 4) / s x) / 4
noncomputable def gauge (x : V) : ℝ := Real.sqrt (q x)
noncomputable def w (b : V) (i : I) : ℝ := (3 + 2 * b i - s b) / 4
noncomputable def base (b x : V) : ℝ := ∑ i, w b i * x i ^ 2
noncomputable def err (b x : V) : V := fun i => x i ^ 2 - b i * s x

lemma s_nonneg (x : V) : 0 ≤ s x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma le_s (x : V) (i : I) : x i ^ 2 ≤ s x :=
  Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma s_pos {x : V} (hx : x ≠ 0) : 0 < s x := by
  by_contra! h
  apply hx
  ext i
  have := le_s x i
  change x i = 0
  nlinarith [sq_nonneg (x i)]

@[simp] lemma s_zero : s 0 = 0 := by simp [s]
@[simp] lemma q_zero : q 0 = 0 := by simp [q]
@[simp] lemma gauge_zero : gauge 0 = 0 := by simp [gauge]

lemma q_nonneg (x : V) : 0 ≤ q x := by
  unfold q
  exact div_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (s_nonneg x))
      (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (s_nonneg x))) (by norm_num)

lemma gauge_sq (x : V) : gauge x ^ 2 = q x := Real.sq_sqrt (q_nonneg x)

lemma gauge_pos {x : V} (hx : x ≠ 0) : 0 < gauge x := by
  apply Real.sqrt_pos.2
  unfold q
  have h := s_pos hx
  have h' : 0 ≤ (∑ i : I, x i ^ 4) / s x :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) h.le
  linarith

lemma sum_a {x : V} (hx : x ≠ 0) : ∑ i, a x i = 1 := by
  simp only [a, ← Finset.sum_div]
  exact div_self (s_pos hx).ne'

lemma a_nonneg (x : V) (i : I) : 0 ≤ a x i :=
  div_nonneg (sq_nonneg _) (s_nonneg x)

lemma a_le_one {x : V} (hx : x ≠ 0) (i : I) : a x i ≤ 1 :=
  (div_le_one (s_pos hx)).2 (le_s x i)

lemma s_a_le_one {x : V} (hx : x ≠ 0) : s (a x) ≤ 1 := by
  rw [← sum_a hx]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [mul_nonneg (a_nonneg x i) (sub_nonneg.mpr (a_le_one hx i))]

lemma w_a_pos {x : V} (hx : x ≠ 0) (i : I) : 0 < w (a x) i := by
  unfold w
  linarith [s_a_le_one hx, a_nonneg x i]

-- Completing the square expresses the gauge squared as a supremum of diagonal forms.
lemma base_gap (b x : V) (hx : x ≠ 0) :
    q x = base b x + s (err b x) / (4 * s x) := by
  have hs := (s_pos hx).ne'
  have h (i : I) :
      4 * s x * (w b i * x i ^ 2) + (err b x i) ^ 2 =
        (3 - s b) * s x * x i ^ 2 + x i ^ 4 + (b i ^ 2) * (s x)^2 := by
    unfold w err
    ring
  have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hh
  change 4 * s x * base b x + s (err b x) =
    (3 - s b) * s x * s x + (∑ i, x i ^ 4) + s b * (s x)^2 at hh
  unfold q
  field_simp
  linear_combination -hh

lemma base_le_q (b x : V) : base b x ≤ q x := by
  by_cases hx : x = 0
  · subst x
    simp [base]
  rw [base_gap b x hx]
  exact le_add_of_nonneg_right (div_nonneg (s_nonneg _) (by positivity [s_nonneg x]))

lemma q_eq_base (x : V) : q x = base (a x) x := by
  by_cases hx : x = 0
  · subst x
    simp [base]
  have hz : err (a x) x = 0 := by
    ext i
    change x i ^ 2 - x i ^ 2 / s x * s x = 0
    rw [div_mul_cancel₀ _ (s_pos hx).ne', sub_self]
  rw [base_gap (a x) x hx, hz, s_zero, zero_div, add_zero]

lemma s_smul (c : ℝ) (x : V) : s (c • x) = c ^ 2 * s x := by
  unfold s
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (c * x i)^2 = _
  ring

lemma gauge_smul (c : ℝ) (x : V) : gauge (c • x) = |c| * gauge x := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hx : x = 0
  · simp [hx]
  have h4 : (∑ i : I, (c • x) i ^ 4) = c ^ 4 * ∑ i : I, x i ^ 4 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (c * x i)^4 = _
    ring
  have hq : q (c • x) = c ^ 2 * q x := by
    unfold q
    rw [s_smul, h4]
    field_simp [(s_pos hx).ne']
  rw [gauge, hq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl

lemma gauge_smooth : ContDiffOn ℝ (⊤ : ℕ∞) gauge {0}ᶜ := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) s x :=
    ContDiffAt.sum (s := Finset.univ) (fun i _ => (contDiff_apply ℝ ℝ i).contDiffAt.pow 2)
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : V => ∑ i, y i ^ 4) x :=
    ContDiffAt.sum (s := Finset.univ) (fun i _ => (contDiff_apply ℝ ℝ i).contDiffAt.pow 4)
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) q x :=
    ((contDiffAt_const.mul hs).add (hp.div hs (s_pos hx0).ne')).div_const 4
  exact (hq.sqrt (ne_of_gt (by
    rw [← gauge_sq]
    exact sq_pos_of_pos (gauge_pos hx0)))).contDiffWithinAt

lemma base_convex (b x y : V) (hw : ∀ i, 0 ≤ w b i) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    base b (t • x + (1 - t) • y) ≤ t * base b x + (1 - t) * base b y := by
  unfold base
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  change w b i * (t * x i + (1 - t) * y i)^2 ≤ _
  have h := mul_nonneg (mul_nonneg (mul_nonneg (hw i) ht) (sub_nonneg.mpr ht'))
    (sq_nonneg (x i - y i))
  linear_combination h

lemma gauge_unit_convex (x y : V) (hx : gauge x ≤ 1) (hy : gauge y ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : gauge (t • x + (1 - t) • y) ≤ 1 := by
  let z := t • x + (1 - t) • y
  change gauge z ≤ 1
  by_cases hz : z = 0
  · simp [hz]
  have hxq : q x ≤ 1 := by
    rw [← gauge_sq]
    simpa only [one_pow, gauge] using (sq_le_sq₀ (Real.sqrt_nonneg (q x)) zero_le_one).2 hx
  have hyq : q y ≤ 1 := by
    rw [← gauge_sq]
    simpa only [one_pow, gauge] using (sq_le_sq₀ (Real.sqrt_nonneg (q y)) zero_le_one).2 hy
  have hb := base_convex (a z) x y (fun i => (w_a_pos hz i).le) t ht ht'
  change base (a z) z ≤ _ at hb
  rw [← q_eq_base] at hb
  have hqx := mul_le_mul_of_nonneg_left ((base_le_q (a z) x).trans hxq) ht
  have hqy := mul_le_mul_of_nonneg_left ((base_le_q (a z) y).trans hyq) (sub_nonneg.mpr ht')
  have hq : q z ≤ 1 := by linarith
  rw [← gauge_sq] at hq
  nlinarith

lemma gauge_triangle (x y : V) : gauge (x + y) ≤ gauge x + gauge y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hp := gauge_pos hx
  have hr := gauge_pos hy
  let c := gauge x + gauge y
  have hc : 0 < c := add_pos hp hr
  let t := gauge x / c
  have ht : 0 ≤ t := div_nonneg hp.le hc.le
  have ht' : t ≤ 1 := (div_le_one hc).2 (by dsimp [c]; linarith)
  have hxy : ∀ z : V, z ≠ 0 → gauge ((gauge z)⁻¹ • z) ≤ 1 := by
    intro z hz
    rw [gauge_smul, abs_of_pos (inv_pos.mpr (gauge_pos hz)),
      inv_mul_cancel₀ (gauge_pos hz).ne']
  have hu := gauge_unit_convex _ _ (hxy x hx) (hxy y hy) t ht ht'
  have he : t • ((gauge x)⁻¹ • x) + (1 - t) • ((gauge y)⁻¹ • y) =
      c⁻¹ • (x + y) := by
    rw [smul_smul, smul_smul, smul_add]
    have h₁ : t * (gauge x)⁻¹ = c⁻¹ := by
      dsimp [t]
      field_simp [hp.ne', hc.ne']
    have h₂ : (1 - t) * (gauge y)⁻¹ = c⁻¹ := by
      dsimp [t]
      field_simp [hr.ne', hc.ne']
      dsimp [c]
      ring
    rw [h₁, h₂]
  rw [he, gauge_smul, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_div, div_le_one hc] at hu
  exact hu

lemma base_midpoint (b x y : V) :
    4 * base b ((1 / 2 : ℝ) • (x + y)) + base b (x - y) =
      2 * base b x + 2 * base b y := by
  unfold base
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change 4 * (w b i * ((1 / 2) * (x i + y i)) ^ 2) + w b i * (x i - y i)^2 =
    2 * (w b i * x i ^ 2) + 2 * (w b i * y i ^ 2)
  ring

lemma gauge_strict (x y : V) (hx : gauge x ≤ 1) (hy : gauge y ≤ 1) (hxy : x ≠ y) :
    gauge ((1 / 2 : ℝ) • (x + y)) < 1 := by
  let z := (1 / 2 : ℝ) • (x + y)
  change gauge z < 1
  by_cases hz : z = 0
  · simp [hz]
  have hxq : q x ≤ 1 := by
    rw [← gauge_sq]
    simpa only [one_pow, gauge] using (sq_le_sq₀ (Real.sqrt_nonneg (q x)) zero_le_one).2 hx
  have hyq : q y ≤ 1 := by
    rw [← gauge_sq]
    simpa only [one_pow, gauge] using (sq_le_sq₀ (Real.sqrt_nonneg (q y)) zero_le_one).2 hy
  have hpos : 0 < base (a z) (x - y) := by
    unfold base
    obtain ⟨i, hi⟩ : ∃ i : I, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    apply lt_of_lt_of_le (b := w (a z) i * ((x - y) i)^2)
    · exact mul_pos (w_a_pos hz i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
    · exact Finset.single_le_sum (fun j _ => mul_nonneg (w_a_pos hz j).le (sq_nonneg _))
        (Finset.mem_univ i)
  have hb := base_midpoint (a z) x y
  change 4 * base (a z) z + _ = _ at hb
  rw [← q_eq_base] at hb
  have hq : q z < 1 :=
    by linarith [(base_le_q (a z) x).trans hxq, (base_le_q (a z) y).trans hyq]
  rw [← gauge_sq] at hq
  nlinarith

lemma coord_le_gauge (x : V) (i : I) : |x i| ≤ gauge x := by
  let b : V := Pi.single i 1
  have hs : s b = 1 := by simp [s, b, Pi.single_apply, ite_pow]
  have hw (j : I) : 0 ≤ w b j := by
    simp only [w, hs, b, Pi.single_apply]
    split <;> norm_num
  have hwi : w b i = 1 := by norm_num [w, hs, b]
  have h := Finset.single_le_sum
    (f := fun j => w b j * x j ^ 2) (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
    (Finset.mem_univ i)
  change w b i * x i ^ 2 ≤ base b x at h
  rw [hwi, one_mul] at h
  have hq := h.trans (base_le_q b x)
  rw [← gauge_sq, ← sq_abs (x i)] at hq
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1 hq

noncomputable def lin (x y : V) : V := fun i =>
  x i * y i - a x i * (x ⬝ᵥ y)

noncomputable def R (x : V) : M := diagonal x - vecMulVec (a x) x

-- The residual in base_gap vanishes at x. Its linear term is twice lin x.
noncomputable def osc (x : V) : M :=
  diagonal (w (a x)) + (s x)⁻¹ • ((R x)ᵀ * R x)

lemma R_mulVec (x y : V) : (R x).mulVec y = lin x y := by
  ext i
  simp [R, lin, Matrix.sub_mulVec, mulVec_diagonal, vecMulVec_mulVec, mul_comm]

lemma dot_self (x : V) : x ⬝ᵥ x = s x := by simp [dotProduct, s, pow_two]

lemma quad_conj (A B : M) (y : V) :
    quad (Bᵀ * A * B) y = quad A (B.mulVec y) := by
  unfold quad
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm y,
    ← dotProduct_mulVec, dotProduct_comm]

lemma quad_osc (x y : V) : quad (osc x) y = base (a x) y + (s x)⁻¹ * s (lin x y) := by
  have hg : y ⬝ᵥ (((R x)ᵀ * R x) *ᵥ y) = s (lin x y) := by
    have hh := quad_conj (1 : M) (R x) y
    simpa [quad, R_mulVec, dot_self] using hh
  have hd : y ⬝ᵥ (diagonal (w (a x)) *ᵥ y) = base (a x) y := by
    unfold dotProduct base
    simp only [mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp only [osc, quad, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    hd, hg, smul_eq_mul]

lemma osc_posDef {x : V} (hx : x ≠ 0) : (osc x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [osc, transpose_mul]
  · intro y hy
    change 0 < quad (osc x) y
    rw [quad_osc]
    have hb : 0 < base (a x) y := by
      obtain ⟨i, hi⟩ : ∃ i : I, y i ≠ 0 := by
        by_contra! h
        exact hy (funext h)
      have hh := Finset.single_le_sum (f := fun i => w (a x) i * y i ^ 2)
        (fun j _ => mul_nonneg (w_a_pos hx j).le (sq_nonneg _)) (Finset.mem_univ i)
      exact (mul_pos (w_a_pos hx i) (sq_pos_of_ne_zero hi)).trans_le hh
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg (inv_nonneg.mpr (s_nonneg x)) (s_nonneg _))

lemma quad_basis (A : M) (i : I) : quad A (Pi.single i 1) = A i i := by
  simp [quad, mulVec_single, dotProduct, Pi.single_apply, Matrix.col]

lemma trace_osc {x : V} (hx : x ≠ 0) : (osc x).trace < 7 := by
  have hs := (s_pos hx).ne'
  have hb (i : I) : base (a x) (Pi.single i 1) = w (a x) i := by
    simp [base, Pi.single_apply, ite_pow, mul_ite]
  have hl (i : I) : s (lin x (Pi.single i 1)) = x i ^ 2 * (1 - 2 * a x i + s (a x)) := by
    have hh (j : I) :
        (lin x (Pi.single i 1) j)^2 =
          (if j = i then x i ^ 2 * (1 - 2 * a x i) else 0) + x i ^ 2 * (a x j)^2 := by
      simp only [lin, dotProduct_single, mul_one, Pi.single_apply]
      split
      · subst j
        ring
      · ring
    simp only [s, hh, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.mul_sum]
    ring
  have hax : (∑ i, x i ^ 2 * a x i) = s x * s (a x) := by
    change (∑ i, x i ^ 2 * a x i) = s x * ∑ i, a x i ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold a
    field_simp [hs]
  have hw : (∑ i, w (a x) i) = (7 * (3 - s (a x)) + 2) / 4 := by
    simp only [w, ← Finset.sum_div]
    congr 1
    calc
      _ = ∑ i : I, ((3 - s (a x)) + 2 * a x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_a hx]
        ring
  have hr : (∑ i : I, s (lin x (Pi.single i 1))) = s x * (1 - s (a x)) := by
    simp only [hl, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_one, ← Finset.sum_mul]
    have h2 : (∑ i, x i ^ 2 * (2 * a x i)) = 2 * (∑ i, x i ^ 2 * a x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h2, hax]
    change s x - 2 * (s x * s (a x)) + s x * s (a x) = _
    ring
  have ht : (osc x).trace = (7 * (3 - s (a x)) + 2) / 4 + (1 - s (a x)) := by
    unfold Matrix.trace
    simp only [Matrix.diag, ← quad_basis (osc x), quad_osc, hb, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw, hr, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [ht]
  linarith [s_nonneg (a x)]

lemma s_add (x y : V) : s (x + y) = s x + 2 * (x ⬝ᵥ y) + s y := by
  unfold s dotProduct
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change (x i + y i)^2 = _
  ring

lemma a_mul_s {x : V} (hx : x ≠ 0) (i : I) : a x i * s x = x i ^ 2 :=
  div_mul_cancel₀ _ (s_pos hx).ne'

lemma err_expand {x : V} (hx : x ≠ 0) (y : V) (i : I) :
    err (a x) (x + y) i = 2 * lin x y i + err (a x) y i := by
  simp only [err, lin, Pi.add_apply, s_add]
  linear_combination -(a_mul_s hx i)

lemma lin_add_self {x : V} (hx : x ≠ 0) (y : V) :
    lin x (x + y) = lin x y := by
  ext i
  simp only [lin, Pi.add_apply, dotProduct_add, dot_self]
  linear_combination -(a_mul_s hx i)

lemma continuous_s : Continuous s := by
  unfold s
  fun_prop

lemma osculation_error {x : V} (hx : x ≠ 0) :
    (fun y => q (x + y) - quad (osc x) (x + y)) =o[𝓝 (0 : V)] (fun y => ‖y‖ ^ 2) := by
  have hnorm : (fun y : V => ‖y‖) =o[𝓝 (0 : V)] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (by simpa using
      (continuous_norm.continuousAt : ContinuousAt (fun y : V => ‖y‖) 0).tendsto)
  have hsmall : (fun y : V => ‖y‖^2) =o[𝓝 (0 : V)] (fun y => ‖y‖) :=
    (hnorm.mul_isBigO (isBigO_refl (fun y : V => ‖y‖) (𝓝 0))).congr
      (fun y => (pow_two ‖y‖).symm) (fun y => one_mul ‖y‖)
  have hcoord (i : I) : (fun y : V => y i) =O[𝓝 (0 : V)] (fun y => ‖y‖) := by
    apply IsBigO.of_bound 1
    filter_upwards with y
    simpa [Real.norm_of_nonneg (norm_nonneg y)] using norm_le_pi_norm y i
  have hdot : (fun y : V => x ⬝ᵥ y) =O[𝓝 (0 : V)] (fun y => ‖y‖) := by
    exact (IsBigO.sum (s := Finset.univ) (fun i _ => (hcoord i).const_mul_left (x i))).congr
      (fun _ => rfl) (fun _ => rfl)
  have hl (i : I) : (fun y => 2 * lin x y i) =O[𝓝 (0 : V)] (fun y => ‖y‖) :=
    (((hcoord i).const_mul_left (x i)).sub (hdot.const_mul_left (a x i))).const_mul_left 2
  have hpow (i : I) : (fun y : V => y i ^ 2) =O[𝓝 (0 : V)] (fun y => ‖y‖ ^ 2) :=
    ((hcoord i).mul (hcoord i)).congr (fun _ => (pow_two _).symm) (fun _ => (pow_two _).symm)
  have hs : s =O[𝓝 (0 : V)] (fun y => ‖y‖ ^ 2) :=
    (IsBigO.sum (s := Finset.univ) (fun i _ => hpow i)).congr (fun _ => rfl) (fun _ => rfl)
  have he (i : I) : (fun y => err (a x) y i) =o[𝓝 (0 : V)] (fun y => ‖y‖) :=
    ((hpow i).sub (hs.const_mul_left (a x i))).trans_isLittleO hsmall
  have herr (i : I) : (fun y => err (a x) (x + y) i) =O[𝓝 (0 : V)] (fun y => ‖y‖) :=
    ((hl i).add (he i).isBigO).congr (fun y => (err_expand hx y i).symm) (fun _ => rfl)
  have hsum : (fun y => s (err (a x) (x + y))) =O[𝓝 (0 : V)] (fun y => ‖y‖^2) := by
    apply (IsBigO.sum (s := Finset.univ) (fun i _ =>
      ((herr i).mul (herr i)).congr (fun _ => (pow_two _).symm)
        (fun _ => (pow_two _).symm))).congr (fun _ => rfl) (fun _ => rfl)
  have hdiff : (fun y => s (err (a x) (x + y)) - 4 * s (lin x y)) =o[𝓝 (0 : V)]
      (fun y => ‖y‖^2) := by
    have hh (i : I) : (fun y => err (a x) (x + y) i ^ 2 - 4 * lin x y i ^ 2)
        =o[𝓝 (0 : V)] (fun y => ‖y‖^2) :=
      ((he i).mul_isBigO ((herr i).add (hl i))).congr
        (fun y => by rw [err_expand hx y i]; ring) (fun _ => (pow_two _).symm)
    apply (IsLittleO.sum (s := Finset.univ) (fun i _ => hh i)).congr ?_ (fun _ => rfl)
    intro y
    simp [s, Finset.sum_sub_distrib, Finset.mul_sum]
  let c : V → ℝ := fun y => (4 * s (x + y))⁻¹
  have hc : ContinuousAt c 0 := by
    apply ContinuousAt.inv₀
    · exact (continuous_const.mul (continuous_s.comp (continuous_const.add continuous_id))).continuousAt
    · simpa [add_zero] using mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (s_pos hx).ne'
  have hc' : (fun y => c y - c 0) =o[𝓝 (0 : V)] (fun _ => (1 : ℝ)) := by
    apply (isLittleO_one_iff ℝ).2
    simpa using hc.tendsto.sub (tendsto_const_nhds (x := c 0))
  apply (((hc'.mul_isBigO hsum).congr (fun _ => rfl) (fun _ => one_mul _)).add
    (hdiff.const_mul_left (c 0))).congr' ?_ (Filter.EventuallyEq.rfl)
  have hn : ∀ᶠ y : V in 𝓝 0, x + y ≠ 0 := by
    apply (continuous_const.add continuous_id).continuousAt.eventually_ne
    simpa
  filter_upwards [hn] with y hy
  rw [quad_osc, lin_add_self hx, base_gap (a x) (x + y) hy]
  simp only [c, add_zero, div_eq_mul_inv]
  field_simp [(s_pos hx).ne', (s_pos hy).ne']
  ring

lemma osc_osculating {x : V} (hx : x ≠ 0) : IsOsculating gauge (osc x) x := by
  refine ⟨osc_posDef hx, ?_⟩
  have ht : Tendsto (fun y : V => y - x) (𝓝 x) (𝓝 0) := by
    have hc : ContinuousAt (fun y : V => y - x) x := by fun_prop
    simpa using hc.tendsto
  apply ((osculation_error hx).comp_tendsto ht).congr ?_ (fun _ => rfl)
  intro y
  simp [gauge_sq]

lemma quad_smul (A : M) (y : V) (t : ℝ) : quad A (t • y) = t ^ 2 * quad A y := by
  simp only [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two]
  ring

lemma quad_even_sum (A : M) (x v : V) :
    quad A (x + v) + quad A (x - v) = 2 * quad A x + 2 * quad A v := by
  simp only [quad, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub]
  ring

lemma osculating_diag {x : V} {A B : M}
    (hA : IsOsculating gauge A x) (hB : IsOsculating gauge B x) (i : I) :
    A i i = B i i := by
  let e : V := Pi.single i 1
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  have h : (fun y => quad A y - quad B y) =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) :=
    (hB.2.sub hA.2).congr (fun _ => by ring) (fun _ => rfl)
  have hx0 : quad A x - quad B x = 0 := by
    have hh := mem_of_mem_nhds (h.bound (c := 1) zero_lt_one)
    simpa using hh
  have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x + t • e) 0 := by fun_prop
    simpa using hc.tendsto
  have hs : Tendsto (fun t : ℝ => x - t • e) (𝓝 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x - t • e) 0 := by fun_prop
    simpa using hc.tendsto
  have hp : (fun t : ℝ => quad A (x + t • e) - quad B (x + t • e)) =o[𝓝 0]
      (fun t => t ^ 2) := (h.comp_tendsto ht).congr (fun _ => rfl)
    (fun t => by simp [norm_smul, he, Real.norm_eq_abs, sq_abs])
  have hm : (fun t : ℝ => quad A (x - t • e) - quad B (x - t • e)) =o[𝓝 0]
      (fun t => t ^ 2) := (h.comp_tendsto hs).congr (fun _ => rfl)
    (fun t => by
      have hh : x - t • e - x = -(t • e) := by abel
      simp [hh, norm_smul, he, Real.norm_eq_abs, sq_abs])
  have hcoef : (fun t : ℝ => t ^ 2 * (2 * (A i i - B i i))) =o[𝓝 0] (fun t => t ^ 2) := by
    apply (hp.add hm).congr ?_ (fun _ => rfl)
    intro t
    change (quad A (x + t • e) - quad B (x + t • e)) +
      (quad A (x - t • e) - quad B (x - t • e)) = _
    have ha := quad_even_sum A x (t • e)
    have hb := quad_even_sum B x (t • e)
    rw [quad_smul, show quad A e = A i i from quad_basis A i] at ha
    rw [quad_smul, show quad B e = B i i from quad_basis B i] at hb
    linear_combination ha - hb + 2 * hx0
  have hlim := hcoef.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hlim' : Tendsto (fun _ : ℝ => 2 * (A i i - B i i)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    field_simp [ht0]
  have hh := tendsto_nhds_unique hlim' (tendsto_const_nhds (x := 2 * (A i i - B i i)))
  linarith

lemma det_le_exp_trace {A : M} (hA : A.PosDef) : A.det ≤ Real.exp (A.trace - 7) := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hsum : (∑ i, hA.isHermitian.eigenvalues i) - 7 =
      ∑ i, (hA.isHermitian.eigenvalues i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => hA.posSemidef.eigenvalues_nonneg i)
    (fun i _ => by simpa using Real.add_one_le_exp (hA.isHermitian.eigenvalues i - 1))

lemma coord_sq_bound {A : M} (hA : A.PosDef) (T : M)
    (hT : ∀ y, quad A y ≤ 1 → gauge (T.mulVec y) ≤ 1) (y : V) (i : I) :
    (T.mulVec y i)^2 ≤ quad A y := by
  by_cases hy : y = 0
  · simp [hy, quad]
  have hp : 0 < quad A y := hA.dotProduct_mulVec_pos hy
  let c := (Real.sqrt (quad A y))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 hp)
  have hsq := Real.sq_sqrt hp.le
  have hnorm : quad A (c • y) ≤ 1 := by
    rw [quad_smul]
    dsimp [c]
    rw [inv_pow, hsq, inv_mul_cancel₀ hp.ne']
  have hh := (coord_le_gauge (T.mulVec (c • y)) i).trans (hT _ hnorm)
  rw [mulVec_smul] at hh
  change |c * T.mulVec y i| ≤ 1 at hh
  rw [abs_mul, abs_of_pos hc] at hh
  dsimp [c] at hh
  rw [inv_mul_eq_div, div_le_one (Real.sqrt_pos.2 hp)] at hh
  have h := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 hh
  rwa [sq_abs, hsq] at h

-- Each coordinate bound gives a diagonal bound on the inverse of the transformed form.
lemma det_one_le_of_fits {A : M} (hA : A.PosDef) (T : SpecialLinearGroup I ℝ)
    (hT : ∀ y, quad A y ≤ 1 → gauge ((T : M).mulVec y) ≤ 1) : 1 ≤ A.det := by
  let U : M := (T : M)⁻¹
  let C : M := Uᵀ * A * U
  have hTdet : (T : M).det = 1 := Matrix.SpecialLinearGroup.det_coe T
  have hTU : (T : M) * U = 1 :=
    Matrix.mul_nonsing_inv (A := (T : M)) (by rw [hTdet]; exact isUnit_one)
  have hu : Function.Injective U.mulVec := by
    intro x y he
    have hh := congrArg (T : M).mulVec he
    simpa only [mulVec_mulVec, hTU, one_mulVec] using hh
  have hC : C.PosDef := by
    rw [show C = Uᴴ * A * U by simp [C, conjTranspose_eq_transpose_of_trivial]]
    exact hA.conjTranspose_mul_mul_same hu
  have hc (z : V) (i : I) : (z i)^2 ≤ quad C z := by
    have hh := coord_sq_bound hA (T : M) hT (U.mulVec z) i
    simpa only [mulVec_mulVec, hTU, one_mulVec, C, quad_conj] using hh
  have htrace : C⁻¹.trace ≤ 7 := by
    have hinv := Matrix.mul_nonsing_inv (A := C) (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
    have hdiag (i : I) : C⁻¹ i i ≤ 1 := by
      let e : V := Pi.single i 1
      have h := hc (C⁻¹.mulVec e) i
      have hh : (C⁻¹.mulVec e) i = C⁻¹ i i := by simp [e, mulVec_single, Matrix.col]
      rw [show quad C (C⁻¹.mulVec e) = C⁻¹ i i by
        unfold quad
        rw [mulVec_mulVec, hinv, one_mulVec, dotProduct_single, mul_one, hh], hh] at h
      nlinarith
    calc
      _ = ∑ i, C⁻¹ i i := rfl
      _ ≤ ∑ _ : I, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hdiag i)
      _ = 7 := by simp
  have hD : C.det = A.det := by
    have hU : U.det = 1 := by simp [U, det_nonsing_inv, hTdet]
    simp [C, det_mul, det_transpose, hU]
  have hdet := (det_le_exp_trace hC.inv).trans
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr htrace))
  rw [det_nonsing_inv, hD, Ring.inverse_eq_inv] at hdet
  exact (inv_le_one₀ hA.det_pos).mp hdet

end MO219837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219837.main) := by
  open MO219837 in
  intro h
  obtain ⟨x, hx, A, hA, T, hT⟩ :=
    h 7 (by decide) gauge gauge_smooth (fun _ => gauge_pos) gauge_zero gauge_smul
      gauge_triangle gauge_strict (fun x hx => by
        have hx0 : x ≠ 0 := by
          intro hzero
          rw [hzero, gauge_zero] at hx
          norm_num at hx
        exact ⟨osc x, osc_osculating hx0⟩)
  have hx0 : x ≠ 0 := by
    intro hzero
    rw [hzero, gauge_zero] at hx
    norm_num at hx
  have ht : A.trace = (osc x).trace := by
    exact Finset.sum_congr rfl (fun i _ => osculating_diag hA (osc_osculating hx0) i)
  have hdet : A.det < 1 :=
    (det_le_exp_trace hA.1).trans_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr (ht ▸ trace_osc hx0)))
  exact (not_lt_of_ge (det_one_le_of_fits hA.1 T hT)) hdet
