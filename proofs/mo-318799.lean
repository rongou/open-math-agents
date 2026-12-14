import OMAStatements.S_mo_318799

/- Crux. In each universe u there exist Y : Type u, a topology on Y, a
   charted-space structure with model ℂ, and Hausdorff, second-countability,
   compactness and connectedness instances. For every x : Y and z : ℂ in the
   target of chartAt ℂ x, im z > 0. For every x, y, p : Y with p in both
   chart sources, put z := chartAt ℂ x p and F := (chartAt ℂ y) ∘
   (chartAt ℂ x).symm. Then F is complex analytic at z and
   normSq (deriv F z) * ((im (chartAt ℂ y p)) ^ 2)⁻¹ = ((im z) ^ 2)⁻¹.
   Thus the chart transitions preserve the Poincaré metric. -/

open Set

namespace HyperbolicCompactCurve

/- The compact region comes from minimizing height in an integral orbit. -/
abbrev Coordinates := ℝ × ℝ × ℝ

def Q (p : Coordinates) : ℝ :=
  p.1 ^ 2 + p.1 * p.2.1 + p.2.1 ^ 2 - 2 * p.2.2 ^ 2

def sheet : Set Coordinates := {p | Q p = -2 ∧ 0 < p.2.2}

def swap (p : Coordinates) : Coordinates := (p.2.1, p.1, p.2.2)

def rotate (p : Coordinates) : Coordinates := (-p.2.1, p.1 + p.2.1, p.2.2)

def rotations (p : Coordinates) : Fin 6 → Coordinates :=
  ![p, rotate p, rotate (rotate p), rotate (rotate (rotate p)),
    rotate (rotate (rotate (rotate p))), rotate (rotate (rotate (rotate (rotate p))))]

def thirdReflection (p : Coordinates) : Coordinates :=
  let c := 2 * p.1 + p.2.1 - 2 * p.2.2
  (p.1 - 2 * c, p.2.1, p.2.2 - c)

theorem Q_swap (p : Coordinates) : Q (swap p) = Q p := by
  simp [Q, swap]
  ring

theorem Q_rotate (p : Coordinates) : Q (rotate p) = Q p := by
  simp [Q, rotate]
  ring

theorem Q_thirdReflection (p : Coordinates) : Q (thirdReflection p) = Q p := by
  simp [Q, thirdReflection]
  ring

theorem thirdReflection_descends {p : Coordinates}
    (h : 2 * p.1 + p.2.1 > 2 * p.2.2) :
    (thirdReflection p).2.2 < p.2.2 := by
  simpa [thirdReflection] using h

theorem rotations_eq (p : Coordinates) :
    rotations p =
      ![p, (-p.2.1, p.1 + p.2.1, p.2.2), (-p.1 - p.2.1, p.1, p.2.2),
        (-p.1, -p.2.1, p.2.2), (p.2.1, -p.1 - p.2.1, p.2.2),
        (p.1 + p.2.1, -p.1, p.2.2)] := by
  funext i
  fin_cases i <;> simp [rotations, rotate] <;> ring

theorem fold_first_quadrant (p : Coordinates) :
    ∃ i, 0 ≤ (rotations p i).1 ∧ 0 ≤ (rotations p i).2.1 := by
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => (rotations p i).1 + (rotations p i).2.1) (by simp)
  refine ⟨i, ?_⟩
  have h (j : Fin 6) := hmax j (Finset.mem_univ j)
  rw [rotations_eq] at h ⊢
  fin_cases i
  · have h₁ := h 1
    have h₂ := h 5
    simp at h₁ h₂ ⊢
    constructor <;> linarith
  · have h₁ := h 0
    have h₂ := h 2
    simp at h₁ h₂ ⊢
    constructor <;> linarith
  · have h₁ := h 1
    have h₂ := h 3
    simp at h₁ h₂ ⊢
    constructor <;> linarith
  · have h₁ := h 2
    have h₂ := h 4
    simp at h₁ h₂ ⊢
    constructor <;> linarith
  · have h₁ := h 3
    have h₂ := h 5
    simp at h₁ h₂ ⊢
    constructor <;> linarith
  · have h₁ := h 4
    have h₂ := h 0
    simp at h₁ h₂ ⊢
    constructor <;> linarith

def reductionRegion : Set Coordinates :=
  {p | p ∈ sheet ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ 2 * p.1 + p.2.1 ≤ 2 * p.2.2}

theorem reduction_height_bound {p : Coordinates} (hp : p ∈ reductionRegion) :
    p.2.2 ^ 2 ≤ 3 := by
  obtain ⟨⟨hq, ht⟩, hy, hxy, hwall⟩ := hp
  unfold Q at hq
  have h₁ : 0 ≤ (2 * p.2.2 - (2 * p.1 + p.2.1)) *
      (2 * p.2.2 + (2 * p.1 + p.2.1)) :=
    mul_nonneg (sub_nonneg.mpr hwall) (by linarith)
  have h₂ : 0 ≤ (p.1 - p.2.1) * (p.1 + 2 * p.2.1) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  nlinarith

theorem continuous_Q : Continuous Q := by
  unfold Q
  fun_prop

theorem sheet_height {p : Coordinates} (hp : p ∈ sheet) : 1 ≤ p.2.2 := by
  obtain ⟨hq, ht⟩ := hp
  unfold Q at hq
  by_contra! h
  have ht' := mul_pos (sub_pos.mpr h) (by linarith : 0 < 1 + p.2.2)
  nlinarith [sq_nonneg (p.1 + p.2.1), sq_nonneg p.1, sq_nonneg p.2.1]

theorem isClosed_sheet : IsClosed sheet := by
  have heq : sheet = {p : Coordinates | Q p = -2} ∩ {p : Coordinates | 1 ≤ p.2.2} := by
    ext p
    exact ⟨fun h => ⟨h.1, sheet_height h⟩,
      fun h => ⟨h.1, lt_of_lt_of_le zero_lt_one h.2⟩⟩
  rw [heq]
  exact (isClosed_eq continuous_Q continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))

theorem isCompact_reductionRegion : IsCompact reductionRegion := by
  refine (isCompact_Icc (a := (0 : Coordinates)) (b := (3, 3, 3))).of_isClosed_subset ?_ ?_
  · change IsClosed (sheet ∩ ({p : Coordinates | 0 ≤ p.2.1} ∩
      ({p : Coordinates | p.2.1 ≤ p.1} ∩ {p : Coordinates | 2 * p.1 + p.2.1 ≤ 2 * p.2.2})))
    apply isClosed_sheet.inter
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop)))
  · intro p hp
    have ht := reduction_height_bound hp
    obtain ⟨⟨_, hpos⟩, hy, hxy, hwall⟩ := hp
    have ht3 : p.2.2 ≤ 3 := by
      by_contra! h
      nlinarith [sq_nonneg (p.2.2 - 3)]
    change (0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) ∧ (p.1 ≤ 3 ∧ p.2.1 ≤ 3 ∧ p.2.2 ≤ 3)
    exact ⟨⟨hy.trans hxy, hy, hpos.le⟩, ⟨by linarith, by linarith, ht3⟩⟩

def twicePolar (p v : Coordinates) : ℝ :=
  (2 * p.1 + p.2.1) * v.1 + (p.1 + 2 * p.2.1) * v.2.1 - 4 * p.2.2 * v.2.2

theorem twicePolar_eq (p v : Coordinates) :
    twicePolar p v = Q (p + v) - Q p - Q v := by
  simp [twicePolar, Q]
  ring

theorem orbit_column_bound {p : Coordinates} (hp : p ∈ sheet)
    {v : Coordinates} (hv : Q v ≤ 1) :
    v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤
      2 + 5 * (1 + twicePolar p v ^ 2) * p.2.2 ^ 2 := by
  let b := twicePolar p v
  have h₀ : (b + 4 * p.2.2 * v.2.2) ^ 2 + 3 * (p.1 * v.2.1 - p.2.1 * v.1) ^ 2 =
      4 * (Q p + 2 * p.2.2 ^ 2) * (Q v + 2 * v.2.2 ^ 2) := by
    dsimp [b, twicePolar, Q]
    ring
  rw [hp.1] at h₀
  have ht : 0 ≤ 2 * p.2.2 ^ 2 - 2 := by
    have h := sheet_height hp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ p.2.2 + 1)]
  have hq := mul_le_mul_of_nonneg_left hv ht
  have ht' : v.2.2 ^ 2 ≤ (1 + b ^ 2) * p.2.2 ^ 2 := by
    nlinarith only [h₀, hq, sq_nonneg b, sq_nonneg (p.1 * v.2.1 - p.2.1 * v.1),
      sq_nonneg (2 * v.2.2 + b * p.2.2), sq_nonneg (b * p.2.2)]
  have hva : v.1 ^ 2 + v.2.1 ^ 2 ≤ 2 + 4 * v.2.2 ^ 2 := by
    dsimp [Q] at hv
    nlinarith [sq_nonneg (v.1 + v.2.1)]
  change _ ≤ 2 + 5 * (1 + b ^ 2) * p.2.2 ^ 2
  linarith

theorem rotations_height (p : Coordinates) (i : Fin 6) :
    (rotations p i).2.2 = p.2.2 := by
  fin_cases i <;> rfl

theorem rotations_mem {S : Set Coordinates} (hrot : ∀ p ∈ S, rotate p ∈ S)
    {p : Coordinates} (hp : p ∈ S) (i : Fin 6) : rotations p i ∈ S := by
  fin_cases i
  · exact hp
  · exact hrot _ hp
  · exact hrot _ (hrot _ hp)
  · exact hrot _ (hrot _ (hrot _ hp))
  · exact hrot _ (hrot _ (hrot _ (hrot _ hp)))
  · exact hrot _ (hrot _ (hrot _ (hrot _ (hrot _ hp))))

theorem reduction_of_minimum {S : Set Coordinates} (hS : S ⊆ sheet)
    (hrot : ∀ p ∈ S, rotate p ∈ S) (hswap : ∀ p ∈ S, swap p ∈ S)
    (hthird : ∀ p ∈ S, thirdReflection p ∈ S)
    {p : Coordinates} (hp : p ∈ S) (hmin : ∀ q ∈ S, p.2.2 ≤ q.2.2) :
    (S ∩ reductionRegion).Nonempty := by
  obtain ⟨i, hx, hy⟩ := fold_first_quadrant p
  let q := rotations p i
  have hq := rotations_mem hrot hp i
  have ht : q.2.2 = p.2.2 := rotations_height p i
  have finish {w : Coordinates} (hw : w ∈ S) (hwt : w.2.2 = p.2.2)
      (hw₀ : 0 ≤ w.2.1) (hw₁ : w.2.1 ≤ w.1) : (S ∩ reductionRegion).Nonempty := by
    refine ⟨w, hw, hS hw, hw₀, hw₁, ?_⟩
    by_contra! h
    have hd := thirdReflection_descends h
    have hc := hmin _ (hthird _ hw)
    linarith
  rcases le_total q.2.1 q.1 with h | h
  · exact finish hq ht hy h
  · exact finish (hswap _ hq) ht hx h

theorem reduction_of_finite_sublevels {S : Set Coordinates} (hS : S ⊆ sheet)
    (hrot : ∀ p ∈ S, rotate p ∈ S) (hswap : ∀ p ∈ S, swap p ∈ S)
    (hthird : ∀ p ∈ S, thirdReflection p ∈ S)
    {p : Coordinates} (hp : p ∈ S)
    (hfinite : (S ∩ {q : Coordinates | q.2.2 ≤ p.2.2}).Finite) :
    (S ∩ reductionRegion).Nonempty := by
  classical
  let K := hfinite.toFinset
  have hpK : p ∈ K := hfinite.mem_toFinset.mpr ⟨hp, show p.2.2 ≤ p.2.2 from le_rfl⟩
  obtain ⟨q, hqK, hqmin⟩ := Finset.exists_min_image K (fun w => w.2.2) ⟨p, hpK⟩
  have hqS := (hfinite.mem_toFinset.mp hqK).1
  apply reduction_of_minimum hS hrot hswap hthird hqS
  intro w hw
  by_cases h : w.2.2 ≤ p.2.2
  · exact hqmin w (hfinite.mem_toFinset.mpr ⟨hw, h⟩)
  · exact (hqmin p hpK).trans (le_of_not_ge h)

def coord (p : Coordinates) : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]

def basisPoint : Fin 3 → Coordinates := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

def intAction (A : Matrix (Fin 3) (Fin 3) ℤ) (p : Coordinates) : Coordinates :=
  let entry (j : Fin 3) := ∑ i, (A j i : ℝ) * coord p i
  (entry 0, entry 1, entry 2)

theorem intAction_add (A : Matrix (Fin 3) (Fin 3) ℤ) (p v : Coordinates) :
    intAction A (p + v) = intAction A p + intAction A v := by
  simp [intAction, coord, Fin.sum_univ_three, mul_add] <;> ring_nf <;> trivial

theorem intAction_polar (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : ∀ p, Q (intAction A p) = Q p) (p v : Coordinates) :
    twicePolar (intAction A p) (intAction A v) = twicePolar p v := by
  rw [twicePolar_eq, twicePolar_eq, ← intAction_add, hA, hA, hA]

theorem intAction_column (A : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    coord (intAction A (basisPoint i)) j = A j i := by
  fin_cases i <;> fin_cases j <;> simp [basisPoint, intAction, coord, Fin.sum_univ_three]

theorem finite_integer_matrices (N : ℤ) :
    {A : Matrix (Fin 3) (Fin 3) ℤ | ∀ j i, A j i ∈ Icc (-N) N}.Finite := by
  exact Set.Finite.pi' (fun _ => Set.Finite.pi' (fun _ => Set.finite_Icc _ _))

theorem finite_bounded_integer_moves (p : Coordinates) (T : ℝ) :
    {A : Matrix (Fin 3) (Fin 3) ℤ |
      (∀ v, Q (intAction A v) = Q v) ∧ intAction A p ∈ sheet ∧ (intAction A p).2.2 ≤ T}.Finite := by
  let B (i : Fin 3) := twicePolar p (basisPoint i) ^ 2
  let C := B 0 + B 1 + B 2
  let R := 2 + 5 * (1 + C) * T ^ 2
  let N : ℤ := ⌈R + 1⌉
  apply (finite_integer_matrices N).subset
  intro A hA
  obtain ⟨hQ, hp, hT⟩ := hA
  have hpos := hp.2
  have hT₂ : (intAction A p).2.2 ^ 2 ≤ T ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (by linarith : 0 ≤ T + (intAction A p).2.2)]
  change ∀ j i, A j i ∈ Icc (-N) N
  intro j i
  have hQb : Q (intAction A (basisPoint i)) ≤ 1 := by
    rw [hQ]
    fin_cases i <;> norm_num [basisPoint, Q]
  have h := orbit_column_bound hp hQb
  rw [intAction_polar A hQ] at h
  change _ ≤ 2 + 5 * (1 + B i) * (intAction A p).2.2 ^ 2 at h
  have hB (k : Fin 3) : 0 ≤ B k := sq_nonneg _
  have hBC : B i ≤ C := by
    have hsum : B i ≤ ∑ k, B k :=
      Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ i)
    simpa [C, Fin.sum_univ_three] using hsum
  have hm := mul_le_mul (by linarith : 5 * (1 + B i) ≤ 5 * (1 + C)) hT₂
    (sq_nonneg (intAction A p).2.2) (by linarith [hB i])
  have hz : (coord (intAction A (basisPoint i)) j) ^ 2 ≤ R := by
    generalize hv : intAction A (basisPoint i) = v at h ⊢
    dsimp [R]
    fin_cases j <;> simp [coord] <;>
      nlinarith only [h, hm, sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  rw [intAction_column] at hz
  have hceil : R + 1 ≤ (N : ℝ) := Int.le_ceil _
  have hl : -(N : ℝ) ≤ (A j i : ℝ) := by
    nlinarith only [hz, hceil, sq_nonneg ((A j i : ℝ) + 1)]
  have hu : (A j i : ℝ) ≤ (N : ℝ) := by
    nlinarith only [hz, hceil, sq_nonneg ((A j i : ℝ) - 1)]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem integer_orbit_reduction {S : Set Coordinates} (hS : S ⊆ sheet)
    (hrot : ∀ p ∈ S, rotate p ∈ S) (hswap : ∀ p ∈ S, swap p ∈ S)
    (hthird : ∀ p ∈ S, thirdReflection p ∈ S)
    {p : Coordinates} (hp : p ∈ S)
    (htransport : ∀ w ∈ S, ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      (∀ v, Q (intAction A v) = Q v) ∧ intAction A p = w) :
    (S ∩ reductionRegion).Nonempty := by
  apply reduction_of_finite_sublevels hS hrot hswap hthird hp
  apply ((finite_bounded_integer_moves p p.2.2).image (fun A => intAction A p)).subset
  intro w hw
  obtain ⟨A, hA, rfl⟩ := htransport w hw.1
  exact ⟨A, ⟨hA, hS hw.1, hw.2⟩, rfl⟩

def rotateMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 1, 0; 0, 0, 1]

def swapMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

def thirdReflectionMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-3, -2, 4; 0, 1, 0; -2, -1, 3]

theorem rotateMatrix_action (p : Coordinates) : intAction rotateMatrix p = rotate p := by
  simp [intAction, rotateMatrix, rotate, coord, Fin.sum_univ_three]

theorem swapMatrix_action (p : Coordinates) : intAction swapMatrix p = swap p := by
  simp [intAction, swapMatrix, swap, coord, Fin.sum_univ_three]

theorem thirdReflectionMatrix_action (p : Coordinates) :
    intAction thirdReflectionMatrix p = thirdReflection p := by
  simp [intAction, thirdReflectionMatrix, thirdReflection, coord, Fin.sum_univ_three] <;> ring_nf <;> trivial

open scoped Matrix
open UpperHalfPlane Complex

/- The Gram coordinates identify the hyperboloid sheet with the upper half-plane. -/
noncomputable def gram (z : ℍ) : Coordinates :=
  (Complex.normSq (z : ℂ) / z.im, z.re / z.im, 1 / z.im)

noncomputable def gramAction (a b c d : ℝ) (p : Coordinates) : Coordinates :=
  (a^2 * p.1 + 2*a*b*p.2.1 + b^2*p.2.2,
   a*c*p.1 + (a*d+b*c)*p.2.1 + b*d*p.2.2,
   c^2 * p.1 + 2*c*d*p.2.1 + d^2*p.2.2)

theorem gram_smul (g : GL (Fin 2) ℝ) (z : ℍ) :
    gram (g • z) = |g.det.val|⁻¹ • gramAction (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gram z) := by
  have hi := z.im_ne_zero
  have hd := abs_ne_zero.mpr g.det_ne_zero
  have hn := UpperHalfPlane.normSq_denom_ne_zero g z.im_ne_zero
  have hn' : Complex.normSq (UpperHalfPlane.denom g z) ≠ 0 := hn
  have hnorm :
      Complex.normSq (↑(g • z) : ℂ) =
        Complex.normSq (UpperHalfPlane.num g z) / Complex.normSq (UpperHalfPlane.denom g z) := by
    rw [UpperHalfPlane.coe_smul]
    unfold UpperHalfPlane.σ
    split_ifs <;> simp [Complex.normSq_div]
  unfold gram
  rw [hnorm, UpperHalfPlane.re_smul, UpperHalfPlane.im_smul_eq_div_normSq]
  simp only [gramAction, Prod.smul_mk, smul_eq_mul]
  generalize hg₀ : g 0 0 = a
  generalize hg₁ : g 0 1 = b
  generalize hg₂ : g 1 0 = c
  generalize hg₃ : g 1 1 = d
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hg₀, hg₁, hg₂, hg₃] at hn' ⊢
  congr 1
  · generalize Complex.normSq ((c : ℂ) * (z : ℂ) + d) = D at hn' ⊢
    field_simp [hi, hd, hn']
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring
  · congr 1
    · rw [Complex.div_re]
      generalize Complex.normSq ((c : ℂ) * (z : ℂ) + d) = D at hn' ⊢
      field_simp [hi, hd, hn']
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im]
      ring
    · field_simp [hi, hd, hn']
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im]
      ring

noncomputable def fromGram (p : Coordinates) : Coordinates :=
  ((p.1-p.2.2) / Real.sqrt 2 - (Real.sqrt 2 / Real.sqrt 3) * p.2.1,
   (2 * Real.sqrt 2 / Real.sqrt 3) * p.2.1, (p.1+p.2.2)/2)

noncomputable def toGram (p : Coordinates) : Coordinates :=
  (p.2.2+(p.1+p.2.1/2)/Real.sqrt 2,
   (Real.sqrt 3 / (2*Real.sqrt 2))*p.2.1,
   p.2.2-(p.1+p.2.1/2)/Real.sqrt 2)

theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem sqrt_two_nz : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
theorem sqrt_three_nz : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)

theorem toGram_fromGram (p : Coordinates) : toGram (fromGram p) = p := by
  obtain ⟨a,b,d⟩ := p
  simp only [toGram, fromGram, Prod.mk.injEq]
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    linear_combination ((d-a)*Real.sqrt 3) * sqrt_two_sq
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    linear_combination ((a-d)*Real.sqrt 3) * sqrt_two_sq

theorem fromGram_toGram (p : Coordinates) : fromGram (toGram p) = p := by
  obtain ⟨x,y,t⟩ := p
  simp only [fromGram, toGram, Prod.mk.injEq]
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    linear_combination -(2*x+y) * sqrt_two_sq
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
  · ring

theorem toGram_det (p : Coordinates) :
    (toGram p).1 * (toGram p).2.2 - (toGram p).2.1 ^ 2 = - Q p / 2 := by
  simp only [toGram, Q]
  field_simp [sqrt_two_nz, sqrt_three_nz]
  linear_combination
    (2*p.1^2+2*p.1*p.2.1+2*p.2.1^2) * sqrt_two_sq -
      p.2.1^2 * sqrt_three_sq

theorem gram_det (z : ℍ) : (gram z).1 * (gram z).2.2 - (gram z).2.1 ^ 2 = 1 := by
  simp only [gram, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp [z.im_ne_zero]
  <;> ring

theorem continuous_fromGram : Continuous fromGram := by
  unfold fromGram
  fun_prop

theorem continuous_toGram : Continuous toGram := by
  unfold toGram
  fun_prop

theorem continuous_gram : Continuous gram := by
  exact ((Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe).div
    UpperHalfPlane.continuous_im UpperHalfPlane.im_ne_zero).prodMk
    ((UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im UpperHalfPlane.im_ne_zero).prodMk
      (continuous_const.div UpperHalfPlane.continuous_im UpperHalfPlane.im_ne_zero))

theorem gram_injective : Function.Injective gram := by
  intro z w h
  have h₁ := congrArg (fun p : Coordinates => p.2.2) h
  have hi : z.im = w.im := by simpa [gram, one_div] using h₁
  have h₂ := congrArg (fun p : Coordinates => p.2.1) h
  have hr : z.re = w.re := by
    simp only [gram, hi, div_left_inj' w.im_ne_zero] at h₂
    exact h₂
  apply UpperHalfPlane.ext
  exact Complex.ext hr hi

noncomputable def flatten (z : ℍ) : Coordinates := fromGram (gram z)

theorem flatten_sheet (z : ℍ) : flatten z ∈ sheet := by
  have he := toGram_det (flatten z)
  unfold flatten at he
  rw [toGram_fromGram, gram_det] at he
  refine ⟨by unfold flatten; linarith, ?_⟩
  exact half_pos (add_pos (div_pos (Complex.normSq_pos.mpr z.ne_zero) z.im_pos)
    (one_div_pos.mpr z.im_pos))

theorem flatten_injective : Function.Injective flatten :=
  fun _ _ h => gram_injective (by simpa only [flatten, toGram_fromGram] using congrArg toGram h)

theorem continuous_flatten : Continuous flatten := continuous_fromGram.comp continuous_gram

theorem toGram_d_pos {p : Coordinates} (hp : p ∈ sheet) : 0 < (toGram p).2.2 := by
  have hq := toGram_det p
  rw [hp.1] at hq
  have ht := hp.2
  have hsum : (toGram p).1 + (toGram p).2.2 = 2*p.2.2 := by simp [toGram]; ring
  by_contra! h
  have ha : 0 ≤ (toGram p).1 := by linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha h, sq_nonneg (toGram p).2.1]

noncomputable def unflatten (p : sheet) : ℍ :=
  ⟨⟨(toGram p).2.1 / (toGram p).2.2, 1 / (toGram p).2.2⟩,
    one_div_pos.mpr (toGram_d_pos p.property)⟩

theorem gram_unflatten (p : sheet) : gram (unflatten p) = toGram p := by
  have hd := toGram_d_pos p.property
  have hq := toGram_det p
  rw [p.property.1] at hq
  apply Prod.ext
  · change (((toGram p).2.1 / (toGram p).2.2) * ((toGram p).2.1 / (toGram p).2.2) +
      (1 / (toGram p).2.2) * (1 / (toGram p).2.2)) / (1 / (toGram p).2.2) = (toGram p).1
    field_simp [hd.ne']
    nlinarith
  · apply Prod.ext
    · change (toGram p).2.1 / (toGram p).2.2 / (1 / (toGram p).2.2) = (toGram p).2.1
      field_simp [hd.ne']
    · change 1 / (1 / (toGram p).2.2) = (toGram p).2.2
      simp

theorem flatten_unflatten (p : sheet) : flatten (unflatten p) = p := by
  rw [flatten, gram_unflatten, fromGram_toGram]

theorem continuous_unflatten : Continuous unflatten := by
  have h : Continuous (fun p : sheet => toGram p) := continuous_toGram.comp continuous_subtype_val
  apply Continuous.upperHalfPlaneMk
  change Continuous (fun p : sheet => Complex.mk ((toGram p).2.1/(toGram p).2.2)
    (1/(toGram p).2.2))
  have hd (p : sheet) : (toGram p).2.2 ≠ 0 := (toGram_d_pos p.property).ne'
  have h₁ := h.snd.fst.div h.snd.snd hd
  have h₂ := (continuous_const : Continuous (fun _ : sheet => (1:ℝ))).div h.snd.snd hd
  have he : (fun p : sheet => Complex.mk ((toGram p).2.1/(toGram p).2.2) (1/(toGram p).2.2)) =
      fun p : sheet => (((toGram p).2.1/(toGram p).2.2 : ℝ) : ℂ) +
        (((1/(toGram p).2.2 : ℝ) : ℂ) * Complex.I) := by
    funext p
    apply Complex.ext <;> simp
  rw [he]
  exact (Complex.continuous_ofReal.comp h₁).add ((Complex.continuous_ofReal.comp h₂).mul continuous_const)

noncomputable def flattenHomeomorph : ℍ ≃ₜ sheet where
  toFun z := ⟨flatten z, flatten_sheet z⟩
  invFun := unflatten
  left_inv z := flatten_injective (flatten_unflatten ⟨flatten z, flatten_sheet z⟩)
  right_inv p := Subtype.ext (flatten_unflatten p)
  continuous_toFun := continuous_flatten.subtype_mk _
  continuous_invFun := continuous_unflatten

open scoped Matrix
open UpperHalfPlane

abbrev IntegralMatrix := GL (Fin 3) ℤ
abbrev RealMatrix := GL (Fin 2) ℝ

theorem intAction_one (p : Coordinates) : intAction (1 : Matrix (Fin 3) (Fin 3) ℤ) p = p := by
  simp [intAction, Fin.sum_univ_three, Matrix.one_apply, coord]

theorem intAction_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) (p : Coordinates) :
    intAction (A * B) p = intAction A (intAction B p) := by
  simp [intAction, coord, Fin.sum_univ_three, Matrix.mul_apply, Int.cast_add, Int.cast_mul]
  exact ⟨by ring, by ring, by ring⟩

noncomputable def rotationUnit : IntegralMatrix :=
  Matrix.GeneralLinearGroup.mk'' rotateMatrix (by rw [show rotateMatrix.det = 1 by decide]; exact isUnit_one)

noncomputable def swapUnit : IntegralMatrix :=
  Matrix.GeneralLinearGroup.mk'' swapMatrix (by rw [show swapMatrix.det = -1 by decide]; exact isUnit_one.neg)

noncomputable def thirdUnit : IntegralMatrix :=
  Matrix.GeneralLinearGroup.mk'' thirdReflectionMatrix
    (by rw [show thirdReflectionMatrix.det = -1 by decide]; exact isUnit_one.neg)

noncomputable def rotationLift : RealMatrix :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![Real.sqrt 3 / 2, -1 / 2; 1 / 2, Real.sqrt 3 / 2] (by
      simp [Matrix.det_fin_two]
      have h := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
      intro he
      nlinarith)

noncomputable def swapLift : RealMatrix :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![Real.sqrt 3 / 2, 1 / 2; 1 / 2, -Real.sqrt 3 / 2] (by
      simp [Matrix.det_fin_two]
      have h := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
      intro he
      nlinarith)

noncomputable def thirdLift : RealMatrix :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, Real.sqrt 2 + 1; Real.sqrt 2 - 1, 0] (by
    simp [Matrix.det_fin_two]
    have h := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
    constructor <;> intro he <;> nlinarith)

/- Pair integral Lorentz transformations with their real Möbius lifts. -/
def isRealized (B : IntegralMatrix × RealMatrix) : Prop :=
  (∀ p, Q (intAction B.1.val p) = Q p) ∧
    (∀ z : ℍ, flatten (B.2 • z) = intAction B.1.val (flatten z))

def pairedGroup : Subgroup (IntegralMatrix × RealMatrix) where
  carrier := {B | isRealized B}
  one_mem' := by simp [isRealized, intAction_one]
  mul_mem' := by
    intro B C hB hC
    change isRealized B at hB
    change isRealized C at hC
    constructor
    · intro p
      rw [Prod.fst_mul, Units.val_mul, intAction_mul, hB.1, hC.1]
    · intro z
      rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, intAction_mul, mul_smul, hB.2, hC.2]
  inv_mem' := by
    intro B hB
    change isRealized B at hB
    have hr (p : Coordinates) : intAction B.1.val (intAction (B.1⁻¹).val p) = p := by
      rw [← intAction_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, intAction_one]
    constructor
    · intro p
      change Q (intAction (B.1⁻¹).val p) = Q p
      rw [← hB.1, hr]
    · intro z
      have h := hB.2 (B.2⁻¹ • z)
      rw [smul_inv_smul] at h
      change flatten (B.2⁻¹ • z) = intAction (B.1⁻¹).val (flatten z)
      rw [h, ← intAction_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, intAction_one]

theorem paired_intertwine (B : pairedGroup) (z : ℍ) :
    flatten (B.val.2 • z) = intAction B.val.1.val (flatten z) := B.property.2 z

def reductionHom : IntegralMatrix →* GL (Fin 3) (ZMod 5) :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 5))

def positiveMatrices : Subgroup RealMatrix where
  carrier := {g | 0 < g.det.val}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change 0 < a.det.val at ha
    change 0 < b.det.val at hb
    simpa only [Set.mem_setOf_eq, map_mul, Units.val_mul] using mul_pos ha hb
  inv_mem' := by
    intro a ha
    change 0 < a.det.val at ha
    change 0 < (Matrix.GeneralLinearGroup.det a⁻¹).val
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

def pairedKernel : Subgroup pairedGroup :=
  (reductionHom.comp ((MonoidHom.fst IntegralMatrix RealMatrix).comp pairedGroup.subtype)).ker ⊓
    positiveMatrices.comap ((MonoidHom.snd IntegralMatrix RealMatrix).comp pairedGroup.subtype)

def arithmeticGroup : Subgroup IntegralMatrix :=
  pairedKernel.map ((MonoidHom.fst IntegralMatrix RealMatrix).comp pairedGroup.subtype)

theorem arithmetic_realization (A : arithmeticGroup) :
    ∃ g : RealMatrix, 0 < g.det.val ∧
      (∀ p, Q (intAction A.val.val p) = Q p) ∧
      ∀ z : ℍ, flatten (g • z) = intAction A.val.val (flatten z) := by
  obtain ⟨B, hB, hBA⟩ := A.property
  change B.val.1 = A.val at hBA
  have hR : isRealized B.val := B.property
  exact ⟨B.val.2, hB.2, hBA ▸ hR⟩

theorem arithmetic_congruence (A : arithmeticGroup) : reductionHom A.val = 1 := by
  obtain ⟨B, hB, hBA⟩ := A.property
  change B.val.1 = A.val at hBA
  exact hBA ▸ hB.1

noncomputable instance : MulAction arithmeticGroup ℍ where
  smul A z := (arithmetic_realization A).choose • z
  one_smul z := by
    apply flatten_injective
    exact ((arithmetic_realization 1).choose_spec.2.2 z).trans (intAction_one (flatten z))
  mul_smul A B z := by
    apply flatten_injective
    change flatten ((arithmetic_realization (A*B)).choose • z) =
      flatten ((arithmetic_realization A).choose • ((arithmetic_realization B).choose • z))
    rw [(arithmetic_realization (A*B)).choose_spec.2.2,
      (arithmetic_realization A).choose_spec.2.2,
      (arithmetic_realization B).choose_spec.2.2]
    exact intAction_mul _ _ _

theorem arithmetic_smul (A : arithmeticGroup) (z : ℍ) :
    flatten (A • z) = intAction A.val.val (flatten z) :=
  (arithmetic_realization A).choose_spec.2.2 z

theorem arithmetic_moebius (A : arithmeticGroup) :
    ∃ g : RealMatrix, 0 < g.det.val ∧ ∀ z : ℍ, A • z = g • z :=
  ⟨_, (arithmetic_realization A).choose_spec.1, fun _ => rfl⟩

instance : ContinuousConstSMul arithmeticGroup ℍ where
  continuous_const_smul A := by
    obtain ⟨g, _, hg⟩ := arithmetic_moebius A
    simpa only [hg] using (continuous_const_smul g : Continuous (fun z : ℍ => g • z))

theorem paired_to_arithmetic {B : pairedGroup} (hB : B ∈ pairedKernel) (z : ℍ) :
    (⟨B.val.1, B, hB, rfl⟩ : arithmeticGroup) • z = B.val.2 • z := by
  apply flatten_injective
  rw [arithmetic_smul, paired_intertwine]

theorem rotationLift_absdet : |rotationLift.det.val| = 1 := by
  change |(!![Real.sqrt 3 / 2, -1 / 2; 1 / 2, Real.sqrt 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ).det| = 1
  have h : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) - (-1 / 2) * (1 / 2) = 1 := by
    nlinarith [sqrt_three_sq]
  rw [Matrix.det_fin_two]
  change |Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) - (-1 / 2) * (1 / 2)| = 1
  rw [h]
  norm_num

theorem swapLift_absdet : |swapLift.det.val| = 1 := by
  change |(!![Real.sqrt 3 / 2, 1 / 2; 1 / 2, -Real.sqrt 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ).det| = 1
  have h : (Real.sqrt 3 / 2) * (-Real.sqrt 3 / 2) - (1 / 2) * (1 / 2) = -1 := by
    nlinarith [sqrt_three_sq]
  rw [Matrix.det_fin_two]
  change |Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2) - (1 / 2) * (1 / 2)| = 1
  rw [h]
  norm_num

theorem thirdLift_absdet : |thirdLift.det.val| = 1 := by
  change |(!![0, Real.sqrt 2 + 1; Real.sqrt 2 - 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det| = 1
  have h : -(Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = -1 := by nlinarith [sqrt_two_sq]
  rw [Matrix.det_fin_two]
  change |0 * 0 - (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1)| = _
  rw [zero_mul, zero_sub, ← neg_mul, h]
  norm_num

theorem sqrt_two_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sqrt_two_sq]
theorem sqrt_three_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, sqrt_three_sq]
theorem sqrt_two_four : Real.sqrt 2 ^ 4 = 4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sqrt_two_sq]; norm_num
theorem sqrt_three_four : Real.sqrt 3 ^ 4 = 9 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sqrt_three_sq]; norm_num

theorem fromGram_rotate (p : Coordinates) :
    fromGram (gramAction (Real.sqrt 3 / 2) (-1/2) (1/2) (Real.sqrt 3 / 2) p) =
      rotate (fromGram p) := by
  obtain ⟨a,b,d⟩ := p
  simp only [fromGram, gramAction, rotate, Prod.mk.injEq]
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring
  · ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring

theorem fromGram_swap (p : Coordinates) :
    fromGram (gramAction (Real.sqrt 3 / 2) (1/2) (1/2) (-Real.sqrt 3 / 2) p) =
      swap (fromGram p) := by
  obtain ⟨a,b,d⟩ := p
  simp only [fromGram, gramAction, swap, Prod.mk.injEq]
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring
  · ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring

theorem fromGram_third (p : Coordinates) :
    fromGram (gramAction 0 (Real.sqrt 2+1) (Real.sqrt 2-1) 0 p) =
      thirdReflection (fromGram p) := by
  obtain ⟨a,b,d⟩ := p
  simp only [fromGram, gramAction, thirdReflection, Prod.mk.injEq]
  constructor
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring
  constructor
  · field_simp [sqrt_three_nz]
    ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring
  · field_simp [sqrt_two_nz, sqrt_three_nz]
    ring_nf
    simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
    ring

theorem rotate_intertwine (z : ℍ) : flatten (rotationLift • z) = rotate (flatten z) := by
  unfold flatten
  rw [gram_smul, rotationLift_absdet, inv_one, one_smul]
  exact fromGram_rotate _

theorem swap_intertwine (z : ℍ) : flatten (swapLift • z) = swap (flatten z) := by
  unfold flatten
  rw [gram_smul, swapLift_absdet, inv_one, one_smul]
  exact fromGram_swap _

theorem third_intertwine (z : ℍ) :
    flatten (thirdLift • z) = thirdReflection (flatten z) := by
  unfold flatten
  rw [gram_smul, thirdLift_absdet, inv_one, one_smul]
  exact fromGram_third _

noncomputable def pairedRotation : pairedGroup :=
  ⟨(rotationUnit, rotationLift), by
    exact ⟨fun p => (congrArg Q (rotateMatrix_action p)).trans (Q_rotate p),
      fun z => (rotate_intertwine z).trans (rotateMatrix_action _).symm⟩⟩

noncomputable def pairedSwap : pairedGroup :=
  ⟨(swapUnit, swapLift), by
    exact ⟨fun p => (congrArg Q (swapMatrix_action p)).trans (Q_swap p),
      fun z => (swap_intertwine z).trans (swapMatrix_action _).symm⟩⟩

noncomputable def pairedThird : pairedGroup :=
  ⟨(thirdUnit, thirdLift), by
    exact ⟨fun p => (congrArg Q (thirdReflectionMatrix_action p)).trans (Q_thirdReflection p),
      fun z => (third_intertwine z).trans (thirdReflectionMatrix_action _).symm⟩⟩

theorem paired_reduction (z : ℍ) :
    ∃ B : pairedGroup, flatten (B.val.2 • z) ∈ reductionRegion := by
  let S := Set.range (fun B : pairedGroup => flatten (B.val.2 • z))
  have hS : S ⊆ sheet := by
    rintro _ ⟨B, rfl⟩
    exact flatten_sheet _
  have hr : ∀ p ∈ S, rotate p ∈ S := by
    rintro _ ⟨B, rfl⟩
    refine ⟨pairedRotation * B, ?_⟩
    change flatten ((rotationLift * B.val.2) • z) = rotate (flatten (B.val.2 • z))
    rw [mul_smul, rotate_intertwine]
  have hs : ∀ p ∈ S, swap p ∈ S := by
    rintro _ ⟨B, rfl⟩
    refine ⟨pairedSwap * B, ?_⟩
    change flatten ((swapLift * B.val.2) • z) = swap (flatten (B.val.2 • z))
    rw [mul_smul, swap_intertwine]
  have ht : ∀ p ∈ S, thirdReflection p ∈ S := by
    rintro _ ⟨B, rfl⟩
    refine ⟨pairedThird * B, ?_⟩
    change flatten ((thirdLift * B.val.2) • z) = thirdReflection (flatten (B.val.2 • z))
    rw [mul_smul, third_intertwine]
  have hz : flatten z ∈ S := ⟨1, by change flatten ((1 : RealMatrix) • z) = _; simp⟩
  obtain ⟨_, ⟨B, rfl⟩, hB⟩ := integer_orbit_reduction hS hr hs ht hz (by
    rintro _ ⟨B, rfl⟩
    exact ⟨B.val.1.val, B.property.1, (paired_intertwine B z).symm⟩)
  exact ⟨B, hB⟩

/- A finite set of translates of the reduction region covers the congruence quotient. -/
noncomputable def color (B : pairedGroup) : GL (Fin 3) (ZMod 5) × Bool :=
  (reductionHom B.val.1, decide (0 < B.val.2.det.val))

theorem same_color_kernel {A B : pairedGroup} (h : color A = color B) :
    A⁻¹ * B ∈ pairedKernel := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change reductionHom A.val.1 = reductionHom B.val.1 at h₁
  change decide (0 < A.val.2.det.val) = decide (0 < B.val.2.det.val) at h₂
  constructor
  · change reductionHom (A.val.1⁻¹ * B.val.1) = 1
    simp [← h₁]
  · change 0 < (Matrix.GeneralLinearGroup.det (A.val.2⁻¹ * B.val.2)).val
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    have hab : (0 < A.val.2.det.val) ↔ (0 < B.val.2.det.val) := by simpa using h₂
    by_cases ha : 0 < A.val.2.det.val
    · exact mul_pos (inv_pos.mpr ha) (hab.mp ha)
    · have hA := lt_of_le_of_ne (le_of_not_gt ha) A.val.2.det.ne_zero
      have hB := lt_of_le_of_ne (le_of_not_gt (fun hb => ha (hab.mpr hb))) B.val.2.det.ne_zero
      exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hA) hB

noncomputable def colorRep (c : Set.range color) : pairedGroup := c.property.choose

theorem colorRep_color (c : Set.range color) : color (colorRep c) = c := c.property.choose_spec

def halfRegion : Set ℍ := flatten ⁻¹' reductionRegion

theorem isCompact_halfRegion : IsCompact halfRegion := by
  exact (isClosed_sheet.isClosedEmbedding_subtypeVal.comp
    flattenHomeomorph.isClosedEmbedding).isCompact_preimage isCompact_reductionRegion

noncomputable def expandedRegion : Set ℍ :=
  ⋃ c : Set.range color, (fun z : ℍ => (colorRep c).val.2⁻¹ • z) '' halfRegion

theorem isCompact_expandedRegion : IsCompact expandedRegion := by
  unfold expandedRegion
  exact isCompact_iUnion (fun c => isCompact_halfRegion.image (continuous_const_smul _))

theorem arithmetic_reduction (z : ℍ) :
    ∃ A : arithmeticGroup, A • z ∈ expandedRegion := by
  obtain ⟨B, hB⟩ := paired_reduction z
  let c : Set.range color := ⟨color B, B, rfl⟩
  let D := (colorRep c)⁻¹ * B
  have hD : D ∈ pairedKernel := same_color_kernel (colorRep_color c)
  refine ⟨⟨D.val.1, D, hD, rfl⟩, ?_⟩
  rw [paired_to_arithmetic hD]
  exact Set.mem_iUnion.mpr ⟨c, B.val.2 • z, hB, (mul_smul _ _ _).symm⟩

open Filter Function Topology

def polarBound (p : Coordinates) : ℝ :=
  ∑ i : Fin 3, twicePolar p (basisPoint i) ^ 2

theorem continuous_polarBound : Continuous polarBound := by
  unfold polarBound twicePolar
  fun_prop

theorem finite_uniform_moves {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {A : arithmeticGroup | ((A • ·) '' K ∩ L).Nonempty}.Finite := by
  obtain ⟨C, hC⟩ := (hK.image (continuous_polarBound.comp continuous_flatten)).bddAbove
  obtain ⟨T, hT⟩ := (hL.image (continuous_snd.snd.comp continuous_flatten)).bddAbove
  let R := 2 + 5 * (1 + C) * T ^ 2
  let N : ℤ := ⌈R + 1⌉
  have hinj : Function.Injective (fun A : arithmeticGroup => A.val.val) :=
    Units.val_injective.comp Subtype.val_injective
  apply ((finite_integer_matrices N).preimage hinj.injOn).subset
  rintro A ⟨_, ⟨z, hz, rfl⟩, hw⟩
  let p := flatten z
  let q := flatten (A • z)
  have hQA := (arithmetic_realization A).choose_spec.2.1
  have hqp : intAction A.val.val p = q := (arithmetic_smul A z).symm
  have hq := flatten_sheet (A • z)
  have ht : q.2.2 ≤ T := hT ⟨_, hw, rfl⟩
  have hc : polarBound p ≤ C := hC ⟨_, hz, rfl⟩
  have hT₂ : q.2.2 ^ 2 ≤ T ^ 2 := by
    have hp : 0 < q.2.2 := hq.2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ T + q.2.2)]
  intro j i
  have hQb : Q (intAction A.val.val (basisPoint i)) ≤ 1 := by
    rw [hQA]
    fin_cases i <;> norm_num [basisPoint, Q]
  have h := orbit_column_bound hq hQb
  have hpolar := intAction_polar A.val.val hQA p (basisPoint i)
  rw [hqp] at hpolar
  change _ ≤ 2 + 5 * (1 + twicePolar q (intAction A.val.val (basisPoint i)) ^ 2) * q.2.2 ^ 2 at h
  rw [hpolar] at h
  have hBC : twicePolar p (basisPoint i) ^ 2 ≤ C :=
    (Finset.single_le_sum (f := fun k => twicePolar p (basisPoint k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hc
  have hm := mul_le_mul (by linarith : 5 * (1 + twicePolar p (basisPoint i) ^ 2) ≤ 5 * (1 + C)) hT₂
    (sq_nonneg q.2.2) (by linarith [sq_nonneg (twicePolar p (basisPoint i))])
  have hz' : (coord (intAction A.val.val (basisPoint i)) j) ^ 2 ≤ R := by
    generalize intAction A.val.val (basisPoint i) = v at h ⊢
    dsimp [R]
    fin_cases j <;> simp [coord] <;>
      nlinarith only [h, hm, sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  rw [intAction_column] at hz'
  have hceil : R + 1 ≤ (N : ℝ) := Int.le_ceil _
  have hl : -(N : ℝ) ≤ (A.val.val j i : ℝ) := by
    nlinarith only [hz', hceil, sq_nonneg ((A.val.val j i : ℝ) + 1)]
  have hu : (A.val.val j i : ℝ) ≤ (N : ℝ) := by
    nlinarith only [hz', hceil, sq_nonneg ((A.val.val j i : ℝ) - 1)]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

instance : ProperlyDiscontinuousSMul arithmeticGroup ℍ :=
  ⟨finite_uniform_moves⟩

def sampleZero : Coordinates := (0,0,1)
noncomputable def sampleX : Coordinates := (2,0,Real.sqrt 3)
noncomputable def sampleY : Coordinates := (0,2,Real.sqrt 3)

theorem sampleZero_mem : sampleZero ∈ sheet := by norm_num [sampleZero, sheet, Q]
theorem sampleX_mem : sampleX ∈ sheet := by
  change Q sampleX = -2 ∧ 0 < Real.sqrt 3
  norm_num [Q, sampleX, sqrt_three_sq, Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)]
theorem sampleY_mem : sampleY ∈ sheet := by
  change Q sampleY = -2 ∧ 0 < Real.sqrt 3
  norm_num [Q, sampleY, sqrt_three_sq, Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)]

theorem intAction_eq_of_samples {A B : Matrix (Fin 3) (Fin 3) ℤ}
    (h₀ : intAction A sampleZero = intAction B sampleZero)
    (hₓ : intAction A sampleX = intAction B sampleX)
    (hᵧ : intAction A sampleY = intAction B sampleY) : A = B := by
  ext j i
  have hh (p : Coordinates) (h : intAction A p = intAction B p) :
      ∑ k, (A j k : ℝ) * coord p k = ∑ k, (B j k : ℝ) * coord p k := by
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg (fun v : Coordinates => v.2.1) h
    · exact congrArg (fun v : Coordinates => v.2.2) h
  have a := hh sampleZero h₀
  have b := hh sampleX hₓ
  have c := hh sampleY hᵧ
  simp [sampleZero, sampleX, sampleY, coord, Fin.sum_univ_three] at a b c
  rw [a] at b c
  fin_cases i
  · exact_mod_cast (by linarith : (A j 0 : ℝ) = (B j 0 : ℝ))
  · exact_mod_cast (by linarith : (A j 1 : ℝ) = (B j 1 : ℝ))
  · exact a

noncomputable def sampleTrace (f : Coordinates → Coordinates) : ℝ :=
  ((f sampleX).1 - Real.sqrt 3 * (f sampleZero).1)/2 +
  ((f sampleY).2.1 - Real.sqrt 3 * (f sampleZero).2.1)/2 + (f sampleZero).2.2

theorem sampleTrace_intAction (A : Matrix (Fin 3) (Fin 3) ℤ) :
    sampleTrace (intAction A) = (A.trace : ℝ) := by
  simp [sampleTrace, intAction, coord, sampleZero, sampleX, sampleY,
    Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

noncomputable def realAction (a b c d δ : ℝ) (p : Coordinates) : Coordinates :=
  fromGram (δ⁻¹ • gramAction a b c d (toGram p))

theorem sampleTrace_realAction (a b c d δ : ℝ) :
    sampleTrace (realAction a b c d δ) = δ⁻¹ * (a^2 + (a*d+b*c) + d^2) := by
  simp only [sampleTrace, realAction, fromGram, gramAction, toGram, sampleZero, sampleX,
    sampleY, Prod.smul_mk, smul_eq_mul]
  field_simp [sqrt_two_nz, sqrt_three_nz]
  ring_nf
  simp only [sqrt_two_sq, sqrt_three_sq, sqrt_two_cube, sqrt_three_cube, sqrt_two_four, sqrt_three_four]
  ring

theorem realAction_flatten (g : RealMatrix) (z : ℍ) :
    realAction (g 0 0) (g 0 1) (g 1 0) (g 1 1) |g.det.val| (flatten z) =
      flatten (g • z) := by
  simp only [realAction, flatten, toGram_fromGram, gram_smul]

theorem trace_realization (A : arithmeticGroup) (g : RealMatrix)
    (hg : ∀ z : ℍ, flatten (g • z) = intAction A.val.val (flatten z)) :
    (A.val.val.trace : ℝ) = |g.det.val|⁻¹ * (g 0 0 ^ 2 +
      (g 0 0 * g 1 1 + g 0 1 * g 1 0) + g 1 1 ^ 2) := by
  have he (p : Coordinates) (hp : p ∈ sheet) :
      intAction A.val.val p = realAction (g 0 0) (g 0 1) (g 1 0) (g 1 1) |g.det.val| p := by
    let z := unflatten ⟨p, hp⟩
    have hz : flatten z = p := flatten_unflatten ⟨p, hp⟩
    rw [← hz, realAction_flatten, hg]
  rw [← sampleTrace_intAction, ← sampleTrace_realAction]
  simp only [sampleTrace, he sampleZero sampleZero_mem, he sampleX sampleX_mem,
    he sampleY sampleY_mem]

theorem trace_congruent (A : arithmeticGroup) : ((A.val.val.trace : ℤ) : ZMod 5) = 3 := by
  have h := congrArg (fun M : GL (Fin 3) (ZMod 5) => M.val.trace) (arithmetic_congruence A)
  simp [reductionHom, Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h ⊢
  exact h

/- A point stabilizer has trace between −1 and 3. Congruence forces its trace to be 3. -/
theorem moebius_fixed_equations (g : RealMatrix) (hg : 0 < g.det.val)
    (z : ℍ) (hz : g • z = z) :
    g 0 0 - g 1 1 = 2 * g 1 0 * z.re ∧
      g 0 1 = -g 1 0 * (z.re^2 + z.im^2) := by
  have he := congrArg UpperHalfPlane.coe hz
  rw [UpperHalfPlane.coe_smul_of_det_pos hg, div_eq_iff (UpperHalfPlane.denom_ne_zero g z)] at he
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom] at he
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.add_re, Complex.mul_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    mul_zero, zero_mul, zero_add, add_zero, sub_zero] at hi hr
  have h₁ : g 0 0 - g 1 1 = 2 * g 1 0 * z.re := by
    apply (sub_eq_zero.mp ?_)
    apply (mul_eq_zero.mp (show (g 0 0 - g 1 1 - 2 * g 1 0 * z.re) * z.im = 0 by
      linear_combination hi)).resolve_right z.im_ne_zero
  refine ⟨h₁, ?_⟩
  linear_combination hr - z.re * h₁

theorem arithmetic_free (A : arithmeticGroup) (z : ℍ) (hz : A • z = z) : A = 1 := by
  let g := (arithmetic_realization A).choose
  have hg : 0 < g.det.val := (arithmetic_realization A).choose_spec.1
  have he : ∀ w : ℍ, flatten (g • w) = intAction A.val.val (flatten w) :=
    (arithmetic_realization A).choose_spec.2.2
  have hz' : g • z = z := hz
  obtain ⟨h₁, h₂⟩ := moebius_fixed_equations g hg z hz'
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let δ := g.det.val
  let t := A.val.val.trace
  change a - d = 2*c*z.re at h₁
  change b = -c*(z.re^2+z.im^2) at h₂
  have hδ : δ = a*d-b*c := Matrix.det_fin_two _
  have hp : 0 < δ := hg
  have ht := trace_realization A g he
  change (t : ℝ) = |δ|⁻¹ * (a^2+(a*d+b*c)+d^2) at ht
  rw [abs_of_pos hp] at ht
  have htrace : (t : ℝ) * δ = a^2+(a*d+b*c)+d^2 := by
    rw [ht]
    field_simp [hp.ne']
  have hp₁ : ((t : ℝ) + 1) * δ = (a+d)^2 := by
    linear_combination htrace + hδ
  have hdisc : (a-d)^2 + 4*b*c = -4 * (c * z.im)^2 := by
    rw [h₁, h₂]
    ring
  have hp₂ : ((t : ℝ) - 3) * δ = -4 * (c * z.im)^2 := by
    linear_combination htrace - 3*hδ + hdisc
  have hl' : (-1 : ℝ) ≤ t := by
    by_contra! h
    nlinarith only [mul_neg_of_neg_of_pos (show (t : ℝ)+1 < 0 by linarith) hp, hp₁, sq_nonneg (a+d)]
  have hu' : (t : ℝ) ≤ 3 := by
    by_contra! h
    nlinarith only [mul_pos (show 0 < (t : ℝ)-3 by linarith) hp, hp₂, sq_nonneg (c*z.im)]
  have hl : -1 ≤ t := by exact_mod_cast hl'
  have hu : t ≤ 3 := by exact_mod_cast hu'
  have hC : (t : ZMod 5) = ((3 : ℤ) : ZMod 5) := trace_congruent A
  have hmod := (ZMod.intCast_eq_intCast_iff_dvd_sub t 3 5).mp hC
  have ht₃ : t = 3 := by
    change (5 : ℤ) ∣ 3-t at hmod
    omega
  have ht' : (t : ℝ) = 3 := by exact_mod_cast ht₃
  rw [ht', sub_self, zero_mul] at hp₂
  have hc : c = 0 := by
    have hcz : c * z.im = 0 := by nlinarith
    exact (mul_eq_zero.mp hcz).resolve_right z.im_ne_zero
  have had : a = d := by simpa [hc, sub_eq_zero] using h₁
  have hb : b = 0 := by simp [h₂, hc]
  have hd : d ≠ 0 := by
    intro H
    simp [H, hb, hc] at hδ
    exact hp.ne' hδ
  have hfix (w : ℍ) : g • w = w := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hg]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom]
    change ((a : ℂ) * (w : ℂ) + (b : ℂ)) / ((c : ℂ) * (w : ℂ) + (d : ℂ)) = _
    simp [had, hb, hc, hd]
  have hs (p : Coordinates) (hp : p ∈ sheet) :
      intAction A.val.val p = intAction (1 : Matrix (Fin 3) (Fin 3) ℤ) p := by
    let w := unflatten ⟨p,hp⟩
    have hw : flatten w = p := flatten_unflatten ⟨p,hp⟩
    rw [intAction_one, ← hw, ← he, hfix]
  apply Subtype.ext
  apply Units.ext
  exact intAction_eq_of_samples (hs _ sampleZero_mem) (hs _ sampleX_mem) (hs _ sampleY_mem)

instance : IsCancelSMul arithmeticGroup ℍ :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr arithmetic_free

open Topology

/- The quotient charts use local sections of the covering map. -/
abbrev CurveBase := Quotient (MulAction.orbitRel arithmeticGroup ℍ)

universe v

abbrev CurveQuotient := ULift.{v} CurveBase

theorem curveBase_t2 : T2Space CurveBase := by
  letI : TopologicalSpace arithmeticGroup := ⊥
  letI : DiscreteTopology arithmeticGroup := ⟨rfl⟩
  letI : ProperSMul arithmeticGroup ℍ :=
    properlyDiscontinuousSMul_iff_properSMul.mp inferInstance
  infer_instance

theorem curveQuotient_t2 : T2Space CurveQuotient.{v} := by
  letI : T2Space CurveBase := curveBase_t2
  infer_instance

theorem curveQuotient_secondCountable : SecondCountableTopology CurveQuotient.{v} := by
  letI : SecondCountableTopology CurveBase := ContinuousConstSMul.secondCountableTopology
  exact Homeomorph.ulift.isEmbedding.secondCountableTopology

theorem curveQuotient_connected : ConnectedSpace CurveQuotient.{v} :=
  (Homeomorph.ulift : CurveQuotient.{v} ≃ₜ CurveBase).connectedSpace_iff.2 inferInstance

noncomputable def curveProjection (z : ℍ) : CurveQuotient.{v} := ⟨Quotient.mk _ z⟩

theorem curveProjection_cover :
    IsQuotientCoveringMap (curveProjection : ℍ → CurveQuotient.{v}) arithmeticGroup :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.homeomorph_comp
    Homeomorph.ulift.symm

theorem curveQuotient_compact : CompactSpace CurveQuotient.{v} := by
  refine ⟨?_⟩
  have h : curveProjection '' expandedRegion = (univ : Set CurveQuotient.{v}) := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z, rfl⟩ := curveProjection_cover.surjective x
    obtain ⟨A, hA⟩ := arithmetic_reduction z
    exact ⟨A • z, hA, curveProjection_cover.map_smul A⟩
  rw [← h]
  exact isCompact_expandedRegion.image curveProjection_cover.continuous

noncomputable def curveLift (x : CurveQuotient.{v}) : ℍ :=
  (curveProjection_cover.surjective x).choose

theorem curveLift_proj (x : CurveQuotient.{v}) : curveProjection (curveLift x) = x :=
  (curveProjection_cover.surjective x).choose_spec

noncomputable def localProjection (x : CurveQuotient.{v}) :
    OpenPartialHomeomorph ℍ CurveQuotient.{v} :=
  (curveProjection_cover.isCoveringMap.isLocalHomeomorph (curveLift x)).choose

theorem localProjection_mem (x : CurveQuotient.{v}) :
    curveLift x ∈ (localProjection x).source :=
  (curveProjection_cover.isCoveringMap.isLocalHomeomorph (curveLift x)).choose_spec.1

theorem localProjection_apply (x : CurveQuotient.{v}) (z : ℍ) :
    localProjection x z = curveProjection z :=
  congrFun (curveProjection_cover.isCoveringMap.isLocalHomeomorph (curveLift x)).choose_spec.2.symm z

noncomputable def halfPlaneChart : OpenPartialHomeomorph ℍ ℂ :=
  UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph UpperHalfPlane.coe

theorem halfPlaneChart_apply (z : ℍ) : halfPlaneChart z = (z : ℂ) :=
  congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply
    UpperHalfPlane.coe UpperHalfPlane.isOpenEmbedding_coe) z

theorem halfPlaneChart_source (z : ℍ) : z ∈ halfPlaneChart.source := by
  simp [halfPlaneChart]

noncomputable def quotientChart (x : CurveQuotient.{v}) :
    OpenPartialHomeomorph CurveQuotient.{v} ℂ :=
  (localProjection x).symm.trans halfPlaneChart

theorem quotientChart_source (x p : CurveQuotient.{v}) :
    p ∈ (quotientChart x).source ↔ p ∈ (localProjection x).target := by
  change (p ∈ (localProjection x).target ∧
    (localProjection x).symm p ∈ halfPlaneChart.source) ↔ _
  exact and_iff_left (halfPlaneChart_source _)

theorem quotientChart_apply (x p : CurveQuotient.{v}) :
    quotientChart x p = ((localProjection x).symm p : ℂ) :=
  halfPlaneChart_apply _

theorem quotientChart_symm (x : CurveQuotient.{v}) (z : ℍ) :
    (quotientChart x).symm (z : ℂ) = curveProjection z := by
  change localProjection x (halfPlaneChart.symm (z : ℂ)) = _
  rw [← halfPlaneChart_apply z, halfPlaneChart.left_inv (halfPlaneChart_source z),
    localProjection_apply]

noncomputable def quotientCharts : ChartedSpace ℂ CurveQuotient.{v} where
  atlas := Set.range quotientChart
  chartAt := quotientChart
  mem_chart_source x := by
    apply (quotientChart_source x x).2
    have h := (localProjection x).map_source (localProjection_mem x)
    rw [localProjection_apply, curveLift_proj] at h
    exact h
  chart_mem_atlas x := ⟨x, rfl⟩

theorem quotientChart_target (x : CurveQuotient.{v}) (z : ℂ)
    (hz : z ∈ (quotientChart x).target) : 0 < z.im := by
  have he := (quotientChart x).right_inv hz
  rw [quotientChart_apply] at he
  rw [← he]
  exact (UpperHalfPlane.im_pos _)

theorem moebius_analytic (g : RealMatrix) (z : ℍ) :
    AnalyticAt ℂ (fun w => UpperHalfPlane.num g w / UpperHalfPlane.denom g w) (z : ℂ) := by
  unfold UpperHalfPlane.num UpperHalfPlane.denom
  apply AnalyticAt.div
  · exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  · exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  · exact UpperHalfPlane.denom_ne_zero g z

theorem moebius_hasDeriv (g : RealMatrix) (z : ℍ) :
    HasDerivAt (fun w => UpperHalfPlane.num g w / UpperHalfPlane.denom g w)
      ((g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2) (z : ℂ) := by
  have hn : HasDerivAt (UpperHalfPlane.num g) (g 0 0 : ℂ) (z : ℂ) := by
    change HasDerivAt (fun w : ℂ => (g 0 0 : ℂ) * w + (g 0 1 : ℂ)) (g 0 0 : ℂ) (z : ℂ)
    rw [hasDerivAt_add_const_iff]
    exact hasDerivAt_const_mul _
  have hd : HasDerivAt (UpperHalfPlane.denom g) (g 1 0 : ℂ) (z : ℂ) := by
    change HasDerivAt (fun w : ℂ => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)) (g 1 0 : ℂ) (z : ℂ)
    rw [hasDerivAt_add_const_iff]
    exact hasDerivAt_const_mul _
  have he : (g 0 0 : ℂ) * UpperHalfPlane.denom g z - UpperHalfPlane.num g z * (g 1 0 : ℂ) =
      (g.det.val : ℂ) := by
    change _ = ((g.val.det : ℝ) : ℂ)
    rw [Matrix.det_fin_two]
    push_cast
    unfold UpperHalfPlane.num UpperHalfPlane.denom
    ring
  simpa only [he] using hn.fun_div hd (UpperHalfPlane.denom_ne_zero g z)

theorem moebius_metric (g : RealMatrix) (hg : 0 < g.det.val) (z : ℍ) :
    Complex.normSq (deriv (fun w => UpperHalfPlane.num g w / UpperHalfPlane.denom g w) (z : ℂ)) *
      (((g • z).im)^2)⁻¹ = (z.im^2)⁻¹ := by
  rw [(moebius_hasDeriv g z).deriv, Complex.normSq_div, map_pow, Complex.normSq_ofReal,
    UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg]
  have hn := UpperHalfPlane.normSq_denom_ne_zero g z.im_ne_zero
  field_simp [hn, hg.ne', z.im_ne_zero]
  <;> ring

theorem quotientChart_transition (x y p : CurveQuotient.{v})
    (hx : p ∈ (quotientChart x).source) (hy : p ∈ (quotientChart y).source) :
    let z := quotientChart x p
    let F := (quotientChart y) ∘ (quotientChart x).symm
    AnalyticAt ℂ F z ∧
      Complex.normSq (deriv F z) * (((quotientChart y p).im)^2)⁻¹ = (z.im^2)⁻¹ := by
  let zx := (localProjection x).symm p
  let zy := (localProjection y).symm p
  have hys : zy ∈ (localProjection y).source :=
    (localProjection y).map_target ((quotientChart_source y p).mp hy)
  have hpx : curveProjection zx = p :=
    (localProjection_apply x zx).symm.trans
      ((localProjection x).right_inv ((quotientChart_source x p).mp hx))
  have hpy : curveProjection zy = p :=
    (localProjection_apply y zy).symm.trans
      ((localProjection y).right_inv ((quotientChart_source y p).mp hy))
  obtain ⟨A, hA⟩ := curveProjection_cover.apply_eq_iff_mem_orbit.mp (hpy.trans hpx.symm)
  obtain ⟨g, hg, hAg⟩ := arithmetic_moebius A
  have hgz : g • zx = zy := (hAg zx).symm.trans hA
  let F := (quotientChart y) ∘ (quotientChart x).symm
  let Mob := fun w : ℂ => UpperHalfPlane.num g w / UpperHalfPlane.denom g w
  have hF : F =ᶠ[𝓝 (zx : ℂ)] Mob := by
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq zx]
    change ∀ᶠ w : ℍ in 𝓝 zx, F (w : ℂ) = Mob (w : ℂ)
    have hn : ∀ᶠ w : ℍ in 𝓝 zx, A • w ∈ (localProjection y).source :=
      (continuous_const_smul A).continuousAt.eventually
        ((localProjection y).open_source.eventually_mem (hA.symm ▸ hys))
    filter_upwards [hn] with w hw
    change quotientChart y ((quotientChart x).symm (w : ℂ)) = _
    rw [quotientChart_symm, ← curveProjection_cover.map_smul A (e := w),
      ← localProjection_apply y, quotientChart_apply, (localProjection y).left_inv hw,
      hAg w, UpperHalfPlane.coe_smul_of_det_pos hg]
  change AnalyticAt ℂ F (quotientChart x p) ∧ _
  rw [quotientChart_apply x p, quotientChart_apply y p]
  change AnalyticAt ℂ F (zx : ℂ) ∧
    Complex.normSq (deriv F (zx : ℂ)) * (zy.im^2)⁻¹ = (zx.im^2)⁻¹
  exact ⟨(moebius_analytic g zx).congr hF.symm, by rw [hF.deriv_eq, ← hgz]; exact moebius_metric g hg zx⟩

end HyperbolicCompactCurve

open Set Function Filter Manifold Complex Metric
open scoped Topology BigOperators ComplexConjugate
open OMA.S_mo_318799

private theorem conjugate_sum_derivatives {ι : Type*} [Fintype ι]
    (a b : ι → ℂ → ℂ) (z : ℂ)
    (ha : ∀ i, DifferentiableAt ℂ (a i) z) (hb : ∀ i, DifferentiableAt ℂ (b i) z)
    (h : (fun t => ∑ i, a i t * conj (b i t)) =ᶠ[𝓝 z] 0) :
    (∑ i, deriv (a i) z * conj (b i z)) = 0 ∧
      (∑ i, a i z * conj (deriv (b i) z)) = 0 := by
  let A := ∑ i, deriv (a i) z * conj (b i z)
  let B := ∑ i, a i z * conj (deriv (b i) z)
  have hdiff := HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    ((ha i).hasDerivAt.hasFDerivAt.restrictScalars ℝ).mul
      (Complex.conjCLE.hasFDerivAt.comp z
        ((hb i).hasDerivAt.hasFDerivAt.restrictScalars ℝ))
  have heq := (hdiff.congr_of_eventuallyEq h.symm).fderiv.symm
  have hval (v : ℂ) : v * A + conj v * B = 0 := by
    have hv := DFunLike.congr_fun heq v
    simp only [fderiv_zero, Pi.zero_apply, Function.comp_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.conjCLE_apply,
      map_mul] at hv
    dsimp only [A, B]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← hv]
    apply Finset.sum_congr rfl
    intro i _
    change _ = a i z * Complex.conjCLE (v * deriv (b i) z) +
      conj (b i z) * (v * deriv (a i) z)
    rw [Complex.conjCLE_apply, map_mul]
    ring
  have h₁ : A + B = 0 := by simpa using hval 1
  have hI : I * A - I * B = 0 := by simpa [sub_eq_add_neg] using hval I
  have h₂ : A - B = 0 := by
    apply (mul_eq_zero.mp (show I * (A - B) = 0 by rw [mul_sub, hI])).resolve_left
    exact Complex.I_ne_zero
  exact ⟨by dsimp only [A] at *; linear_combination (h₁ + h₂) / 2,
    by dsimp only [B] at *; linear_combination (h₁ - h₂) / 2⟩

private theorem conjugate_sum_mixed {ι : Type*} [Fintype ι]
    (a b : ι → ℂ → ℂ) {s : Set ℂ} (hs : IsOpen s) {z : ℂ} (hz : z ∈ s)
    (ha : ∀ i, AnalyticOnNhd ℂ (a i) s) (hb : ∀ i, AnalyticOnNhd ℂ (b i) s)
    (h : ∀ t ∈ s, (∑ i, a i t * conj (b i t)) = 0) :
    (∑ i, deriv (a i) z * conj (deriv (b i) z)) = 0 := by
  refine (conjugate_sum_derivatives (fun i => deriv (a i)) b z
    (fun i => (ha i z hz).deriv.differentiableAt)
    (fun i => (hb i z hz).differentiableAt) ?_).2
  filter_upwards [hs.eventually_mem hz] with t ht
  apply (conjugate_sum_derivatives a b t
    (fun i => (ha i t ht).differentiableAt) (fun i => (hb i t ht).differentiableAt) ?_).1
  filter_upwards [hs.eventually_mem ht] with w hw using h w hw

private theorem cauchy_bound_inner {g : ℂ → Model} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ g (ball 0 (2 * r)))
    (hM : ∀ z ∈ ball 0 (2 * r), ‖g z‖ ≤ M) :
    ∀ z ∈ ball 0 r, ‖deriv g z‖ ≤ M / r := by
  intro z hz
  have hsub : closedBall z r ⊆ ball 0 (2 * r) := by
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle w z 0]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · refine ⟨hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball _ hr.ne']
    exact hd.continuousOn.mono hsub
  · exact fun w hw => hM w (hsub (sphere_subset_closedBall hw))

private theorem difference_quotient_error {g : ℂ → Model} {r M : ℝ}
    (hr : 0 < r) (hM₀ : 0 ≤ M) (hd : DifferentiableOn ℂ g (ball 0 (2 * (2 * r))))
    (hM : ∀ z ∈ ball 0 (2 * (2 * r)), ‖g z‖ ≤ M)
    {h : ℂ} (hh : h ≠ 0) (hsmall : ‖h‖ < r) :
    ‖h⁻¹ • (g h - g 0) - deriv g 0‖ ≤ (M / (2 * r) / r) * ‖h‖ := by
  have hd' : DifferentiableOn ℂ (deriv g) (ball 0 (2 * (2 * r))) := hd.deriv isOpen_ball
  have hderiv := cauchy_bound_inner (by positivity : 0 < 2 * r) hd hM
  have hderiv₂ := cauchy_bound_inner hr
    (hd'.mono (ball_subset_ball (by linarith))) hderiv
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  let B := M / (2 * r) / r
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfirst (z : ℂ) (hz : z ∈ ball 0 r) : ‖deriv g z - deriv g 0‖ ≤ B * ‖z‖ := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun (x : ℂ) hx => (hd' x (ball_subset_ball (by linarith) hx)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx)))
      hderiv₂ (convex_ball 0 r) h0 hz
    simpa [B] using h
  let R := g - fun z : ℂ => z • deriv g 0
  have hR (z : ℂ) (hz : z ∈ ball 0 r) :
      HasDerivAt R (deriv g z - deriv g 0) z := by
    have hzg : z ∈ ball 0 (2 * (2 * r)) := ball_subset_ball (by linarith) hz
    simpa [R] using ((hd z hzg).differentiableAt (isOpen_ball.mem_nhds hzg)).hasDerivAt.sub
      ((hasDerivAt_id z).smul_const (deriv g 0))
  have hsub : closedBall (0 : ℂ) ‖h‖ ⊆ ball 0 r := by
    intro x hx
    rw [mem_closedBall] at hx
    exact lt_of_le_of_lt hx hsmall
  have hsec := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := closedBall (0 : ℂ) ‖h‖)
    (fun x hx => (hR x (hsub hx)).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => by
      rw [ContinuousLinearMap.norm_toSpanSingleton]
      exact (hfirst x (hsub hx)).trans (mul_le_mul_of_nonneg_left
        (by simpa [mem_closedBall, dist_zero_right] using hx) hB))
    (convex_closedBall 0 ‖h‖) (mem_closedBall_self (norm_nonneg h))
    (show h ∈ closedBall 0 ‖h‖ by simp [mem_closedBall, dist_zero_right])
  have heq : h⁻¹ • (g h - g 0) - deriv g 0 = h⁻¹ • (R h - R 0) := by
    simp only [R, Pi.sub_apply, zero_smul, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul]
    abel
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  rw [heq, norm_smul, norm_inv]
  calc
    ‖h‖⁻¹ * ‖R h - R 0‖ ≤ ‖h‖⁻¹ * ((B * ‖h‖) * ‖h‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using hsec
    _ = _ := by dsimp [B]; field_simp

private theorem analytic_line_fderiv (F : Model → Model) {s : Set Model} (hs : IsOpen s)
    (hF : ∀ z ∈ s, DifferentiableAt ℂ F z) (u v : Model) :
    AnalyticOnNhd ℂ (fun t : ℂ => fderiv ℂ F (t • u) v) ((fun t : ℂ => t • u) ⁻¹' s) := by
  intro t ht
  change t • u ∈ s at ht
  let M := ‖F (t • u)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hnear := (hs.eventually_mem ht).and
    ((hF _ ht).continuousAt.norm.eventually_lt (g := fun _ => M) continuousAt_const
      (by dsimp [M]; linarith))
  obtain ⟨δ, hδ, hlocal⟩ := eventually_nhds_iff_ball.mp hnear
  let r := δ / (4 * (‖u‖ + ‖v‖ + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : 4 * r * (‖u‖ + ‖v‖ + 1) = δ := by
    dsimp [r]
    have : 0 < ‖u‖ + ‖v‖ + 1 := by positivity
    field_simp
  have hbox {q w : ℂ} (hq : q ∈ ball t r) (hw : ‖w‖ < 2 * (2 * r)) :
      q • u + w • v ∈ s ∧ ‖F (q • u + w • v)‖ < M := by
    apply hlocal
    rw [mem_ball, dist_eq_norm]
    have heq : q • u + w • v - t • u = (q - t) • u + w • v := by
      rw [sub_smul]
      abel
    rw [heq]
    have hq' : ‖q - t‖ < r := by simpa [mem_ball, dist_eq_norm] using hq
    calc
      ‖(q - t) • u + w • v‖ ≤ ‖q - t‖ * ‖u‖ + ‖w‖ * ‖v‖ := by
        simpa only [norm_smul] using norm_add_le ((q - t) • u) (w • v)
      _ ≤ (4 * r) * ‖u‖ + (4 * r) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
      _ < δ := by nlinarith [hrδ]
  let g (q w : ℂ) := F (q • u + w • v)
  have hGD (q : ℂ) (hq : q ∈ ball t r) :
      DifferentiableOn ℂ (g q) (ball 0 (2 * (2 * r))) := by
    intro z hz
    have hzs := (hbox hq (by simpa [mem_ball, dist_zero_right] using hz)).1
    exact ((hF _ hzs).comp z (by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ => q • u + w • v) z)).differentiableWithinAt
  have hGB (q : ℂ) (hq : q ∈ ball t r) :
      ∀ z ∈ ball 0 (2 * (2 * r)), ‖g q z‖ ≤ M := fun z hz =>
    (hbox hq (by simpa [mem_ball, dist_zero_right] using hz)).2.le
  have hzeroLess : ‖(0 : ℂ)‖ < 2 * (2 * r) := by simp; positivity
  have hG0 (q : ℂ) (hq : q ∈ ball t r) : deriv (g q) 0 = fderiv ℂ F (q • u) v := by
    have hh := (hF _ (hbox hq hzeroLess).1).hasFDerivAt
    simp only [zero_smul, add_zero] at hh
    have hlin : HasDerivAt (fun w : ℂ => q • u + w • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (q • u)
    have hh' : HasFDerivAt F (fderiv ℂ F (q • u)) (q • u + (0 : ℂ) • v) := by
      simpa using hh
    have he := (hh'.comp (0 : ℂ) hlin.hasFDerivAt).hasDerivAt.deriv
    simpa [g, Function.comp_def] using he
  let A (h : ℂ) := h⁻¹ • ((fun q : ℂ => g q h) - (fun q : ℂ => g q 0))
  let H (q : ℂ) := fderiv ℂ F (q • u) v
  let B := M / (2 * r) / r
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : TendstoUniformlyOn A H (𝓝[≠] (0 : ℂ)) (ball t r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδ' : 0 < min r (ε / B) := lt_min hr (div_pos hε hB)
    have hev := Filter.Eventually.filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0) (Metric.ball_mem_nhds (0 : ℂ) hδ')
    filter_upwards [hev, eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with h hsmall hh
    intro q hq
    change h ≠ 0 at hh
    have hh' : ‖h‖ < r ∧ ‖h‖ < ε / B := by
      simpa [mem_ball, dist_zero_right, lt_min_iff] using hsmall
    have herr := difference_quotient_error hr hM.le (hGD q hq) (hGB q hq) hh hh'.1
    rw [dist_comm, dist_eq_norm]
    change ‖h⁻¹ • (g q h - g q 0) - fderiv ℂ F (q • u) v‖ < ε
    rw [← hG0 q hq]
    apply herr.trans_lt
    change B * ‖h‖ < ε
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp hh'.2
  have hD : ∀ᶠ h in 𝓝[≠] (0 : ℂ), DifferentiableOn ℂ (A h) (ball t r) := by
    have hev := Filter.Eventually.filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0) (Metric.ball_mem_nhds (0 : ℂ) hr)
    filter_upwards [hev] with h hh
    intro q hq
    have hsmall : ‖h‖ < 2 * (2 * r) := by
      have : ‖h‖ < r := by simpa [mem_ball, dist_zero_right] using hh
      linarith
    have h₁ : DifferentiableAt ℂ (fun p : ℂ => g p h) q :=
      (hF _ (hbox hq hsmall).1).comp q (by fun_prop)
    have h₂ : DifferentiableAt ℂ (fun p : ℂ => g p 0) q :=
      (hF _ (hbox hq hzeroLess).1).comp q (by fun_prop)
    exact ((h₁.sub h₂).const_smul h⁻¹).differentiableWithinAt
  exact (hU.tendstoLocallyUniformlyOn.differentiableOn hD isOpen_ball).analyticAt
    (Metric.ball_mem_nhds t hr)

private def pair₂ (v w : Model) : ℂ :=
  v 0 * conj (w 0) + v 1 * conj (w 1)

private def cross₂ (v w : Model) : ℂ :=
  v 0 * w 1 - v 1 * w 0

private theorem pair₂_conj (v w : Model) : conj (pair₂ v w) = pair₂ w v := by
  simp only [pair₂, map_add, map_mul, conj_conj]
  ring

private theorem pair₂_self_ne_zero {v : Model} (hv : v ≠ 0) : pair₂ v v ≠ 0 := by
  have hnorm : pair₂ v v = (normSq (v 0) : ℂ) + (normSq (v 1) : ℂ) := by
    simp only [pair₂, normSq_eq_conj_mul_self]
    ring
  intro h
  have hsum := congrArg Complex.re (hnorm.symm.trans h)
  simp only [add_re, ofReal_re, zero_re] at hsum
  have h0 : v 0 = 0 := normSq_eq_zero.mp (by
    linarith [normSq_nonneg (v 0), normSq_nonneg (v 1)])
  have h1 : v 1 = 0 := normSq_eq_zero.mp (by
    linarith [normSq_nonneg (v 0), normSq_nonneg (v 1)])
  apply hv
  ext i
  fin_cases i <;> assumption

private theorem pair₂_product (a b w : Model) :
    pair₂ a b * pair₂ w w =
      pair₂ a w * pair₂ w b + cross₂ a w * conj (cross₂ b w) := by
  simp only [pair₂, cross₂, map_sub, map_mul]
  ring

private theorem cross₂_ne_zero {v w : Model} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : pair₂ v w = 0) : cross₂ v w ≠ 0 := by
  intro hc
  have he := pair₂_product v v w
  rw [h, hc, zero_mul, zero_mul, add_zero] at he
  exact (mul_ne_zero (pair₂_self_ne_zero hv) (pair₂_self_ne_zero hw)) he

private theorem pair₂_eq_zero_of_orthogonal {a b v w : Model}
    (hv : v ≠ 0) (hw : w ≠ 0) (h : pair₂ v w = 0)
    (ha : pair₂ a w = 0) (hb : pair₂ v b = 0) : pair₂ a b = 0 := by
  have hwv : pair₂ w v = 0 := by rw [← pair₂_conj, h, map_zero]
  have hbv : pair₂ b v = 0 := by rw [← pair₂_conj, hb, map_zero]
  have hc : cross₂ b w * pair₂ v v =
      cross₂ v w * pair₂ b v - cross₂ v b * pair₂ w v := by
    unfold cross₂ pair₂
    ring
  have hc' : cross₂ b w = 0 := by
    rw [hwv, hbv, mul_zero, mul_zero, sub_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_right (pair₂_self_ne_zero hv)
  have he := pair₂_product a b w
  rw [ha, hc', map_zero, zero_mul, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (pair₂_self_ne_zero hw)

private theorem no_orthogonal_frame {s : Set Model} (hs : IsOpen s) (h0 : 0 ∈ s)
    (V W : Model → Model) (hv : V 0 ≠ 0) (hw : W 0 ≠ 0)
    (ha : ∀ (u : Model) (i : Fin 2),
      AnalyticOnNhd ℂ (fun t : ℂ => V (t • u) i) ((fun t : ℂ => t • u) ⁻¹' s))
    (hb : ∀ (u : Model) (i : Fin 2),
      AnalyticOnNhd ℂ (fun t : ℂ => W (t • u) i) ((fun t : ℂ => t • u) ⁻¹' s))
    (h : ∀ z ∈ s, pair₂ (V z) (W z) =
      cross₂ (V z) z * conj (cross₂ (W z) z)) : False := by
  have horth : pair₂ (V 0) (W 0) = 0 := by simpa [cross₂] using h 0 h0
  let u := V 0 + W 0
  let v : ℂ → Model := fun t => V (t • u)
  let w : ℂ → Model := fun t => W (t • u)
  let s' := (fun t : ℂ => t • u) ⁻¹' s
  have hu : Continuous (fun t : ℂ => t • u) := continuous_id.smul continuous_const
  have hs' : IsOpen s' := hs.preimage hu
  have h0' : (0 : ℂ) ∈ s' := by simpa [s'] using h0
  have hav (i : Fin 2) : AnalyticOnNhd ℂ (fun t => v t i) s' := ha u i
  have hbw (i : Fin 2) : AnalyticOnNhd ℂ (fun t => w t i) s' := hb u i
  let a : Fin 3 → ℂ → ℂ := ![fun t => v t 0, fun t => v t 1,
    fun t => -(t * cross₂ (v t) u)]
  let b : Fin 3 → ℂ → ℂ := ![fun t => w t 0, fun t => w t 1,
    fun t => t * cross₂ (w t) u]
  have ha' (i : Fin 3) : AnalyticOnNhd ℂ (a i) s' := by
    intro t ht
    have h0v : AnalyticAt ℂ (fun t => v t 0) t := hav 0 t ht
    have h1v : AnalyticAt ℂ (fun t => v t 1) t := hav 1 t ht
    have hcross : AnalyticAt ℂ (fun t => cross₂ (v t) u) t :=
      (h0v.mul analyticAt_const).sub (h1v.mul analyticAt_const)
    fin_cases i
    · exact h0v
    · exact h1v
    · exact (analyticAt_id.mul hcross).neg
  have hb' (i : Fin 3) : AnalyticOnNhd ℂ (b i) s' := by
    intro t ht
    have h0w : AnalyticAt ℂ (fun t => w t 0) t := hbw 0 t ht
    have h1w : AnalyticAt ℂ (fun t => w t 1) t := hbw 1 t ht
    have hcross : AnalyticAt ℂ (fun t => cross₂ (w t) u) t :=
      (h0w.mul analyticAt_const).sub (h1w.mul analyticAt_const)
    fin_cases i
    · exact h0w
    · exact h1w
    · exact analyticAt_id.mul hcross
  have hsum (t : ℂ) (ht : t ∈ s') : (∑ i, a i t * conj (b i t)) = 0 := by
    rw [Fin.sum_univ_three]
    change pair₂ (v t) (w t) + (-(t * cross₂ (v t) u)) * conj (t * cross₂ (w t) u) = 0
    have hc (a : Model) : cross₂ a (t • u) = t * cross₂ a u := by
      simp only [cross₂, Pi.smul_apply, smul_eq_mul]
      ring
    rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero]
    simpa only [hc] using h (t • u) ht
  have he := conjugate_sum_mixed a b hs' h0' ha' hb' hsum
  have hf₀ := conjugate_sum_derivatives a b 0
    (fun i => (ha' i 0 h0').differentiableAt) (fun i => (hb' i 0 h0').differentiableAt)
    (by filter_upwards [hs'.eventually_mem h0'] with t ht using hsum t ht)
  let av : Model := ![deriv (a 0) 0, deriv (a 1) 0]
  let bw : Model := ![deriv (b 0) 0, deriv (b 1) 0]
  have hleft : pair₂ av (W 0) = 0 := by
    simpa [pair₂, av, Fin.sum_univ_three, b, w] using hf₀.1
  have hright : pair₂ (V 0) bw = 0 := by
    simpa [pair₂, bw, Fin.sum_univ_three, a, v] using hf₀.2
  have hab : pair₂ av bw = 0 := pair₂_eq_zero_of_orthogonal hv hw horth hleft hright
  have hLast (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0) :
      deriv (fun t => t * f t) 0 = f 0 := by
    have hId : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id 0
    have hmul := (hId.mul hf.hasDerivAt).deriv
    change deriv (fun t => t * f t) 0 = _ at hmul
    simpa using hmul
  have hdv : deriv (a 2) 0 = -cross₂ (V 0) u := by
    change deriv (-(fun t => t * cross₂ (v t) u)) 0 = _
    rw [deriv.neg, hLast]
    · simp [v]
    · exact ((hav 0 0 h0').differentiableAt.mul_const _).sub
        ((hav 1 0 h0').differentiableAt.mul_const _)
  have hdw : deriv (b 2) 0 = cross₂ (W 0) u := by
    change deriv (fun t => t * cross₂ (w t) u) 0 = _
    rw [hLast]
    · simp [w]
    · exact ((hbw 0 0 h0').differentiableAt.mul_const _).sub
        ((hbw 1 0 h0').differentiableAt.mul_const _)
  have huu : cross₂ (V 0) u = cross₂ (V 0) (W 0) := by
    simp only [u, cross₂, Pi.add_apply]
    ring
  have huw : cross₂ (W 0) u = -cross₂ (V 0) (W 0) := by
    simp only [u, cross₂, Pi.add_apply]
    ring
  have he' : pair₂ av bw + deriv (a 2) 0 * conj (deriv (b 2) 0) = 0 := by
    simpa [pair₂, av, bw, Fin.sum_univ_three] using he
  rw [hab, zero_add, hdv, hdw, huu, huw] at he'
  have hne := neg_ne_zero.mpr (cross₂_ne_zero hv hw horth)
  exact (mul_ne_zero hne ((map_ne_zero (starRingEnd ℂ)).mpr hne)) he'

private theorem ball_form (r : ℝ) {z : Model} (hz : z ∈ unitBall) (v w : Model) :
    hermitianForm (ballCoefficients r z) v w =
      (r : ℂ) / (ballDenominator z : ℂ) ^ 2 *
        (pair₂ v w - cross₂ v z * conj (cross₂ w z)) := by
  have hd : (ballDenominator z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz)
  have hden : (ballDenominator z : ℂ) = 1 - conj (z 0) * z 0 - conj (z 1) * z 1 := by
    simp only [ballDenominator, Fin.sum_univ_two, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_add, normSq_eq_conj_mul_self]
    ring
  simp only [hermitianForm, ballCoefficients, Fin.sum_univ_two, if_true, if_false,
    Fin.zero_ne_one, (show (1 : Fin 2) ≠ 0 by decide), zero_div, zero_add,
    pair₂, cross₂, map_sub, map_mul, ← starRingEnd_apply]
  field_simp
  rw [hden]
  ring

private theorem diagonal_not_ball {X : Type*} [TopologicalSpace X] [ChartedSpace Model X]
    (g : KahlerMetric X)
    (hdiag : ∀ x z, g.coefficients x z 0 1 = 0 ∧ g.coefficients x z 1 0 = 0) :
    ¬ IsBallQuotient g := by
  rintro ⟨r, f, hr, _, hcov, hf⟩
  have hopen : IsOpen unitBall := by
    apply isOpen_lt continuous_const
    unfold ballDenominator
    fun_prop
  have hball0 : (0 : Model) ∈ unitBall := by
    show 0 < ballDenominator 0
    simp [ballDenominator]
  let x := f 0
  let e := chartAt Model x
  let s := Subtype.val '' ((fun z : unitBall => f z) ⁻¹' e.source)
  have hs : IsOpen s := hopen.isOpenMap_subtype_val _ (e.open_source.preimage hcov.continuous)
  have h0 : (0 : Model) ∈ s := ⟨⟨0, hball0⟩, mem_chart_source Model x, rfl⟩
  have hs' {z : Model} (hz : z ∈ s) : z ∈ unitBall ∧ f z ∈ e.source := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w.property, hw⟩
  let F := e ∘ f
  let D := fderiv ℂ F
  have hF : ∀ z ∈ s, DifferentiableAt ℂ F z := fun z hz =>
    (hf z (hs' hz).1 x (hs' hz).2).1
  let e₀ : Model := ![1, 0]
  let e₁ : Model := ![0, 1]
  have hD (z v : Model) : D z v = v 0 • D z e₀ + v 1 • D z e₁ := by
    have hv : v = v 0 • e₀ + v 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    calc
      D z v = D z (v 0 • e₀ + v 1 • e₁) := congrArg (D z) hv
      _ = _ := by simp
  let V : Model → Model := fun z => ![D z e₁ 1, -D z e₀ 1]
  let W : Model → Model := fun z => ![-D z e₁ 0, D z e₀ 0]
  have hA (u v : Model) (i : Fin 2) :
      AnalyticOnNhd ℂ (fun t : ℂ => D (t • u) v i) ((fun t : ℂ => t • u) ⁻¹' s) :=
    (ContinuousLinearMap.proj i : Model →L[ℂ] ℂ).comp_analyticOnNhd
      (analytic_line_fderiv F hs hF u v)
  have hV (u : Model) (i : Fin 2) :
      AnalyticOnNhd ℂ (fun t : ℂ => V (t • u) i) ((fun t : ℂ => t • u) ⁻¹' s) := by
    fin_cases i
    · exact hA u e₁ 1
    · exact fun z hz => (hA u e₀ 1 z hz).neg
  have hW (u : Model) (i : Fin 2) :
      AnalyticOnNhd ℂ (fun t : ℂ => W (t • u) i) ((fun t : ℂ => t • u) ⁻¹' s) := by
    fin_cases i
    · exact fun z hz => (hA u e₁ 0 z hz).neg
    · exact hA u e₀ 0
  have hform {z : Model} (hz : z ∈ s) (v w : Model) :
      hermitianForm (g.coefficients x (F z)) (D z v) (D z w) =
        hermitianForm (ballCoefficients r z) v w :=
    (hf z (hs' hz).1 x (hs' hz).2).2 v w
  have hker (v : Model) (hv : D 0 v = 0) : v = 0 := by
    have hzero := (hform h0 v v).symm
    rw [hv, ball_form r hball0] at hzero
    have hpair : (r : ℂ) / (ballDenominator 0 : ℂ) ^ 2 * pair₂ v v = 0 := by
      simpa [hermitianForm, cross₂] using hzero
    by_contra hv'
    exact (mul_ne_zero
      (div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hball0))))
      (pair₂_self_ne_zero hv')) hpair
  have hsurj : Surjective (D 0) := by
    apply (LinearMap.injective_iff_surjective (f := (D 0).toLinearMap)).mp
    intro a b hab
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  have hV0 : V 0 ≠ 0 := by
    intro hv
    have h₁ : D 0 e₁ 1 = 0 := by simpa [V] using congrFun hv 0
    have h₂ : D 0 e₀ 1 = 0 := by simpa [V] using congrFun hv 1
    obtain ⟨v, hv⟩ := hsurj e₁
    have he := congrFun ((hD 0 v).symm.trans hv) 1
    simpa [h₁, h₂, e₁] using he
  have hW0 : W 0 ≠ 0 := by
    intro hw
    have h₁ : D 0 e₁ 0 = 0 := by simpa [W] using congrFun hw 0
    have h₂ : D 0 e₀ 0 = 0 := by simpa [W] using congrFun hw 1
    obtain ⟨v, hv⟩ := hsurj e₀
    have he := congrFun ((hD 0 v).symm.trans hv) 0
    simpa [h₁, h₂, e₀] using he
  apply no_orthogonal_frame hs h0 V W hV0 hW0 hV hW
  intro z hz
  have hv : D z (V z) 1 = 0 := by
    rw [hD]
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hw : D z (W z) 0 = 0 := by
    rw [hD]
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have he := (hform hz (V z) (W z)).symm
  rw [ball_form r (hs' hz).1] at he
  simp only [hermitianForm, Fin.sum_univ_two, (hdiag x (F z)).1, (hdiag x (F z)).2,
    hv, hw, star_zero, mul_zero, zero_mul, add_zero] at he
  have hden : (ballDenominator z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hs' hz).1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) (pow_ne_zero _ hden)))

private def hpDomain : Set Model := {z | ∀ i, 0 < (z i).im}

private theorem hpDomain_open : IsOpen hpDomain := by
  unfold hpDomain
  rw [show {z : Model | ∀ i, 0 < (z i).im} =
    ⋂ i : Fin 2, {z : Model | 0 < (z i).im} by ext z; simp]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)

private noncomputable def hpFactor (w : ℂ) : ℝ := ((w.im) ^ 2)⁻¹

private noncomputable def hpCoefficients (z : Model) : Coefficients :=
  Matrix.diagonal (fun i => (hpFactor (z i) : ℂ))

private noncomputable def imCoord (i : Fin 2) : Model →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.proj i : Model →L[ℂ] ℂ).restrictScalars ℝ)

private theorem imCoord_single (i j : Fin 2) : imCoord j (Pi.single i 1) = 0 := by
  change ((Pi.single i 1 : Model) j).im = 0
  by_cases h : j = i <;> simp [Pi.single_apply, h]

private theorem imCoord_I_single (i j : Fin 2) :
    imCoord j (I • Pi.single i 1) = if i = j then 1 else 0 := by
  change (I * (Pi.single i 1 : Model) j).im = _
  by_cases h : i = j
  · subst j
    simp
  · simp [Pi.single_apply, h, Ne.symm h]

private theorem coord_derivative {h : ℝ → ℂ} {d : ℂ} {z : Model} {k : Fin 2}
    (hh : HasDerivAt h d (z k).im) :
    HasFDerivAt (fun w : Model => h (w k).im)
      ((ContinuousLinearMap.toSpanSingleton ℝ d).comp (imCoord k)) z :=
  hh.hasFDerivAt.comp z (imCoord k).hasFDerivAt

private noncomputable def hpLog (y : ℝ) : ℂ := (-2 * Real.log y : ℝ)

private theorem hpLog_deriv {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt hpLog ((-2 * y⁻¹ : ℝ) : ℂ) y :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y ((Real.hasDerivAt_log hy).const_mul (-2))

private theorem hpLog_det {z : Model} (hz : z ∈ hpDomain) :
    (Real.log (hpCoefficients z).det.re : ℂ) = hpLog (z 0).im + hpLog (z 1).im := by
  have h0 : hpFactor (z 0) ≠ 0 := inv_ne_zero (pow_ne_zero _ (ne_of_gt (hz 0)))
  have h1 : hpFactor (z 1) ≠ 0 := inv_ne_zero (pow_ne_zero _ (ne_of_gt (hz 1)))
  rw [hpCoefficients, Matrix.det_diagonal, Fin.prod_univ_two, ← Complex.ofReal_mul,
    Complex.ofReal_re, Real.log_mul h0 h1]
  simp only [hpFactor, Real.log_inv, Real.log_pow, Nat.cast_ofNat, hpLog]
  push_cast
  ring

private theorem hpAntiholomorphicPartial {z : Model} (hz : z ∈ hpDomain) (j : Fin 2) :
    antiholomorphicPartial j (fun w => (Real.log (hpCoefficients w).det.re : ℂ)) z =
      -I * ((z j).im⁻¹ : ℝ) := by
  have h0 := coord_derivative (z := z) (k := 0) (hpLog_deriv (ne_of_gt (hz 0)))
  have h1 := coord_derivative (z := z) (k := 1) (hpLog_deriv (ne_of_gt (hz 1)))
  have hder := (h0.add h1).congr_of_eventuallyEq (by
    filter_upwards [hpDomain_open.eventually_mem hz] with w hw using hpLog_det hw)
  rw [antiholomorphicPartial, hder.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, imCoord_single, imCoord_I_single, zero_smul,
    add_zero, zero_add]
  fin_cases j <;> norm_num [Complex.real_smul] <;> push_cast <;> ring

private theorem hpInverse_deriv {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ => -I * (t⁻¹ : ℝ)) (I * (((y ^ 2)⁻¹ : ℝ) : ℂ)) y := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_inv hy)
  have he := h.const_smul (-I)
  change HasDerivAt (fun t : ℝ => -I * (t⁻¹ : ℝ)) _ y at he
  simpa [smul_eq_mul] using he

private theorem hpRicci {z : Model} (hz : z ∈ hpDomain) (i j : Fin 2) :
    -holomorphicPartial i (antiholomorphicPartial j
      (fun w => (Real.log (hpCoefficients w).det.re : ℂ))) z =
      ((-(1 / 2) : ℝ) : ℂ) * hpCoefficients z i j := by
  have hj := coord_derivative (z := z) (k := j) (hpInverse_deriv (ne_of_gt (hz j)))
  have hder := hj.congr_of_eventuallyEq (by
    filter_upwards [hpDomain_open.eventually_mem hz] with w hw using hpAntiholomorphicPartial hw j)
  rw [holomorphicPartial, hder.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    imCoord_single, imCoord_I_single, zero_smul]
  by_cases h : i = j
  · subst j
    simp [hpCoefficients, hpFactor, Complex.real_smul, mul_assoc]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [hpCoefficients, Matrix.diagonal_apply, h]

private theorem hp_form (z v w : Model) :
    hermitianForm (hpCoefficients z) v w =
      ∑ i, (hpFactor (z i) : ℂ) * v i * conj (w i) := by
  unfold hermitianForm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [hpCoefficients, ← starRingEnd_apply]
  · intro j _ hji
    simp [hpCoefficients, Matrix.diagonal_apply, Ne.symm hji]
  · simp

private theorem hp_factor_pos {z : Model} (hz : z ∈ hpDomain) (i : Fin 2) :
    0 < hpFactor (z i) :=
  inv_pos.mpr (sq_pos_of_pos (hz i))

private theorem hp_positive {z : Model} (hz : z ∈ hpDomain) {v : Model} (hv : v ≠ 0) :
    0 < (hermitianForm (hpCoefficients z) v v).re := by
  have hterm (i : Fin 2) : (hpFactor (z i) : ℂ) * v i * conj (v i) =
      ((hpFactor (z i) * normSq (v i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, normSq_eq_conj_mul_self]
    ring
  rw [hp_form, Fin.sum_univ_two, hterm 0, hterm 1, ← Complex.ofReal_add, Complex.ofReal_re]
  have h0 := hp_factor_pos hz 0
  have h1 := hp_factor_pos hz 1
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hh
    apply hv
    ext i
    fin_cases i
    · exact hh.1
    · exact hh.2
  rcases hv' with hv' | hv'
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 (normSq_pos.mpr hv'))
      (mul_nonneg h1.le (normSq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le (normSq_nonneg _))
      (mul_pos h1 (normSq_pos.mpr hv'))

private theorem hp_kahler {z : Model} (hz : z ∈ hpDomain) (i j k : Fin 2) :
    holomorphicPartial i (fun w => hpCoefficients w j k) z =
      holomorphicPartial j (fun w => hpCoefficients w i k) z := by
  have hvanish (m n p : Fin 2) (hmn : m ≠ n) :
      holomorphicPartial m (fun w => hpCoefficients w n p) z = 0 := by
    by_cases hnp : n = p
    · subst p
      let f : ℝ → ℂ := fun t => (((t ^ 2)⁻¹ : ℝ) : ℂ)
      have hnonzero : (z n).im ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (hz n))
      have hd : DifferentiableAt ℝ f (z n).im := by
        unfold f
        fun_prop
      have hc := coord_derivative (z := z) (k := n) hd.hasDerivAt
      have he : (fun w => hpCoefficients w n n) = fun w => f (w n).im := by
        funext w
        simp [hpCoefficients, hpFactor, f]
      rw [he, holomorphicPartial, hc.fderiv]
      simp [imCoord_single, imCoord_I_single, hmn]
    · have he : (fun w => hpCoefficients w n p) = 0 := by
        funext w
        simp [hpCoefficients, Matrix.diagonal_apply, hnp]
      rw [he]
      simp [holomorphicPartial]
  by_cases h : i = j
  · subst j
    rfl
  · rw [hvanish i j k h, hvanish j i k (Ne.symm h)]

universe u

private structure CompactProductAtlas where
  X : Type u
  topology : TopologicalSpace X
  charts : letI := topology; ChartedSpace Model X
  manifold : letI := topology; letI := charts; IsManifold (𝓘(ℂ, Model)) ⊤ X
  hausdorff : letI := topology; T2Space X
  secondCountable : letI := topology; SecondCountableTopology X
  compact : letI := topology; CompactSpace X
  connected : letI := topology; ConnectedSpace X
  targets : letI := topology; letI := charts
    ∀ x : X, (chartAt Model x).target ⊆ hpDomain
  transitions : letI := topology; letI := charts
    ∀ x y p : X, p ∈ (chartAt Model x).source → p ∈ (chartAt Model y).source →
      let z := chartAt Model x p
      let D := fderiv ℂ ((chartAt Model y) ∘ (chartAt Model x).symm) z
      ∀ i : Fin 2, ∃ a : ℂ, (∀ v : Model, D v i = a * v i) ∧
        normSq a * hpFactor (chartAt Model y p i) = hpFactor (z i)


private structure CompactHyperbolicCurve where
  Y : Type u
  topology : TopologicalSpace Y
  charts : letI := topology; ChartedSpace ℂ Y
  hausdorff : letI := topology; T2Space Y
  secondCountable : letI := topology; SecondCountableTopology Y
  compact : letI := topology; CompactSpace Y
  connected : letI := topology; ConnectedSpace Y
  targets : letI := topology; letI := charts
    ∀ (x : Y) (z : ℂ), z ∈ (chartAt ℂ x).target → 0 < z.im
  transitions : letI := topology; letI := charts
    ∀ x y p : Y, p ∈ (chartAt ℂ x).source → p ∈ (chartAt ℂ y).source →
      let z := chartAt ℂ x p
      let F := (chartAt ℂ y) ∘ (chartAt ℂ x).symm
      AnalyticAt ℂ F z ∧ normSq (deriv F z) * hpFactor (chartAt ℂ y p) = hpFactor z

private theorem exists_compact_hyperbolic_curve : Nonempty CompactHyperbolicCurve.{u} :=
  ⟨{ Y := HyperbolicCompactCurve.CurveQuotient.{u}
     topology := inferInstance
     charts := HyperbolicCompactCurve.quotientCharts
     hausdorff := HyperbolicCompactCurve.curveQuotient_t2
     secondCountable := HyperbolicCompactCurve.curveQuotient_secondCountable
     compact := HyperbolicCompactCurve.curveQuotient_compact
     connected := HyperbolicCompactCurve.curveQuotient_connected
     targets := HyperbolicCompactCurve.quotientChart_target
     transitions := HyperbolicCompactCurve.quotientChart_transition }⟩

private noncomputable def curve_product_chart {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (p : Fin 2 → Y) : OpenPartialHomeomorph (Fin 2 → Y) Model :=
  OpenPartialHomeomorph.pi (fun i => chartAt ℂ (p i))

private theorem curve_product_source {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (p x : Fin 2 → Y) :
    x ∈ (curve_product_chart p).source ↔ ∀ i, x i ∈ (chartAt ℂ (p i)).source :=
  Set.mem_univ_pi

private theorem curve_product_target {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (p : Fin 2 → Y) (z : Model) :
    z ∈ (curve_product_chart p).target ↔ ∀ i, z i ∈ (chartAt ℂ (p i)).target :=
  Set.mem_univ_pi

private noncomputable def curve_product_charts {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] : ChartedSpace Model (Fin 2 → Y) where
  atlas := Set.range curve_product_chart
  chartAt := curve_product_chart
  mem_chart_source := fun x => (curve_product_source x x).mpr (fun i => mem_chart_source ℂ (x i))
  chart_mem_atlas := fun x => ⟨x, rfl⟩

private theorem product_chart_analytic (a : CompactHyperbolicCurve)
    (x y : Fin 2 → a.Y)
    (z : Model)
    (hz : letI := a.topology; letI := a.charts
      z ∈ ((curve_product_chart x).symm.trans (curve_product_chart y)).source)
    (i : Fin 2) :
    letI := a.topology; letI := a.charts
    AnalyticAt ℂ ((chartAt ℂ (y i)) ∘ (chartAt ℂ (x i)).symm) (z i) := by
  letI := a.topology
  letI := a.charts
  let p := (curve_product_chart x).symm z
  have hz' : z ∈ (curve_product_chart x).target ∧ p ∈ (curve_product_chart y).source := hz
  have hpx := (curve_product_source x p).mp ((curve_product_chart x).map_target hz'.1) i
  have hpy := (curve_product_source y p).mp hz'.2 i
  have hv := congrFun ((curve_product_chart x).right_inv hz'.1) i
  change chartAt ℂ (x i) (p i) = z i at hv
  rw [← hv]
  exact (a.transitions (x i) (y i) (p i) hpx hpy).1

private noncomputable def curve_to_product (a : CompactHyperbolicCurve) :
    CompactProductAtlas := by
  letI := a.topology
  letI := a.charts
  letI := a.hausdorff
  letI := a.secondCountable
  letI := a.compact
  letI := a.connected
  letI : ChartedSpace Model (Fin 2 → a.Y) := curve_product_charts
  refine {
    X := Fin 2 → a.Y
    topology := inferInstance
    charts := inferInstance
    hausdorff := inferInstance
    secondCountable := inferInstance
    compact := inferInstance
    connected := inferInstance
    manifold := ?_
    targets := ?_
    transitions := ?_ }
  · have hCD (x y : Fin 2 → a.Y) :
        ContDiffOn ℂ ⊤ ((curve_product_chart x).symm.trans (curve_product_chart y))
          ((curve_product_chart x).symm.trans (curve_product_chart y)).source := by
      apply contDiffOn_pi.mpr
      intro i z hz
      have hi := product_chart_analytic a x y z hz i
      have hproj := (ContinuousLinearMap.proj i : Model →L[ℂ] ℂ).analyticOnNhd univ z (mem_univ z)
      change AnalyticAt ℂ _ ((ContinuousLinearMap.proj i : Model →L[ℂ] ℂ) z) at hi
      exact ((hi.comp hproj).contDiffAt).contDiffWithinAt
    apply isManifold_of_contDiffOn
    rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩
    simpa using hCD x y
  · intro x z hz i
    exact a.targets (x i) (z i) ((curve_product_target x z).mp hz i)
  · intro x y p hx hy
    dsimp only
    have hx' := (curve_product_source x p).mp hx
    have hy' := (curve_product_source y p).mp hy
    let F (i : Fin 2) := (chartAt ℂ (y i)) ∘ (chartAt ℂ (x i)).symm
    let z : Model := curve_product_chart x p
    let d (i : Fin 2) := deriv (F i) (z i)
    have ha (i : Fin 2) := a.transitions (x i) (y i) (p i) (hx' i) (hy' i)
    let D : Model →L[ℂ] Model := ContinuousLinearMap.pi
      (fun i => (ContinuousLinearMap.toSpanSingleton ℂ (d i)).comp (ContinuousLinearMap.proj i))
    have hD : HasFDerivAt ((curve_product_chart y) ∘ (curve_product_chart x).symm) D z := by
      apply hasFDerivAt_pi.mpr
      intro i
      exact (ha i).1.differentiableAt.hasDerivAt.hasFDerivAt.comp z
        (ContinuousLinearMap.proj i : Model →L[ℂ] ℂ).hasFDerivAt
    intro i
    refine ⟨d i, ?_, (ha i).2⟩
    intro v
    change (fderiv ℂ ((curve_product_chart y) ∘ (curve_product_chart x).symm) z) v i = d i * v i
    rw [hD.fderiv]
    change v i • d i = d i * v i
    exact mul_comm _ _

private theorem exists_compact_product_atlas : Nonempty CompactProductAtlas.{u} :=
  exists_compact_hyperbolic_curve.map curve_to_product


private noncomputable def product_metric (a : CompactProductAtlas) :
    letI := a.topology; letI := a.charts; KahlerMetric a.X := by
  letI := a.topology
  letI := a.charts
  refine { coefficients := fun _ => hpCoefficients
           smooth := ?_, hermitian := ?_, positive := ?_, changeOfChart := ?_, kahler := ?_ }
  · intro x i j z hz
    by_cases h : i = j
    · subst j
      have hn : (z i).im ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (a.targets x hz i))
      have he : (fun w => hpCoefficients w i i) =
          (fun w : Model => ((hpFactor (w i) : ℝ) : ℂ)) := by
        funext w
        simp [hpCoefficients]
      rw [he]
      have hi : ContDiffAt ℝ (↑⊤) (fun w : Model => (w i).im) z :=
        (imCoord i).contDiff.contDiffAt
      have hs : ContDiffAt ℝ (↑⊤) (fun w : Model => hpFactor (w i)) z :=
        (hi.pow 2).inv hn
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hs).contDiffWithinAt
    · have he : (fun w => hpCoefficients w i j) = 0 := by
        funext w
        simp [hpCoefficients, Matrix.diagonal_apply, h]
      rw [he]
      exact contDiff_const.contDiffOn.contDiffWithinAt hz
  · intro x z hz
    change (hpCoefficients z).conjTranspose = hpCoefficients z
    ext i j
    by_cases h : i = j
    · subst j
      simp [hpCoefficients]
    · simp [hpCoefficients, Matrix.diagonal_apply, h, Ne.symm h]
  · exact fun x z hz v hv => hp_positive (a.targets x hz) hv
  · intro x y p hx hy
    dsimp only
    intro v w
    rw [hp_form, hp_form]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨m, hm, hnorm⟩ := a.transitions x y p hx hy i
    rw [hm v, hm w, map_mul]
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hnorm
    push_cast at hc
    rw [normSq_eq_conj_mul_self] at hc
    calc
      _ = ((conj m * m) * (hpFactor (chartAt Model y p i) : ℂ)) * v i * conj (w i) := by
        rw [hc]
      _ = _ := by ring
  · exact fun x z hz => hp_kahler (a.targets x hz)

private theorem product_metric_negative (a : CompactProductAtlas) :
    letI := a.topology; letI := a.charts; HasNegativeEinsteinConstant (product_metric a) := by
  letI := a.topology
  letI := a.charts
  refine ⟨-(1 / 2), by norm_num, ?_⟩
  intro x z hz i j
  exact hpRicci (a.targets x hz) i j

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318799.main) := by
  intro target
  obtain ⟨a⟩ := exists_compact_product_atlas
  letI := a.topology
  letI := a.charts
  letI := a.manifold
  letI := a.hausdorff
  letI := a.secondCountable
  letI := a.compact
  letI := a.connected
  have hdiag (x : a.X) (z : Model) :
      (product_metric a).coefficients x z 0 1 = 0 ∧
      (product_metric a).coefficients x z 1 0 = 0 := by
    change hpCoefficients z 0 1 = 0 ∧ hpCoefficients z 1 0 = 0
    simp [hpCoefficients, Matrix.diagonal_apply, Fin.zero_ne_one,
      (show (1 : Fin 2) ≠ 0 by decide)]
  exact diagonal_not_ball (product_metric a) hdiag
    (target a.X (product_metric a) (product_metric_negative a))
