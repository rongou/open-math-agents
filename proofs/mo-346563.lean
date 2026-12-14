import OMAStatements.S_mo_346563

/-
Crux: For all C : Set ℂ and r : ℝ, if 0 < r and
Metric.ball 0 r ⊆ C ⊆ Metric.closedBall 0 (5 * r / 4),
then ¬ OMA.S_mo_346563.Kisses C 8.
The comparison body is a scaled square with clipped corners.
-/

open Set MeasureTheory OMA.S_mo_346563
open scoped Pointwise ENNReal

noncomputable section

private theorem normSq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem norm_eq_of_coordSq {z w : ℂ}
    (h : z.re ^ 2 + z.im ^ 2 = w.re ^ 2 + w.im ^ 2) : ‖z‖ = ‖w‖ := by
  have hh := (normSq_coords z).trans (h.trans (normSq_coords w).symm)
  nlinarith [norm_nonneg z, norm_nonneg w, sq_nonneg (‖z‖ - ‖w‖)]

private theorem octant_distance {z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : 0 ≤ z.im ∧ z.im ≤ z.re) (hw : 0 ≤ w.im ∧ w.im ≤ w.re)
    (hz₀ : 2 * r ≤ ‖z‖) (hz₁ : ‖z‖ ≤ 5 * r / 2)
    (hw₀ : 2 * r ≤ ‖w‖) (hw₁ : ‖w‖ ≤ 5 * r / 2) :
    dist z w < 2 * r := by
  let d := z.re * w.re + z.im * w.im
  let c := z.re * w.im - z.im * w.re
  have hzx : 0 ≤ z.re := hz.1.trans hz.2
  have hwx : 0 ≤ w.re := hw.1.trans hw.2
  have hd : 0 ≤ d := add_nonneg (mul_nonneg hzx hwx) (mul_nonneg hz.1 hw.1)
  have hc₁ : -d ≤ c := by
    dsimp [c, d]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) hwx, mul_nonneg hzx hw.1,
      mul_nonneg hz.1 hw.1]
  have hc₂ : c ≤ d := by
    dsimp [c, d]
    nlinarith [mul_nonneg hzx (sub_nonneg.mpr hw.2), mul_nonneg hz.1 hwx,
      mul_nonneg hz.1 hw.1]
  have hc : c ^ 2 ≤ d ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc₂) ((show 0 ≤ d + c by linarith))]
  have hp : d ^ 2 + c ^ 2 = (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, normSq_coords, normSq_coords]
    dsimp [c, d]
    ring
  have hdot : (141 / 200 : ℝ) * (‖z‖ * ‖w‖) ≤ d := by
    have hs : ((141 / 200 : ℝ) * (‖z‖ * ‖w‖)) ^ 2 ≤ d ^ 2 := by
      nlinarith [sq_nonneg (‖z‖ * ‖w‖)]
    exact (sq_le_sq₀ (by positivity) hd).mp hs
  have hdiff : (‖z‖ - ‖w‖) ^ 2 ≤ (r / 2) ^ 2 := by
    have h₁ : ‖z‖ - ‖w‖ ≤ r / 2 := by linarith
    have h₂ : -(r / 2) ≤ ‖z‖ - ‖w‖ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ r / 2 + (‖z‖ - ‖w‖) by linarith)]
  have hprod : ‖z‖ * ‖w‖ ≤ (5 * r / 2) ^ 2 := by
    simpa [pow_two] using mul_le_mul hz₁ hw₁ (norm_nonneg w) (by positivity : 0 ≤ 5 * r / 2)
  have hdist : dist z w ^ 2 = (‖z‖ - ‖w‖) ^ 2 + 2 * (‖z‖ * ‖w‖) - 2 * d := by
    rw [dist_eq_norm, normSq_coords]
    simp only [Complex.sub_re, Complex.sub_im]
    have hzz := normSq_coords z
    have hww := normSq_coords w
    dsimp [d]
    nlinarith
  exact (sq_lt_sq₀ dist_nonneg (by positivity)).mp (by nlinarith [sq_pos_of_pos hr])

private noncomputable def octantIndex (z : ℂ) : Fin 6 :=
  if 0 ≤ z.im then
    if 0 ≤ z.re then 0 else if -z.re ≤ z.im then 1 else 2
  else
    if 0 ≤ z.re then 3 else if -z.re ≤ -z.im then 4 else 5

private def octantMap (i : Fin 6) (z : ℂ) : ℂ :=
  ![⟨z.im, z.re⟩, ⟨z.im, -z.re⟩, ⟨-z.re, z.im⟩,
    ⟨-z.im, z.re⟩, ⟨-z.im, -z.re⟩, ⟨-z.re, -z.im⟩] i

private theorem octantMap_norm (i : Fin 6) (z : ℂ) : ‖octantMap i z‖ = ‖z‖ := by
  apply norm_eq_of_coordSq
  fin_cases i <;> simp [octantMap, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

private theorem octantMap_dist (i : Fin 6) (z w : ℂ) :
    dist (octantMap i z) (octantMap i w) = dist z w := by
  simp only [dist_eq_norm]
  apply norm_eq_of_coordSq
  fin_cases i <;> simp [octantMap, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

private theorem octantMap_mem (z : ℂ) (h : z.re < |z.im|) :
    0 ≤ (octantMap (octantIndex z) z).im ∧
      (octantMap (octantIndex z) z).im ≤ (octantMap (octantIndex z) z).re := by
  by_cases hy : 0 ≤ z.im
  · rw [abs_of_nonneg hy] at h
    by_cases hx : 0 ≤ z.re
    · simpa [octantIndex, octantMap, hy, hx] using And.intro hx h.le
    · by_cases hxy : -z.re ≤ z.im
      · simpa [octantIndex, octantMap, hy, hx, hxy] using And.intro
          (neg_nonneg.mpr (le_of_not_ge hx)) hxy
      · simpa [octantIndex, octantMap, hy, hx, hxy] using And.intro hy (le_of_not_ge hxy)
  · rw [abs_of_nonpos (le_of_not_ge hy)] at h
    by_cases hx : 0 ≤ z.re
    · simpa [octantIndex, octantMap, hy, hx] using And.intro hx h.le
    · by_cases hxy : -z.re ≤ -z.im
      · simpa [octantIndex, octantMap, hy, hx, hxy] using And.intro
          (neg_nonneg.mpr (le_of_not_ge hx)) hxy
      · simpa [octantIndex, octantMap, hy, hx, hxy] using And.intro
          (neg_nonneg.mpr (le_of_not_ge hy)) (le_of_not_ge hxy)

private theorem eight_centers_impossible {r : ℝ} (hr : 0 < r) (v : Fin 8 → ℂ)
    (hlo : ∀ i, 2 * r ≤ ‖v i‖) (hhi : ∀ i, ‖v i‖ ≤ 5 * r / 2)
    (hsep : Pairwise fun i j => 2 * r ≤ dist (v i) (v j)) : False := by
  have hv : v 0 ≠ 0 := by
    intro hv
    have h := hlo 0
    rw [hv, norm_zero] at h
    linarith
  let u : ℂ := (‖v 0‖ : ℂ) / v 0
  have hu : ‖u‖ = 1 := by
    simp [u, norm_div, Complex.norm_real, abs_of_nonneg (norm_nonneg _), hv]
  let w (i : Fin 8) := u * v i
  have hn (i : Fin 8) : ‖w i‖ = ‖v i‖ := by simp [w, norm_mul, hu]
  have hd (i j : Fin 8) : dist (w i) (w j) = dist (v i) (v j) := by
    simp [w, dist_eq_norm, ← mul_sub, norm_mul, hu]
  have h0 : w 0 = (‖v 0‖ : ℂ) := by
    simpa [w, u] using div_mul_cancel₀ (↑‖v 0‖ : ℂ) hv
  have he (i : Fin 7) : (w i.succ).re < |(w i.succ).im| := by
    by_contra! h
    let z : ℂ := ⟨(w i.succ).re, |(w i.succ).im|⟩
    have hzn : ‖z‖ = ‖w i.succ‖ := by
      apply norm_eq_of_coordSq
      simp [z, sq_abs]
    have hdis : dist z (w 0) = dist (w i.succ) (w 0) := by
      simp only [dist_eq_norm]
      apply norm_eq_of_coordSq
      simp [z, h0, sq_abs]
    have hlt := octant_distance hr (z := z) (w := w 0) (by exact ⟨abs_nonneg _, h⟩)
      (by simp [h0]) (by rw [hzn, hn]; exact hlo _) (by rw [hzn, hn]; exact hhi _)
      (by rw [hn]; exact hlo _) (by rw [hn]; exact hhi _)
    rw [hdis, hd] at hlt
    exact (not_lt_of_ge (hsep i.succ_ne_zero)) hlt
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 7 => octantIndex (w i.succ)) (by decide)
  change octantIndex (w i.succ) = octantIndex (w j.succ) at heq
  have hlt := octant_distance hr
    (octantMap_mem (w i.succ) (he i))
    (heq ▸ octantMap_mem (w j.succ) (he j))
    (by rw [octantMap_norm, hn]; exact hlo _)
    (by rw [octantMap_norm, hn]; exact hhi _)
    (by rw [octantMap_norm, hn]; exact hlo _)
    (by rw [octantMap_norm, hn]; exact hhi _)
  rw [octantMap_dist, hd] at hlt
  exact (not_lt_of_ge (hsep (by simpa using hij : i.succ ≠ j.succ))) hlt

private theorem ball_copy_subset {C : Set ℂ} {r : ℝ} {u v : ℂ}
    (hu : ‖u‖ = 1) (hC : Metric.ball 0 r ⊆ C) :
    Metric.ball v r ⊆ interior (copy C u v) := by
  apply interior_maximal _ Metric.isOpen_ball
  intro z hz
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  refine ⟨(z - v) / u, hC ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_eq_norm, norm_div, hu] using hz
  · field_simp
    <;> ring

private theorem separated_of_disjoint_balls {z w : ℂ} {r : ℝ}
    (h : Disjoint (Metric.ball z r) (Metric.ball w r)) : 2 * r ≤ dist z w := by
  by_contra! hd
  apply (Set.disjoint_left.mp h) (a := (1 / 2 : ℝ) • (z + w))
  · rw [Metric.mem_ball, dist_eq_norm]
    have he : (1 / 2 : ℝ) • (z + w) - z = (1 / 2 : ℝ) • (w - z) := by module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← dist_eq_norm, dist_comm]
    linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have he : (1 / 2 : ℝ) • (z + w) - w = (1 / 2 : ℝ) • (z - w) := by module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← dist_eq_norm]
    linarith

private theorem no_eight_of_balls {C : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hin : Metric.ball 0 r ⊆ C) (hout : C ⊆ Metric.closedBall 0 (5 * r / 4)) :
    ¬ Kisses C 8 := by
  rintro ⟨u, v, hu, htouch, hcenter, hpair⟩
  have hb (i) := ball_copy_subset (hu i) hin (v := v i)
  have hc := interior_maximal hin Metric.isOpen_ball
  apply eight_centers_impossible hr v
  · intro i
    have hh := separated_of_disjoint_balls ((hcenter i).mono (hb i) hc)
    simpa [dist_eq_norm] using hh
  · intro i
    obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := htouch i
    have h₁ : ‖y‖ ≤ 5 * r / 4 := by simpa using hout hy
    have h₂ : ‖u i * y + v i‖ ≤ 5 * r / 4 := by simpa using hout hz
    have h₃ := norm_sub_le (u i * y + v i) (u i * y)
    rw [add_sub_cancel_left, norm_mul, hu i, one_mul] at h₃
    linarith
  · intro i j hij
    exact separated_of_disjoint_balls ((hpair hij).mono (hb i) (hb j))

private def clipped (t : ℝ) : Set ℂ :=
  {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ |z.re| + |z.im| ≤ 1 + t}

private def ea : ℝ := 41 / 25

private def dot (d z : ℂ) : ℝ := d.re * z.re + d.im * z.im

private theorem dot_le_norm (d z : ℂ) : dot d z ≤ ‖d‖ * ‖z‖ := by
  calc
    dot d z = ((starRingEnd ℂ) d * z).re := by simp [dot, Complex.mul_re]
    _ ≤ ‖(starRingEnd ℂ) d * z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = _ := by rw [norm_mul, Complex.norm_conj]

private def diskMap (u x : ℂ) : ℂ := u * ⟨ea * x.re, x.im⟩

private def supportVec (u d : ℂ) : ℂ := ⟨ea * dot d u, dot d (u * Complex.I)⟩

private def supportPt (u d : ℂ) : ℂ := diskMap u (‖supportVec u d‖⁻¹ • supportVec u d)

private theorem dot_diskMap (d u x : ℂ) : dot d (diskMap u x) = dot (supportVec u d) x := by
  simp [dot, diskMap, supportVec, Complex.mul_re, Complex.mul_im]
  ring

private theorem ellipse_diskMap : ellipse ea 1 = diskMap 1 '' Metric.closedBall 0 1 := by
  ext z
  change ((z.re / ea) ^ 2 + (z.im / 1) ^ 2 ≤ 1) ↔ _
  constructor
  · intro hz
    refine ⟨⟨z.re / ea, z.im⟩, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [normSq_coords]
      simpa using hz
    · apply Complex.ext <;> simp [diskMap, ea] <;> ring
  · rintro ⟨x, hx, rfl⟩
    have hs := (sq_le_sq₀ (norm_nonneg x) zero_le_one).mpr (by simpa using hx)
    rw [normSq_coords] at hs
    simp only [diskMap, one_mul, div_one]
    change (ea * x.re / ea)^2 + x.im^2 ≤ 1
    rw [mul_comm ea, mul_div_cancel_right₀ _ (by norm_num [ea] : ea ≠ 0)]
    simpa using hs

private theorem copy_diskMap (u v : ℂ) :
    copy (ellipse ea 1) u v = (fun x => diskMap u x + v) '' Metric.closedBall 0 1 := by
  rw [ellipse_diskMap]
  simp [copy, image_image, Function.comp_def, diskMap]

private theorem diskMap_support {x : ℂ} (hx : ‖x‖ ≤ 1) (u d : ℂ) :
    dot d (diskMap u x) ≤ ‖supportVec u d‖ := by
  rw [dot_diskMap]
  exact (dot_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

private theorem diskMap_support_lower {x : ℂ} (hx : ‖x‖ ≤ 1) (u d : ℂ) :
    -‖supportVec u d‖ ≤ dot d (diskMap u x) := by
  have h := diskMap_support (x := -x) (by simpa using hx) u d
  rw [dot_diskMap] at h ⊢
  simp only [dot, Complex.neg_re, Complex.neg_im] at h
  simp only [dot]
  linarith

private theorem support_arg_norm (s : ℂ) : ‖‖s‖⁻¹ • s‖ ≤ 1 := by
  by_cases hs : s = 0
  · simp [hs]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)).le

private theorem supportPt_eq (u d : ℂ) : dot d (supportPt u d) = ‖supportVec u d‖ := by
  let s := supportVec u d
  rw [supportPt, dot_diskMap]
  change dot s (‖s‖⁻¹ • s) = ‖s‖
  by_cases hs : s = 0
  · simp [hs, dot]
  have h : dot s (‖s‖⁻¹ • s) = ‖s‖⁻¹ * ‖s‖ ^ 2 := by
    rw [normSq_coords]
    simp [dot, Complex.smul_re, Complex.smul_im]
    ring
  rw [h]
  field_simp

private theorem dot_add (d x y : ℂ) : dot d (x + y) = dot d x + dot d y := by
  simp [dot, add_mul, mul_add]
  ring

private theorem dot_sub (d x y : ℂ) : dot d (x - y) = dot d x - dot d y := by
  simp [dot, sub_mul, mul_sub]
  ring

private theorem dot_strict_interior {D : Set ℂ} {d : ℂ} {c : ℝ}
    (hd : d ≠ 0) (h : ∀ x ∈ D, dot d x ≤ c) {z : ℂ} (hz : z ∈ interior D) :
    dot d z < c := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let k := ε / (2 * ‖d‖)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkdist : k * ‖d‖ = ε / 2 := by
    dsimp [k]
    field_simp
  have hw : z + k • d ∈ D := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hk, hkdist]
    linarith
  have hdot : 0 < dot d (k • d) := by
    have he : dot d (k • d) = k * ‖d‖ ^ 2 := by
      rw [normSq_coords]
      simp [dot, Complex.smul_re, Complex.smul_im]
      ring
    rw [he]
    positivity
  have hb := h _ hw
  rw [dot_add] at hb
  linarith

private theorem touching_copy (u d : ℂ) (hd : d ≠ 0) :
    let v := supportPt 1 d + supportPt u d
    (copy (ellipse ea 1) u v ∩ ellipse ea 1).Nonempty ∧
      Disjoint (interior (copy (ellipse ea 1) u v)) (interior (ellipse ea 1)) := by
  dsimp only
  refine ⟨⟨supportPt 1 d, ?_, ?_⟩, ?_⟩
  · rw [copy_diskMap]
    refine ⟨-(‖supportVec u d‖⁻¹ • supportVec u d), ?_, ?_⟩
    · simpa using support_arg_norm (supportVec u d)
    · have hn (x : ℂ) : diskMap u (-x) = -diskMap u x := by
        apply Complex.ext <;> simp [diskMap, Complex.mul_re, Complex.mul_im] <;> ring
      change diskMap u (-(‖supportVec u d‖⁻¹ • supportVec u d)) + _ = _
      rw [hn, ← supportPt]
      abel
  · rw [ellipse_diskMap]
    exact ⟨_, by simpa using support_arg_norm (supportVec 1 d), rfl⟩
  · apply Set.disjoint_left.mpr
    intro z hcopy hcentral
    have hlt : dot d z < ‖supportVec 1 d‖ := by
      apply dot_strict_interior hd _ hcentral
      rw [ellipse_diskMap]
      rintro _ ⟨x, hx, rfl⟩
      exact diskMap_support (by simpa using hx) 1 d
    have hmem := interior_subset hcopy
    rw [copy_diskMap] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    have hlow := diskMap_support_lower (by simpa using hx : ‖x‖ ≤ 1) u d
    rw [dot_add, dot_add, supportPt_eq, supportPt_eq] at hlt
    linarith

private theorem copies_separated {u u' v v' d : ℂ}
    (h : ‖supportVec u d‖ + ‖supportVec u' d‖ < dot d (v' - v)) :
    Disjoint (interior (copy (ellipse ea 1) u v)) (interior (copy (ellipse ea 1) u' v')) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hm := interior_subset hz
  have hm' := interior_subset hz'
  rw [copy_diskMap] at hm hm'
  obtain ⟨x, hx, hxe⟩ := hm
  obtain ⟨x', hx', hxe'⟩ := hm'
  have hh := diskMap_support (by simpa using hx : ‖x‖ ≤ 1) u d
  have hh' := diskMap_support_lower (by simpa using hx' : ‖x'‖ ≤ 1) u' d
  have he := congrArg (dot d) (hxe.trans hxe'.symm)
  rw [dot_add, dot_add] at he
  rw [dot_sub] at h
  linarith

private def packingRot (i : Fin 8) : ℂ :=
  ![1, ⟨3/5, 4/5⟩, Complex.I, ⟨3/5, -4/5⟩,
    1, ⟨3/5, 4/5⟩, Complex.I, ⟨3/5, -4/5⟩] i

private def packingNormal (i : Fin 8) : ℂ :=
  ![1, ⟨5, 8⟩, Complex.I, ⟨-5, 8⟩, -1, ⟨-5, -8⟩, -Complex.I, ⟨5, -8⟩] i

private noncomputable def invH₀ : ℝ := (Real.sqrt ((ea * 5)^2 + 8^2))⁻¹
private noncomputable def invH₁ : ℝ := (Real.sqrt ((ea * (47/5))^2 + (4/5)^2))⁻¹
private noncomputable def centerX : ℝ := ea^2 * 5 * invH₀ + ((3/5) * ea^2 * (47/5) - (4/5)^2) * invH₁
private noncomputable def centerY : ℝ := 8 * invH₀ + ((4/5) * ea^2 * (47/5) + (3/5) * (4/5)) * invH₁

private noncomputable def packingCenter (i : Fin 8) : ℂ :=
  ![⟨2*ea, 0⟩, ⟨centerX, centerY⟩, ⟨0, 1+ea⟩, ⟨-centerX, centerY⟩,
    ⟨-2*ea, 0⟩, ⟨-centerX, -centerY⟩, ⟨0, -(1+ea)⟩, ⟨centerX, -centerY⟩] i

private theorem packingCenter_eq (i : Fin 8) :
    packingCenter i = supportPt 1 (packingNormal i) + supportPt (packingRot i) (packingNormal i) := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [packingCenter, packingRot, packingNormal, centerX, centerY, invH₀, invH₁,
      supportPt, diskMap, supportVec, dot, Complex.mul_re, Complex.mul_im, Complex.smul_re,
      Complex.smul_im, Complex.norm_def, Complex.normSq_apply, ea] <;>
    ring_nf

private theorem inv_sqrt_bounds {s lo hi : ℝ} (hs : 0 < s) (hlo : 0 < lo) (hhi : 0 < hi)
    (hl : lo ^ 2 * s < 1) (hh : 1 < hi ^ 2 * s) :
    lo < (Real.sqrt s)⁻¹ ∧ (Real.sqrt s)⁻¹ < hi := by
  have hs' := Real.sqrt_pos.2 hs
  constructor
  · rw [← one_div]
    apply (lt_div_iff₀ hs').2
    apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
    rwa [mul_pow, Real.sq_sqrt hs.le, one_pow]
  · rw [← one_div]
    apply (div_lt_iff₀ hs').2
    apply (sq_lt_sq₀ zero_le_one (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt hs.le, one_pow]

private theorem center_bounds :
    211/100 < centerX ∧ centerX < 212/100 ∧
    203/100 < centerY ∧ centerY < 205/100 := by
  obtain ⟨h0lo, h0hi⟩ : (8729/100000 : ℝ) < invH₀ ∧ invH₀ < 8730/100000 := by
    unfold invH₀
    apply inv_sqrt_bounds <;> norm_num [ea]
  obtain ⟨h1lo, h1hi⟩ : (6478/100000 : ℝ) < invH₁ ∧ invH₁ < 6479/100000 := by
    unfold invH₁
    apply inv_sqrt_bounds <;> norm_num [ea]
  unfold centerX centerY
  norm_num [ea]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private def packingCertificate (i j : Fin 8) : ℂ × ℝ × ℝ :=
  match i.val, j.val with
  | 0, 1 => (⟨-1, 2⟩, 13/5, 13/5)
  | 0, 7 | 3, 4 => (⟨-1, -2⟩, 13/5, 13/5)
  | 4, 5 => (⟨1, -2⟩, 13/5, 13/5)
  | 1, 2 => (⟨-3, 1⟩, 343/100, 343/100)
  | 2, 3 => (⟨-3, -1⟩, 343/100, 343/100)
  | 5, 6 => (⟨3, -1⟩, 343/100, 343/100)
  | 6, 7 => (⟨3, 1⟩, 343/100, 343/100)
  | 0, 2 | 0, 6 => (-1, ea, 1)
  | 2, 4 => (-1, 1, ea)
  | 4, 6 => (1, ea, 1)
  | 0, 3 | 0, 5 | 1, 3 | 1, 4 | 1, 5 => (-1, ea, ea)
  | 0, 4 => (-1, ea, ea)
  | 1, 6 | 1, 7 | 2, 5 | 2, 6 | 2, 7 | 3, 5 | 3, 6 => (-Complex.I, ea, ea)
  | 3, 7 | 4, 7 | 5, 7 => (1, ea, ea)
  | _, _ => (0, 0, 0)

set_option maxHeartbeats 1600000 in
private theorem packing_separates (i j : Fin 8) (hij : i < j) :
    Disjoint (interior (copy (ellipse ea 1) (packingRot i) (packingCenter i)))
      (interior (copy (ellipse ea 1) (packingRot j) (packingCenter j))) := by
  let c := packingCertificate i j
  have h₁ : ‖supportVec (packingRot i) c.1‖ ≤ c.2.1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ c.2.1 by
      fin_cases i <;> fin_cases j <;> norm_num [c, packingCertificate, ea])).mp
    rw [normSq_coords]
    fin_cases i <;> fin_cases j <;>
      norm_num [c, packingCertificate, packingRot, supportVec, dot, Complex.mul_re, Complex.mul_im, ea]
  have h₂ : ‖supportVec (packingRot j) c.1‖ ≤ c.2.2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ c.2.2 by
      fin_cases i <;> fin_cases j <;> norm_num [c, packingCertificate, ea])).mp
    rw [normSq_coords]
    fin_cases i <;> fin_cases j <;>
      norm_num [c, packingCertificate, packingRot, supportVec, dot, Complex.mul_re, Complex.mul_im, ea]
  have h₃ : c.2.1 + c.2.2 < dot c.1 (packingCenter j - packingCenter i) := by
    obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := center_bounds
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals
      norm_num [c, packingCertificate, packingCenter, dot, ea]
    all_goals linarith only [hx₀, hx₁, hy₀, hy₁]
  apply copies_separated (d := c.1)
  linarith

private theorem eight_ellipse : Kisses (ellipse (41 / 25) 1) 8 := by
  change Kisses (ellipse ea 1) 8
  have hn (i : Fin 8) : packingNormal i ≠ 0 := by
    intro h
    have hc := congrArg (fun z : ℂ => z.re ^ 2 + z.im ^ 2) h
    fin_cases i <;> norm_num [packingNormal] at hc
  have ht (i : Fin 8) := touching_copy (packingRot i) (packingNormal i) (hn i)
  refine ⟨packingRot, packingCenter, ?_, ?_, ?_, ?_⟩
  · intro i
    have hs : ‖packingRot i‖ ^ 2 = 1 := by
      rw [normSq_coords]
      fin_cases i <;> norm_num [packingRot]
    nlinarith [norm_nonneg (packingRot i)]
  · intro i
    rw [packingCenter_eq]
    exact (ht i).1
  · intro i
    rw [packingCenter_eq]
    exact (ht i).2
  · intro i j hij
    obtain h | h := lt_or_gt_of_ne hij
    · exact packing_separates i j h
    · exact (packing_separates j i h).symm

private theorem clipped_closed (t : ℝ) : IsClosed (clipped t) := by
  exact ((isClosed_le Complex.continuous_re.abs continuous_const).inter
    ((isClosed_le Complex.continuous_im.abs continuous_const).inter
      (isClosed_le (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const)))

private theorem clipped_convex (t : ℝ) : Convex ℝ (clipped t) := by
  intro z hz w hw a b ha hb hab
  change |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ |z.re| + |z.im| ≤ 1 + t at hz
  change |w.re| ≤ 1 ∧ |w.im| ≤ 1 ∧ |w.re| + |w.im| ≤ 1 + t at hw
  change |(a • z + b • w).re| ≤ 1 ∧ |(a • z + b • w).im| ≤ 1 ∧
    |(a • z + b • w).re| + |(a • z + b • w).im| ≤ 1 + t
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h (x y : ℝ) : |a*x + b*y| ≤ a*|x| + b*|y| := by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  refine ⟨(h _ _).trans ?_, (h _ _).trans ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hz.1 ha, mul_le_mul_of_nonneg_left hw.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hz.2.1 ha, mul_le_mul_of_nonneg_left hw.2.1 hb]
  · have hh := add_le_add (h z.re w.re) (h z.im w.im)
    nlinarith [mul_le_mul_of_nonneg_left hz.2.2 ha, mul_le_mul_of_nonneg_left hw.2.2 hb,
      congrArg (fun x : ℝ => x * (1+t)) hab]

private theorem clipped_inner {t : ℝ} (ht : 1 / 2 ≤ t) :
    Metric.ball 0 1 ⊆ clipped t := by
  intro z hz
  have hn : ‖z‖ < 1 := by simpa using hz
  refine ⟨(Complex.abs_re_le_norm z).trans hn.le, (Complex.abs_im_le_norm z).trans hn.le, ?_⟩
  have hs := (sq_lt_sq₀ (norm_nonneg z) zero_le_one).2 hn
  rw [normSq_coords, ← sq_abs z.re, ← sq_abs z.im] at hs
  have hh : |z.re| + |z.im| ≤ 3/2 := by
    by_contra! h
    have hk := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 3/2) (by positivity)).2 h
    nlinarith [sq_nonneg (|z.re| - |z.im|)]
  linarith

private theorem clipped_outer {t : ℝ} (ht : t ≤ 3 / 4) :
    clipped t ⊆ Metric.closedBall 0 (5/4) := by
  intro z hz
  obtain ⟨hx, hy, hs⟩ : |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ |z.re| + |z.im| ≤ 1+t := hz
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [normSq_coords, ← sq_abs z.re, ← sq_abs z.im]
  by_cases hxl : |z.re| ≤ 3/4
  · have h₁ := (sq_le_sq₀ (abs_nonneg z.re) (by norm_num)).2 hxl
    have h₂ := (sq_le_sq₀ (abs_nonneg z.im) zero_le_one).2 hy
    nlinarith
  by_cases hyl : |z.im| ≤ 3/4
  · have h₁ := (sq_le_sq₀ (abs_nonneg z.re) zero_le_one).2 hx
    have h₂ := (sq_le_sq₀ (abs_nonneg z.im) (by norm_num)).2 hyl
    nlinarith
  have h₁ := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (le_of_not_ge hxl))
  have h₂ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (le_of_not_ge hyl))
  nlinarith

private def clippedArea (t : ℝ) : ℝ := 4 - 2*(1-t)^2
private def clippedPerim (t : ℝ) : ℝ := 8*t + 4*Real.sqrt 2 * (1-t)

private theorem clipped_volume {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) (3/4)) :
    volume (clipped t) = ENNReal.ofReal (clippedArea t) := by
  let S : Set (ℝ × ℝ) := {z | |z.1| ≤ 1 ∧ |z.2| ≤ 1 ∧ |z.1| + |z.2| ≤ 1+t}
  have hS : MeasurableSet S := by
    apply IsClosed.measurableSet
    exact ((isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le continuous_snd.abs continuous_const).inter
        (isClosed_le (continuous_fst.abs.add continuous_snd.abs) continuous_const)))
  have hv : volume (clipped t) = volume S := by
    exact Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet
  let f (x : ℝ) := 2 * min 1 (1+t-|x|)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hsection (x : ℝ) :
      volume (Prod.mk x ⁻¹' S) =
        (Icc (-1 : ℝ) 1).indicator (fun x => ENNReal.ofReal (f x)) x := by
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · have hxa := abs_le.mpr hx
      rw [indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' S = Icc (-(min 1 (1+t-|x|))) (min 1 (1+t-|x|)) := by
        ext y
        change (|x| ≤ 1 ∧ |y| ≤ 1 ∧ |x| + |y| ≤ 1+t) ↔ _
        change _ ↔ (-(min 1 (1+t-|x|)) ≤ y ∧ y ≤ min 1 (1+t-|x|))
        rw [← abs_le, le_min_iff]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩,
          fun h => ⟨hxa, h.1, by linarith [h.2]⟩⟩
      rw [he, Real.volume_Icc]
      congr 1
      unfold f
      ring
    · rw [indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' S = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hx (abs_le.mp (show |x| ≤ 1 from hy.1))
      rw [he, measure_empty]
  have hfI : IntegrableOn f (Icc (-1 : ℝ) 1) volume := hf.integrableOn_Icc
  rw [hv, Measure.volume_eq_prod, Measure.prod_apply hS, funext hsection,
    lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hfI]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (a := -1) (b := -t)) (hf.intervalIntegrable (μ := volume) (a := -t) (b := t))
    have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (a := -1) (b := t)) (hf.intervalIntegrable (μ := volume) (a := t) (b := 1))
    rw [← hsplit₂, ← hsplit₁]
    have hleft : (∫ x in (-1 : ℝ)..(-t), f x) = (2*(1+t)*(-t)+(-t)^2) - (2*(1+t)*(-1)+(-1)^2) := by
      trans ∫ x in (-1 : ℝ)..(-t), 2*(1+t)+2*x
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith [ht.2] : (-1 : ℝ) ≤ -t)] at hx
        dsimp [f]
        rw [abs_of_nonpos (by linarith [hx.2, ht.1]), min_eq_right (by linarith [hx.2])]
        ring
      · apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 2*(1+t)*x+x^2)
        · intro x _
          have he : 2 * (1+t) * 1 + (2 : ℝ) * x^(2-1) * 1 = 2*(1+t)+2*x := by ring
          rw [← he]
          exact (((hasDerivAt_id x).const_mul (2*(1+t))).add ((hasDerivAt_id x).pow 2))
        · exact (by fun_prop : Continuous fun x : ℝ => 2*(1+t)+2*x).intervalIntegrable _ _
    have hright : (∫ x in t..(1 : ℝ), f x) = (2*(1+t)*1-1^2) - (2*(1+t)*t-t^2) := by
      trans ∫ x in t..(1 : ℝ), 2*(1+t)-2*x
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith [ht.2] : t ≤ 1)] at hx
        dsimp [f]
        rw [abs_of_nonneg (by linarith [hx.1, ht.1]), min_eq_right (by linarith [hx.1])]
        ring
      · apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 2*(1+t)*x-x^2)
        · intro x _
          have he : 2 * (1+t) * 1 - (2 : ℝ) * x^(2-1) * 1 = 2*(1+t)-2*x := by ring
          rw [← he]
          exact (((hasDerivAt_id x).const_mul (2*(1+t))).sub ((hasDerivAt_id x).pow 2))
        · exact (by fun_prop : Continuous fun x : ℝ => 2*(1+t)-2*x).intervalIntegrable _ _
    have hmid : (∫ x in (-t)..t, f x) = (t-(-t))*2 := by
      trans ∫ _x in (-t)..t, (2 : ℝ)
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith [ht.1] : -t ≤ t)] at hx
        have hh : |x| ≤ t := abs_le.mpr hx
        dsimp [f]
        rw [min_eq_left (by linarith)]
        ring
      · simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hleft, hmid, hright]
    congr 1
    unfold clippedArea
    ring
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    have hh := abs_le.mpr (show x ∈ Icc (-1 : ℝ) 1 from hx)
    dsimp [f]
    exact mul_nonneg (by norm_num) (le_min (by norm_num) (by linarith [ht.1]))

private abbrev lengthMeasure : Measure ℂ := Measure.hausdorffMeasure 1

private theorem len_singleton (z : ℂ) : lengthMeasure ({z} : Set ℂ) = 0 := by
  let f (x : ℝ) := z + (x : ℂ)
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by
    have he : f x - f y = ((x-y : ℝ) : ℂ) := by
      simp only [f, add_sub_add_left_eq_sub, Complex.ofReal_sub]
    rw [dist_eq_norm, dist_eq_norm, he, Complex.norm_real]
  have he : ({z} : Set ℂ) = f '' ({0} : Set ℝ) := by simp [f]
  rw [he, hf.hausdorffMeasure_image (Or.inl (by norm_num)), hausdorffMeasure_real]
  exact measure_singleton 0

private theorem len_union {s t : Set ℂ} (ht : MeasurableSet t) (h : (s ∩ t).Finite) :
    lengthMeasure (s ∪ t) = lengthMeasure s + lengthMeasure t := by
  apply measure_union₀ ht.nullMeasurableSet
  letI : NullSingletonClass lengthMeasure := ⟨len_singleton⟩
  exact h.measure_zero _

private def flipX (z : ℂ) : ℂ := ⟨-z.re, z.im⟩
private def flipY (z : ℂ) : ℂ := ⟨z.re, -z.im⟩

private theorem len_split {s : Set ℂ} (hs : MeasurableSet s)
    {f : ℂ → ℂ} (hf : Isometry f) (hff : Function.Involutive f)
    {p : ℂ → ℝ} (hp : Continuous p) (hpf : ∀ z, p (f z) = - p z)
    (hfs : ∀ z, f z ∈ s ↔ z ∈ s)
    (hfin : (s ∩ {z | p z = 0}).Finite) :
    lengthMeasure s = 2 * lengthMeasure (s ∩ {z | 0 ≤ p z}) := by
  let a := s ∩ {z | 0 ≤ p z}
  let b := s ∩ {z | p z ≤ 0}
  have hb : MeasurableSet b := hs.inter (isClosed_le hp continuous_const).measurableSet
  have hU : s = a ∪ b := by
    ext z
    change z ∈ s ↔ (z ∈ s ∧ 0 ≤ p z) ∨ (z ∈ s ∧ p z ≤ 0)
    constructor
    · intro hz
      exact (le_total 0 (p z)).elim (fun h => Or.inl ⟨hz,h⟩) (fun h => Or.inr ⟨hz,h⟩)
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  have hass : b = f '' a := by
    ext z
    constructor
    · intro hz
      refine ⟨f z, ⟨(hfs z).2 hz.1, ?_⟩, hff z⟩
      change 0 ≤ p (f z)
      rw [hpf]
      exact neg_nonneg.mpr hz.2
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hfs z).2 hz.1, ?_⟩
      change p (f z) ≤ 0
      rw [hpf]
      exact neg_nonpos.mpr hz.2
  have hfin' : (a ∩ b).Finite := hfin.subset (by
    rintro z ⟨⟨hz,h₁⟩,⟨_,h₂⟩⟩
    exact ⟨hz, le_antisymm h₂ h₁⟩)
  calc
    lengthMeasure s = lengthMeasure (a ∪ b) := congrArg lengthMeasure hU
    _ = lengthMeasure a + lengthMeasure b := len_union hb hfin'
    _ = 2 * lengthMeasure a := by
      rw [hass, hf.hausdorffMeasure_image (Or.inl (by norm_num)), two_mul]

private theorem first_quadrant_length {s : Set ℂ} (hs : MeasurableSet s)
    (hx : ∀ z, flipX z ∈ s ↔ z ∈ s) (hy : ∀ z, flipY z ∈ s ↔ z ∈ s)
    (hfx : (s ∩ {z | z.re = 0}).Finite) (hfy : (s ∩ {z | z.im = 0}).Finite) :
    lengthMeasure s = 4 * lengthMeasure (s ∩ {z | 0 ≤ z.im} ∩ {z | 0 ≤ z.re}) := by
  have hisoX : Isometry flipX := Isometry.of_dist_eq fun z w => by
    simp only [dist_eq_norm]
    apply norm_eq_of_coordSq
    simp [flipX]
    ring
  have hisoY : Isometry flipY := Isometry.of_dist_eq fun z w => by
    simp only [dist_eq_norm]
    apply norm_eq_of_coordSq
    simp [flipY]
    ring
  have hiy : Function.Involutive flipY := by intro z; apply Complex.ext <;> simp [flipY]
  have hix : Function.Involutive flipX := by intro z; apply Complex.ext <;> simp [flipX]
  have h₁ := len_split hs hisoY hiy Complex.continuous_im (fun _ => rfl) hy hfy
  have hs' : MeasurableSet (s ∩ {z : ℂ | 0 ≤ z.im}) :=
    hs.inter ((isClosed_le continuous_const Complex.continuous_im).measurableSet)
  have hx' (z : ℂ) : flipX z ∈ s ∩ {z : ℂ | 0 ≤ z.im} ↔ z ∈ s ∩ {z : ℂ | 0 ≤ z.im} := by
    change (flipX z ∈ s ∧ 0 ≤ z.im) ↔ (z ∈ s ∧ 0 ≤ z.im)
    rw [hx]
  have hfx' : ((s ∩ {z : ℂ | 0 ≤ z.im}) ∩ {z | z.re = 0}).Finite :=
    hfx.subset (fun _ hz => ⟨hz.1.1, hz.2⟩)
  rw [h₁, len_split hs' hisoX hix Complex.continuous_re (fun _ => rfl) hx' hfx', ← mul_assoc]
  norm_num

private theorem curve_length_lower {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ENNReal.ofReal (dist (f a) (f b)) ≤ lengthMeasure (f '' Icc a b) := by
  let g (z : ℂ) := dist z (f a)
  have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [g, Real.dist_eq] using abs_dist_sub_le x y (f a)
  have hI : Icc 0 (dist (f a) (f b)) ⊆ g '' (f '' Icc a b) := by
    rw [image_image]
    simpa [g, dist_comm] using intermediate_value_Icc hab (hg.continuous.comp_continuousOn hf)
  have hle := hg.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (f '' Icc a b)
  have hmeas := measure_mono (μ := (Measure.hausdorffMeasure 1 : Measure ℝ)) hI
  rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero] at hmeas
  exact hmeas.trans (by simpa using hle)

private def edge (a b : ℂ) : Set ℂ :=
  (fun s : ℝ => a + s • (b-a)) '' Icc 0 1

private theorem edge_compact (a b : ℂ) : IsCompact (edge a b) :=
  isCompact_Icc.image (by fun_prop)

private theorem edge_length {a b : ℂ} (hab : a ≠ b) :
    lengthMeasure (edge a b) = ENNReal.ofReal (dist a b) := by
  let d := dist a b
  have hd : 0 < d := dist_pos.mpr hab
  let g (s : ℝ) := a + (s / d) • (b-a)
  have hnorm : ‖b-a‖ = d := by rw [← dist_eq_norm, dist_comm]
  have hg : Isometry g := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, Real.dist_eq]
    have he : g x - g y = ((x-y)/d) • (b-a) := by
      simp only [g, sub_div]
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd, hnorm, div_mul_cancel₀ _ hd.ne']
  have him : edge a b = g '' Icc 0 d := by
    unfold edge
    ext z
    constructor
    · rintro ⟨s, ⟨hs,hs'⟩, rfl⟩
      refine ⟨s*d, ⟨mul_nonneg hs hd.le, by simpa using mul_le_mul_of_nonneg_right hs' hd.le⟩, ?_⟩
      change a + ((s*d)/d) • (b-a) = _
      rw [mul_div_cancel_right₀ _ hd.ne']
    · rintro ⟨s, ⟨hs,hs'⟩, rfl⟩
      exact ⟨s/d, ⟨div_nonneg hs hd.le, (div_le_one₀ hd).2 hs'⟩, rfl⟩
  rw [him, hg.hausdorffMeasure_image (Or.inl (by norm_num)), hausdorffMeasure_real, Real.volume_Icc, sub_zero]

private theorem mem_clipped_frontier {t : ℝ} {z : ℂ} :
    z ∈ frontier (clipped t) ↔ z ∈ clipped t ∧
      (|z.re| = 1 ∨ |z.im| = 1 ∨ |z.re| + |z.im| = 1+t) := by
  rw [frontier, (clipped_closed t).closure_eq]
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_contra! h
    exact hn (interior_maximal
      (t := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.re|+|z.im| < 1+t})
      (show {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.re|+|z.im| < 1+t} ⊆ clipped t from
        fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩)
      ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
        ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
          (isOpen_lt (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const)))
      ⟨lt_of_le_of_ne hz.1 h.1, lt_of_le_of_ne hz.2.1 h.2.1, lt_of_le_of_ne hz.2.2 h.2.2⟩)
  · rintro ⟨hz, he⟩
    refine ⟨hz, ?_⟩
    intro hi
    let a : ℝ := if 0 ≤ z.re then 1 else -1
    let b : ℝ := if 0 ≤ z.im then 1 else -1
    have ha (x : ℝ) : a*x ≤ |x| := by unfold a; split <;> linarith [le_abs_self x, neg_le_abs x]
    have hb (x : ℝ) : b*x ≤ |x| := by unfold b; split <;> linarith [le_abs_self x, neg_le_abs x]
    have haz : a*z.re = |z.re| := by unfold a; split <;> simp_all [abs_of_nonneg, abs_of_neg]
    have hbz : b*z.im = |z.im| := by unfold b; split <;> simp_all [abs_of_nonneg, abs_of_neg]
    have ha₀ : a ≠ 0 := by unfold a; split <;> norm_num
    have hb₀ : b ≠ 0 := by unfold b; split <;> norm_num
    rcases he with h | h | h
    · have hd : (⟨a, 0⟩ : ℂ) ≠ 0 := fun he => ha₀ (congrArg Complex.re he)
      have he := dot_strict_interior hd (c := 1)
        (fun x hx => by simpa [dot] using (ha x.re).trans hx.1) hi
      simpa [dot, haz, h] using he
    · have hd : (⟨0, b⟩ : ℂ) ≠ 0 := fun he => hb₀ (congrArg Complex.im he)
      have he := dot_strict_interior hd (c := 1)
        (fun x hx => by simpa [dot] using (hb x.im).trans hx.2.1) hi
      simpa [dot, hbz, h] using he
    · have hd : (⟨a, b⟩ : ℂ) ≠ 0 := fun he => ha₀ (congrArg Complex.re he)
      have he := dot_strict_interior hd (c := 1+t)
        (fun x hx => (add_le_add (ha x.re) (hb x.im)).trans hx.2.2) hi
      simpa [dot, haz, hbz, h] using he

private theorem clipped_perimeter {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) (3/4)) :
    Measure.hausdorffMeasure 1 (frontier (clipped t)) = ENNReal.ofReal (clippedPerim t) := by
  let a : ℂ := 1
  let b : ℂ := ⟨1,t⟩
  let c : ℂ := ⟨t,1⟩
  let d : ℂ := Complex.I
  have H (z : ℂ) (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) :
      z ∈ frontier (clipped t) ↔
        z.re ≤ 1 ∧ z.im ≤ 1 ∧ z.re + z.im ≤ 1+t ∧
          (z.re = 1 ∨ z.im = 1 ∨ z.re+z.im = 1+t) := by
    rw [mem_clipped_frontier]
    simp only [clipped, mem_setOf_eq, abs_of_nonneg hx, abs_of_nonneg hy]
    tauto
  have edge₁ (z : ℂ) : z ∈ edge a b ↔ z.re = 1 ∧ 0 ≤ z.im ∧ z.im ≤ t := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hu with ⟨hu₁,hu₂⟩
      simp [a,b,Complex.smul_re,Complex.smul_im]
      exact ⟨mul_nonneg hu₁ (by linarith [ht.1]), by nlinarith [mul_nonneg (show 0 ≤ t by linarith [ht.1]) (show 0 ≤ 1-u by linarith)]⟩
    · rintro ⟨hz, hzl, hzu⟩
      have ht₀ : 0 < t := by linarith [ht.1]
      refine ⟨z.im/t, ⟨div_nonneg hzl ht₀.le, (div_le_one₀ ht₀).2 hzu⟩, ?_⟩
      apply Complex.ext <;> simp [a,b,Complex.smul_re,Complex.smul_im,hz, div_mul_cancel₀ _ ht₀.ne']
  have edge₃ (z : ℂ) : z ∈ edge c d ↔ z.im = 1 ∧ 0 ≤ z.re ∧ z.re ≤ t := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hu with ⟨hu₁,hu₂⟩
      simp [c,d,Complex.smul_re,Complex.smul_im]
      constructor <;> nlinarith [mul_nonneg (show 0 ≤ t by linarith [ht.1]) hu₁,
        mul_nonneg (show 0 ≤ t by linarith [ht.1]) (show 0 ≤ 1-u by linarith)]
    · rintro ⟨hz, hzl, hzu⟩
      have ht₀ : 0 < t := by linarith [ht.1]
      refine ⟨(t-z.re)/t, ⟨div_nonneg (by linarith) ht₀.le, (div_le_one₀ ht₀).2 (by linarith)⟩, ?_⟩
      apply Complex.ext <;> simp [c,d,Complex.smul_re,Complex.smul_im,hz]
      field_simp
      ring
  have edge₂ (z : ℂ) : z ∈ edge b c ↔ z.re+z.im = 1+t ∧ t ≤ z.im ∧ z.im ≤ 1 := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hu with ⟨hu₁,hu₂⟩
      simp only [b,c,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.sub_re,Complex.sub_im,smul_eq_mul]
      exact ⟨by ring,
        by nlinarith [mul_nonneg hu₁ (show 0 ≤ 1-t by linarith [ht.2])],
        by nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ 1-t by linarith [ht.2])]⟩
    · rintro ⟨hz, hzl, hzu⟩
      have ht₀ : 0 < 1-t := by linarith [ht.2]
      let u := (z.im-t)/(1-t)
      have hu : u*(1-t) = z.im-t := div_mul_cancel₀ _ ht₀.ne'
      refine ⟨u, ⟨div_nonneg (by linarith) ht₀.le, (div_le_one₀ ht₀).2 (by linarith)⟩, ?_⟩
      apply Complex.ext <;> simp [b,c,Complex.smul_re,Complex.smul_im] <;> nlinarith
  have hfront : frontier (clipped t) ∩ {z : ℂ | 0 ≤ z.im} ∩ {z | 0 ≤ z.re} =
      (edge a b ∪ edge b c) ∪ edge c d := by
    ext z
    simp only [mem_inter_iff, mem_setOf_eq, mem_union, edge₁, edge₂, edge₃]
    constructor
    · rintro ⟨⟨hz,hy⟩,hx⟩
      obtain ⟨h₁,h₂,h₃,he⟩ := (H z hx hy).1 hz
      rcases he with h | h | h
      · exact Or.inl (Or.inl ⟨h,hy,by linarith⟩)
      · exact Or.inr ⟨h,hx,by linarith⟩
      · exact Or.inl (Or.inr ⟨h,by linarith,h₂⟩)
    · intro hz
      rcases hz with ((⟨h,hl,hu⟩ | ⟨h,hl,hu⟩) | ⟨h,hl,hu⟩)
      · have hx : 0 ≤ z.re := by linarith
        exact ⟨⟨(H z hx hl).2 ⟨h.le, by linarith [ht.2], by linarith, Or.inl h⟩,hl⟩,hx⟩
      · have hx : 0 ≤ z.re := by linarith [ht.1]
        have hy : 0 ≤ z.im := by linarith [ht.1]
        exact ⟨⟨(H z hx hy).2 ⟨by linarith,hu,h.le,Or.inr (Or.inr h)⟩,hy⟩,hx⟩
      · have hy : 0 ≤ z.im := by linarith
        exact ⟨⟨(H z hl hy).2 ⟨by linarith [ht.2],h.le,by linarith,Or.inr (Or.inl h)⟩,hy⟩,hl⟩
  have hfx : ((frontier (clipped t)) ∩ {z : ℂ | z.re = 0}).Finite := by
    apply (Set.finite_singleton (Complex.I : ℂ)).insert (-Complex.I) |>.subset
    rintro z ⟨hz,he⟩
    change z.re = 0 at he
    obtain ⟨hc, h⟩ := mem_clipped_frontier.1 hz
    change |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ _ at hc
    rw [he, abs_zero, zero_add] at h
    have hi : |z.im| = 1 := by rcases h with h|h|h <;> linarith [hc.2.1,ht.1]
    rcases eq_or_eq_neg_of_abs_eq hi with h | h
    · right
      exact Complex.ext he h
    · left
      exact Complex.ext (by simp [he]) (by simpa using h)
  have hfy : ((frontier (clipped t)) ∩ {z : ℂ | z.im = 0}).Finite := by
    apply (Set.finite_singleton (1 : ℂ)).insert (-1) |>.subset
    rintro z ⟨hz,he⟩
    change z.im = 0 at he
    obtain ⟨hc, h⟩ := mem_clipped_frontier.1 hz
    change |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ _ at hc
    rw [he, abs_zero, add_zero] at h
    have hi : |z.re| = 1 := by rcases h with h|h|h <;> linarith [hc.1,ht.1]
    rcases eq_or_eq_neg_of_abs_eq hi with h | h
    · right
      exact Complex.ext h he
    · left
      exact Complex.ext (by simpa using h) (by simp [he])
  have h₁ : (edge a b ∩ edge b c).Finite := (Set.finite_singleton b).subset (by
    intro z hz
    obtain ⟨h₁,_,_⟩ := (edge₁ z).1 hz.1
    obtain ⟨h₂,_,_⟩ := (edge₂ z).1 hz.2
    apply Complex.ext h₁
    dsimp [b]
    linarith)
  have h₂ : ((edge a b ∪ edge b c) ∩ edge c d).Finite := (Set.finite_singleton c).subset (by
    rintro z ⟨(hz|hz),hw⟩
    · obtain ⟨h₁,_,_⟩ := (edge₁ z).1 hz
      obtain ⟨_,_,h₂⟩ := (edge₃ z).1 hw
      linarith [ht.2]
    · obtain ⟨h₁,_,_⟩ := (edge₂ z).1 hz
      obtain ⟨h₂,_,_⟩ := (edge₃ z).1 hw
      apply Complex.ext _ h₂
      dsimp [c]
      linarith)
  rw [first_quadrant_length isClosed_frontier.measurableSet
    (fun z => by rw [mem_clipped_frontier, mem_clipped_frontier]; simp [clipped, flipX])
    (fun z => by rw [mem_clipped_frontier, mem_clipped_frontier]; simp [clipped, flipY]) hfx hfy, hfront,
    len_union (edge_compact c d).isClosed.measurableSet h₂,
    len_union (edge_compact b c).isClosed.measurableSet h₁]
  have hd₁ : dist a b = t := by
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
    simpa [a,b,pow_two, abs_of_nonneg (show 0 ≤ t by linarith [ht.1])] using
      Real.sqrt_sq_eq_abs t
  have hd₃ : dist c d = t := by
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
    simpa [c,d,pow_two, abs_of_nonneg (show 0 ≤ t by linarith [ht.1])] using
      Real.sqrt_sq_eq_abs t
  have hd₂ : dist b c = Real.sqrt 2 * (1-t) := by
    rw [dist_eq_norm]
    have he : ‖b-c‖^2 = (Real.sqrt 2 * (1-t))^2 := by
      rw [normSq_coords, mul_pow, Real.sq_sqrt (by norm_num)]
      simp [b,c]
      ring
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (show 0 ≤ Real.sqrt 2 * (1-t) from mul_nonneg (by positivity) (by linarith [ht.2]))).mp he.le)
      ((sq_le_sq₀ (show 0 ≤ Real.sqrt 2 * (1-t) from mul_nonneg (by positivity) (by linarith [ht.2])) (norm_nonneg _)).mp he.ge)
  have hab : a ≠ b := dist_pos.mp (by rw [hd₁]; linarith [ht.1])
  have hbc : b ≠ c := dist_pos.mp (by rw [hd₂]; exact mul_pos (by positivity) (by linarith [ht.2]))
  have hcd : c ≠ d := dist_pos.mp (by rw [hd₃]; linarith [ht.1])
  rw [edge_length hab, edge_length hbc, edge_length hcd, hd₁, hd₂, hd₃]
  have hnon : 0 ≤ t := by linarith [ht.1]
  have hnon' : 0 ≤ Real.sqrt 2 * (1-t) := mul_nonneg (by positivity) (by linarith [ht.2])
  rw [← ENNReal.ofReal_add hnon hnon', ← ENNReal.ofReal_add (add_nonneg hnon hnon') hnon,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  unfold clippedPerim
  ring

private def axisScale : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := ⟨ea * z.re, z.im⟩
  invFun z := ⟨z.re / ea, z.im⟩
  left_inv z := by apply Complex.ext <;> simp [ea] <;> ring
  right_inv z := by apply Complex.ext <;> simp [ea] <;> ring
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' r z := by apply Complex.ext <;> simp [Complex.smul_re, Complex.smul_im] <;> ring

private theorem axisScale_eq (z : ℂ) : axisScale z = diskMap 1 z := by simp [axisScale, diskMap]

private theorem ellipse_volume : volume (ellipse ea 1) = ENNReal.ofReal (Real.pi * ea) := by
  rw [ellipse_diskMap, show diskMap 1 = ⇑axisScale.toLinearMap from funext fun z => (axisScale_eq z).symm,
    Measure.addHaar_image_linearMap, Complex.volume_closedBall]
  have hd : LinearMap.det axisScale.toLinearMap = ea := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, axisScale, ea]
  rw [hd, abs_of_pos (by norm_num [ea])]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [show (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
    ← ENNReal.ofReal_mul (by norm_num [ea]), mul_comm]

private theorem ellipse_frontier :
    frontier (ellipse ea 1) = axisScale '' Metric.sphere 0 1 := by
  rw [ellipse_diskMap, show diskMap 1 = ⇑axisScale from funext fun z => (axisScale_eq z).symm]
  exact (axisScale.toContinuousLinearEquiv.toHomeomorph.image_frontier _).symm.trans
    (congrArg (fun s => axisScale '' s) (frontier_closedBall (0 : ℂ) one_ne_zero))

private theorem mem_ellipse_frontier {z : ℂ} :
    z ∈ frontier (ellipse ea 1) ↔ (z.re / ea)^2 + z.im^2 = 1 := by
  rw [ellipse_frontier]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hn : ‖w‖ = 1 := by simpa using hw
    have h := normSq_coords w
    rw [hn, one_pow] at h
    simpa [axisScale, ea] using h.symm
  · intro hz
    refine ⟨axisScale.symm z, ?_, axisScale.apply_symm_apply z⟩
    have h : ‖axisScale.symm z‖ ^ 2 = 1 := by
      rw [normSq_coords]
      exact hz
    have he : ‖axisScale.symm z‖ = 1 := by nlinarith [norm_nonneg (axisScale.symm z)]
    simpa using he

private def ellipseGraph (x : ℝ) : ℂ := ⟨x, Real.sqrt (1-(x/ea)^2)⟩

private theorem ellipseGraph_continuous : Continuous ellipseGraph := by
  have he (x : ℝ) : ellipseGraph x = (x : ℂ) + (Real.sqrt (1-(x/ea)^2) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [ellipseGraph, Complex.mul_re, Complex.mul_im]
  rw [show ellipseGraph = _ from funext he]
  fun_prop

private theorem curve_adjacent_add {f : ℝ → ℂ} (hf : Continuous f) (hi : Function.Injective f)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    lengthMeasure (f '' Icc a c) =
      lengthMeasure (f '' Icc a b) + lengthMeasure (f '' Icc b c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc, image_union]
  refine len_union (isCompact_Icc.image hf).isClosed.measurableSet
    ((Set.finite_singleton (f b)).subset ?_)
  rintro z ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
  have hxy := hi he
  have heq : x = b := by have h₁ := hx.2; have h₂ := hy.1; linarith
  rw [heq]
  exact mem_singleton _

private theorem ellipse_perim_lower :
    ENNReal.ofReal (83/10 : ℝ) ≤ lengthMeasure (frontier (ellipse ea 1)) := by
  let s := frontier (ellipse ea 1)
  have hfx : (s ∩ {z : ℂ | z.re = 0}).Finite := ((Set.finite_singleton Complex.I).insert (-Complex.I)).subset (by
    rintro z ⟨hz,hx⟩
    change z.re = 0 at hx
    have hh := mem_ellipse_frontier.1 hz
    rw [hx, zero_div, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at hh
    have he : z.im = 1 ∨ z.im = -1 := by
      have h := mul_eq_zero.mp (show (z.im-1)*(z.im+1)=0 by nlinarith)
      exact h.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
    rcases he with h | h
    · right
      exact Complex.ext hx h
    · left
      exact Complex.ext (by simp [hx]) (by simpa using h))
  have hfy : (s ∩ {z : ℂ | z.im = 0}).Finite :=
    ((Set.finite_singleton (ea : ℂ)).insert (-(ea : ℂ))).subset (by
      rintro z ⟨hz,hy⟩
      change z.im = 0 at hy
      have hh := mem_ellipse_frontier.1 hz
      rw [hy, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at hh
      have he : z.re / ea = 1 ∨ z.re / ea = -1 := by
        have h := mul_eq_zero.mp (show (z.re/ea-1)*(z.re/ea+1)=0 by nlinarith)
        exact h.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
      rcases he with h | h
      · right
        exact Complex.ext (by simpa using (div_eq_iff (by norm_num [ea])).mp h) hy
      · left
        exact Complex.ext (by simpa using (div_eq_iff (by norm_num [ea])).mp h) (by simp [hy]))
  have hq := first_quadrant_length (s := s) isClosed_frontier.measurableSet
    (fun z => by simp [s, mem_ellipse_frontier, flipX, neg_div])
    (fun z => by simp [s, mem_ellipse_frontier, flipY]) hfx hfy
  have him : ellipseGraph '' Icc 0 ea ⊆ s ∩ {z | 0 ≤ z.im} ∩ {z | 0 ≤ z.re} := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨mem_ellipse_frontier.2 ?_, Real.sqrt_nonneg _⟩,hx.1⟩
    change (x/ea)^2 + (Real.sqrt (1-(x/ea)^2))^2 = 1
    have hp : 0 < ea := by norm_num [ea]
    have hu : (x/ea)^2 ≤ 1 := by
      simpa using (sq_le_sq₀ (div_nonneg hx.1 hp.le) zero_le_one).2 ((div_le_one₀ hp).2 hx.2)
    rw [Real.sq_sqrt (sub_nonneg.2 hu)]
    ring
  let b := ea * (8/17)
  let c := ea * (15/17)
  have hab : 0 ≤ b := by norm_num [b,ea]
  have hbc : b ≤ c := by norm_num [b,c,ea]
  have hcd : c ≤ ea := by norm_num [c,ea]
  have hinj : Function.Injective ellipseGraph := fun _ _ h => congrArg Complex.re h
  have hu := curve_adjacent_add ellipseGraph_continuous hinj hab hbc
  have hv := curve_adjacent_add ellipseGraph_continuous hinj (hab.trans hbc) hcd
  have h0 : ellipseGraph 0 = Complex.I := by
    apply Complex.ext <;> norm_num [ellipseGraph]
  have h1 : ellipseGraph b = ⟨b,15/17⟩ := by
    refine Complex.ext ?_ ?_
    · rfl
    · change Real.sqrt (1-(b/ea)^2) = 15/17
      rw [show 1-(b/ea)^2 = (15/17:ℝ)^2 by norm_num [b,ea], Real.sqrt_sq (by norm_num)]
  have h2 : ellipseGraph c = ⟨c,8/17⟩ := by
    refine Complex.ext ?_ ?_
    · rfl
    · change Real.sqrt (1-(c/ea)^2) = 8/17
      rw [show 1-(c/ea)^2 = (8/17:ℝ)^2 by norm_num [c,ea], Real.sqrt_sq (by norm_num)]
  have h3 : ellipseGraph ea = ⟨ea,0⟩ := by
    refine Complex.ext ?_ ?_
    · rfl
    · norm_num [ellipseGraph,ea]
  have hd₁ : (78/100 : ℝ) ≤ dist (ellipseGraph 0) (ellipseGraph b) := by
    rw [h0,h1,dist_eq_norm]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [normSq_coords]
    norm_num [b,ea]
  have hd₂ : (79/100 : ℝ) ≤ dist (ellipseGraph b) (ellipseGraph c) := by
    rw [h1,h2,dist_eq_norm]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [normSq_coords]
    norm_num [b,c,ea]
  have hd₃ : (505/1000 : ℝ) ≤ dist (ellipseGraph c) (ellipseGraph ea) := by
    rw [h2,h3,dist_eq_norm]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [normSq_coords]
    norm_num [c,ea]
  have h₁ := (ENNReal.ofReal_le_ofReal hd₁).trans (curve_length_lower hab ellipseGraph_continuous.continuousOn)
  have h₂ := (ENNReal.ofReal_le_ofReal hd₂).trans (curve_length_lower hbc ellipseGraph_continuous.continuousOn)
  have h₃ := (ENNReal.ofReal_le_ofReal hd₃).trans (curve_length_lower hcd ellipseGraph_continuous.continuousOn)
  have hadd := add_le_add (add_le_add h₁ h₂) h₃
  rw [← hu, ← hv, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hadd
  rw [show frontier (ellipse ea 1) = s from rfl, hq,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  have he : (83/10 : ℝ) = 4 * (78/100 + 79/100 + 505/1000) := by norm_num
  rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  exact mul_le_mul_right (hadd.trans (measure_mono him)) _

private theorem curve_length_upper {f : ℝ → ℂ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x y : ℝ, x ≤ y → dist (f x) (f y) ≤ g y-g x) :
    lengthMeasure (f '' Icc a b) ≤ ENNReal.ofReal (g b-g a) := by
  classical
  let S := g '' Icc a b
  let F (y : ℝ) : ℂ := if h : y ∈ S then f h.choose else 0
  have he' (x : ℝ) (hx : x ∈ Icc a b) : F (g x) = f x := by
    have hmem : g x ∈ S := mem_image_of_mem _ hx
    dsimp only [F]
    rw [dif_pos hmem]
    have hEq : g hmem.choose = g x := hmem.choose_spec.2
    apply dist_eq_zero.mp
    rcases le_total hmem.choose x with h|h
    · have hh := hd _ _ h
      rw [hEq, sub_self] at hh
      exact le_antisymm hh dist_nonneg
    · have hh := hd _ _ h
      rw [hEq, sub_self] at hh
      rw [dist_comm]
      exact le_antisymm hh dist_nonneg
  have hLip : LipschitzOnWith 1 F S := LipschitzOnWith.of_dist_le_mul (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he' x hx, he' y hy, NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with h|h
    · exact (hd x y h).trans (by simpa only [neg_sub] using neg_le_abs (g x - g y))
    · rw [dist_comm]
      exact (hd y x h).trans (le_abs_self _))
  have hIm : f '' Icc a b ⊆ F '' S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨g x,mem_image_of_mem _ hx,he' x hx⟩
  have hS : S ⊆ Icc (g a) (g b) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨by linarith [hd a x hx.1, (show 0 ≤ dist (f a) (f x) from dist_nonneg)],
      by linarith [hd x b hx.2, (show 0 ≤ dist (f x) (f b) from dist_nonneg)]⟩
  have hh := hLip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
  have hm := measure_mono (μ := (Measure.hausdorffMeasure 1 : Measure ℝ)) hS
  rw [hausdorffMeasure_real, Real.volume_Icc] at hm
  have hle : lengthMeasure (F '' S) ≤ (Measure.hausdorffMeasure 1 : Measure ℝ) S := by simpa using hh
  exact (measure_mono hIm).trans (hle.trans (by simpa only [hausdorffMeasure_real] using hm))

private def ellipseCurve (x : ℝ) : ℂ :=
  ((ea * Real.cos x : ℝ) : ℂ) + (Real.sin x : ℂ) * Complex.I

private def ellipseVelocity (x : ℝ) : ℂ :=
  ((-ea * Real.sin x : ℝ) : ℂ) + (Real.cos x : ℂ) * Complex.I

private theorem ellipseCurve_deriv (x : ℝ) : HasDerivAt ellipseCurve (ellipseVelocity x) x := by
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((Real.hasDerivAt_cos x).const_mul ea)
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_sin x)).mul_const Complex.I
  have he : Complex.ofRealCLM (ea * -Real.sin x) + Complex.ofRealCLM (Real.cos x) * Complex.I =
      ellipseVelocity x := by
    change ((ea * -Real.sin x : ℝ) : ℂ) + (Real.cos x : ℂ) * Complex.I = _
    rw [show ea * -Real.sin x = -ea * Real.sin x by ring]
    rfl
  rw [← he]
  exact h₁.add h₂

private theorem ellipse_perim_upper :
    lengthMeasure (frontier (ellipse ea 1)) ≤ ENNReal.ofReal (427/50 : ℝ) := by
  let k := Real.sqrt ((ea^2+1)/2)
  have hk : 0 < k := by dsimp [k]; positivity
  have hks : k^2 = (ea^2+1)/2 := Real.sq_sqrt (by positivity)
  let c := (ea^2-1)/(8*k)
  let g (x : ℝ) := k*x - c*Real.sin (2*x)
  let g' (x : ℝ) := k - 2*c*Real.cos (2*x)
  have hgd (x : ℝ) : HasDerivAt g (g' x) x := by
    have hs := (Real.hasDerivAt_sin (2*x)).comp x ((hasDerivAt_id x).const_mul 2)
    have he : k * 1 - c * (Real.cos (2*x) * (2*1)) = g' x := by dsimp [g']; ring
    rw [← he]
    exact ((hasDerivAt_id x).const_mul k).sub (hs.const_mul c)
  have hm (x : ℝ) : ‖ellipseVelocity x‖ ≤ g' x := by
    let n := ‖ellipseVelocity x‖
    have hns : n^2 = (ea^2+1)/2 - (ea^2-1)/2*Real.cos (2*x) := by
      dsimp [n]
      rw [normSq_coords]
      simp only [ellipseVelocity, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq x, congrArg (fun t : ℝ => ea^2*t) (Real.sin_sq_add_cos_sq x)]
    have he : 2*k*g' x = k^2+n^2 := by
      dsimp [g',c]
      rw [hns, ← hks]
      field_simp
      ring
    change n ≤ g' x
    apply le_of_mul_le_mul_left _ (show 0 < 2*k by positivity)
    rw [he]
    nlinarith [sq_nonneg (n-k)]
  have hdist (a b : ℝ) (hab : a ≤ b) : dist (ellipseCurve a) (ellipseCurve b) ≤ g b-g a := by
    have hv : Continuous ellipseVelocity := by unfold ellipseVelocity; fun_prop
    have hg : Continuous g' := by dsimp [g']; fun_prop
    have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ellipseCurve_deriv x) (hv.intervalIntegrable a b)
    have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hgd x) (hg.intervalIntegrable a b)
    rw [dist_comm, dist_eq_norm, ← h₁, ← h₂]
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab (hv.norm.intervalIntegrable a b) (hg.intervalIntegrable a b) (fun x _ => hm x))
  have hf : frontier (ellipse ea 1) ⊆ ellipseCurve '' Icc (-Real.pi) Real.pi := by
    rw [ellipse_frontier]
    rintro _ ⟨z,hz,rfl⟩
    have hn : ‖z‖ = 1 := by simpa using hz
    have hz₀ : z ≠ 0 := by intro he; simp [he] at hn
    refine ⟨z.arg, ⟨(Complex.arg_mem_Ioc z).1.le, (Complex.arg_mem_Ioc z).2⟩, ?_⟩
    apply Complex.ext <;> simp [ellipseCurve, axisScale, Complex.mul_re, Complex.mul_im,
      Complex.cos_arg hz₀, Complex.sin_arg, hn]
  have hu := curve_length_upper (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos]) hdist
  have he : g Real.pi - g (-Real.pi) = 2*Real.pi*k := by
    have hn : Real.sin (2*(-Real.pi)) = 0 := by rw [show 2*(-Real.pi) = -(2*Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
    simp [g, Real.sin_two_pi, hn]
    ring
  have hkb : k ≤ (1359/1000 : ℝ) := by
    apply (sq_le_sq₀ hk.le (by norm_num)).mp
    rw [hks]
    norm_num [ea]
  have hπ : Real.pi ≤ (31416/10000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hb : 2*Real.pi*k ≤ (427/50 : ℝ) := by
    have hh := mul_le_mul hπ hkb hk.le (by norm_num : (0 : ℝ) ≤ 31416/10000)
    nlinarith
  apply (measure_mono hf).trans
  rw [he] at hu
  exact hu.trans (ENNReal.ofReal_le_ofReal hb)

private theorem ellipse_perim_bounds :
    ENNReal.ofReal (83/10 : ℝ) ≤ Measure.hausdorffMeasure 1 (frontier (ellipse ea 1)) ∧
      Measure.hausdorffMeasure 1 (frontier (ellipse ea 1)) ≤ ENNReal.ofReal (427/50 : ℝ) :=
  ⟨ellipse_perim_lower,ellipse_perim_upper⟩

private theorem clipped_area_pos {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) (3/4)) :
    0 < clippedArea t := by
  have h := (sq_le_sq₀ (show 0 ≤ 1-t by linarith [ht.2]) (by norm_num : (0:ℝ) ≤ 1/2)).2
    (by linarith [ht.1] : 1-t ≤ 1/2)
  unfold clippedArea
  nlinarith

private theorem matching_clipped :
    ∃ C : Set ℂ, ∃ r : ℝ, 0 < r ∧ IsConvexRegion C ∧
      Metric.ball 0 r ⊆ C ∧ C ⊆ Metric.closedBall 0 (5 * r / 4) ∧
      volume (ellipse ea 1) = volume C ∧
      Measure.hausdorffMeasure 1 (frontier (ellipse ea 1)) =
        Measure.hausdorffMeasure 1 (frontier C) := by
  let M := Measure.hausdorffMeasure 1 (frontier (ellipse ea 1))
  let p := M.toReal
  let A := Real.pi * ea
  have hA : 0 < A := mul_pos Real.pi_pos (by norm_num [ea])
  have hM : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ellipse_perim_bounds.2
  have hp₀ : (83/10 : ℝ) ≤ p := by
    simpa only [p, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 83/10)] using ENNReal.toReal_mono hM ellipse_perim_bounds.1
  have hp₁ : p ≤ (427/50 : ℝ) := by
    simpa only [p, M, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 427/50)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ellipse_perim_bounds.2
  have has₀ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 83/10) (by linarith : 0 ≤ p)).2 hp₀
  have has₁ := (sq_le_sq₀ (by linarith : 0 ≤ p) (by norm_num : (0 : ℝ) ≤ 427/50)).2 hp₁
  let f (t : ℝ) := (clippedPerim t)^2 / clippedArea t
  have hf : ContinuousOn f (Icc (1/2 : ℝ) (3/4)) := by
    apply (by unfold clippedPerim; fun_prop : Continuous fun t => (clippedPerim t)^2).continuousOn.div
      (by unfold clippedArea; fun_prop)
    exact fun t ht => (clipped_area_pos ht).ne'
  have sqrtlo : (14142/10000 : ℝ) < Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have sqrthi : Real.sqrt 2 < (14143/10000 : ℝ) := by
    apply (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hlo : f (1/2) ≤ p^2/A := by
    apply (le_div_iff₀ hA).2
    have hf₀ : f (1/2) ≤ (1333/100 : ℝ) := by
      unfold f clippedArea clippedPerim
      apply (div_le_iff₀ (by norm_num)).2
      have he := (sq_le_sq₀ (show 0 ≤ 8*(1/2) + 4*Real.sqrt 2*(1-1/2) by positivity)
        (by norm_num : (0 : ℝ) ≤ 68286/10000)).2 (by linarith : 8*(1/2) + 4*Real.sqrt 2*(1-1/2) ≤ 68286/10000)
      nlinarith
    have hAf := mul_le_mul_of_nonneg_right hf₀ hA.le
    have hπ : Real.pi < 31416/10000 := by linarith [Real.pi_lt_d20]
    dsimp [A, ea] at *
    nlinarith
  have hhi : p^2/A ≤ f (3/4) := by
    apply (div_le_iff₀ hA).2
    have hf₁ : (1418/100 : ℝ) ≤ f (3/4) := by
      unfold f clippedArea clippedPerim
      apply (le_div_iff₀ (by norm_num)).2
      have he := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 74142/10000)
        (show 0 ≤ 8*(3/4) + 4*Real.sqrt 2*(1-3/4) by positivity)).2
        (by linarith : (74142/10000 : ℝ) ≤ 8*(3/4) + 4*Real.sqrt 2*(1-3/4))
      nlinarith
    have hAf := mul_le_mul_of_nonneg_right hf₁ hA.le
    have hπ : (31415/10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
    dsimp [A, ea] at *
    nlinarith
  obtain ⟨t, ht, hratio⟩ := intermediate_value_Icc (by norm_num : (1/2 : ℝ) ≤ 3/4) hf
    (show p^2/A ∈ Icc (f (1/2)) (f (3/4)) from ⟨hlo,hhi⟩)
  have haft := clipped_area_pos ht
  have hpt : 0 ≤ clippedPerim t := by
    unfold clippedPerim
    exact add_nonneg (by linarith [ht.1]) (mul_nonneg (by positivity) (by linarith [ht.2]))
  let r := Real.sqrt (A / clippedArea t)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hA haft)
  have hrs : r^2 * clippedArea t = A := by
    dsimp [r]
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ haft.ne']
  have hrp : r * clippedPerim t = p := by
    have he : (r * clippedPerim t)^2 = p^2 := by
      have ht' : clippedPerim t ^ 2 = (p ^ 2 / A) * clippedArea t :=
        (div_eq_iff haft.ne').mp hratio
      rw [mul_pow, ht']
      calc
        r ^ 2 * (p ^ 2 / A * clippedArea t) = (r ^ 2 * clippedArea t) * (p ^ 2 / A) := by ring
        _ = p ^ 2 := by rw [hrs]; field_simp
    exact le_antisymm ((sq_le_sq₀ (by positivity) (by linarith)).mp he.le)
      ((sq_le_sq₀ (by linarith) (by positivity)).mp he.ge)
  let C : Set ℂ := r • clipped t
  have hcompact : IsCompact (clipped t) :=
    (isCompact_closedBall (0 : ℂ) (5/4)).of_isClosed_subset (clipped_closed _) (clipped_outer ht.2)
  have hin : Metric.ball 0 r ⊆ C := by
    intro z hz
    refine ⟨r⁻¹ • z, clipped_inner ht.1 ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (inv_mul_lt_one₀ hr).2 (by simpa using hz)
    · change r • (r⁻¹ • z) = z
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hout : C ⊆ Metric.closedBall 0 (5*r/4) := by
    rintro _ ⟨z, hz, rfl⟩
    have h := clipped_outer ht.2 hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hn : ‖z‖ ≤ 5/4 := by simpa using h
    nlinarith [mul_le_mul_of_nonneg_left hn hr.le]
  refine ⟨C, r, hr, ⟨hcompact.smul _, (clipped_convex t).smul r, ?_⟩, hin, hout, ?_, ?_⟩
  · exact ⟨0, interior_maximal hin Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
  · rw [ellipse_volume, Measure.addHaar_smul_of_nonneg volume hr.le, clipped_volume ht,
      Complex.finrank_real_complex, ← ENNReal.ofReal_mul (sq_nonneg _), hrs]
  · have hfront : frontier C = r • frontier (clipped t) :=
      ((Homeomorph.smul (Units.mk0 r hr.ne') : ℂ ≃ₜ ℂ).image_frontier (clipped t)).symm
    rw [hfront, Measure.hausdorffMeasure_smul₀ (by norm_num : (0 : ℝ) ≤ 1) hr.ne', NNReal.rpow_one,
      ENNReal.smul_def, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hr, clipped_perimeter ht]
    change M = ENNReal.ofReal r * ENNReal.ofReal (clippedPerim t)
    rw [← ENNReal.ofReal_mul hr.le, hrp]
    exact (ENNReal.ofReal_toReal hM).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346563.main) := by
  intro h
  obtain ⟨C, r, hr, hC, hin, hout, hA, hP⟩ := matching_clipped
  exact no_eight_of_balls hr hin hout
    (h C hC (41 / 25) 1 (by norm_num) (by norm_num) hA hP 8 eight_ellipse)
