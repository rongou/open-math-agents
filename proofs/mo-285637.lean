import OMAStatements.S_mo_285637

-- Crux: For every a : ℝ with 0 < a, every q : Euler with q ∈ eulerDomain a, and every w : Euler,
-- write p = polar a q, d = fderiv ℝ (polar a) q w,
-- R = √(a^4 + dotProduct p.2 p.2), and c = d.2 + (dotProduct d.1 p.2) • p.1.
-- Then R / 4 * dotProduct d.1 d.1 + (1 / (4 * R)) * dotProduct c c
-- equals eulerEnergy a q w.

open OMA.S_mo_285637
open scoped ContDiff
open Real

noncomputable section

private def spherePoint (θ φ : ℝ) : Vec3 :=
  ![sin θ * cos φ, sin θ * sin φ, cos θ]

private def meridian (θ φ : ℝ) : Vec3 :=
  ![cos θ * cos φ, cos θ * sin φ, -sin θ]

private def parallel (φ : ℝ) : Vec3 :=
  ![-sin φ, cos φ, 0]

private def frame (θ φ A B C : ℝ) : Vec3 :=
  A • spherePoint θ φ + B • meridian θ φ + C • parallel φ

private theorem frame_dot (θ φ A B C D E F : ℝ) :
    dotProduct (frame θ φ A B C) (frame θ φ D E F) = A*D + B*E + C*F := by
  have hxx : dotProduct (spherePoint θ φ) (spherePoint θ φ) = 1 := by
    simp [dotProduct, spherePoint, Fin.sum_univ_three]
    linear_combination (sin θ)^2 * (sin_sq_add_cos_sq φ) + sin_sq_add_cos_sq θ
  have hee : dotProduct (meridian θ φ) (meridian θ φ) = 1 := by
    simp [dotProduct, meridian, Fin.sum_univ_three]
    linear_combination (cos θ)^2 * (sin_sq_add_cos_sq φ) + sin_sq_add_cos_sq θ
  have hbb : dotProduct (parallel φ) (parallel φ) = 1 := by
    simp [dotProduct, parallel, Fin.sum_univ_three]
    linear_combination sin_sq_add_cos_sq φ
  have hxe : dotProduct (spherePoint θ φ) (meridian θ φ) = 0 := by
    simp [dotProduct, spherePoint, meridian, Fin.sum_univ_three]
    linear_combination sin θ * cos θ * (sin_sq_add_cos_sq φ)
  have hxb : dotProduct (spherePoint θ φ) (parallel φ) = 0 := by
    simp [dotProduct, spherePoint, parallel, Fin.sum_univ_three]
    ring
  have heb : dotProduct (meridian θ φ) (parallel φ) = 0 := by
    simp [dotProduct, meridian, parallel, Fin.sum_univ_three]
    ring
  have hex := (dotProduct_comm (meridian θ φ) (spherePoint θ φ)).trans hxe
  have hbx := (dotProduct_comm (parallel φ) (spherePoint θ φ)).trans hxb
  have hbe := (dotProduct_comm (parallel φ) (meridian θ φ)).trans heb
  simp [frame, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hxx, hee, hbb, hxe, hxb, heb, hex, hbx, hbe, mul_assoc]
  ring

private theorem frame_base (θ φ : ℝ) : frame θ φ 1 0 0 = spherePoint θ φ := by
  simp [frame]

private theorem frame_add (θ φ A B C D E F : ℝ) :
    frame θ φ A B C + frame θ φ D E F = frame θ φ (A+D) (B+E) (C+F) := by
  simp only [frame, add_smul]
  abel

private theorem frame_smul (θ φ k A B C : ℝ) :
    k • frame θ φ A B C = frame θ φ (k*A) (k*B) (k*C) := by
  simp only [frame, smul_add, smul_smul, smul_eq_mul]

private theorem polar_frame (a r θ φ ψ : ℝ) :
    polar a (r,θ,φ,ψ) =
      (spherePoint θ φ,
        frame θ φ 0 (sqrt (r^4-a^4) * cos ψ) (sqrt (r^4-a^4) * sin ψ)) := by
  simp [polar, frame, spherePoint, meridian, parallel, smul_add, smul_smul, smul_eq_mul,
    mul_add, mul_assoc]

private def radiusSq (a : ℝ) (v : Vec3) : ℝ :=
  sqrt (a^4 + dotProduct v v)

private def adjusted (p w : Ambient) : Vec3 :=
  w.2 + (dotProduct w.1 p.2) • p.1

private theorem radial_pos {a r : ℝ} (ha : 0 < a) (hr : a < r) : 0 < r^4-a^4 :=
  sub_pos.mpr (pow_lt_pow_left₀ hr ha.le (by decide))

private theorem hasDerivAt_coords {f : ℝ → Vec3} {v : Vec3}
    (h : ∀ i, HasDerivAt (fun t => f t i) (v i) 0) :
    HasDerivAt f v 0 := by
  change HasFDerivAt f ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0
  rw [hasFDerivAt_pi']
  intro i
  have hi : (ContinuousLinearMap.proj i).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (v i) := by
    ext t
    rfl
  rw [hi]
  exact (h i).hasFDerivAt

private theorem polar_velocity (a r θ φ ψ dr dθ dφ dψ : ℝ) (h : 0 < r^4-a^4) :
    let s := sqrt (r^4-a^4)
    let k := dψ + cos θ * dφ
    let ds := 2*r^3*dr/s
    let n := -(dθ * cos ψ + sin θ * dφ * sin ψ) * s
    fderiv ℝ (polar a) (r,θ,φ,ψ) (dr,dθ,dφ,dψ) =
      (frame θ φ 0 dθ (sin θ * dφ),
       frame θ φ n (ds*cos ψ-s*k*sin ψ) (ds*sin ψ+s*k*cos ψ)) := by
  dsimp only
  let path (x dx t : ℝ) := x + t * dx
  have path_deriv (x dx : ℝ) : HasDerivAt (path x dx) dx 0 := by
    simpa [path] using ((hasDerivAt_id (0 : ℝ)).mul_const dx).const_add x
  have path_zero (x dx : ℝ) : path x dx 0 = x := by simp [path]
  have hr := path_deriv r dr
  have ht := path_deriv θ dθ
  have hf := path_deriv φ dφ
  have hp := path_deriv ψ dψ
  have hs : HasDerivAt (fun t => sqrt (path r dr t ^ 4 - a ^ 4))
      (2*r^3*dr/sqrt (r^4-a^4)) 0 := by
    have hh := ((hr.pow 4).sub_const (a^4)).sqrt (by simpa [path_zero] using h.ne')
    refine hh.congr_deriv ?_
    simp [path] <;> ring
  have hx : HasDerivAt (fun t => spherePoint (path θ dθ t) (path φ dφ t))
      (frame θ φ 0 dθ (sin θ*dφ)) 0 := by
    apply hasDerivAt_coords
    intro i
    fin_cases i
    · change HasDerivAt (fun t => sin (path θ dθ t) * cos (path φ dφ t)) _ 0
      refine (ht.sin.fun_mul hf.cos).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul] <;> ring
    · change HasDerivAt (fun t => sin (path θ dθ t) * sin (path φ dφ t)) _ 0
      refine (ht.sin.fun_mul hf.sin).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul] <;> ring
    · change HasDerivAt (fun t => cos (path θ dθ t)) _ 0
      refine (ht.cos).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul] <;> ring
  have he : HasDerivAt (fun t => meridian (path θ dθ t) (path φ dφ t))
      (frame θ φ (-dθ) 0 (cos θ*dφ)) 0 := by
    apply hasDerivAt_coords
    intro i
    fin_cases i
    · change HasDerivAt (fun t => cos (path θ dθ t) * cos (path φ dφ t)) _ 0
      refine (ht.cos.fun_mul hf.cos).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul] <;> ring
    · change HasDerivAt (fun t => cos (path θ dθ t) * sin (path φ dφ t)) _ 0
      refine (ht.cos.fun_mul hf.sin).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul] <;> ring
    · change HasDerivAt (fun t => -sin (path θ dθ t)) _ 0
      refine (ht.sin.neg).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul] <;> ring
  have hb : HasDerivAt (fun t => parallel (path φ dφ t))
      (frame θ φ (-(sin θ*dφ)) (-(cos θ*dφ)) 0) 0 := by
    apply hasDerivAt_coords
    intro i
    fin_cases i
    · change HasDerivAt (fun t => -sin (path φ dφ t)) _ 0
      refine (hf.sin.neg).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul]
      linear_combination (dφ * cos φ) * (sin_sq_add_cos_sq θ)
    · change HasDerivAt (fun t => cos (path φ dφ t)) _ 0
      refine (hf.cos).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul]
      linear_combination (dφ * sin φ) * (sin_sq_add_cos_sq θ)
    · change HasDerivAt (fun t => (0 : ℝ)) _ 0
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_deriv ?_
      simp [frame, spherePoint, meridian, parallel, path_zero, smul_eq_mul] <;> ring
  let s := sqrt (r^4-a^4)
  let k := dψ + cos θ * dφ
  let ds := 2*r^3*dr/s
  let n := -(dθ * cos ψ + sin θ * dφ * sin ψ) * s
  have hv : HasDerivAt (fun t =>
      (sqrt (path r dr t ^ 4 - a ^ 4) * cos (path ψ dψ t)) •
        meridian (path θ dθ t) (path φ dφ t) +
      (sqrt (path r dr t ^ 4 - a ^ 4) * sin (path ψ dψ t)) • parallel (path φ dφ t))
      (frame θ φ n (ds*cos ψ-s*k*sin ψ) (ds*sin ψ+s*k*cos ψ)) 0 := by
    refine (((hs.fun_mul hp.cos).smul he).add ((hs.fun_mul hp.sin).smul hb)).congr_deriv ?_
    have he₀ : meridian θ φ = frame θ φ 0 1 0 := by simp [frame]
    have hb₀ : parallel φ = frame θ φ 0 0 1 := by simp [frame]
    simp only [path_zero, he₀, hb₀, frame_smul, frame_add]
    dsimp [path, s, k, ds, n]
    congr 1 <;> ring
  let q : Euler := (r,θ,φ,ψ)
  let w : Euler := (dr,dθ,dφ,dψ)
  have hline : HasDerivAt (fun t : ℝ => q+t•w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hpolar : polar a = fun z : Euler =>
      (spherePoint z.2.1 z.2.2.1,
        (sqrt (z.1^4-a^4) * cos z.2.2.2) • meridian z.2.1 z.2.2.1 +
        (sqrt (z.1^4-a^4) * sin z.2.2.2) • parallel z.2.2.1) := by
    funext ⟨rr, tt, ff, pp⟩
    rw [polar_frame]
    simp [frame]
  have hdiff : DifferentiableAt ℝ (polar a) q := by
    rw [hpolar]
    have hsq : DifferentiableAt ℝ (fun z : Euler => sqrt (z.1^4-a^4)) q :=
      (by fun_prop : DifferentiableAt ℝ (fun z : Euler => z.1^4-a^4) q).sqrt h.ne'
    apply DifferentiableAt.prodMk
    · rw [differentiableAt_pi]
      intro i
      fin_cases i <;> simp [spherePoint] <;> fun_prop
    · apply DifferentiableAt.add
      · apply DifferentiableAt.smul (hsq.mul (by fun_prop))
        rw [differentiableAt_pi]
        intro i
        fin_cases i <;> simp [meridian] <;> fun_prop
      · apply DifferentiableAt.smul (hsq.mul (by fun_prop))
        rw [differentiableAt_pi]
        intro i
        fin_cases i <;> simp [parallel] <;> fun_prop
  have hAt : HasFDerivAt (polar a) (fderiv ℝ (polar a) q) (q + (0 : ℝ) • w) := by
    simpa using hdiff.hasFDerivAt
  have hh : HasDerivAt (fun t : ℝ => polar a (q+t•w)) (fderiv ℝ (polar a) q w) 0 :=
    by simpa only [Function.comp_def] using (hAt.comp_hasDerivAt 0 hline)
  apply hh.unique
  rw [hpolar]
  exact hx.prodMk hv

private theorem fiber_dot (θ φ ψ s : ℝ) :
    dotProduct (frame θ φ 0 (s*cos ψ) (s*sin ψ)) (frame θ φ 0 (s*cos ψ) (s*sin ψ)) = s^2 := by
  rw [frame_dot]
  linear_combination s^2 * sin_sq_add_cos_sq ψ

private theorem energy_identity (a : ℝ) (ha : 0 < a) (q : Euler)
    (hq : q ∈ eulerDomain a) (w : Euler) :
    let p := polar a q
    let d := fderiv ℝ (polar a) q w
    radiusSq a p.2 / 4 * dotProduct d.1 d.1 +
      (1 / (4 * radiusSq a p.2)) * dotProduct (adjusted p d) (adjusted p d) =
        eulerEnergy a q w := by
  rcases q with ⟨r, θ, φ, ψ⟩
  rcases w with ⟨dr, dθ, dφ, dψ⟩
  have hr : a < r := hq.1
  have hr₀ : 0 < r := ha.trans hr
  have h := radial_pos ha hr
  let s := sqrt (r^4-a^4)
  let k := dψ + cos θ * dφ
  let ds := 2*r^3*dr/s
  let n := -(dθ * cos ψ + sin θ * dφ * sin ψ) * s
  have hs : 0 < s := sqrt_pos_of_pos h
  have hss : s^2 = r^4-a^4 := sq_sqrt h.le
  have hR : radiusSq a (frame θ φ 0 (s*cos ψ) (s*sin ψ)) = r^2 := by
    rw [radiusSq, fiber_dot, hss]
    convert sqrt_sq (sq_nonneg r) using 2 <;> ring
  have hadd : adjusted (spherePoint θ φ, frame θ φ 0 (s*cos ψ) (s*sin ψ))
        (frame θ φ 0 dθ (sin θ*dφ), frame θ φ n (ds*cos ψ-s*k*sin ψ) (ds*sin ψ+s*k*cos ψ)) =
      frame θ φ 0 (ds*cos ψ-s*k*sin ψ) (ds*sin ψ+s*k*cos ψ) := by
    change frame θ φ n (ds*cos ψ-s*k*sin ψ) (ds*sin ψ+s*k*cos ψ) +
      (dotProduct (frame θ φ 0 dθ (sin θ*dφ)) (frame θ φ 0 (s*cos ψ) (s*sin ψ))) •
        spherePoint θ φ = _
    rw [frame_dot, ← frame_base θ φ, frame_smul, frame_add]
    congr 1 <;> (try dsimp [n]) <;> ring
  have hdn : dotProduct (frame θ φ 0 (ds*cos ψ-s*k*sin ψ) (ds*sin ψ+s*k*cos ψ))
      (frame θ φ 0 (ds*cos ψ-s*k*sin ψ) (ds*sin ψ+s*k*cos ψ)) = ds^2+s^2*k^2 := by
    rw [frame_dot]
    linear_combination (ds^2+s^2*k^2) * sin_sq_add_cos_sq ψ
  have hco : ((-cos ψ*dθ-sin θ*sin ψ*dφ)/2)^2 +
      ((sin ψ*dθ-sin θ*cos ψ*dφ)/2)^2 = (dθ^2+(sin θ*dφ)^2)/4 := by
    linear_combination ((dθ^2+(sin θ*dφ)^2)/4) * sin_sq_add_cos_sq ψ
  have hg : 1 - (a/r)^4 = s^2/r^4 := by
    rw [hss]
    field_simp
  have hdr : 1 / (4*r^2) * ds^2 = dr^2 / (s^2/r^4) := by
    dsimp only [ds]
    field_simp
    <;> ring
  dsimp only
  rw [polar_frame, polar_velocity a r θ φ ψ dr dθ dφ dψ h]
  change radiusSq a (frame θ φ 0 (s*cos ψ) (s*sin ψ)) / 4 *
      dotProduct (frame θ φ 0 dθ (sin θ*dφ)) (frame θ φ 0 dθ (sin θ*dφ)) +
      (1 / (4 * radiusSq a (frame θ φ 0 (s*cos ψ) (s*sin ψ)))) *
        dotProduct (adjusted _ _) (adjusted _ _) = _
  rw [hR, frame_dot, hadd, hdn]
  simp only [eulerEnergy]
  rw [hco, hg, mul_add (1 / (4*r^2)), hdr]
  dsimp only [k]
  field_simp
  <;> ring

private theorem dot_nonneg (v : Vec3) : 0 ≤ dotProduct v v := by
  simp only [dotProduct, Fin.sum_univ_three, ← pow_two]
  positivity

private theorem dot_pos {v : Vec3} (hv : v ≠ 0) : 0 < dotProduct v v :=
  lt_of_le_of_ne (dot_nonneg v) (Ne.symm (fun h => hv (dotProduct_self_eq_zero.mp h)))

private theorem radiusSq_pos {a : ℝ} (ha : 0 < a) (v : Vec3) : 0 < radiusSq a v :=
  sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (pow_pos ha _) (dot_nonneg v))

private def coordX (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3)

private def coordV (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)

private def adjustCoord (p : Ambient) (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  coordV i + ∑ j : Fin 3, (p.1 i * p.2 j) • coordX j

private theorem adjustCoord_apply (p u : Ambient) (i : Fin 3) :
    adjustCoord p i u = adjusted p u i := by
  simp [adjustCoord, coordX, coordV, adjusted, dotProduct, Fin.sum_univ_three, smul_eq_mul]
  ring

private def squareForm (f : Ambient →L[ℝ] ℝ) : BilinearForm :=
  f.smulRight f

private theorem squareForm_apply (f : Ambient →L[ℝ] ℝ) (u v : Ambient) :
    squareForm f u v = f u * f v := rfl

private def metric (a : ℝ) (p : Ambient) : BilinearForm :=
  (radiusSq a p.2 / 4) • (∑ i : Fin 3, squareForm (coordX i)) +
  (1 / (4 * radiusSq a p.2)) • (∑ i : Fin 3, squareForm (adjustCoord p i))

private theorem metric_apply (a : ℝ) (p u v : Ambient) :
    metric a p u v =
      radiusSq a p.2 / 4 * dotProduct u.1 v.1 +
      (1 / (4 * radiusSq a p.2)) * dotProduct (adjusted p u) (adjusted p v) := by
  simp [metric, dotProduct, Fin.sum_univ_three, squareForm_apply,
    adjustCoord_apply, coordX, smul_eq_mul]
  ring

private theorem metric_smooth (a : ℝ) (ha : 0 < a) : ContDiff ℝ ∞ (metric a) := by
  have hX (i : Fin 3) : ContDiff ℝ ∞ (fun p : Ambient => p.1 i) := (coordX i).contDiff
  have hV (i : Fin 3) : ContDiff ℝ ∞ (fun p : Ambient => p.2 i) := (coordV i).contDiff
  have hR : ContDiff ℝ ∞ (fun p : Ambient => radiusSq a p.2) := by
    unfold radiusSq
    apply ContDiff.sqrt
    · simp only [dotProduct, Fin.sum_univ_three]
      fun_prop
    · intro p
      exact (add_pos_of_pos_of_nonneg (pow_pos ha _) (dot_nonneg p.2)).ne'
  have hA (i : Fin 3) : ContDiff ℝ ∞ (fun p => adjustCoord p i) := by
    simp only [adjustCoord, Fin.sum_univ_three]
    fun_prop
  have hC : ContDiff ℝ ∞ (fun p : Ambient => 1 / (4 * radiusSq a p.2)) :=
    contDiff_const.div (contDiff_const.mul hR) fun p => mul_ne_zero (by norm_num) (radiusSq_pos ha p.2).ne'
  have hD : ContDiff ℝ ∞ (fun p : Ambient => radiusSq a p.2 / 4) := hR.div_const 4
  have hBX (i : Fin 3) : ContDiff ℝ ∞ (fun p : Ambient =>
      (coordX i).smulRight ((radiusSq a p.2 / 4) • coordX i)) :=
    contDiff_const.smulRight (hD.smul_const (coordX i))
  have hBV (i : Fin 3) : ContDiff ℝ ∞ (fun p =>
      (adjustCoord p i).smulRight ((1 / (4 * radiusSq a p.2)) • adjustCoord p i)) :=
    (hA i).smulRight (hC.smul (hA i))
  have hscale (c : ℝ) (f : Ambient →L[ℝ] ℝ) :
      c • squareForm f = f.smulRight (c • f) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change c * (f u * f v) = f u * (c * f v)
    ring
  change ContDiff ℝ ∞ (fun p => metric a p)
  simp only [metric, Fin.sum_univ_three, smul_add, hscale]
  exact (((hBX 0).add (hBX 1)).add (hBX 2)).add (((hBV 0).add (hBV 1)).add (hBV 2))

private theorem metric_pos (a : ℝ) (ha : 0 < a) (p w : Ambient) (hw : w ≠ 0) :
    0 < metric a p w w := by
  have hR := radiusSq_pos ha p.2
  have hp : 0 < radiusSq a p.2 / 4 := by positivity
  have hq : 0 < 1 / (4 * radiusSq a p.2) := by positivity
  rw [metric_apply]
  by_cases hx : w.1 = 0
  · have hv : w.2 ≠ 0 := by
      intro hv
      exact hw (Prod.ext hx hv)
    have hadj : adjusted p w = w.2 := by simp [adjusted, hx]
    rw [hadj]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hp.le (dot_nonneg _)) (mul_pos hq (dot_pos hv))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hp (dot_pos hx)) (mul_nonneg hq.le (dot_nonneg _))

private theorem frame_coordinates (θ φ : ℝ) (v : Vec3) :
    frame θ φ (dotProduct (spherePoint θ φ) v) (dotProduct (meridian θ φ) v)
      (dotProduct (parallel φ) v) = v := by
  funext i
  fin_cases i
  · simp [frame, dotProduct, spherePoint, meridian, parallel, Fin.sum_univ_three, smul_eq_mul]
    linear_combination
      (v 0 * cos φ ^ 2 + v 1 * cos φ * sin φ) * sin_sq_add_cos_sq θ +
        v 0 * sin_sq_add_cos_sq φ
  · simp [frame, dotProduct, spherePoint, meridian, parallel, Fin.sum_univ_three, smul_eq_mul]
    linear_combination
      (v 0 * cos φ * sin φ + v 1 * sin φ ^ 2) * sin_sq_add_cos_sq θ +
        v 1 * sin_sq_add_cos_sq φ
  · simp [frame, dotProduct, spherePoint, meridian, parallel, Fin.sum_univ_three, smul_eq_mul]
    linear_combination v 2 * sin_sq_add_cos_sq θ

private theorem plane_polar (x y : ℝ) :
    ∃ φ ∈ Set.Icc 0 (2*Real.pi), sqrt (x^2+y^2) * cos φ = x ∧ sqrt (x^2+y^2) * sin φ = y := by
  let z : ℂ := ⟨x,y⟩
  have hz : ‖z‖ = sqrt (x^2 + y^2) := by
    rw [Complex.norm_def]
    congr 1
    change x*x + y*y = x^2+y^2
    ring
  have hcos : sqrt (x^2+y^2) * cos z.arg = x := hz ▸ Complex.norm_mul_cos_arg z
  have hsin : sqrt (x^2+y^2) * sin z.arg = y := hz ▸ Complex.norm_mul_sin_arg z
  by_cases hp : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨hp, ?_⟩, hcos, hsin⟩
    linarith [Complex.arg_le_pi z, pi_pos]
  · have hp' : z.arg < 0 := lt_of_not_ge hp
    refine ⟨z.arg+2*Real.pi, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [Complex.neg_pi_lt_arg z, pi_pos]
    · linarith
    · simpa only [cos_add_two_pi] using hcos
    · simpa only [sin_add_two_pi] using hsin

private theorem sphere_coordinates (x : Vec3) (hx : dotProduct x x = 1) :
    ∃ θ φ : ℝ, θ ∈ Set.Icc 0 Real.pi ∧ φ ∈ Set.Icc 0 (2*Real.pi) ∧ spherePoint θ φ = x := by
  have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, pow_two] using hx
  have hrad : 1 - x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by linarith
  have hbound : -1 ≤ x 2 ∧ x 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2+1), sq_nonneg (x 2-1)]
  obtain ⟨φ, hφ, hc, hs⟩ := plane_polar (x 0) (x 1)
  refine ⟨arccos (x 2), φ, ⟨arccos_nonneg _, arccos_le_pi _⟩, hφ, ?_⟩
  funext i
  fin_cases i
  · change sin (arccos (x 2)) * cos φ = x 0
    rw [sin_arccos, hrad, hc]
  · change sin (arccos (x 2)) * sin φ = x 1
    rw [sin_arccos, hrad, hs]
  · exact cos_arccos hbound.1 hbound.2

private theorem polar_image (a : ℝ) (ha : 0 < a) :
    polar a '' eulerDomain a = {p ∈ tangentBundle | p.2 ≠ 0} := by
  ext p
  constructor
  · rintro ⟨⟨r, θ, φ, ψ⟩, hq, rfl⟩
    let s := sqrt (r^4-a^4)
    let v := frame θ φ 0 (s*cos ψ) (s*sin ψ)
    have hs : 0 < s := sqrt_pos_of_pos (radial_pos ha hq.1)
    rw [polar_frame]
    change (dotProduct (spherePoint θ φ) (spherePoint θ φ) = 1 ∧
      dotProduct (spherePoint θ φ) v = 0) ∧ v ≠ 0
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← frame_base θ φ, frame_dot]
      norm_num
    · dsimp only [v]
      rw [← frame_base θ φ, frame_dot]
      ring
    · intro hv
      have hv' : dotProduct v v = s^2 := fiber_dot θ φ ψ s
      rw [hv, dotProduct_zero] at hv'
      exact (pow_ne_zero 2 hs.ne') hv'.symm
  · rcases p with ⟨x,v⟩
    rintro ⟨⟨hx, hxv⟩, hv⟩
    obtain ⟨θ, φ, hθ, hφ, rfl⟩ := sphere_coordinates x hx
    let b := dotProduct (meridian θ φ) v
    let c := dotProduct (parallel φ) v
    have hv_frame : frame θ φ 0 b c = v := by
      have hh := frame_coordinates θ φ v
      rw [hxv] at hh
      exact hh
    obtain ⟨ψ, hψ, hc, hs⟩ := plane_polar b c
    have hv_sq : dotProduct v v = b^2+c^2 := by
      rw [← hv_frame, frame_dot]
      ring
    let r := sqrt (radiusSq a v)
    have hR := radiusSq_pos ha v
    have hd := dot_pos hv
    have hr4 : r^4 = a^4+dotProduct v v := calc
      r^4 = (r^2)^2 := by ring
      _ = radiusSq a v ^ 2 := by rw [show r^2 = radiusSq a v from sq_sqrt hR.le]
      _ = a^4+dotProduct v v := sq_sqrt (add_nonneg (by positivity) (dot_nonneg v))
    have hr : a < r := by
      by_contra! hn
      have hle := pow_le_pow_left₀ (sqrt_nonneg (radiusSq a v)) hn 4
      linarith
    have hrad : r^4-a^4 = b^2+c^2 := by rw [hr4, hv_sq]; ring
    refine ⟨(r,θ,φ,ψ), ⟨hr, hθ, hφ, ⟨hψ.1, hψ.2.trans ?_⟩⟩, ?_⟩
    · linarith [pi_pos]
    · rw [polar_frame, hrad, hc, hs, hv_frame]

theorem OMA.solution : type_of% @OMA.S_mo_285637.main := by
  intro a ha
  refine ⟨polar_image a ha, metric a, metric_smooth a ha, ?_, ?_, ?_⟩
  · intro p _ u _ v _
    simp only [metric_apply]
    rw [dotProduct_comm u.1 v.1, dotProduct_comm (adjusted p u) (adjusted p v)]
  · intro p _ w _ hw
    exact metric_pos a ha p w hw
  · intro q hq w
    dsimp only
    rw [metric_apply]
    exact energy_identity a ha q hq w

