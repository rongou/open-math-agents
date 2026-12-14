import OMAStatements.S_mo_336470

-- Crux: there exists x : SymplecticQuotient 1 such that there exist
-- a b : HomotopyGroup (Fin 2) (SymplecticQuotient 1) x with a ≠ b.

open OMA.S_mo_336470 Matrix Topology
open scoped Matrix unitInterval Topology ComplexConjugate

noncomputable section

private abbrev Index := Fin 1 ⊕ Fin 1
private abbrev L : Index := Sum.inl 0
private abbrev R : Index := Sum.inr 0
private abbrev Mat := Matrix Index Index ℂ
private abbrev G := ComplexSymplectic 1
private abbrev Q := SymplecticQuotient 1
private abbrev V := ℂ × ℂ

private theorem matMul (A B : Mat) (i j : Index) :
    (A * B) i j = A i L * B L j + A i R * B R j := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]

private def mat (a b c d : ℂ) : Mat :=
  fun i j => match i, j with
    | Sum.inl _, Sum.inl _ => a
    | Sum.inl _, Sum.inr _ => b
    | Sum.inr _, Sum.inl _ => c
    | Sum.inr _, Sum.inr _ => d

private theorem groupMat_mem (a b c d : ℂ) (h : a * d - b * c = 1) :
    mat a b c d ∈ Matrix.symplecticGroup (Fin 1) ℂ := by
  rw [SymplecticGroup.mem_iff]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp [matMul, mat, J, L, R, Matrix.transpose_apply]
  case inl.inl => ring
  case inl.inr => linear_combination -h
  case inr.inl => linear_combination h
  case inr.inr => ring

private theorem group_det (A : G) :
    A.val L L * A.val R R - A.val L R * A.val R L = 1 := by
  have h := SymplecticGroup.mem_iff.mp A.property
  have h' := congrArg (fun M : Mat => M R L) h
  simp [matMul, J, L, R, Matrix.transpose_apply] at h'
  linear_combination h'

private def firstCol (A : G) : V := (A.val L L, A.val R L)

private def coeff (A : G) (v : V) : ℂ :=
  A.val R R * v.1 - A.val L R * v.2

-- Project onto the first column along the second column. Right multiplication by
-- the embedded unitary subgroup preserves both lines.
private def project (A : G) (v : V) : V :=
  coeff A v • firstCol A

private theorem continuous_entry (i j : Index) : Continuous (fun A : G => A.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem continuous_project : Continuous (fun av : G × V => project av.1 av.2) := by
  exact (((continuous_entry R R).comp continuous_fst).mul (continuous_fst.comp continuous_snd) |>.sub
      (((continuous_entry L R).comp continuous_fst).mul (continuous_snd.comp continuous_snd))).smul
    (((continuous_entry L L).comp continuous_fst).prodMk ((continuous_entry R L).comp continuous_fst))

private theorem project_firstCol (A : G) (z : ℂ) : project A (z • firstCol A) = z • firstCol A := by
  have h : coeff A (z • firstCol A) = z := by
    change A.val R R * (z * A.val L L) - A.val L R * (z * A.val R L) = z
    linear_combination z * group_det A
  simp only [project, h]

private theorem unitaryScalar (u : UnitaryGroup 1) :
    u.val 0 0 * conj (u.val 0 0) = 1 := by
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
    (Unitary.coe_star_mul_self u)
  simpa [Matrix.mul_apply, Fintype.sum_unique, Matrix.star_apply, mul_comm] using h

private theorem unitary_matrix (u : UnitaryGroup 1) :
    (unitaryToSymplectic 1 u).val =
      mat (u.val 0 0) 0 0 (conj (u.val 0 0)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    rfl

private theorem project_mul (A : G) (u : UnitaryGroup 1) (v : V) :
    project (A * unitaryToSymplectic 1 u) v = project A v := by
  have h := unitaryScalar u
  apply Prod.ext
  all_goals
    simp only [project, coeff, firstCol, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    change _ = _
    simp [show (A * unitaryToSymplectic 1 u).val = A.val * (unitaryToSymplectic 1 u).val from rfl,
      unitary_matrix, matMul, mat, L, R]
    first
    | linear_combination ((A.val R R * v.1 - A.val L R * v.2) * A.val L L) * h
    | linear_combination ((A.val R R * v.1 - A.val L R * v.2) * A.val R L) * h

private def proj (q : Q) (v : V) : V :=
  Quotient.lift (fun A : G => project A v) (by
    intro A B h
    obtain ⟨u, hu⟩ := QuotientGroup.leftRel_apply.mp h
    have hb : B = A * unitaryToSymplectic 1 u := by
      rw [hu, mul_inv_cancel_left]
    rw [hb, project_mul]) q

private theorem proj_mk (A : G) (v : V) :
    proj (A : Q) v = project A v := rfl

private theorem continuous_proj : Continuous (fun qv : Q × V => proj qv.1 qv.2) := by
  let f : G → Q := Quotient.mk''
  have hf : IsQuotientMap f := isQuotientMap_quotient_mk'
  exact hf.continuous_lift_prod_left continuous_project

private theorem proj_fixed (q : Q) (v : V) : proj q (proj q v) = proj q v := by
  induction q using QuotientGroup.induction_on with
  | _ A =>
    simp only [proj_mk, project]
    exact show project A (coeff A v • firstCol A) = _ from project_firstCol _ _

private def base : Q := ((1 : G) : Q)

private theorem project_base : proj base (1, 0) = (1, 0) := by
  change project (1 : G) (1, 0) = (1, 0)
  simp [project, coeff, firstCol, show (1 : G).val = (1 : Mat) from rfl, L, R]

private theorem proj_smul (q : Q) (z : ℂ) (v : V) :
    proj q (z • v) = z • proj q v := by
  induction q using QuotientGroup.induction_on with
  | _ A =>
    simp only [proj_mk, project, smul_smul]
    congr 1
    change A.val R R * (z * v.1) - A.val L R * (z * v.2) =
      z * (A.val R R * v.1 - A.val L R * v.2)
    ring

private def unitVector (v : V) : V := (↑‖v‖ : ℂ)⁻¹ • v

private theorem norm_unitVector {v : V} (h : v ≠ 0) : ‖unitVector v‖ = 1 := by
  rw [unitVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem unitVector_fixed {v : V} (h : ‖v‖ = 1) : unitVector v = v := by
  simp [unitVector, h]

private theorem continuous_unitVector_comp {X : Type*} [TopologicalSpace X] {f : X → V}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Continuous (fun x => unitVector (f x)) := by
  have h : Continuous (fun x => ((‖f x‖ : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hf.norm
  apply (h.inv₀ ?_).smul hf
  intro x
  exact_mod_cast norm_ne_zero_iff.mpr (hn x)

-- Transport a unit vector through a homotopy of projections in uniformly small
-- time steps. Each new projection stays within distance one of the old vector.
private theorem transport {X Q : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace Q]
    (P : Q → V → V) (Pc : Continuous (fun qv : Q × V => P qv.1 qv.2))
    (Pid : ∀ q v, P q (P q v) = P q v)
    (Psmul : ∀ q (z : ℂ) v, P q (z • v) = z • P q v)
    (H : C(I × X, Q)) (S : Set X) (q₀ : Q) (v₀ : V)
    (hv₀ : ‖v₀‖ = 1) (hP₀ : P q₀ v₀ = v₀)
    (hH₀ : ∀ x, H (0, x) = q₀) (hb : ∀ t x, x ∈ S → H (t, x) = q₀) :
    ∃ u : C(X, V), (∀ x, u x ≠ 0 ∧ P (H (1, x)) (u x) = u x) ∧
      ∀ x ∈ S, u x = v₀ := by
  let F : I × (X × Metric.sphere (0 : V) 1) → V :=
    fun a => P (H (a.1, a.2.1)) a.2.2.val
  have hF : Continuous F :=
    Pc.comp ((H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hF) 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let e : ℝ := 1 / ((n : ℝ) + 1)
  have he : 0 ≤ e := by dsimp [e]; positivity
  let t (j : ℕ) : I := ⟨min ((j : ℝ) * e) 1,
    le_min (mul_nonneg (Nat.cast_nonneg j) he) zero_le_one, min_le_right _ _⟩
  have ht0 : t 0 = 0 := by ext; simp [t]
  have htn : t (n+1) = 1 := by
    apply Subtype.ext
    change min (((n+1 : ℕ) : ℝ) * e) 1 = 1
    rw [Nat.cast_add, Nat.cast_one]
    have hm : ((n : ℝ) + 1) * e = 1 := by
      dsimp [e]
      field_simp
    rw [hm, min_self]
  have ht_step (j : ℕ) : dist (t (j+1)) (t j) < δ := by
    change |min (((j+1 : ℕ) : ℝ) * e) 1 - min ((j : ℝ) * e) 1| < δ
    have hdiff : ((j+1 : ℕ) : ℝ) * e - (j : ℝ) * e = e := by
      push_cast
      ring
    calc
      _ ≤ max |((j+1 : ℕ) : ℝ) * e - (j : ℝ) * e| |(1 : ℝ) - 1| :=
        abs_min_sub_min_le_max _ _ _ _
      _ = e := by rw [hdiff, abs_of_nonneg he, sub_self, abs_zero, max_eq_left he]
      _ < δ := hn
  -- The section has unit norm, lies in the image, and keeps its boundary value.
  have go (j : ℕ) :
      ∃ u : C(X, V), (∀ x, ‖u x‖ = 1 ∧ P (H (t j, x)) (u x) = u x) ∧
        ∀ x ∈ S, u x = v₀ := by
    induction j with
    | zero =>
      exact ⟨ContinuousMap.const X v₀, fun x => ⟨hv₀, by rw [ht0, hH₀]; exact hP₀⟩,
        fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨u, hu, hub⟩ := ih
      let v (x : X) := P (H (t (j+1), x)) (u x)
      have vc : Continuous v := Pc.comp
        ((H.continuous.comp (continuous_const.prodMk continuous_id)).prodMk u.continuous)
      have vn (x : X) : v x ≠ 0 := by
        let w : Metric.sphere (0 : V) 1 := ⟨u x, by simpa [Metric.mem_sphere, dist_zero_right] using (hu x).1⟩
        have hd : dist (t (j+1), (x, w)) (t j, (x, w)) < δ := by
          simpa [Prod.dist_eq, abs_of_nonneg, dist_nonneg] using ht_step j
        have hh := hclose hd
        change dist (v x) (P (H (t j, x)) (u x)) < 1 at hh
        rw [(hu x).2] at hh
        intro hz
        rw [hz, dist_zero_left, (hu x).1] at hh
        exact (lt_irrefl _ hh)
      refine ⟨⟨fun x => unitVector (v x), continuous_unitVector_comp vc vn⟩, ?_, ?_⟩
      · intro x
        refine ⟨norm_unitVector (vn x), ?_⟩
        change P (H (t (j+1), x)) (unitVector (v x)) = unitVector (v x)
        rw [unitVector, Psmul, show P (H (t (j+1), x)) (v x) = v x from Pid _ _]
      · intro x hx
        change unitVector (v x) = v₀
        have h : v x = v₀ := by unfold v; rw [hb _ _ hx, hub _ hx, hP₀]
        rw [h, unitVector_fixed hv₀]
  obtain ⟨u, hu, hub⟩ := go (n+1)
  refine ⟨u, fun x => ⟨?_, ?_⟩, hub⟩
  · intro he
    simpa [he] using (hu x).1
  · simpa only [htn] using (hu x).2

private def angle (t : I) : ℂ := (↑(2 * Real.pi * (t : ℝ)) : ℂ) * Complex.I

private def turn : ℂ := 2 * Real.pi * Complex.I

private theorem angle_zero : angle 0 = 0 := by simp [angle]

private theorem angle_one : angle 1 = turn := by simp [angle, turn]

private theorem continuous_angle : Continuous angle := by unfold angle; fun_prop

private def phase (t : I) : ℂ := Complex.exp (angle t)

private theorem continuous_phase : Continuous phase := Complex.continuous_exp.comp continuous_angle

private theorem phase_ends : phase 0 = phase 1 := by
  simp [phase, angle_zero, angle_one, turn, Complex.exp_two_pi_mul_I]

private theorem norm_phase (t : I) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

-- The two endpoint lifts start one period apart and keep that separation.
private theorem winding_obstruction (H : C(I × I, ℂ)) (hn : ∀ p, H p ≠ 0)
    (h₀ : ∀ t, H (0, t) = phase t) (he : ∀ s, H (s, 0) = H (s, 1))
    (h₁ : ∀ t, H (1, t) = H (1, 0)) : False := by
  let S : Set ℂ := {0}ᶜ
  let E := Complex.exp ⁻¹' S
  let p : E → S := S.restrictPreimage Complex.exp
  have cov : IsCoveringMap p := Complex.isCoveringMapOn_exp.isCoveringMap_restrictPreimage S
  let H' : C(I × I, S) := ⟨fun a => ⟨H a, hn a⟩, H.continuous.subtype_mk _⟩
  let a : C(I, E) := ⟨fun t => ⟨angle t, Complex.exp_ne_zero _⟩, continuous_angle.subtype_mk _⟩
  have hstart (t : I) : H' (0, t) = p (a t) := Subtype.ext (h₀ t)
  let K := cov.liftHomotopy H' a hstart
  have hp (s t : I) : p (K (s, t)) = H' (s, t) :=
    congrFun (cov.liftHomotopy_lifts H' a hstart) (s, t)
  have hk (t : I) : K (0, t) = a t := cov.liftHomotopy_zero H' a hstart t
  let shift (z : E) : E := ⟨z.val + turn, Complex.exp_ne_zero _⟩
  have hs : Continuous shift :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  have hshift (z : E) : p (shift z) = p z := by
    apply Subtype.ext
    change Complex.exp (z.val + turn) = Complex.exp z.val
    simp [Complex.exp_add, turn, Complex.exp_two_pi_mul_I]
  have hl : Continuous (fun s : I => K (s, 1)) :=
    K.continuous.comp (continuous_id.prodMk continuous_const)
  have hr : Continuous (fun s : I => shift (K (s, 0))) :=
    hs.comp (K.continuous.comp (continuous_id.prodMk continuous_const))
  have hend (s : I) : K (s, 1) = shift (K (s, 0)) := by
    apply congrFun (cov.eq_of_comp_eq hl hr _ 0 _) s
    · funext s
      change p (K (s, 1)) = p (shift (K (s, 0)))
      rw [hshift, hp, hp]
      exact Subtype.ext (he s).symm
    · rw [hk, hk]
      apply Subtype.ext
      change angle 1 = angle 0 + turn
      rw [angle_one, angle_zero, zero_add]
  have hc : K (1, 1) = K (1, 0) :=
    cov.const_of_comp (K.continuous.comp (continuous_const.prodMk continuous_id))
      (fun t u => by
        change p (K (1, t)) = p (K (1, u))
        rw [hp, hp]
        exact Subtype.ext ((h₁ t).trans (h₁ u).symm)) 1 0
  have ht := congrArg Subtype.val (hc.symm.trans (hend 1))
  change (K (1, 0)).val = (K (1, 0)).val + turn at ht
  have hzero : turn = 0 := by linear_combination -ht
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero) hzero

private abbrev Square := Fin 2 → I

private def squareZ (x : Square) : ℂ :=
  (↑(2 * (x 0 : ℝ) - 1) : ℂ) + (↑(2 * (x 1 : ℝ) - 1) : ℂ) * Complex.I

private theorem continuous_squareZ : Continuous squareZ := by
  unfold squareZ
  fun_prop

private def squareRadius (z : ℂ) : ℝ := max |z.re| |z.im|

private theorem continuous_squareRadius : Continuous squareRadius :=
  Complex.continuous_re.abs.max Complex.continuous_im.abs

private theorem squareRadius_pos {z : ℂ} (h : z ≠ 0) : 0 < squareRadius z := by
  by_contra! hn
  apply h
  apply Complex.ext
  · have := (le_max_left |z.re| |z.im|).trans hn
    simpa using this
  · have := (le_max_right |z.re| |z.im|).trans hn
    simpa using this

private def direction (s t : I) : ℝ := (1 - (s : ℝ)) / squareRadius (phase t)

private theorem continuous_direction : Continuous (fun a : I × I => direction a.1 a.2) :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
    (continuous_squareRadius.comp (continuous_phase.comp continuous_snd))
    (fun a => (squareRadius_pos (Complex.exp_ne_zero (angle a.2))).ne')

private theorem direction_nonneg (s t : I) : 0 ≤ direction s t :=
  div_nonneg (sub_nonneg.mpr s.property.2) (squareRadius_pos (Complex.exp_ne_zero (angle t))).le

private theorem direction_bound (s t : I) (v : ℝ) (hv : |v| ≤ squareRadius (phase t)) :
    (direction s t * v + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := squareRadius_pos (Complex.exp_ne_zero (angle t))
  have h : |direction s t * v| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (direction_nonneg s t)]
    calc
      direction s t * |v| ≤ direction s t * squareRadius (phase t) :=
        mul_le_mul_of_nonneg_left hv (direction_nonneg s t)
      _ = 1 - (s : ℝ) := div_mul_cancel₀ _ hp.ne'
      _ ≤ 1 := sub_le_self _ s.property.1
  obtain ⟨ha, hb⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

private def squarePoint (s t : I) : Square :=
  Fin.cases
    ⟨(direction s t * (phase t).re + 1) / 2, direction_bound s t _ (le_max_left _ _)⟩
    (fun _ => ⟨(direction s t * (phase t).im + 1) / 2, direction_bound s t _ (le_max_right _ _)⟩)

private theorem continuous_squarePoint : Continuous (fun a : I × I => squarePoint a.1 a.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Continuous.subtype_mk
    exact ((continuous_direction.mul (Complex.continuous_re.comp
      (continuous_phase.comp continuous_snd))).add continuous_const).div_const _
  · apply Continuous.subtype_mk
    exact ((continuous_direction.mul (Complex.continuous_im.comp
      (continuous_phase.comp continuous_snd))).add continuous_const).div_const _

private theorem squarePoint_fst (s t : I) :
    (squarePoint s t 0 : ℝ) = (direction s t * (phase t).re + 1) / 2 := rfl

private theorem squarePoint_snd (s t : I) :
    (squarePoint s t 1 : ℝ) = (direction s t * (phase t).im + 1) / 2 := rfl

private theorem squareZ_squarePoint (s t : I) :
    squareZ (squarePoint s t) = (direction s t : ℂ) * phase t := by
  apply Complex.ext <;> simp [squareZ, squarePoint_fst, squarePoint_snd, Complex.mul_re, Complex.mul_im] <;> ring

private theorem radius_squarePoint_zero (t : I) :
    squareRadius (squareZ (squarePoint 0 t)) = 1 := by
  rw [squareZ_squarePoint]
  simp only [squareRadius, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, zero_add, add_zero, abs_mul, abs_of_nonneg (direction_nonneg 0 t),
    ← mul_max_of_nonneg _ _ (direction_nonneg 0 t)]
  change (1 - (0 : I) : ℝ) / squareRadius (phase t) * squareRadius (phase t) = 1
  have hr : squareRadius (phase t) ≠ 0 := (squareRadius_pos (Complex.exp_ne_zero (angle t))).ne'
  rw [div_mul_cancel₀ _ hr]
  simp

private theorem squarePoint_zero_boundary (t : I) :
    squarePoint 0 t ∈ Cube.boundary (Fin 2) := by
  have h := radius_squarePoint_zero t
  have h0 : |2 * (squarePoint 0 t 0 : ℝ) - 1| = 1 ∨
      |2 * (squarePoint 0 t 1 : ℝ) - 1| = 1 := by
    have hs : max |2 * (squarePoint 0 t 0 : ℝ) - 1| |2 * (squarePoint 0 t 1 : ℝ) - 1| = 1 := by
      simpa [squareRadius, squareZ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using h
    rcases le_total |2 * (squarePoint 0 t 0 : ℝ) - 1| |2 * (squarePoint 0 t 1 : ℝ) - 1| with hh | hh
    · exact Or.inr ((max_eq_right hh).symm.trans hs)
    · exact Or.inl ((max_eq_left hh).symm.trans hs)
  rcases h0 with h0 | h0
  · refine ⟨0, ?_⟩
    rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp h0 with hh | hh
    · exact Or.inr (Subtype.ext (by change _ = (1 : ℝ); linarith))
    · exact Or.inl (Subtype.ext (by change _ = (0 : ℝ); linarith))
  · refine ⟨1, ?_⟩
    rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp h0 with hh | hh
    · exact Or.inr (Subtype.ext (by change _ = (1 : ℝ); linarith))
    · exact Or.inl (Subtype.ext (by change _ = (0 : ℝ); linarith))

private theorem squarePoint_ends (s : I) : squarePoint s 0 = squarePoint s 1 := by
  have h : direction s 0 = direction s 1 := by simp only [direction, phase_ends]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> apply Subtype.ext <;>
    simp [squarePoint, h, phase_ends]

private theorem squarePoint_one (t : I) : squarePoint 1 t = squarePoint 1 0 := by
  have h (u : I) : direction 1 u = 0 := by simp [direction]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> apply Subtype.ext <;> simp [squarePoint, h]

private theorem squareRadius_boundary {x : Square} (hx : x ∈ Cube.boundary (Fin 2)) :
    squareRadius (squareZ x) = 1 := by
  have hb (i : Fin 2) : |2 * (x i : ℝ) - 1| ≤ 1 := by
    rcases (x i).property with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := hx
  have he : |2 * (x i : ℝ) - 1| = 1 := by
    rcases hi with hi | hi <;> rw [hi] <;> norm_num
  have hr : max |2 * (x 0 : ℝ) - 1| |2 * (x 1 : ℝ) - 1| = 1 := by
    apply le_antisymm (max_le (hb 0) (hb 1))
    fin_cases i
    · exact he.ge.trans (le_max_left _ _)
    · exact he.ge.trans (le_max_right _ _)
  simpa [squareRadius, squareZ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hr

-- Use the normalized pair (z, 1 - max |Re z| |Im z|) as the first column.
-- The second entry vanishes on the square boundary.
private def squareW (x : Square) : ℂ :=
  ((1 - squareRadius (squareZ x) : ℝ) : ℂ)

private theorem continuous_squareW : Continuous squareW :=
  Complex.continuous_ofReal.comp (continuous_const.sub (continuous_squareRadius.comp continuous_squareZ))

private theorem squareW_boundary {x : Square} (hx : x ∈ Cube.boundary (Fin 2)) :
    squareW x = 0 := by
  rw [squareW, squareRadius_boundary hx, sub_self, Complex.ofReal_zero]

private def lengthSq (x : Square) : ℝ := Complex.normSq (squareZ x) + Complex.normSq (squareW x)

private theorem lengthSq_pos (x : Square) : 0 < lengthSq x := by
  by_cases hz : squareZ x = 0
  · have hw : squareW x = 1 := by simp [squareW, hz, squareRadius]
    simp [lengthSq, hz, hw]
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz) (Complex.normSq_nonneg _)

private def diskLength (x : Square) : ℝ := Real.sqrt (lengthSq x)

private theorem diskLength_pos (x : Square) : 0 < diskLength x :=
  Real.sqrt_pos_of_pos (lengthSq_pos x)

private theorem continuous_diskLength : Continuous diskLength := by
  unfold diskLength lengthSq
  exact ((Complex.continuous_normSq.comp continuous_squareZ).add
    (Complex.continuous_normSq.comp continuous_squareW)).sqrt

private def diskA (x : Square) : ℂ := squareZ x / (diskLength x : ℂ)

private def diskC (x : Square) : ℂ := squareW x / (diskLength x : ℂ)

private theorem continuous_diskA : Continuous diskA :=
  continuous_squareZ.div (Complex.continuous_ofReal.comp continuous_diskLength)
    (fun x => by exact_mod_cast (diskLength_pos x).ne')

private theorem continuous_diskC : Continuous diskC :=
  continuous_squareW.div (Complex.continuous_ofReal.comp continuous_diskLength)
    (fun x => by exact_mod_cast (diskLength_pos x).ne')

private theorem disk_normSq (x : Square) :
    Complex.normSq (diskA x) + Complex.normSq (diskC x) = 1 := by
  have hd : diskLength x * diskLength x = lengthSq x := by
    rw [← pow_two, diskLength, Real.sq_sqrt (lengthSq_pos x).le]
  simp only [diskA, diskC, Complex.normSq_div, Complex.normSq_ofReal, hd, ← add_div]
  exact div_self (lengthSq_pos x).ne'

private def diskMat (x : Square) : G :=
  ⟨mat (diskA x) (-conj (diskC x)) (diskC x) (conj (diskA x)), groupMat_mem _ _ _ _ (by
    rw [neg_mul, sub_neg_eq_add, mul_comm (conj (diskC x)), Complex.mul_conj, Complex.mul_conj,
      ← Complex.ofReal_add, disk_normSq, Complex.ofReal_one])⟩

private theorem continuous_diskMat : Continuous diskMat := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  rcases i with i | i <;> rcases j with j | j
  · exact continuous_diskA
  · exact (Complex.continuous_conj.comp continuous_diskC).neg
  · exact continuous_diskC
  · exact Complex.continuous_conj.comp continuous_diskA

private theorem diskMat_boundary {x : Square} (hx : x ∈ Cube.boundary (Fin 2)) :
    (diskMat x : Q) = base := by
  have hc : diskC x = 0 := by simp [diskC, squareW_boundary hx]
  have ha : Complex.normSq (diskA x) = 1 := by simpa [hc] using disk_normSq x
  have hunit : diskA x * conj (diskA x) = 1 := by
    rw [Complex.mul_conj, ha, Complex.ofReal_one]
  let M : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _ => diskA x)
  let u : UnitaryGroup 1 := ⟨M, Unitary.mem_iff.mpr (by
    constructor <;> ext i j
    all_goals
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.star_apply, Matrix.one_apply_eq]
    · exact (mul_comm _ _).trans hunit
    · exact hunit)⟩
  have hu : diskMat x = unitaryToSymplectic 1 u := by
    apply Subtype.ext
    rw [unitary_matrix]
    change mat (diskA x) (-conj (diskC x)) (diskC x) (conj (diskA x)) =
      mat (diskA x) 0 0 (conj (diskA x))
    simp [hc]
  apply QuotientGroup.eq.mpr
  change (diskMat x)⁻¹ * (1 : G) ∈ (unitaryToSymplectic 1).range
  rw [mul_one, hu]
  exact (unitaryToSymplectic 1).range.inv_mem ⟨u, rfl⟩

private theorem diskA_squarePoint (t : I) : diskA (squarePoint 0 t) = phase t := by
  have hr : diskLength (squarePoint 0 t) = direction 0 t := by
    unfold diskLength lengthSq
    rw [squareW_boundary (squarePoint_zero_boundary t), map_zero, add_zero,
      squareZ_squarePoint, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (direction_nonneg 0 t), norm_phase, mul_one,
      Real.sqrt_sq (direction_nonneg 0 t)]
  have hd : (direction 0 t : ℂ) ≠ 0 := by
    have h : direction 0 t ≠ 0 := hr ▸ (diskLength_pos (squarePoint 0 t)).ne'
    exact_mod_cast h
  rw [diskA, squareZ_squarePoint, hr, mul_comm, mul_div_cancel_right₀ _ hd]

private def diskLoop : GenLoop (Fin 2) Q base :=
  ⟨⟨fun x => (diskMat x : Q), continuous_quot_mk.comp continuous_diskMat⟩,
    fun _ hx => diskMat_boundary hx⟩

private theorem rankOnePiTwo :
    ∃ x : SymplecticQuotient 1,
      ∃ a b : HomotopyGroup (Fin 2) (SymplecticQuotient 1) x, a ≠ b := by
  refine ⟨base, Quotient.mk _ diskLoop, Quotient.mk _ GenLoop.const, ?_⟩
  intro he
  have hh : GenLoop.Homotopic GenLoop.const diskLoop := Quotient.exact he.symm
  obtain ⟨F⟩ := hh
  obtain ⟨u, hu, hub⟩ :=
    transport proj continuous_proj proj_fixed proj_smul F.toHomotopy.toContinuousMap
      (Cube.boundary (Fin 2)) base (1, 0) (by simp [Prod.norm_def]) project_base
      (fun x => F.toHomotopy.apply_zero x) (fun t x hx => F.eq_fst t hx)
  have hu' (x : Square) : project (diskMat x) (u x) = u x := by
    have h := (hu x).2
    change proj (F.toHomotopy (1, x)) (u x) = u x at h
    rw [F.toHomotopy.apply_one x] at h
    exact h
  -- The transported vector is a nonzero multiple of the original first column.
  -- The conjugate of that multiple extends the phase on the boundary.
  let b (x : Square) : ℂ := conj (coeff (diskMat x) (u x))
  have bc : Continuous b := Complex.continuous_conj.comp
    ((((continuous_entry R R).comp continuous_diskMat).mul (continuous_fst.comp u.continuous)).sub
      (((continuous_entry L R).comp continuous_diskMat).mul (continuous_snd.comp u.continuous)))
  have bn (x : Square) : b x ≠ 0 := by
    intro hz
    apply (hu x).1
    have hcoeff : coeff (diskMat x) (u x) = 0 := (starRingEnd ℂ).injective (hz.trans (map_zero _).symm)
    rw [← hu' x, project, hcoeff, zero_smul]
  have bb (t : I) : b (squarePoint 0 t) = phase t := by
    unfold b
    rw [hub _ (squarePoint_zero_boundary t)]
    simpa [coeff, diskMat, mat, R, L] using diskA_squarePoint t
  exact winding_obstruction ⟨fun st => b (squarePoint st.1 st.2), bc.comp continuous_squarePoint⟩
    (fun st => bn _) bb (fun s => congrArg b (squarePoint_ends s))
    (fun t => congrArg b (squarePoint_one t))

private theorem specialUnitaryOne : Subsingleton (SpecialUnitary 1) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  have ha : Matrix.det a.val = 1 := a.property.2
  have hb : Matrix.det b.val = 1 := b.property.2
  ext i j
  fin_cases i
  fin_cases j
  change a.val 0 0 = b.val 0 0
  simpa only [Matrix.det_fin_one] using ha.trans hb.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336470.main) := by
  intro h
  obtain ⟨f, hf⟩ := h 1 Nat.zero_lt_one
  obtain ⟨x, a, b, hab⟩ := rankOnePiTwo
  letI := specialUnitaryOne
  apply hab
  apply (hf.2 x 2 (by decide)).1
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      exact congrArg (Quotient.mk _) (show mapGenLoop f a = mapGenLoop f b from by
        apply Subtype.ext
        apply ContinuousMap.ext
        intro t
        exact Subsingleton.elim _ _)
