import OMAStatements.S_mo_431502

/- The topological crux is that for every continuous loop e : C(ParamCircle,
   I × ParamCircle) and every continuous F : ℝ → ℝ with
   (F t : ParamCircle) = (e (t : ParamCircle)).2 and F (t + 1) = F t + 2
   for every real t, there exist distinct s,t : ParamCircle with e s = e t. -/

open Set Filter OMA.S_mo_431502
open scoped Manifold ContDiff unitInterval Topology

namespace OMA.Counterexample431502

abbrev Annulus := I × ParamCircle

private theorem qsurj : Function.Surjective ((↑) : ℝ → ParamCircle) :=
  Quotient.mk_surjective

private theorem qeq (x y : ℝ) :
    (x : ParamCircle) = (y : ParamCircle) ↔ ∃ n : ℤ, (n : ℝ) = x - y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [zsmul_one]

private theorem qaddInt (x : ℝ) (n : ℤ) :
    ((x + n : ℝ) : ParamCircle) = (x : ParamCircle) := by
  exact (qeq _ _).2 ⟨n, by ring⟩

private theorem intConstant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (hi : ∀ x, ∃ n : ℤ, (n : ℝ) = f x)
    (a b : X) : f a = f b :=
  isPreconnected_univ.constant_of_mapsTo
    Real.isClosedEmbedding_intCast.isEmbedding.isDiscrete_range hf.continuousOn
    (fun x _ => hi x) (mem_univ a) (mem_univ b)

private theorem angularLift {a b : Loop Annulus} {d : ℝ}
    (ha : ∀ t : ℝ, (a (t : ParamCircle)).2 = ((d * t : ℝ) : ParamCircle))
    (hab : loopClass a = loopClass b) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ t : ℝ, (F t : ParamCircle) = (b (t : ParamCircle)).2) ∧
      (∀ t : ℝ, F (t + 1) = F t + d) := by
  have hrel : (freeHomotopy Annulus).r a b := Quotient.exact hab
  obtain ⟨H⟩ := hrel
  let f : C(ℝ × ℝ, ParamCircle) :=
    ⟨fun p => (H (projIcc 0 1 zero_le_one p.1, (p.2 : ParamCircle))).2,
      continuous_snd.comp (H.continuous.comp
        ((continuous_projIcc.comp continuous_fst).prodMk
          ((AddCircle.continuous_mk' 1).comp continuous_snd)))⟩
  obtain ⟨e, he⟩ := qsurj (f (0, 0))
  obtain ⟨G, ⟨_, hG⟩, _⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f (0, 0) e he
  have hG' (p : ℝ × ℝ) : (G p : ParamCircle) = f p := congrFun hG p
  have hf₀ (t : ℝ) : f (0, t) = ((d * t : ℝ) : ParamCircle) := by
    change (H (projIcc 0 1 zero_le_one 0, (t : ParamCircle))).2 = _
    simpa using ha t
  have hf₁ (t : ℝ) : f (1, t) = (b (t : ParamCircle)).2 := by
    change (H (projIcc 0 1 zero_le_one 1, (t : ParamCircle))).2 = _
    simp
  have hPer (r t : ℝ) : f (r, t + 1) = f (r, t) := by
    change (H (_, ((t + 1 : ℝ) : ParamCircle))).2 = (H (_, (t : ParamCircle))).2
    rw [show ((t + 1 : ℝ) : ParamCircle) = (t : ParamCircle) by
      simpa using qaddInt t 1]
  have h₀ (t : ℝ) : G (0, t) - d * t = G (0, 0) - d * 0 := by
    apply intConstant (f := fun s : ℝ => G (0, s) - d * s) (by fun_prop) _ t 0
    intro s
    exact (qeq _ _).1 ((hG' (0, s)).trans (hf₀ s))
  refine ⟨fun t => G (1, t), by fun_prop, fun t => (hG' (1, t)).trans (hf₁ t), ?_⟩
  intro t
  have hd : G (1, t + 1) - G (1, t) = G (0, 1) - G (0, 0) := by
    have hi (p : ℝ × ℝ) : ∃ n : ℤ, (n : ℝ) = G (p.1, p.2 + 1) - G p := by
      rcases p with ⟨r, s⟩
      exact (qeq _ _).1 ((hG' (r, s + 1)).trans ((hPer r s).trans (hG' (r, s)).symm))
    simpa using intConstant (by fun_prop) hi (1, t) (0, 0)
  linarith [h₀ 1]

private theorem periodInt (F : ℝ → ℝ) (d : ℝ)
    (h : ∀ t, F (t + 1) = F t + d) (n : ℤ) (t : ℝ) :
    F (t + n) = F t + n * d := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih
    push_cast
    rw [show t + ((n : ℝ) + 1) = (t + n) + 1 by ring, h, ih]
    ring
  | pred n ih =>
    push_cast
    have hh := h (t + (-(n : ℝ) - 1))
    rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring] at hh
    push_cast at ih
    linarith

private theorem doubleCoverForcesCollision (e : Loop Annulus) (F : ℝ → ℝ)
    (hF : Continuous F) (hl : ∀ t : ℝ, (F t : ParamCircle) = (e (t : ParamCircle)).2)
    (hd : ∀ t, F (t + 1) = F t + 2) :
    ∃ s t : ParamCircle, s ≠ t ∧ e s = e t := by
  by_contra! hn
  let v : ℝ → ℝ := fun t => (e (t : ParamCircle)).1
  have hv : Continuous v := continuous_subtype_val.comp
    (continuous_fst.comp (e.continuous.comp (AddCircle.continuous_mk' 1)))
  have hp (t : ℝ) : v (t + 1) = v t := by
    have h := qaddInt t 1
    simpa [v] using congrArg (fun s : ParamCircle => (e s).1.val) h
  let D : C(ℝ × ℝ, ℂ) :=
    ⟨fun p => ⟨F (p.1 + p.2) - F p.1 - 1, v (p.1 + p.2) - v p.1⟩,
      Complex.equivRealProdCLM.symm.continuous.comp (show
        Continuous (fun p : ℝ × ℝ => (F (p.1 + p.2) - F p.1 - 1, v (p.1 + p.2) - v p.1))
        by fun_prop)⟩
  have nz (p : ℝ × ℝ) : D p ≠ 0 := by
    intro h
    have hr : F (p.1 + p.2) - F p.1 = 1 := by
      have := congrArg Complex.re h
      change F (p.1 + p.2) - F p.1 - 1 = 0 at this
      linarith
    have hi : v (p.1 + p.2) = v p.1 := by
      have := congrArg Complex.im h
      change v (p.1 + p.2) - v p.1 = 0 at this
      linarith
    have h' : e ((p.1 + p.2 : ℝ) : ParamCircle) = e (p.1 : ParamCircle) := by
      apply Prod.ext
      · exact Subtype.ext hi
      · rw [← hl, ← hl]
        exact (qeq _ _).2 ⟨1, by simpa using hr.symm⟩
    have hsame : ((p.1 + p.2 : ℝ) : ParamCircle) = (p.1 : ParamCircle) := by
      by_contra hne
      exact hn _ _ hne h'
    obtain ⟨n, hn⟩ := (qeq _ _).1 hsame
    have harg : p.1 + p.2 = p.1 + n := by linarith
    rw [harg, periodInt F 2 hd] at hr
    have hh : (2 : ℝ) * (n : ℝ) = 1 := by linarith
    exact (by omega : ¬ (2 * n = 1)) (by exact_mod_cast hh)
  let p₀ : ℝ × ℝ := (0, 0)
  obtain ⟨G, ⟨_, hG⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    D (a₀ := p₀) (Complex.exp_log (nz p₀)) (fun p => nz p)
  have hexp (p : ℝ × ℝ) : Complex.exp (G p) = D p := congrFun hG p
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2, 1 - p.2)
  have hT : Continuous T := by fun_prop
  have hDT (p : ℝ × ℝ) : D (T p) = -D p := by
    have hsum : p.1 + p.2 + (1 - p.2) = p.1 + 1 := by ring
    apply Complex.ext
    · change F (p.1 + p.2 + (1 - p.2)) - F (p.1 + p.2) - 1 = _
      rw [hsum, hd]
      change _ = -(F (p.1 + p.2) - F p.1 - 1)
      ring
    · change v (p.1 + p.2 + (1 - p.2)) - v (p.1 + p.2) = _
      rw [hsum, hp]
      change _ = -(v (p.1 + p.2) - v p.1)
      ring
  have hphase (p : ℝ × ℝ) :
      ∃ n : ℤ, (n : ℝ) = ((G (T p) - G p).im - Real.pi) / (2 * Real.pi) := by
    have he : Complex.exp (G (T p)) = Complex.exp (G p + Real.pi * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, hexp, hexp, hDT]
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    refine ⟨n, ?_⟩
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im] at hi ⊢
    exact (eq_div_iff (by positivity)).2 (by linarith)
  have hover : (G (1, 0)).im = (G (0, 0)).im := by
    have hi (t : ℝ) : ∃ n : ℤ, (n : ℝ) =
        ((G (t, 0) - G (0, 0)).im) / (2 * Real.pi) := by
      have he : Complex.exp (G (t, 0)) = Complex.exp (G (0, 0)) := by
        rw [hexp, hexp]
        apply Complex.ext
        · change F (t + 0) - F t - 1 = F (0 + 0) - F 0 - 1
          simp
        · change v (t + 0) - v t = v (0 + 0) - v 0
          simp
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
      refine ⟨n, ?_⟩
      have hh := congrArg Complex.im hn
      simp [Complex.mul_im] at hh ⊢
      exact (eq_div_iff (by positivity)).2 (by linarith)
    have he := intConstant (f := fun t : ℝ =>
      ((G (t, 0) - G (0, 0)).im) / (2 * Real.pi)) (by fun_prop) hi 1 0
    simp only [Complex.sub_im, Complex.zero_im, sub_self, zero_div] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (by positivity))
  have hsame := intConstant (f := fun p : ℝ × ℝ =>
    ((G (T p) - G p).im - Real.pi) / (2 * Real.pi)) (by fun_prop) hphase (0, 0) (0, 1)
  have hT₀ : T (0, 0) = (0, 1) := by simp [T]
  have hT₁ : T (0, 1) = (1, 0) := by simp [T]
  simp only [hT₀, hT₁, Complex.sub_im, hover] at hsame
  have he := (div_left_inj' (by positivity : 2 * Real.pi ≠ 0)).1 hsame
  obtain ⟨n, hn⟩ := hphase (0, 0)
  rw [hT₀, Complex.sub_im] at hn
  have hh := (eq_div_iff (by positivity : 2 * Real.pi ≠ 0)).1 hn
  have hcast : (2 : ℝ) * (n : ℝ) = -1 := by
    apply (mul_right_cancel₀ Real.pi_ne_zero)
    linarith
  exact (by omega : ¬ (2 * n = -1)) (by exact_mod_cast hcast)

private local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def vec (r t : ℝ) : E := WithLp.toLp 2 ![r, t]

@[simp] private theorem vec_zero (r t : ℝ) : vec r t 0 = r := rfl

@[simp] private theorem vec_one (r t : ℝ) : vec r t 1 = t := rfl

private theorem vec_eta (x : E) : vec (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

private theorem continuous_vec {X : Type*} [TopologicalSpace X]
    {r t : X → ℝ} (hr : Continuous r) (ht : Continuous t) :
    Continuous (fun x => vec (r x) (t x)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hr
  · exact ht

private noncomputable def halfHomeo : (Ici (0 : ℝ) × ℝ) ≃ₜ EuclideanHalfSpace 2 where
  toFun x := ⟨vec x.1.val x.2, x.1.property⟩
  invFun x := (⟨x.val 0, x.property⟩, x.val 1)
  left_inv _ := rfl
  right_inv x := Subtype.ext (vec_eta x.val)
  continuous_toFun := (continuous_vec (continuous_subtype_val.comp continuous_fst)
    continuous_snd).subtype_mk _
  continuous_invFun :=
    (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).subtype_mk _).prodMk
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)

private noncomputable def radialChart : OpenPartialHomeomorph I (Ici (0 : ℝ)) where
  toFun x := ⟨x.val, x.property.1⟩
  invFun x := projIcc 0 1 zero_le_one x.val
  source := {x | x.val < 1}
  target := {x | x.val < 1}
  map_source' _ h := h
  map_target' x h := by
    change (projIcc 0 1 zero_le_one x.val).val < 1
    change x.val < 1 at h
    simpa [projIcc, max_eq_right (show 0 ≤ x.val from x.property), min_eq_right h.le] using h
  left_inv' x _ := by
    apply Subtype.ext
    simp [projIcc, max_eq_right x.property.1, min_eq_right x.property.2]
  right_inv' x h := by
    apply Subtype.ext
    change x.val < 1 at h
    simp [projIcc, max_eq_right (show 0 ≤ x.val from x.property), min_eq_right h.le]
  open_source := isOpen_lt continuous_subtype_val continuous_const
  open_target := isOpen_lt continuous_subtype_val continuous_const
  continuousOn_toFun := (continuous_subtype_val.subtype_mk _).continuousOn
  continuousOn_invFun := (continuous_projIcc.comp continuous_subtype_val).continuousOn

private noncomputable def angularChart (l : ℝ) : OpenPartialHomeomorph ParamCircle ℝ := by
  let J := Ioo (l - 1 / 2) (l - 1 / 2 + 1)
  let q : ℝ → ParamCircle := (↑)
  let e : PartialEquiv ℝ ParamCircle :=
    { toFun := q
      invFun := fun z => (AddCircle.equivIco 1 (l - 1 / 2) z).val
      source := J
      target := q '' J
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := by
        rintro _ ⟨x, hx, rfl⟩
        change (AddCircle.equivIco 1 (l - 1 / 2) (x : ParamCircle)).val ∈ J
        rw [AddCircle.equivIco_coe_eq
          (show x ∈ Ico (l - 1 / 2) (l - 1 / 2 + 1) from ⟨hx.1.le, hx.2⟩)]
        exact hx
      left_inv' := by
        intro x hx
        exact congrArg Subtype.val
          (AddCircle.equivIco_coe_eq (show x ∈ Ico (l - 1 / 2) (l - 1 / 2 + 1) from
            ⟨hx.1.le, hx.2⟩))
      right_inv' := fun _ _ => AddCircle.coe_equivIco }
  exact (OpenPartialHomeomorph.ofContinuousOpen e (AddCircle.continuous_mk' 1).continuousOn
    QuotientAddGroup.isOpenMap_coe isOpen_Ioo).symm

private theorem angularChart_at (l : ℝ) :
    (l : ParamCircle) ∈ (angularChart l).source := by
  exact ⟨l, ⟨by linarith, by linarith⟩, rfl⟩

private theorem angularChart_coe (l : ℝ) (x : ParamCircle) :
    ((angularChart l x : ℝ) : ParamCircle) = x :=
  AddCircle.coe_equivIco

private noncomputable def flipAnnulus (b : Bool) : Annulus ≃ₜ Annulus :=
  if b then
    { toFun := fun x => (⟨1 - x.1.val, ⟨sub_nonneg.2 x.1.property.2,
          sub_le_self _ x.1.property.1⟩⟩, -x.2)
      invFun := fun x => (⟨1 - x.1.val, ⟨sub_nonneg.2 x.1.property.2,
          sub_le_self _ x.1.property.1⟩⟩, -x.2)
      left_inv := fun x => Prod.ext (Subtype.ext (by simp)) (by simp)
      right_inv := fun x => Prod.ext (Subtype.ext (by simp)) (by simp)
      continuous_toFun := ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd.neg
      continuous_invFun := ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd.neg }
  else Homeomorph.refl _

private noncomputable def annulusChart (b : Bool) (l : ℝ) :
    OpenPartialHomeomorph Annulus (EuclideanHalfSpace 2) :=
  (flipAnnulus b).transOpenPartialHomeomorph
    ((radialChart.prod (angularChart l)).transHomeomorph halfHomeo)

private noncomputable def sign (b : Bool) : ℝ := if b then -1 else 1

private noncomputable def offset (b : Bool) : ℝ := if b then 1 else 0

private theorem chart_height (b : Bool) (l : ℝ) (p : Annulus) :
    (annulusChart b l p).val 0 = sign b * p.1.val + offset b := by
  change ((flipAnnulus b p).1 : ℝ) = _
  cases b <;> simp [flipAnnulus, sign, offset] <;> ring

private theorem chart_angle (b : Bool) (l : ℝ) (p : Annulus) :
    ((sign b * (annulusChart b l p).val 1 : ℝ) : ParamCircle) = p.2 := by
  change ((sign b * angularChart l (flipAnnulus b p).2 : ℝ) : ParamCircle) = p.2
  cases b
  · simp [sign, flipAnnulus, angularChart_coe]
  · simp [sign, flipAnnulus, AddCircle.coe_neg, angularChart_coe]

private theorem chart_mem (p : Annulus) (b : Bool) (l : ℝ)
    (hr : ((flipAnnulus b p).1 : ℝ) < 1)
    (ht : (l : ParamCircle) = (flipAnnulus b p).2) :
    p ∈ (annulusChart b l).source := by
  change flipAnnulus b p ∈ (radialChart.prod (angularChart l)).source
  exact ⟨hr, ht ▸ angularChart_at l⟩

private noncomputable def side (p : Annulus) : Bool := decide (p.1.val = 1)

private noncomputable def center (p : Annulus) : ℝ :=
  (qsurj (flipAnnulus (side p) p).2).choose

private noncomputable local instance : ChartedSpace (EuclideanHalfSpace 2) Annulus where
  atlas := {e | ∃ b l, e = annulusChart b l}
  chartAt p := annulusChart (side p) (center p)
  mem_chart_source p := by
    apply chart_mem
    · by_cases h : p.1.val = 1
      · simp [side, h, flipAnnulus]
      · simpa [side, h, flipAnnulus] using lt_of_le_of_ne p.1.property.2 h
    · exact (qsurj _).choose_spec
  chart_mem_atlas p := ⟨side p, center p, rfl⟩

private theorem intLocallyConstant {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → ℝ} {a : X} (ha : a ∈ s) (hf : ContinuousWithinAt f s a)
    (hi : ∀ x ∈ s, ∃ n : ℤ, (n : ℝ) = f x) :
    ∀ᶠ x in 𝓝[s] a, f x = f a := by
  have hc : ∀ᶠ x in 𝓝[s] a, f x ∈ Ioo (f a - 1) (f a + 1) :=
    hf (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨m, hm⟩ := hi a ha
  filter_upwards [self_mem_nhdsWithin, hc] with x hx h
  obtain ⟨n, hn⟩ := hi x hx
  have h₁ : m - 1 < n := by
    exact_mod_cast (show (m : ℝ) - 1 < (n : ℝ) by linarith [h.1])
  have h₂ : n < m + 1 := by
    exact_mod_cast (show (n : ℝ) < (m : ℝ) + 1 by linarith [h.2])
  rw [← hn, ← hm, show n = m by omega]

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private abbrev model := 𝓡∂ 2

private theorem transitionAffine (b b' : Bool) (l l' : ℝ)
    {x : E} (hx : x ∈ (model.extendCoordChange (annulusChart b l) (annulusChart b' l')).source) :
    ∃ w : E,
      (model.extendCoordChange (annulusChart b l) (annulusChart b' l') : E → E)
      =ᶠ[𝓝[range model] x] fun z => (sign b' * sign b) • z + w := by
  let c := annulusChart b l
  let d := annulusChart b' l'
  let ec := c.extend model
  let ed := d.extend model
  let U := (model.extendCoordChange c d).source
  let f : E → E := ed ∘ ec.symm
  have hU (z : E) (hz : z ∈ U) : z ∈ ec.target ∧ ec.symm z ∈ ed.source := hz
  have hf : ContinuousOn f U :=
    d.continuousOn_extend.comp (c.continuousOn_extend_symm.mono (fun z hz => (hU z hz).1))
      (fun z hz => (hU z hz).2)
  let g : E → ℝ := fun z => sign b' * f z 1 - sign b * z 1
  let k := sign b' * sign b
  have hg : ContinuousOn g U :=
    (continuousOn_const.mul ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hf)).sub
      (continuousOn_const.mul (PiLp.continuous_apply 2 _ 1).continuousOn)
  have hback (z : E) (hz : z ∈ U) : ec (ec.symm z) = z := ec.right_inv (hU z hz).1
  have hInt (z : E) (hz : z ∈ U) : ∃ n : ℤ, (n : ℝ) = g z := by
    apply (qeq _ _).1
    change ((sign b' * (d (ec.symm z)).val 1 : ℝ) : ParamCircle) =
      ((sign b * z 1 : ℝ) : ParamCircle)
    calc
      _ = (ec.symm z).2 := chart_angle b' l' _
      _ = ((sign b * ec (ec.symm z) 1 : ℝ) : ParamCircle) :=
        (chart_angle b l _).symm
      _ = _ := by rw [hback z hz]
  have hUn : 𝓝[U] x = 𝓝[range model] x :=
    le_antisymm (nhdsWithin_mono _ (fun z hz =>
      c.extend_target_subset_range (hU z hz).1))
      (nhdsWithin_le_of_mem (model.extendCoordChange_source_mem_nhdsWithin hx))
  have hG := intLocallyConstant hx (hg x hx) hInt
  refine ⟨vec (offset b' - k * offset b) (sign b' * g x), ?_⟩
  rw [← hUn]
  filter_upwards [self_mem_nhdsWithin, hG] with z hz hzG
  change f z = k • z + _
  have h₁ : (ec (ec.symm z)) 0 = sign b * (ec.symm z).1.val + offset b :=
    chart_height b l (ec.symm z)
  rw [hback z hz] at h₁
  have h₂ : f z 0 = sign b' * (ec.symm z).1.val + offset b' :=
    chart_height b' l' (ec.symm z)
  have h₃ := congrArg (fun r : ℝ => sign b' * r) hzG
  change sign b' * (sign b' * f z 1 - sign b * z 1) = _ at h₃
  ext i
  fin_cases i
  · change f z 0 = k * z 0 + (offset b' - k * offset b)
    rw [h₂, h₁]
    dsimp [k]
    have h := sign_sq b
    linear_combination -sign b' * (ec.symm z).1.val * h
  · change f z 1 = k * z 1 + sign b' * g x
    dsimp [k]
    have h := sign_sq b'
    linear_combination h₃ - f z 1 * h

private local instance : IsManifold model ∞ Annulus := by
  apply isManifold_of_contDiffOn
  rintro c d ⟨b, l, rfl⟩ ⟨b', l', rfl⟩
  rw [← model.image_eq, ← model.extendCoordChange_source]
  intro x hx
  obtain ⟨w, hw⟩ := transitionAffine b b' l l' hx
  have hc : ContDiff ℝ ∞ (fun z : E => (sign b' * sign b) • z + w) := by fun_prop
  exact hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem (hw.filter_mono
    (nhdsWithin_mono _ (fun y hy =>
      (annulusChart b l).extend_target_subset_range hy.1))) hx

private theorem annulusOriented : OrientedCharts Annulus := by
  intro i j p hi hj
  have hx : (extChartAt model i p) ∈
      (model.extendCoordChange (annulusChart (side i) (center i))
        (annulusChart (side j) (center j))).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨hi, hj⟩, rfl⟩
  obtain ⟨w, hw⟩ := transitionAffine (side i) (side j) (center i) (center j) hx
  let k := sign (side j) * sign (side i)
  let A : E →L[ℝ] E := k • ContinuousLinearMap.id ℝ E
  have hd : HasFDerivAt (fun z : E => k • z + w) A (extChartAt model i p) :=
    A.hasFDerivAt.add_const w
  have hr : extChartAt model i p ∈ range model := ⟨_, rfl⟩
  have hh := hd.hasFDerivWithinAt.congr_of_eventuallyEq hw (hw.eq_of_nhdsWithin hr)
  change 0 < (fderivWithin ℝ
    (model.extendCoordChange (annulusChart (side i) (center i))
      (annulusChart (side j) (center j))) (range model) (extChartAt model i p)).toLinearMap.det
  rw [hh.fderivWithin (model.uniqueDiffOn _ hr)]
  change 0 < (k • LinearMap.id (R := ℝ) (M := E)).det
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  dsimp [k]
  cases side i <;> cases side j <;> norm_num [sign]

private noncomputable def liftedProfile (d : ℤ) (h : ℝ → I) (t : ℝ) : Annulus :=
  (h t, ((d : ℝ) * t : ℝ))

private theorem profilePeriod (d : ℤ) {h : ℝ → I}
    (hp : ∀ (t : ℝ) (n : ℤ), h (t + n) = h t) (t : ℝ) (n : ℤ) :
    liftedProfile d h (t + n) = liftedProfile d h t := by
  apply Prod.ext (hp _ _)
  change ((((d : ℝ) * (t + (n : ℝ))) : ℝ) : ParamCircle) =
    (((d : ℝ) * t : ℝ) : ParamCircle)
  exact (qeq _ _).2 ⟨d * n, by push_cast; ring⟩

private theorem continuousProfile (d : ℤ) {h : ℝ → I} (hc : Continuous h) :
    Continuous (liftedProfile d h) :=
  hc.prodMk ((AddCircle.continuous_mk' 1).comp (by fun_prop))

private noncomputable def profile (d : ℤ) (h : ℝ → I) (hc : Continuous h)
    (hp : ∀ (t : ℝ) (n : ℤ), h (t + n) = h t) : Loop Annulus :=
  ⟨AddCircle.liftIco 1 0 (liftedProfile d h),
    AddCircle.liftIco_zero_continuous
      (by simpa using (profilePeriod d hp 0 1).symm)
      (continuousProfile d hc).continuousOn⟩

private theorem profileEval (d : ℤ) (h : ℝ → I) (hc : Continuous h)
    (hp : ∀ (t : ℝ) (n : ℤ), h (t + n) = h t) (t : ℝ) :
    profile d h hc hp (t : ParamCircle) = liftedProfile d h t := by
  obtain ⟨s, hs, he⟩ := AddCircle.eq_coe_Ico (t : ParamCircle)
  obtain ⟨n, hn⟩ := (qeq _ _).1 he.symm
  have ht : t = s + (n : ℝ) := by linarith
  change AddCircle.liftIco 1 0 (liftedProfile d h) (t : ParamCircle) = _
  rw [← he, AddCircle.liftIco_zero_coe_apply hs, ht, profilePeriod d hp]

private theorem profileChart (d : ℤ) {h : ℝ → I} (hc : Continuous h) (t : ℝ) :
    ∃ c : ℝ,
      (fun s : ℝ => extChartAt model (liftedProfile d h t) (liftedProfile d h s))
      =ᶠ[𝓝 t] fun s => vec (sign (side (liftedProfile d h t)) * (h s).val +
          offset (side (liftedProfile d h t)))
        (sign (side (liftedProfile d h t)) * ((d : ℝ) * s + c)) := by
  let p := liftedProfile d h t
  let b := side p
  let l := center p
  let f : ℝ → E := fun s => extChartAt model p (liftedProfile d h s)
  have hf' : ContinuousAt ((annulusChart b l).extend model) p :=
    (annulusChart b l).continuousAt_extend (mem_chart_source (EuclideanHalfSpace 2) p)
  have hf : ContinuousAt f t :=
    ContinuousAt.comp (f := liftedProfile d h) hf' (continuousProfile d hc).continuousAt
  let g : ℝ → ℝ := fun s => sign b * f s 1 - (d : ℝ) * s
  have hg : ContinuousAt g t :=
    (continuousAt_const.mul ((PiLp.continuous_apply 2 _ 1).continuousAt.comp hf)).sub
      (by fun_prop)
  have hi (s : ℝ) (_hs : s ∈ (univ : Set ℝ)) : ∃ n : ℤ, (n : ℝ) = g s :=
    (qeq _ _).1 (chart_angle b l (liftedProfile d h s))
  have hh := intLocallyConstant (mem_univ t) hg.continuousWithinAt hi
  rw [nhdsWithin_univ] at hh
  refine ⟨g t, ?_⟩
  filter_upwards [hh] with s hs
  change f s = vec (sign b * (h s).val + offset b) (sign b * ((d : ℝ) * s + g t))
  ext i
  fin_cases i
  · exact chart_height b l (liftedProfile d h s)
  · change f s 1 = sign b * ((d : ℝ) * s + g t)
    dsimp [g] at hs
    linear_combination sign b * hs - f s 1 * sign_sq b

private theorem hasDerivAt_vec {r a : ℝ → ℝ} {r' a' t : ℝ}
    (hr : HasDerivAt r r' t) (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => vec (r s) (a s)) (vec r' a') t := by
  have hp : HasDerivAt (fun s => ![r s, a s]) (![r', a'] : Fin 2 → ℝ) t := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · exact hr
    · exact ha
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t hp

private theorem profileVelocity (d : ℤ) {h : ℝ → I} (hc : Continuous h)
    (hp : ∀ (t : ℝ) (n : ℤ), h (t + n) = h t) {t h' : ℝ}
    (hh : HasDerivAt (fun s => (h s).val) h' t) :
    velocity (profile d h hc hp) (t : ParamCircle) (liftedProfile d h t) =
      vec (sign (side (liftedProfile d h t)) * h')
        (sign (side (liftedProfile d h t)) * (d : ℝ)) := by
  obtain ⟨c, he⟩ := profileChart d hc t
  let b := side (liftedProfile d h t)
  have ha : HasDerivAt (fun s : ℝ => sign b * ((d : ℝ) * s + c))
      (sign b * (d : ℝ)) t := by
    simpa using (((hasDerivAt_id t).const_mul (d : ℝ)).add_const c).const_mul (sign b)
  have hd := (hasDerivAt_vec ((hh.const_mul (sign b)).add_const (offset b)) ha)
    |>.congr_of_eventuallyEq he
  have hd' := hd.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add t) (by simp)
  simp only [id_eq, add_zero, one_smul] at hd'
  unfold velocity
  have heq : (fun r : ℝ => extChartAt model (liftedProfile d h t)
      (profile d h hc hp ((t : ParamCircle) + (r : ParamCircle)))) =
      fun r => extChartAt model (liftedProfile d h t) (liftedProfile d h (t + r)) := by
    funext r
    rw [← AddCircle.coe_add, profileEval]
  rw [heq]
  exact hd'.deriv

private theorem profileImmersed (d : ℤ) (hd : d ≠ 0) {h : ℝ → I} (hc : Continuous h)
    (hp : ∀ (t : ℝ) (n : ℤ), h (t + n) = h t)
    (hs : ContDiff ℝ ∞ (fun t => (h t).val)) : ImmersedLoop (profile d h hc hp) := by
  constructor
  · have heq : (fun t : ℝ => profile d h hc hp (t : ParamCircle)) = liftedProfile d h :=
      funext (profileEval d h hc hp)
    rw [heq]
    intro t
    rw [contMDiffAt_iff, extChartAt_model_space_eq_id,
      ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
    refine ⟨(continuousProfile d hc).continuousAt, ?_⟩
    obtain ⟨c, he⟩ := profileChart d hc t
    have hs' : ContDiff ℝ ∞ (fun s : ℝ =>
        vec (sign (side (liftedProfile d h t)) * (h s).val + offset (side (liftedProfile d h t)))
          (sign (side (liftedProfile d h t)) * ((d : ℝ) * s + c))) := by
      apply (contDiff_piLp 2).2
      intro i
      fin_cases i
      · change ContDiff ℝ ∞ (fun s => sign (side (liftedProfile d h t)) * (h s).val +
          offset (side (liftedProfile d h t)))
        exact (contDiff_const.mul hs).add contDiff_const
      · change ContDiff ℝ ∞ (fun s : ℝ => sign (side (liftedProfile d h t)) * ((d : ℝ) * s + c))
        fun_prop
    exact hs'.contDiffAt.congr_of_eventuallyEq he
  · intro s
    obtain ⟨t, rfl⟩ := qsurj s
    rw [profileEval, profileVelocity d hc hp
      ((hs.differentiable (by simp) t).hasDerivAt)]
    intro hzero
    have hh := congrArg (fun w : E => w 1) hzero
    change sign (side (liftedProfile d h t)) * (d : ℝ) = 0 at hh
    rcases mul_eq_zero.mp hh with hh | hh
    · have hsg := sign_sq (side (liftedProfile d h t))
      rw [hh, zero_mul] at hsg
      norm_num at hsg
    · exact hd (by exact_mod_cast hh)

private noncomputable def wave (t : ℝ) : I :=
  ⟨(1 + Real.sin (2 * Real.pi * t)) / 2, by
    constructor
    · linarith [Real.neg_one_le_sin (2 * Real.pi * t)]
    · linarith [Real.sin_le_one (2 * Real.pi * t)]⟩

private theorem waveContinuous : Continuous wave := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => (1 + Real.sin (2 * Real.pi * t)) / 2)
  fun_prop

private theorem wavePeriodic (t : ℝ) (n : ℤ) : wave (t + n) = wave t := by
  apply Subtype.ext
  change (1 + Real.sin (2 * Real.pi * (t + n))) / 2 = _
  rw [show 2 * Real.pi * (t + (n : ℝ)) = 2 * Real.pi * t + n * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]
  rfl

private theorem waveSmooth : ContDiff ℝ ∞ (fun t => (wave t).val) := by
  change ContDiff ℝ ∞ (fun t : ℝ => (1 + Real.sin (2 * Real.pi * t)) / 2)
  fun_prop

private theorem waveDerivative (t : ℝ) :
    HasDerivAt (fun s => (wave s).val) (Real.pi * Real.cos (2 * Real.pi * t)) t := by
  have hd := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))).const_add 1 |>.div_const 2
  have heq : Real.cos (2 * Real.pi * t) * (2 * Real.pi * 1) / 2 =
      Real.pi * Real.cos (2 * Real.pi * t) := by ring
  change HasDerivAt (fun s : ℝ => (1 + Real.sin (2 * Real.pi * s)) / 2)
    (Real.pi * Real.cos (2 * Real.pi * t)) t
  simpa only [Function.comp_def, id_eq, heq] using hd

private noncomputable def eight : Loop Annulus := profile 2 wave waveContinuous wavePeriodic

private theorem eightEval (t : ℝ) :
    eight (t : ParamCircle) = (wave t, ((2 * t : ℝ) : ParamCircle)) := by
  rw [eight, profileEval]
  rfl

private noncomputable def round (d : ℤ) (h : I) : Loop Annulus :=
  profile d (fun _ => h) continuous_const (fun _ _ => rfl)

private theorem roundEval (d : ℤ) (h : I) (t : ℝ) :
    round d h (t : ParamCircle) = (h, (((d : ℝ) * t : ℝ) : ParamCircle)) :=
  profileEval _ _ _ _ _

private theorem radialHomotopy (a b : Loop Annulus) (h : ∀ s, (a s).2 = (b s).2) :
    loopClass a = loopClass b := by
  apply Quotient.sound
  refine ⟨{
    toFun := fun p =>
      (⟨(1 - p.1.val) * (a p.2).1.val + p.1.val * (b p.2).1.val, ?_⟩, (a p.2).2)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · exact convex_Icc (0 : ℝ) 1 (a p.2).1.property (b p.2).1.property
      (sub_nonneg.2 p.1.property.2) p.1.property.1 (sub_add_cancel 1 _)
  · apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have ha := a.continuous
      have hb := b.continuous
      fun_prop
    · exact continuous_snd.comp (a.continuous.comp continuous_snd)
  · intro s
    exact Prod.ext (Subtype.ext (by simp)) rfl
  · intro s
    exact Prod.ext (Subtype.ext (by simp)) (h s)

private theorem sameEightOrdered {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1)
    (h : eight (u : ParamCircle) = eight (v : ParamCircle)) : u = 0 ∧ v = 1 / 2 := by
  rw [eightEval, eightEval] at h
  obtain ⟨n, hn⟩ := (qeq (2 * v) (2 * u)).1 (congrArg Prod.snd h).symm
  have hn₁ : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
  have hn₂ : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
  have hshift : v = u + 1 / 2 := by
    rw [show n = 1 by omega] at hn
    norm_num at hn
    linarith
  have hh := congrArg (fun p : Annulus => p.1.val) h
  change (1 + Real.sin (2 * Real.pi * u)) / 2 = (1 + Real.sin (2 * Real.pi * v)) / 2 at hh
  rw [hshift, show 2 * Real.pi * (u + 1 / 2) = 2 * Real.pi * u + Real.pi by ring,
    Real.sin_add_pi] at hh
  have hz : Real.sin (2 * Real.pi * u) = 0 := by linarith
  have hb : u < 1 / 2 := by linarith
  have hp : 0 < 2 * Real.pi := by positivity
  have hupper : 2 * Real.pi * u < Real.pi := by
    calc
      _ < 2 * Real.pi * (1 / 2) := mul_lt_mul_of_pos_left hb hp
      _ = _ := by ring
  have hlower : -Real.pi < 2 * Real.pi * u :=
    lt_of_lt_of_le (by linarith [Real.pi_pos]) (mul_nonneg hp.le hu)
  have hzu := (Real.sin_eq_zero_iff_of_lt_of_lt hlower hupper).1 hz
  have hu0 : u = 0 := (mul_eq_zero.mp hzu).resolve_left hp.ne'
  exact ⟨hu0, by linarith⟩

private theorem eightFigure : IsFigureEight eight := by
  let q₀ : ParamCircle := ((0 : ℝ) : ParamCircle)
  let q₁ : ParamCircle := ((1 / 2 : ℝ) : ParamCircle)
  have hne : q₀ ≠ q₁ := by
    intro h
    obtain ⟨n, hn⟩ := (qeq 0 (1 / 2)).1 h
    have hh : (2 : ℝ) * (n : ℝ) = -1 := by linarith
    have hh' : 2 * n = -1 := by exact_mod_cast hh
    omega
  have heq : eight q₀ = eight q₁ := by
    change eight ((0 : ℝ) : ParamCircle) = eight ((1 / 2 : ℝ) : ParamCircle)
    rw [eightEval, eightEval]
    apply Prod.ext
    · apply Subtype.ext
      change (1 + Real.sin (2 * Real.pi * 0)) / 2 =
        (1 + Real.sin (2 * Real.pi * (1 / 2))) / 2
      rw [mul_zero, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
      simp
    · exact (qeq _ _).2 ⟨-1, by norm_num⟩
  refine ⟨profileImmersed 2 (by norm_num) waveContinuous wavePeriodic waveSmooth,
    q₀, q₁, hne, heq, ?_, ?_⟩
  · have hp₀ : eight q₀ = liftedProfile 2 wave 0 := profileEval _ _ _ _ _
    have hp₁ : eight q₀ = liftedProfile 2 wave (1 / 2) :=
      heq.trans (profileEval _ _ _ _ _)
    have h₀ : velocity eight q₀ (eight q₀) =
        vec (sign (side (eight q₀)) * Real.pi) (sign (side (eight q₀)) * 2) := by
      rw [hp₀]
      simpa [q₀, eight] using profileVelocity 2 waveContinuous wavePeriodic (waveDerivative 0)
    have h₁ : velocity eight q₁ (eight q₀) =
        vec (sign (side (eight q₀)) * -Real.pi) (sign (side (eight q₀)) * 2) := by
      rw [hp₁]
      have hd := waveDerivative (1 / 2)
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi, mul_neg_one] at hd
      simpa [q₁, eight] using profileVelocity 2 waveContinuous wavePeriodic hd
    rw [h₀, h₁]
    cases hside : side (eight q₀) <;> simp [crossingDet, hside, sign] <;>
      linarith [Real.pi_pos]
  · intro a b hab h
    obtain ⟨u, hu, heu⟩ := AddCircle.eq_coe_Ico a
    obtain ⟨v, hv, hev⟩ := AddCircle.eq_coe_Ico b
    rw [← heu, ← hev] at hab h ⊢
    rcases lt_trichotomy u v with huv | hsame | hvu
    · obtain ⟨rfl, rfl⟩ := sameEightOrdered hu.1 huv hv.2 h
      exact Or.inl ⟨rfl, rfl⟩
    · exact False.elim (hab (congrArg ((↑) : ℝ → ParamCircle) hsame))
    · obtain ⟨rfl, rfl⟩ := sameEightOrdered hv.1 hvu hu.2 h.symm
      exact Or.inr ⟨rfl, rfl⟩

private theorem roundInterior (d : ℤ) (h : I) (hh : 0 < h.val) (hh' : h.val < 1) :
    range (round d h) ⊆ model.interior Annulus := by
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, rfl⟩ := qsurj s
  rw [roundEval]
  change model.IsInteriorPoint _
  unfold ModelWithCorners.IsInteriorPoint
  rw [interior_range_modelWithCornersEuclideanHalfSpace 2]
  let p : Annulus := (h, (((d : ℝ) * t : ℝ) : ParamCircle))
  change 0 < (annulusChart (side p) (center p) p).val 0
  rw [chart_height]
  have hs : side p = false := by
    unfold side
    exact decide_eq_false hh'.ne
  rw [hs]
  simpa only [sign, offset, Bool.false_eq_true, if_false, one_mul, add_zero] using hh

private noncomputable def low : I := ⟨1 / 3, by constructor <;> norm_num⟩
private noncomputable def high : I := ⟨2 / 3, by constructor <;> norm_num⟩

private theorem roundsDisjoint (s t : ParamCircle) : round 2 low s ≠ round 1 high t := by
  obtain ⟨s, rfl⟩ := qsurj s
  obtain ⟨t, rfl⟩ := qsurj t
  intro h
  rw [roundEval, roundEval] at h
  have hh := congrArg (fun p : Annulus => p.1.val) h
  norm_num [low, high] at hh

private theorem roundTwoClass : loopClass (round 2 low) = loopClass eight := by
  apply radialHomotopy
  intro s
  obtain ⟨t, rfl⟩ := qsurj s
  rw [roundEval, eightEval]
  norm_num

private theorem eightNoSimple :
    ¬ ∃ e : Loop Annulus, loopClass e = loopClass eight ∧ Topology.IsEmbedding e := by
  rintro ⟨e, h, he⟩
  obtain ⟨F, hc, hl, hd⟩ := angularLift (a := eight) (b := e) (d := 2)
    (fun t => by rw [eightEval]) h.symm
  obtain ⟨s, t, hne, heq⟩ := doubleCoverForcesCollision e F hc hl hd
  exact hne (he.injective heq)

private theorem eightMeetsRoundClass (e : Loop Annulus)
    (he : loopClass e = loopClass (round 1 high)) :
    ¬ Disjoint (range e) (range eight) := by
  intro hdisj
  obtain ⟨F, hc, hl, hd⟩ := angularLift (a := round 1 high) (b := e) (d := 1)
    (fun t => by rw [roundEval]; norm_num) he.symm
  let n : ℤ := ⌊1 / 2 - F 0⌋
  have hn : F (n : ℝ) = F 0 + n := by
    simpa using periodInt F 1 hd n 0
  have h₀ : F (n : ℝ) ≤ 1 / 2 := by
    linarith [Int.floor_le (1 / 2 - F 0)]
  have h₁ : 1 / 2 ≤ F ((n : ℝ) + 1) := by
    linarith [Int.lt_floor_add_one (1 / 2 - F 0), hd (n : ℝ)]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
    hc.continuousOn (show (1 / 2 : ℝ) ∈ Icc (F (n : ℝ)) (F ((n : ℝ) + 1)) from ⟨h₀, h₁⟩)
  let v : ℝ → ℝ := fun s => (e (s : ParamCircle)).1.val
  have hv : Continuous v := continuous_subtype_val.comp
    (continuous_fst.comp (e.continuous.comp (AddCircle.continuous_mk' 1)))
  let g : ℝ → ℝ := fun s => v s - (wave (F s / 2)).val
  have hg : Continuous g :=
    hv.sub (continuous_subtype_val.comp (waveContinuous.comp (hc.div_const 2)))
  have hgt : g t ≤ 0 := by
    have hle := (e (t : ParamCircle)).1.property.2
    change v t ≤ 1 at hle
    change v t - (1 + Real.sin (2 * Real.pi * (F t / 2))) / 2 ≤ 0
    rw [ht, show 2 * Real.pi * ((1 / 2 : ℝ) / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    linarith
  have hgt' : 0 ≤ g (t + 1) := by
    have hle := (e ((t + 1 : ℝ) : ParamCircle)).1.property.1
    change 0 ≤ v (t + 1) at hle
    change 0 ≤ v (t + 1) - (1 + Real.sin (2 * Real.pi * (F (t + 1) / 2))) / 2
    rw [hd, ht, show 2 * Real.pi * (((1 / 2 : ℝ) + 1) / 2) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    linarith
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show t ≤ t + 1 by linarith)
    hg.continuousOn (show (0 : ℝ) ∈ Icc (g t) (g (t + 1)) from ⟨hgt, hgt'⟩)
  have hp : e (s : ParamCircle) = eight ((F s / 2 : ℝ) : ParamCircle) := by
    rw [eightEval]
    apply Prod.ext
    · exact Subtype.ext (sub_eq_zero.mp hs)
    · change (e (s : ParamCircle)).2 = ((2 * (F s / 2) : ℝ) : ParamCircle)
      rw [← hl, show 2 * (F s / 2) = F s by ring]
  exact Set.disjoint_left.1 hdisj ⟨s, rfl⟩ ⟨((F s / 2 : ℝ) : ParamCircle), hp.symm⟩

universe u

private abbrev LiftAnnulus := ULift.{u} Annulus

private noncomputable def liftChart (c : OpenPartialHomeomorph Annulus (EuclideanHalfSpace 2)) :
    OpenPartialHomeomorph LiftAnnulus.{u} (EuclideanHalfSpace 2) where
  toFun x := c x.down
  invFun x := ⟨c.symm x⟩
  source := ULift.down ⁻¹' c.source
  target := c.target
  map_source' _ h := c.map_source h
  map_target' _ h := c.map_target h
  left_inv' x h := congrArg ULift.up (c.left_inv h)
  right_inv' _ h := c.right_inv h
  open_source := c.open_source.preimage continuous_uliftDown
  open_target := c.open_target
  continuousOn_toFun := c.continuousOn.comp continuous_uliftDown.continuousOn (fun _ h => h)
  continuousOn_invFun := continuous_uliftUp.comp_continuousOn c.continuousOn_symm

private noncomputable local instance : ChartedSpace (EuclideanHalfSpace 2) LiftAnnulus.{u} where
  atlas := range (liftChart.{u} ∘ chartAt (EuclideanHalfSpace 2) (M := Annulus))
  chartAt x := liftChart (chartAt (EuclideanHalfSpace 2) x.down)
  mem_chart_source x := mem_chart_source (EuclideanHalfSpace 2) x.down
  chart_mem_atlas x := ⟨x.down, rfl⟩

private local instance : IsManifold model ∞ LiftAnnulus.{u} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  rw [← model.image_eq, ← model.extendCoordChange_source]
  have hp : chartAt (EuclideanHalfSpace 2) p ∈ IsManifold.maximalAtlas model ∞ Annulus :=
    IsManifold.chart_mem_maximalAtlas p
  have hq : chartAt (EuclideanHalfSpace 2) q ∈ IsManifold.maximalAtlas model ∞ Annulus :=
    IsManifold.chart_mem_maximalAtlas q
  have hc := model.contDiffOn_extendCoordChange hp hq
  exact hc

private local instance : SecondCountableTopology LiftAnnulus.{u} :=
  (Homeomorph.ulift : LiftAnnulus.{u} ≃ₜ Annulus).secondCountableTopology

private local instance : ConnectedSpace LiftAnnulus.{u} :=
  (Homeomorph.ulift : LiftAnnulus.{u} ≃ₜ Annulus).connectedSpace_iff.2 inferInstance

private theorem liftOriented : OrientedCharts LiftAnnulus.{u} := by
  intro i j p hi hj
  exact annulusOriented i.down j.down p.down hi hj

private def upMap : C(Annulus, LiftAnnulus.{u}) := ⟨ULift.up, continuous_uliftUp⟩
private def downMap : C(LiftAnnulus.{u}, Annulus) := ⟨ULift.down, continuous_uliftDown⟩

private def upLoop (a : Loop Annulus) : Loop LiftAnnulus.{u} := upMap.comp a

private theorem classComp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : Loop X} (h : loopClass a = loopClass b) :
    loopClass (f.comp a) = loopClass (f.comp b) := by
  apply Quotient.sound
  exact (ContinuousMap.Homotopic.refl f).comp
    (Quotient.exact h : (freeHomotopy X).r a b)

private theorem upImmersed {a : Loop Annulus} (ha : ImmersedLoop a) :
    ImmersedLoop (upLoop.{u} a) := by
  refine ⟨?_, ha.2⟩
  intro t
  rw [contMDiffAt_iff]
  exact ⟨(upLoop a).continuous.continuousAt.comp (AddCircle.continuous_mk' 1).continuousAt,
    (contMDiffAt_iff.1 (ha.1 t)).2⟩

private theorem upFigure : IsFigureEight (upLoop.{u} eight) := by
  obtain ⟨ha, s, t, hne, heq, hdet, huniq⟩ := eightFigure
  exact ⟨upImmersed ha, s, t, hne, congrArg ULift.up heq, hdet,
    fun i j hij h => huniq i j hij (congrArg ULift.down h)⟩

private theorem upInterior {a : Loop Annulus} (ha : range a ⊆ model.interior Annulus) :
    range (upLoop.{u} a) ⊆ model.interior LiftAnnulus.{u} := by
  rintro _ ⟨t, rfl⟩
  exact ha ⟨t, rfl⟩

private theorem upBracketZero :
    GoldmanBracketZero (loopClass (upLoop.{u} eight)) (loopClass (upLoop.{u} (round 1 high))) := by
  have hEmpty (st : intersections (upLoop.{u} (round 2 low)) (upLoop.{u} (round 1 high))) :
      False := roundsDisjoint _ _ (congrArg ULift.down st.property)
  refine ⟨upLoop (round 2 low), upLoop (round 1 high), classComp upMap roundTwoClass, rfl,
    ?_, ∅, fun st => (hEmpty st).elim, by simp⟩
  exact ⟨upImmersed (profileImmersed 2 (by norm_num) _ _ contDiff_const),
    upImmersed (profileImmersed 1 (by norm_num) _ _ contDiff_const),
    upInterior (roundInterior 2 low (by norm_num [low]) (by norm_num [low])),
    upInterior (roundInterior 1 high (by norm_num [high]) (by norm_num [high])),
    fun st hst => (hEmpty ⟨st, hst⟩).elim⟩

private theorem upNoSimple :
    ¬ ∃ e : Loop LiftAnnulus.{u}, loopClass e = loopClass (upLoop eight) ∧ Topology.IsEmbedding e := by
  rintro ⟨e, h, he⟩
  have hh : Topology.IsEmbedding (downMap.comp e) :=
    (Homeomorph.ulift : LiftAnnulus.{u} ≃ₜ Annulus).isEmbedding.comp he
  exact eightNoSimple ⟨downMap.comp e, classComp downMap h, hh⟩

private theorem counterexample : ¬ (type_of% @OMA.S_mo_431502.main.{u}) := by
  intro h
  have hh := h LiftAnnulus.{u} liftOriented (upLoop eight) (loopClass (upLoop (round 1 high)))
    upFigure upNoSimple
  obtain ⟨e, he, hd⟩ := hh.1 upBracketZero
  apply eightMeetsRoundClass (downMap.comp e) (classComp downMap he)
  rw [Set.disjoint_left] at hd ⊢
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact hd ⟨s, rfl⟩ ⟨t, congrArg ULift.up ht⟩

end OMA.Counterexample431502

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431502.main) :=
  OMA.Counterexample431502.counterexample
