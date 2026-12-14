import OMAStatements.S_mo_314849

open MeasureTheory Filter Topology
open OMA.S_mo_314849

namespace SpectralProof
noncomputable section


private theorem coordD (i j : Fin 3) (z : Space) :
    D i (fun w => w j) z = if i.val = j.val then 1 else 0 := by
  rw [D, (hasFDerivAt_apply j z).fderiv, ContinuousLinearMap.proj_apply]
  by_cases e : i = j
  · subst j
    simp
  · simp [Pi.single_eq_of_ne (Ne.symm e), show i.val ≠ j.val from fun h => e (Fin.ext h)]

private theorem constD (i : Fin 3) (z : Space) (r : ℝ) :
    D i (fun _ => r) z = 0 := by simp [D]

private theorem addD {f g : Field} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (z : Space) :
    D i (fun w => f w + g w) z = D i f z + D i g z := by
  simp [D, fderiv_fun_add (hf z) (hg z)]

private theorem subD {f g : Field} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (z : Space) :
    D i (fun w => f w - g w) z = D i f z - D i g z := by
  simp [D, fderiv_fun_sub (hf z) (hg z)]

private theorem mulD {f g : Field} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (z : Space) :
    D i (fun w => f w * g w) z = D i f z * g z + f z * D i g z := by
  simp [D, fderiv_fun_mul (hf z) (hg z), mul_comm, add_comm]

private theorem powD {f : Field} (hf : Differentiable ℝ f) (i : Fin 3) (z : Space) :
    D i (fun w => f w ^ 2) z = 2 * f z * D i f z := by
  simp [D, fderiv_fun_pow 2 (hf z), nsmul_eq_mul]

private theorem expD {f : Field} (hf : Differentiable ℝ f) (i : Fin 3) (z : Space) :
    D i (fun w => Real.exp (f w)) z = Real.exp (f z) * D i f z := by
  simp [D, fderiv_exp (hf z)]

private theorem sinD {f : Field} (hf : Differentiable ℝ f) (i : Fin 3) (z : Space) :
    D i (fun w => Real.sin (f w)) z = Real.cos (f z) * D i f z := by
  simp [D, fderiv_sin (hf z)]

private theorem cosD {f : Field} (hf : Differentiable ℝ f) (i : Fin 3) (z : Space) :
    D i (fun w => Real.cos (f w)) z = -Real.sin (f z) * D i f z := by
  simp [D, fderiv_cos (hf z)]

private theorem partD (m : Modes) (hm : ∀ j, ContDiff ℝ 1 (m j))
    (i : Fin 3) (z : Space) (n : ℕ) :
    D i (part n m) z = ∑ j ∈ Finset.range n, D i (m j) z := by
  simp only [D, part, fderiv_sum (fun j _ => (hm j).differentiable one_ne_zero z),
    sum_apply]

private theorem part_apply (n : ℕ) (m : Modes) (z : Space) :
    part n m z = ∑ j ∈ Finset.range n, m j z := by simp [part]

private theorem partSmooth (m : Modes) (hm : ∀ j, ContDiff ℝ 1 (m j)) (n : ℕ) :
    ContDiff ℝ 1 (part n m) := by
  rw [show part n m = (fun z => ∑ j ∈ Finset.range n, m j z) from funext (part_apply n m)]
  exact ContDiff.sum (s := Finset.range n) (fun j _ => hm j)

private theorem modeDerivs (a b ω : Seq) (hw : ∀ j, 1 ≤ ω j) (j : ℕ) (z : Space) :
    D 1 (shear b ω j) z = 0 ∧ D 2 (shear b ω j) z = 0 ∧
    D 0 (prim b ω j) z = shear b ω j z ∧
    D 1 (prim b ω j) z = 0 ∧ D 2 (prim b ω j) z = 0 ∧
    D 0 (twice b ω j) z = prim b ω j z ∧
    D 1 (twice b ω j) z = 0 ∧ D 2 (twice b ω j) z = 0 ∧
    D 1 (heat a j) z = 0 ∧ D 2 (heat a j) z = OMA.S_mo_314849.slope a j z ∧
    D 0 (heat a j) z + OMA.S_mo_314849.slope a j z - D 2 (OMA.S_mo_314849.slope a j) z = 0 := by
  have hw' : ω j ≠ 0 := by linarith [hw j]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := { unfoldPartialApp := true }) (disch := fun_prop) only [shear, prim, twice, heat, OMA.S_mo_314849.slope, subD, mulD, expD,
      sinD, cosD, constD, coordD]
  all_goals norm_num [Fin.val_ofNat]
  all_goals field_simp
  all_goals ring

private theorem continuousD {f : Field} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (D i f) :=
  Continuous.clm_apply (hf.continuous_fderiv one_ne_zero) continuous_const

private theorem gradient {f : Field} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Grad i f (D i f) := by
  intro φ hφ
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((continuousD hf i).mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((hf.continuous.mul (continuousD hφ.1 i)).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ (Pi.single i 1)).mul_left)
    ((hf.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun z _ => hf.differentiable one_ne_zero z)
    (fun z _ => hφ.1.differentiable one_ne_zero z)

private theorem projected {a b c : Field} (n : ℕ)
    (h : ∀ z, D 0 a z + D 1 b z + D 2 c z = 0) : Projects n a b c := by
  intro t ht ψ hψ
  simp [h]

private theorem balanced {a b c : Field} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hc : ContDiff ℝ 1 c) (h : ∀ z, D 0 a z + D 1 b z + D 2 c z = 0) : Balance a b c := by
  intro φ hφ
  have intg {f : Field} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
      Integrable (fun z => D i f z * φ z) :=
    ((continuousD hf i).mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have hab : Integrable (fun z => D 0 a z * φ z + D 1 b z * φ z) :=
    (intg ha 0).add (intg hb 1)
  rw [gradient ha 0 φ hφ, gradient hb 1 φ hφ, gradient hc 2 φ hφ, ← neg_add, ← neg_add,
    ← integral_add (intg ha 0) (intg hb 1),
    ← integral_add hab (intg hc 2)]
  have he : (fun z => D 0 a z * φ z + D 1 b z * φ z + D 2 c z * φ z) = 0 := by
    funext z
    change _ = (0 : ℝ)
    rw [← add_mul, ← add_mul, h, zero_mul]
  rw [he]
  change -(∫ z : Space, (0 : ℝ)) = 0
  simp

private theorem pressure (s l r h d : Space → ℝ) :
    (assemble s l r h d).p - (assemble s l r h d).u =
      fun z => -((assemble s l r h d).c z * z 1) := by
  funext z
  simp only [Pi.sub_apply, assemble]
  ring

private theorem assemblyFinite (s l r h d : Space → ℝ) (n : ℕ)
    (hs : ContDiff ℝ 1 s) (hl : ContDiff ℝ 1 l) (hr : ContDiff ℝ 1 r)
    (hh : ContDiff ℝ 1 h) (hd : ContDiff ℝ 1 d)
    (hs1 : ∀ z, D 1 s z = 0) (hs2 : ∀ z, D 2 s z = 0)
    (hl0 : ∀ z, D 0 l z = s z) (hl1 : ∀ z, D 1 l z = 0) (hl2 : ∀ z, D 2 l z = 0)
    (hr0 : ∀ z, D 0 r z = l z) (hr1 : ∀ z, D 1 r z = 0) (hr2 : ∀ z, D 2 r z = 0)
    (hh1 : ∀ z, D 1 h z = 0) (hh2 : ∀ z, D 2 h z = d z)
    (hh0 : ∀ z, D 0 h z + d z - D 2 d z = 0) :
    let F := assemble s l r h d
    Galerkin n F ∧ Weak F := by
  dsimp only
  let F := assemble s l r h d
  change Galerkin n F ∧ Weak F
  have ds := hs.differentiable one_ne_zero
  have dl := hl.differentiable one_ne_zero
  have dr := hr.differentiable one_ne_zero
  have dh := hh.differentiable one_ne_zero
  have dd := hd.differentiable one_ne_zero
  have cc : ContDiff ℝ 1 F.c := contDiff_const.add hs
  have ct : ContDiff ℝ 1 (fun z : Space => z 0) := by fun_prop
  have cx : ContDiff ℝ 1 (fun z : Space => z 1) := by fun_prop
  have cy : ContDiff ℝ 1 (fun z : Space => z 2) := by fun_prop
  have c2 : ContDiff ℝ 1 (fun _ : Space => (2 : ℝ)) := contDiff_const
  have cv : ContDiff ℝ 1 F.v := ct.add (cc.mul cy)
  have cu : ContDiff ℝ 1 F.u :=
    (((cx.add ((cy.sub ct).pow 2)).sub ((ct.add hl).mul cy)).add (c2.mul ct) |>.add hr).add hh
  have cg : ContDiff ℝ 1 F.g := ((c2.mul (cy.sub ct)).sub (ct.add hl)).add hd
  have cp : ContDiff ℝ 1 F.p := cu.sub (cc.mul cx)
  have hv1 : D 1 F.v = 0 := by
    funext z
    change D 1 (fun w => w 0 + (1 + s w) * w 2) z = (0 : ℝ)
    simp (disch := first | assumption | fun_prop) only [addD, mulD, coordD, constD, hs1]
    norm_num [Fin.val_ofNat]
  have hv2 : D 2 F.v = F.c := by
    funext z
    change D 2 (fun w => w 0 + (1 + s w) * w 2) z = 1 + s z
    simp (disch := first | assumption | fun_prop) only [addD, mulD, coordD, constD, hs2]
    norm_num [Fin.val_ofNat]
  have hu1 : D 1 F.u = 1 := by
    funext z
    change D 1 F.u z = (1 : ℝ)
    dsimp [F, assemble]
    simp (disch := first | assumption | fun_prop) only [addD, subD, mulD, powD, coordD, constD, hl1, hr1, hh1]
    norm_num [Fin.val_ofNat]
  have hu2 : D 2 F.u = F.g := by
    funext z
    dsimp [F, assemble]
    simp (disch := first | assumption | fun_prop) only [addD, subD, mulD, powD, coordD, constD, hl2, hr2, hh2]
    norm_num [Fin.val_ofNat]
  have hu0 (z : Space) :
      D 0 F.u z = -2 * (z 2 - z 0) - F.c z * z 2 + 2 + l z + D 0 h z := by
    dsimp [F, assemble]
    simp (disch := first | assumption | fun_prop) only [addD, subD, mulD, powD, coordD, constD, hl0, hr0]
    norm_num [Fin.val_ofNat]
  have hg2 (z : Space) : D 2 F.g z = 2 + D 2 d z := by
    dsimp [F, assemble]
    simp (disch := first | assumption | fun_prop) only [addD, subD, mulD, coordD, constD, hl2]
    norm_num [Fin.val_ofNat]
  have hp : F.p - F.u = fun z => -((1 + s z) * z 1) := pressure s l r h d
  have h₁ (z : Space) : D 0 0 z + D 1 F.v z + D 2 1 z = 0 := by
    rw [hv1]
    change D 0 (fun _ => 0) z + 0 + D 2 (fun _ => 1) z = 0
    simp [constD]
  have h₂ (z : Space) :
      D 0 0 z + D 1 (F.v * F.v + (F.p - F.u)) z + D 2 (F.v - F.c) z = 0 := by
    rw [hp]
    change D 0 (fun _ => 0) z + D 1 (fun w => F.v w * F.v w - ((1 + s w) * w 1)) z +
      D 2 (fun w => F.v w - (1 + s w)) z = 0
    have dv := cv.differentiable one_ne_zero
    have dc := cc.differentiable one_ne_zero
    have dx : Differentiable ℝ (fun w : Space => w 1) := by fun_prop
    have dcc : Differentiable ℝ (fun w => 1 + s w) := dc
    have dprod : Differentiable ℝ (fun w => (1 + s w) * w 1) := dcc.mul dx
    have dvv : Differentiable ℝ (fun w => F.v w * F.v w) := dv.mul dv
    rw [subD dvv dprod, subD dv dcc, mulD dv dv, mulD dcc dx, hv1, hv2]
    simp only [addD (differentiable_const 1) ds, constD, hs1, hs2, coordD]
    norm_num [Fin.val_ofNat, F, assemble]
  have h₃ (z : Space) : D 0 0 z + D 1 F.v z + D 2 (1 + (F.p - F.u)) z = 0 := by
    rw [hp, hv1]
    change D 0 (fun _ => 0) z + 0 + D 2 (fun w => 1 - ((1 + s w) * w 1)) z = 0
    simp (disch := first | assumption | fun_prop) only [addD, subD, mulD, coordD, constD, hs2]
    norm_num [Fin.val_ofNat]
  have h₄ (z : Space) : D 0 F.u z + D 1 (F.v * F.u - 1) z + D 2 (F.u - F.g) z = 0 := by
    change D 0 F.u z + D 1 (fun w => F.v w * F.u w - 1) z +
      D 2 (fun w => F.u w - F.g w) z = 0
    have dv := cv.differentiable one_ne_zero
    have du := cu.differentiable one_ne_zero
    have dg := cg.differentiable one_ne_zero
    have dvu : Differentiable ℝ (fun w => F.v w * F.u w) := dv.mul du
    rw [subD dvu (differentiable_const 1), subD du dg, mulD dv du, hv1, hu1, hu2, hu0, hg2, constD]
    change -2 * (z 2 - z 0) - (1 + s z) * z 2 + 2 + l z + D 0 h z +
      (0 * F.u z + F.v z * 1 - 0) + (F.g z - (2 + D 2 d z)) = 0
    dsimp [F, assemble]
    linarith [hh0 z]
  have c0 : ContDiff ℝ 1 (0 : Field) := contDiff_const
  have c1 : ContDiff ℝ 1 (1 : Field) := contDiff_const
  exact ⟨⟨projected n h₁, projected n h₂, projected n h₃, projected n h₄⟩,
    by simpa only [hv1] using gradient cv 1,
    by simpa only [hv2] using gradient cv 2,
    by simpa only [hu1] using gradient cu 1,
    by simpa only [hu2] using gradient cu 2,
    balanced c0 cv c1 h₁,
    balanced c0 ((cv.mul cv).add (cp.sub cu)) (cv.sub cc) h₂,
    balanced c0 cv (c1.add (cp.sub cu)) h₃,
    balanced cu ((cv.mul cu).sub c1) (cu.sub cg) h₄⟩

private theorem finiteWeak (a b ω : Seq) (hw : ∀ j, 1 ≤ ω j) (n : ℕ) :
    Galerkin n (spectral (part n) a b ω) ∧ Weak (spectral (part n) a b ω) := by
  have sm : ∀ j, ContDiff ℝ 1 (shear b ω j) := by intro j; unfold shear; fun_prop
  have lm : ∀ j, ContDiff ℝ 1 (prim b ω j) := by intro j; unfold prim; fun_prop
  have rm : ∀ j, ContDiff ℝ 1 (twice b ω j) := by intro j; unfold twice; fun_prop
  have hm : ∀ j, ContDiff ℝ 1 (heat a j) := by intro j; unfold heat; fun_prop
  have dm : ∀ j, ContDiff ℝ 1 (OMA.S_mo_314849.slope a j) := by
    intro j
    unfold OMA.S_mo_314849.slope
    fun_prop
  refine assemblyFinite _ _ _ _ _ n (partSmooth _ sm n) (partSmooth _ lm n)
    (partSmooth _ rm n) (partSmooth _ hm n) (partSmooth _ dm n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    intro z
    simp only [partD _ sm, partD _ lm, partD _ rm, partD _ hm, partD _ dm, part_apply]
  all_goals first
    | (apply Finset.sum_eq_zero; intro j _; have hh := modeDerivs a b ω hw j z; tauto)
    | (apply Finset.sum_congr rfl; intro j _; have hh := modeDerivs a b ω hw j z; tauto)
    | (rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
       apply Finset.sum_eq_zero
       intro j _
       have hh := modeDerivs a b ω hw j z
       tauto)

private theorem timeOnly (b ω : Seq) (n : ℕ) (z w : Space) (e : z 0 = w 0) :
    part n (shear b ω) z = part n (shear b ω) w ∧
    part n (prim b ω) z = part n (prim b ω) w ∧
    part n (twice b ω) z = part n (twice b ω) w := by
  simp [part_apply, shear, prim, twice, e]

private theorem trials (a b ω : Seq) (n : ℕ) :
    let F := spectral (part n) a b ω
    Trial n F.v ∧ Trial n F.p ∧ Trial n F.u := by
  dsimp only
  let F := spectral (part n) a b ω
  change Trial n F.v ∧ Trial n F.p ∧ Trial n F.u
  have hc (z w : Space) (e : z 0 = w 0) : F.c z = F.c w := by
    change 1 + part n (shear b ω) z = 1 + part n (shear b ω) w
    rw [(timeOnly b ω n z w e).1]
  have hu : Trial n F.u := by
    intro t
    let w : Space := ![t, 0, 0]
    refine ⟨t ^ 2 + 2 * t + part n (twice b ω) w, 1,
      -2 * t - (t + part n (prim b ω) w), 1,
      fun j => a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * t),
      fun j => -(a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * t)), ?_⟩
    intro z hz
    have e : z 0 = w 0 := hz
    obtain ⟨_, hl, hr⟩ := timeOnly b ω n z w e
    change z 1 + (z 2 - z 0)^2 - (z 0 + part n (prim b ω) z) * z 2 +
      2 * z 0 + part n (twice b ω) z + part n (heat a) z = _
    rw [hl, hr, part_apply n (heat a) z]
    have hsum : (∑ j ∈ Finset.range n, heat a j z) =
        ∑ j ∈ Finset.range n,
          (a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * t) * Real.sin (k j * z 2) +
           -(a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * t)) * Real.cos (k j * z 2)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [heat, hz, mul_sub, Real.sin_sub]
      ring
    rw [hsum, hz]
    ring
  refine ⟨?_, ?_, hu⟩
  · intro t
    let w : Space := ![t, 0, 0]
    refine ⟨t, 0, F.c w, 0, 0, 0, ?_⟩
    intro z hz
    change z 0 + F.c z * z 2 = _
    rw [hc z w hz, hz]
    simp
  · intro t
    let w : Space := ![t, 0, 0]
    obtain ⟨A, B, C, E, P, Q, h⟩ := hu t
    refine ⟨A, B - F.c w, C, E, P, Q, ?_⟩
    intro z hz
    change F.u z - F.c z * z 1 = _
    rw [hc z w hz, h z hz]
    ring

private theorem finiteInitial (a b ω : Seq) (n : ℕ) (z : Space) (hz : z 0 = 0) :
    (spectral (part n) a b ω).u z =
      z 1 + z 2 ^ 2 + ∑ j ∈ Finset.range n, a j * Real.sin (k j * z 2) := by
  simp [spectral, assemble, part_apply, prim, twice, heat, hz]

private theorem fullInitial (a b ω : Seq) (z : Space) (hz : z 0 = 0) :
    (spectral full a b ω).u z = z 1 + z 2 ^ 2 + ∑' j, a j * Real.sin (k j * z 2) := by
  simp [spectral, assemble, full, prim, twice, heat, hz]

private def domain : Set Space := {z | 0 ≤ z 0}

private structure Approx (f : ℕ → Field) (g : Field) : Prop where
  conv : TendstoLocallyUniformlyOn f g atTop domain
  cont : ∀ n, Continuous (f n)

private theorem Approx.limitContinuous {f : ℕ → Field} {g : Field} (h : Approx f g) :
    ContinuousOn g domain :=
  h.conv.continuousOn (Frequently.of_forall fun n => (h.cont n).continuousOn)

private theorem Approx.constant (g : Field) (hg : Continuous g) :
    Approx (fun _ => g) g := by
  refine ⟨(Metric.tendstoUniformlyOn_iff.mpr ?_).tendstoLocallyUniformlyOn, fun _ => hg⟩
  intro ε hε
  exact Eventually.of_forall fun n z hz => by simpa using hε

private theorem Approx.add {f q : ℕ → Field} {g r : Field}
    (h : Approx f g) (hq : Approx q r) : Approx (fun n => f n + q n) (g + r) :=
  ⟨h.conv.add hq.conv, fun n => (h.cont n).add (hq.cont n)⟩

private theorem Approx.sub {f q : ℕ → Field} {g r : Field}
    (h : Approx f g) (hq : Approx q r) : Approx (fun n => f n - q n) (g - r) :=
  ⟨h.conv.sub hq.conv, fun n => (h.cont n).sub (hq.cont n)⟩

private theorem Approx.mul {f q : ℕ → Field} {g r : Field}
    (h : Approx f g) (hq : Approx q r) : Approx (fun n => f n * q n) (g * r) :=
  ⟨h.conv.mul₀ hq.conv h.limitContinuous hq.limitContinuous, fun n => (h.cont n).mul (hq.cont n)⟩

private theorem modeApprox (m : Modes) (u : Seq) (hu : Summable u)
    (hb : ∀ j z, z ∈ domain → |m j z| ≤ u j) (hm : ∀ j, ContDiff ℝ 1 (m j)) :
    Approx (fun n => part n m) (full m) := by
  refine ⟨?_, fun n => (partSmooth m hm n).continuous⟩
  have ht := tendstoUniformlyOn_tsum_nat (f := m) hu
    (fun j z hz => by rw [Real.norm_eq_abs]; exact hb j z hz)
  have e : (fun n => part n m) = (fun n z => ∑ j ∈ Finset.range n, m j z) :=
    funext fun n => funext (part_apply n m)
  rw [e]
  exact ht.tendstoLocallyUniformlyOn

private theorem absMulBound (x y : ℝ) (hy : |y| ≤ 1) : |x * y| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) hy

private theorem modalApprox (a b ω : Seq) (ha : Summable (fun j => |a j| * k j))
    (hb : Summable (fun j => |b j|)) (hw : ∀ j, 1 ≤ ω j) :
    Approx (fun n => part n (shear b ω)) (full (shear b ω)) ∧
    Approx (fun n => part n (prim b ω)) (full (prim b ω)) ∧
    Approx (fun n => part n (twice b ω)) (full (twice b ω)) ∧
    Approx (fun n => part n (heat a)) (full (heat a)) ∧
    Approx (fun n => part n (OMA.S_mo_314849.slope a)) (full (OMA.S_mo_314849.slope a)) := by
  have hk (j : ℕ) : 1 ≤ k j := by exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have expBound (j : ℕ) (z : Space) (hz : z ∈ domain) :
      |a j * Real.exp (-(k j)^2 * z 0)| ≤ |a j| := by
    refine absMulBound _ _ ?_
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hz
  have divBound (j : ℕ) (x : ℝ) (hx : 1 ≤ x) : |b j / x| ≤ |b j| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < x)]
    exact div_le_self (abs_nonneg _) hx
  refine ⟨modeApprox _ _ hb ?_ ?_, modeApprox _ _ hb ?_ ?_,
    modeApprox _ _ (hb.mul_left 2) ?_ ?_, modeApprox _ _ ha ?_ ?_, modeApprox _ _ ha ?_ ?_⟩
  · intro j z _
    exact absMulBound _ _ (Real.abs_cos_le_one _)
  · intro j
    unfold shear
    fun_prop
  · intro j z _
    exact (absMulBound _ _ (Real.abs_sin_le_one _)).trans (divBound j _ (hw j))
  · intro j
    unfold prim
    fun_prop
  · intro j z _
    have hcos : |1 - Real.cos (ω j * z 0)| ≤ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      linarith [Real.neg_one_le_cos (ω j * z 0)]
    rw [twice, abs_mul, mul_comm 2]
    exact mul_le_mul (divBound j _ (one_le_pow₀ (hw j))) hcos (abs_nonneg _) (abs_nonneg _)
  · intro j
    unfold twice
    fun_prop
  · intro j z hz
    exact ((absMulBound _ _ (Real.abs_sin_le_one _)).trans (expBound j z hz)).trans
      (le_mul_of_one_le_right (abs_nonneg _) (hk j))
  · intro j
    unfold heat
    fun_prop
  · intro j z hz
    rw [OMA.S_mo_314849.slope, abs_mul, abs_of_nonneg (zero_le_one.trans (hk j))]
    exact mul_le_mul_of_nonneg_right
      ((absMulBound _ _ (Real.abs_cos_le_one _)).trans (expBound j z hz)) (zero_le_one.trans (hk j))
  · intro j
    unfold OMA.S_mo_314849.slope
    fun_prop

private theorem Approx.square {f : ℕ → Field} {g : Field} (h : Approx f g) :
    Approx (fun n => f n ^ 2) (g ^ 2) := by
  simpa only [pow_two] using h.mul h

private theorem flowsApprox (a b ω : Seq) (ha : Summable (fun j => |a j| * k j))
    (hb : Summable (fun j => |b j|)) (hw : ∀ j, 1 ≤ ω j) :
    let F n := spectral (part n) a b ω
    let L := spectral full a b ω
    Approx (fun n => (F n).v) L.v ∧ Approx (fun n => (F n).u) L.u ∧
    Approx (fun n => (F n).p) L.p ∧ Approx (fun n => (F n).c) L.c ∧
    Approx (fun n => (F n).g) L.g := by
  obtain ⟨hs, hl, hr, hh, hd⟩ := modalApprox a b ω ha hb hw
  let t : Field := fun z => z 0
  let x : Field := fun z => z 1
  let y : Field := fun z => z 2
  have ht := Approx.constant t (by dsimp [t]; fun_prop)
  have hx := Approx.constant x (by dsimp [x]; fun_prop)
  have hy := Approx.constant y (by dsimp [y]; fun_prop)
  have h1 := Approx.constant (1 : Field) continuous_const
  have h2 := Approx.constant (fun _ => (2 : ℝ)) continuous_const
  have hq := hy.sub ht
  have hc := h1.add hs
  have hu := ((((hx.add hq.square).sub ((ht.add hl).mul hy)).add (h2.mul ht)).add hr).add hh
  have hv := ht.add (hc.mul hy)
  have hp := hu.sub (hc.mul hx)
  have hg := ((h2.mul hq).sub (ht.add hl)).add hd
  exact ⟨hv, hu, hp, hc, hg⟩

private theorem Approx.integrals {f : ℕ → Field} {g ψ : Field}
    (h : Approx f g) (hc : Continuous ψ) (hs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ domain) :
    Tendsto (fun n => ∫ z, f n z * ψ z) atTop (𝓝 (∫ z, g z * ψ z)) := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp (h.conv.mono hsub)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (h.limitContinuous.mono hsub)
  have hc' : HasCompactSupport (fun z => |ψ z|) := by
    simpa only [Real.norm_eq_abs] using hs.norm
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (C + 1) * |ψ z|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => ((h.cont n).mul hc).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with n hn
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ tsupport ψ
    · have hnorm : ‖f n z‖ ≤ ‖g z‖ + dist (g z) (f n z) := by
        simpa [dist_zero_right, dist_comm (f n z) (g z), add_comm] using
          dist_triangle (f n z) (g z) 0
      rw [norm_mul, Real.norm_eq_abs (ψ z)]
      exact mul_le_mul_of_nonneg_right
        (hnorm.trans (add_le_add (hC z hz) (hn z hz).le)) (abs_nonneg _)
    · have he : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [he]
  · exact (continuous_const.mul hc.abs).integrable_of_hasCompactSupport hc'.mul_left
  · refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ tsupport ψ
    · exact (h.conv.tendsto_at (hsub hz)).mul tendsto_const_nhds
    · have he : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simpa only [he, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem testSubset {φ : Field} (hφ : Test φ) : tsupport φ ⊆ domain :=
  fun z hz => (hφ.2.2 z hz).le

private theorem Approx.testDeriv {f : ℕ → Field} {g φ : Field}
    (h : Approx f g) (hφ : Test φ) (i : Fin 3) :
    Tendsto (fun n => ∫ z, f n z * D i φ z) atTop (𝓝 (∫ z, g z * D i φ z)) :=
  h.integrals (continuousD hφ.1 i) (hφ.2.1.fderiv_apply ℝ (Pi.single i 1))
    ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)).trans (testSubset hφ))

private theorem Approx.pass {f : ℕ → Field} {g : Field} (h : Approx f g) : Pass f g :=
  ⟨fun _ hz => h.conv.tendsto_at hz, h.limitContinuous, fun _ hφ i => h.testDeriv hφ i⟩

private theorem gradLimit {f q : ℕ → Field} {g r : Field} (hf : Approx f g) (hq : Approx q r)
    (i : Fin 3) (hn : ∀ n, Grad i (f n) (q n)) : Grad i g r := by
  intro φ hφ
  exact tendsto_nhds_unique (hf.testDeriv hφ i)
    ((hq.integrals hφ.1.continuous hφ.2.1 (testSubset hφ)).neg.congr'
      (Eventually.of_forall fun n => (hn n φ hφ).symm))

private theorem balanceLimit {a b c : ℕ → Field} {a' b' c' : Field}
    (ha : Approx a a') (hb : Approx b b') (hc : Approx c c')
    (hn : ∀ n, Balance (a n) (b n) (c n)) : Balance a' b' c' := by
  intro φ hφ
  have ht := ((ha.testDeriv hφ 0).add (hb.testDeriv hφ 1)).add (hc.testDeriv hφ 2)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hn n φ hφ).symm))

end
end SpectralProof

open SpectralProof

theorem OMA.solution : type_of% @OMA.S_mo_314849.main := by
  intro a b ω ha hb hw
  let F n := spectral (part n) a b ω
  let L := spectral full a b ω
  obtain ⟨hv, hu, hp, hc, hg⟩ := flowsApprox a b ω ha hb hw
  have h0 := Approx.constant (0 : Field) continuous_const
  have h1 := Approx.constant (1 : Field) continuous_const
  have hF (n : ℕ) : Weak (F n) := (finiteWeak a b ω hw n).2
  have hL : Weak L := by
    refine ⟨gradLimit hv h0 1 ?_, gradLimit hv hc 2 ?_, gradLimit hu h1 1 ?_,
      gradLimit hu hg 2 ?_, balanceLimit h0 hv h1 ?_,
      balanceLimit h0 ((hv.mul hv).add (hp.sub hu)) (hv.sub hc) ?_,
      balanceLimit h0 hv (h1.add (hp.sub hu)) ?_,
      balanceLimit hu ((hv.mul hu).sub h1) (hu.sub hg) ?_⟩
    all_goals
      intro n
      have hh := hF n
      unfold Weak at hh
      tauto
  refine ⟨F, L, ?_, rfl, fullInitial a b ω, hv.pass, hu.pass, hp.pass, hc.pass, hg.pass,
    (hv.mul hv).pass, (hv.mul hu).pass, hL, ?_, ?_⟩
  · intro n
    obtain ⟨tv, tp, tu⟩ := trials a b ω n
    obtain ⟨gF, wF⟩ := finiteWeak a b ω hw n
    exact ⟨rfl, tv, tp, tu, gF, wF, finiteInitial a b ω n⟩
  · intro v c p U
    simp [Momentum]
  · let P (U : Field) : Field := U - fun z => L.c z * z 1
    have hP : P L.u = L.p := rfl
    have hbase (U : Field) : P U - U = L.p - L.u := by
      rw [← hP]
      funext z
      simp only [P, Pi.sub_apply]
      ring
    refine ⟨P, hP, ?_, ?_⟩
    · intro U hU
      constructor
      · have hx : Continuous (fun z : Space => z 1) := by fun_prop
        exact hU.sub (hc.limitContinuous.mul hx.continuousOn)
      · unfold Momentum
        rw [hbase]
        obtain ⟨w1, w2, _, _, w3, w4, w5, _⟩ := hL
        exact ⟨w1, w2, w3, w4, w5⟩
    · intro U V
      funext z
      simp only [P, Pi.sub_apply]
      ring
