import OMAStatements.S_mo_479839

/-!
The complement of the embedded square is connected. In the planar q3, local inverse
charts give a single exterior side at each point of the free edges, including their endpoints.
The unused lower-rim arc joins the two edges in the closure of the exterior. Every point
in the common boundary lies on this connected set.
-/

open Set Filter Topology
open scoped ContDiff

namespace OMA.S_mo_479839

private abbrev q0 := Icc (0 : ℝ) 1

private theorem q1 : IsCompact square :=
  isCompact_Icc.prod isCompact_Icc

private theorem q2 : UniqueDiffOn ℝ square := by
  apply uniqueDiffOn_convex ((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1))
  change (interior (q0 ×ˢ q0)).Nonempty
  rw [interior_prod_eq, interior_Icc]
  exact ⟨(1/2, 1/2), by norm_num⟩

private def q3 : Set ℂ := {z | ‖z‖ ∈ Icc (1 : ℝ) 2}

private noncomputable def q4 (z : ℂ) : ℂ := ‖z‖⁻¹ • z

private theorem q5 {z : ℂ} (hz : z ≠ 0) : ‖q4 z‖ = 1 := by
  rw [q4, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private noncomputable def q6 (p : cylinder) : ℂ :=
  (1 + p.val.1) • p.val.2

private theorem q7 (p : cylinder) : ‖q6 p‖ = 1 + p.val.1 := by
  have hp : ‖p.val.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p.property.2
  rw [q6, norm_smul_of_nonneg (by linarith [p.property.1.1]), hp, mul_one]

private theorem q8 (p : cylinder) : q6 p ∈ q3 := by
  rw [show q6 p ∈ q3 ↔ ‖q6 p‖ ∈ Icc (1 : ℝ) 2 from Iff.rfl,
    q7]
  exact ⟨by linarith [p.property.1.1], by linarith [p.property.1.2]⟩

private theorem q9 : Continuous q6 := by
  unfold q6
  fun_prop

private noncomputable def q10 (z : ℂ) : ℝ × ℂ := (‖z‖ - 1, q4 z)

private theorem q11 (p : cylinder) : q10 (q6 p) = p.val := by
  apply Prod.ext
  · change ‖q6 p‖ - 1 = p.val.1
    rw [q7]
    ring
  · change ‖q6 p‖⁻¹ • ((1 + p.val.1) • p.val.2) = p.val.2
    rw [q7, smul_smul, inv_mul_cancel₀ (by linarith [p.property.1.1]), one_smul]

private theorem q12 : IsEmbedding q6 := by
  let : CompactSpace cylinder := isCompact_iff_compactSpace.mp
    (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1))
  refine (q9.isClosedEmbedding ?_).isEmbedding
  intro p q hpq
  exact Subtype.ext ((q11 p).symm.trans
    ((congrArg q10 hpq).trans (q11 q)))

private theorem q13 : range q6 = q3 := by
  refine (range_subset_iff.mpr q8).antisymm ?_
  intro z hz
  have hz' : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := hz
  have hn : z ≠ 0 := by rintro rfl; norm_num at hz'
  have hp : q10 z ∈ cylinder :=
    ⟨⟨by dsimp [q10]; linarith [hz'.1], by dsimp [q10]; linarith [hz'.2]⟩,
      by simpa [Metric.mem_sphere, dist_zero_right, q10] using q5 hn⟩
  refine ⟨⟨q10 z, hp⟩, ?_⟩
  change (1 + (‖z‖ - 1)) • (‖z‖⁻¹ • z) = z
  rw [show 1 + (‖z‖ - 1) = ‖z‖ by ring, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]

private theorem q14 {n : ℕ∞ω} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n q4 z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

private theorem q15 {n : ℕ∞ω} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n q10 z :=
  ((contDiffAt_norm ℝ hz).sub contDiffAt_const).prodMk (q14 hz)

private noncomputable def q16 (g : ℝ × ℝ → ℝ × ℂ) (q : ℝ × ℝ) : ℂ :=
  (1 + (g q).1) • q4 (g q).2

private theorem q17 {g : ℝ × ℝ → ℝ × ℂ} {q : ℝ × ℝ}
    (h : 0 ≤ 1 + (g q).1) (hz : (g q).2 ≠ 0) : ‖q16 g q‖ = 1 + (g q).1 := by
  rw [q16, norm_smul_of_nonneg h, q5 hz, mul_one]

private theorem q18 {f : square → cylinder} {g : ℝ × ℝ → ℝ × ℂ} {q : square}
    (hg : g q.val = (f q).val) : q16 g q.val = q6 (f q) := by
  have hq : ‖(f q).val.2‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using (f q).property.2
  simp [q16, hg, q6, q4, hq]

/-- The inverse function theorem gives an open chart for a smooth map of full rank.
adapted from `local_inverse` in PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H2.lean. -/
private theorem q19 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ F)
    {g : ℝ × ℝ → F} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 1 g p)
    (hi : Function.Injective (fderiv ℝ g p)) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) F, p ∈ e.source ∧ (e : (ℝ × ℝ) → F) = g := by
  let L := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ g p).toLinearMap hi hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt g (L : _ →L[ℝ] _) p :=
    (hg.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hg.toOpenPartialHomeomorph g hL one_ne_zero,
    hg.mem_toOpenPartialHomeomorph_source hL one_ne_zero, rfl⟩

private theorem q20 {f : square → cylinder} {p : square}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hp : p.val ∈ U)
    {g : ℝ × ℝ → ℝ × ℂ} (hg : ContDiffOn ℝ 1 g U)
    (he : ∀ q : square, q.val ∈ U → g q.val = (f q).val)
    (hi : Function.Injective (fderiv ℝ g p.val)) :
    ContDiffAt ℝ 1 (q16 g) p.val ∧ Function.Injective (fderiv ℝ (q16 g) p.val) := by
  have hgp := hg.contDiffAt (hU.mem_nhds hp)
  have hnorm : ‖(g p.val).2‖ = 1 := by
    rw [he p hp]
    simpa [Metric.mem_sphere, dist_zero_right] using (f p).property.2
  have hgz : (g p.val).2 ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hnormDiff : ContDiffAt ℝ 1 (fun q => q4 (g q).2) p.val := by
    change ContDiffAt ℝ 1 (q4 ∘ (fun q => (g q).2)) p.val
    exact (q14 hgz).comp p.val hgp.snd
  have hc : ContDiffAt ℝ 1 (q16 g) p.val :=
    (contDiffAt_const.add hgp.fst).smul hnormDiff
  refine ⟨hc, ?_⟩
  have hn : q16 g p.val ≠ 0 := by
    rw [q18 (he p hp)]
    intro h
    have hh := q7 (f p)
    rw [h, norm_zero] at hh
    linarith [(f p).property.1.1]
  have hd₁ := (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ := ((q15 (n := 1) hn).differentiableAt one_ne_zero).hasFDerivAt
  have hEq : EqOn g (q10 ∘ q16 g) (square ∩ U) := by
    intro q hq
    rw [Function.comp_apply, q18 (he ⟨q, hq.1⟩ hq.2), q11]
    exact he ⟨q, hq.1⟩ hq.2
  have hu := (q2 p.val p.property).inter (hU.mem_nhds hp)
  have hd := ((hd₂.comp p.val hd₁).hasFDerivWithinAt.congr' hEq ⟨p.property, hp⟩).fderivWithin hu
  rw [((hgp.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt).fderivWithin hu] at hd
  intro a b hab
  apply hi
  rw [hd]
  exact congrArg (fderiv ℝ q10 (q16 g p.val)) hab

private theorem q21 {f : square → cylinder} (hf : IsEmbedding f)
    (hs : smoothImmersion f) (p : square) :
    ∃ (g : ℝ × ℝ → ℝ × ℂ) (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (U : Set (ℝ × ℝ)),
      IsOpen U ∧ p.val ∈ U ∧ U ⊆ e.source ∧ ContDiffOn ℝ 1 g U ∧
      (∀ q : square, q.val ∈ U → g q.val = (f q).val) ∧
      e p.val = q6 (f p) ∧
      (∀ q ∈ U, ‖e q‖ = 1 + (g q).1) ∧
      ContDiffAt ℝ 1 e p.val ∧ Function.Injective (fderiv ℝ e p.val) ∧
      (∀ q ∈ U, e q ∈ range (q6 ∘ f) ↔ q ∈ square) := by
  obtain ⟨V, hV, hpV, g, hg, hEq, hInj⟩ := hs p
  have hg₁ : ContDiffOn ℝ 1 g V := hg.of_le (by simp)
  obtain ⟨hd, hdi⟩ := q20 hV hpV hg₁ hEq hInj
  obtain ⟨e, hpe, he⟩ := q19 (by simp [Module.finrank_prod, Complex.finrank_real_complex])
    hd hdi
  let W : Set (ℝ × ℝ) := V ∩ e.source ∩
    {q | 0 < 1 + (g q).1 ∧ (g q).2 ≠ 0}
  have hWopen : IsOpen W := by
    have hO : IsOpen {z : ℝ × ℂ | 0 < 1 + z.1 ∧ z.2 ≠ 0} :=
      (isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
        (isOpen_ne_fun continuous_snd continuous_const)
    have h := hg₁.continuousOn.isOpen_inter_preimage hV hO
    have hset : W = (V ∩ g ⁻¹' {z : ℝ × ℂ | 0 < 1 + z.1 ∧ z.2 ≠ 0}) ∩ e.source := by
      ext x
      simp only [W, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      tauto
    rw [hset]
    exact h.inter e.open_source
  have hpW : p.val ∈ W := by
    refine ⟨⟨hpV, hpe⟩, ?_⟩
    change 0 < 1 + (g p.val).1 ∧ (g p.val).2 ≠ 0
    rw [hEq p hpV]
    refine ⟨by linarith [(f p).property.1.1], ?_⟩
    have h : ‖(f p).val.2‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using (f p).property.2
    intro h'
    simp [h'] at h
  let bad := (q6 ∘ f) '' ((Subtype.val : square → ℝ × ℝ) ⁻¹' Wᶜ)
  have hbad : IsClosed bad := by
    let : CompactSpace square := isCompact_iff_compactSpace.mp q1
    exact ((hWopen.isClosed_compl.preimage continuous_subtype_val).isCompact.image
      (q9.comp hf.continuous)).isClosed
  have hab : Function.Injective (q6 ∘ f) := q12.injective.comp hf.injective
  let U := W ∩ e ⁻¹' badᶜ
  have hUs : U ⊆ e.source := fun _ hq => hq.1.1.2
  have hUo : IsOpen U := (e.continuousOn.mono (show W ⊆ e.source from fun _ hq => hq.1.2))
    |>.isOpen_inter_preimage hWopen hbad.isOpen_compl
  have hep : e p.val = q6 (f p) := by rw [he, q18 (hEq p hpV)]
  have hpU : p.val ∈ U := by
    refine ⟨hpW, ?_⟩
    change e p.val ∉ bad
    rw [hep]
    rintro ⟨q, hq, hqp⟩
    have hq' := hab hqp
    subst q
    exact hq hpW
  refine ⟨g, e, U, hUo, hpU, hUs, hg₁.mono (fun _ hq => hq.1.1.1),
    (fun q hq => hEq q hq.1.1.1), hep, ?_, by rwa [he], by rwa [he], ?_⟩
  · intro q hq
    rw [he, q17 hq.1.2.1.le hq.1.2.2]
  · intro q hq
    constructor
    · rintro ⟨r, hr⟩
      have hrW : r.val ∈ W := by
        by_contra h
        exact hq.2 ⟨r, h, hr⟩
      have her : e r.val = (q6 ∘ f) r := by
        rw [he, q18 (hEq r hrW.1.1)]
        rfl
      have hqr := e.injOn hrW.1.2 (hUs hq) (her.trans hr)
      exact hqr ▸ r.property
    · intro h
      exact ⟨⟨q, h⟩, by rw [he, q18 (hEq ⟨q, h⟩ hq.1.1.1)]; rfl⟩

private theorem q22 {h : ℝ × ℝ → ℝ} {e : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hh : DifferentiableAt ℝ h p) (he : DifferentiableAt ℝ e p)
    (hi : Function.Injective (fderiv ℝ e p)) (hz : e p ≠ 0)
    (hEq : ∀ᶠ q in 𝓝 p, ‖e q‖ = 1 + h q) : fderiv ℝ h p ≠ 0 := by
  intro hd
  let L := LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ e p).toLinearMap hi
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])
  obtain ⟨v, hv⟩ := L.surjective (e p)
  change fderiv ℝ e p v = e p at hv
  have h₁ := (hasStrictFDerivAt_norm_sq (e p)).hasFDerivAt.comp p he.hasFDerivAt
  have h₂ := ((hasFDerivAt_const (1 : ℝ) p).add hh.hasFDerivAt).pow 2
  have h₂' := h₂.congr_of_eventuallyEq (hEq.mono fun q hq => by
    change ‖e q‖ ^ 2 = (1 + h q) ^ 2
    rw [hq])
  have heq := h₁.unique h₂'
  have hval := congrArg (fun M : (ℝ × ℝ) →L[ℝ] ℝ => M v) heq
  apply hz
  simpa [hd, hv] using hval

private theorem q23 {p : ℝ × ℝ} {h : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hpU : p ∈ U) (hy : p.2 ∈ q0) (hh : ContDiffAt ℝ 1 h p)
    (hd : fderiv ℝ h p ≠ 0)
    (hRim : ∀ y ∈ q0, (p.1, y) ∈ U → h (p.1, y) = p.1) :
    ∃ a : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), p ∈ a.source ∧
      (a : (ℝ × ℝ) → (ℝ × ℝ)) = fun q => (h q, q.2) := by
  let D := fderiv ℝ h p
  have hD : HasFDerivAt h D p := (hh.differentiableAt one_ne_zero).hasFDerivAt
  let line : ℝ → ℝ × ℝ := fun y => (p.1, y)
  have hLine : HasDerivAt line ((0, 1) : ℝ × ℝ) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  let S := q0 ∩ line ⁻¹' U
  have hSU : UniqueDiffWithinAt ℝ S p.2 :=
    (uniqueDiffOn_Icc_zero_one _ hy).inter (hLine.continuousAt (hU.mem_nhds hpU))
  have hzero : D (0, 1) = 0 := by
    have hV := (hD.comp_hasDerivAt p.2 hLine).hasDerivWithinAt (s := S)
    have hC : HasDerivWithinAt (h ∘ line) 0 S p.2 :=
      (hasDerivWithinAt_const _ _ _).congr_of_mem
        (fun y hy' => hRim y hy'.1 hy'.2) ⟨hy, hpU⟩
    exact hSU.eq_deriv S hV hC
  have hEval (v : ℝ × ℝ) : D v = v.1 * D (1, 0) := by
    have heq : v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) = v := by
      ext <;> simp
    calc
      D v = D (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ)) := congrArg D heq.symm
      _ = _ := by simp only [map_add, map_smul, hzero, smul_eq_mul, mul_zero, add_zero]
  have hNonzero : D (1, 0) ≠ 0 := by
    intro h
    apply hd
    change D = 0
    apply ContinuousLinearMap.ext
    intro v
    simp [hEval v, h]
  have hP := hD.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  apply q19 rfl (hh.prodMk contDiffAt_snd)
  rw [hP.fderiv]
  intro v w hvw
  have h₁ : D v = D w := congrArg Prod.fst hvw
  have h₂ : v.2 = w.2 := by
    have heq := congrArg Prod.snd hvw
    exact heq
  rw [hEval v, hEval w] at h₁
  exact Prod.ext (mul_right_cancel₀ hNonzero h₁) h₂

private theorem q24 {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ a b c d : ℝ, p ∈ Ioo a b ×ˢ Ioo c d ∧ Ioo a b ×ˢ Ioo c d ⊆ U := by
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨⟨a, b⟩, hab, ha⟩ := (nhds_basis_Ioo p.1).mem_iff.mp hS
  obtain ⟨⟨c, d⟩, hcd, hc⟩ := (nhds_basis_Ioo p.2).mem_iff.mp hT
  exact ⟨a, b, c, d, ⟨hab, hcd⟩, (prod_mono ha hc).trans hST⟩

/-- A chart with height as its first coordinate sends the square locally to a product interval. -/
private theorem q25 {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hpU : p ∈ U)
    (hp : p ∈ square) (hx : p.1 = 0 ∨ p.1 = 1) {h : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn h U) (hJ : ∀ q ∈ U, q ∈ square → h q ∈ q0)
    (hRim : ∀ y ∈ q0, (p.1, y) ∈ U → h (p.1, y) = p.1)
    {A : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hpA : p ∈ A.source) (hA : ∀ q, A q = (h q, q.2)) :
    ∃ a b c d : ℝ, A p ∈ Ioo a b ×ˢ Ioo c d ∧
      (∀ w ∈ Ioo a b ×ˢ Ioo c d, w ∈ A.target ∧ A.symm w ∈ U) ∧
      (∀ w ∈ Ioo a b ×ˢ Ioo c d, w.1 ∈ q0 →
        (A.symm w ∈ square ↔ w.2 ∈ q0)) := by
  obtain ⟨a₀, b₀, c₀, d₀, hpB, hB⟩ :=
    q24 ((hU.inter A.open_source).mem_nhds ⟨hpU, hpA⟩)
  have hpX : p.1 ∈ Ioo a₀ b₀ := hpB.1
  have hpY : p.2 ∈ Ioo c₀ d₀ := hpB.2
  have hpJ : p.2 ∈ q0 := hp.2
  have hhp : h p = p.1 := hRim _ hpJ (by simpa using hpU)
  obtain ⟨x, hxB, hxJ, hxp⟩ : ∃ x ∈ Ioo a₀ b₀, x ∈ Ioo (0 : ℝ) 1 ∧ x ≠ p.1 := by
    rcases hx with hl | hr
    · obtain ⟨x, h₀, h₁⟩ := exists_between (show (0 : ℝ) < min b₀ 1 by
        exact lt_min (hl ▸ hpX.2) zero_lt_one)
      rw [lt_min_iff] at h₁
      exact ⟨x, ⟨by linarith [hpX.1], h₁.1⟩, ⟨h₀, h₁.2⟩, by linarith⟩
    · obtain ⟨x, h₀, h₁⟩ := exists_between (show max a₀ (0 : ℝ) < 1 by
        exact max_lt (hr ▸ hpX.1) zero_lt_one)
      rw [max_lt_iff] at h₀
      exact ⟨x, ⟨h₀.1, by linarith [hpX.2]⟩, ⟨h₀.2, h₁⟩, by linarith⟩
  have hxU := hB (show (x, p.2) ∈ Ioo a₀ b₀ ×ˢ Ioo c₀ d₀ from ⟨hxB, hpY⟩)
  have hhx : h (x, p.2) ∈ q0 := hJ _ hxU.1 ⟨Ioo_subset_Icc_self hxJ, hpJ⟩
  have hhne : h (x, p.2) ≠ p.1 := by
    intro hEq
    apply hxp
    have heq : A (x, p.2) = A p := by rw [hA, hA, hEq, hhp]
    exact congrArg Prod.fst (A.injOn hxU.2 hpA heq)
  let ε := |h (x, p.2) - p.1| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hhne))
  have hεlt : ε < |h (x, p.2) - p.1| := by dsimp [ε] at *; linarith
  have hcy : ContinuousAt (fun y : ℝ => h (x, y)) p.2 :=
    (hcont.continuousAt (hU.mem_nhds hxU.1)).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hNear : {v : ℝ | ε < |h (x, v) - p.1|} ∈ 𝓝 p.2 :=
    (hcy.sub continuousAt_const).abs (isOpen_Ioi.mem_nhds hεlt)
  let W := Ioo (p.1 - ε) (p.1 + ε) ×ˢ
    (Ioo c₀ d₀ ∩ {v : ℝ | ε < |h (x, v) - p.1|})
  have hWp : W ∈ 𝓝 (A p) := by
    rw [hA, hhp]
    exact mem_nhds_prod_iff.mpr ⟨_, Ioo_mem_nhds (by linarith) (by linarith),
      _, inter_mem (Ioo_mem_nhds hpY.1 hpY.2) hNear, Subset.rfl⟩
  let V := U ∩ A.source
  have hV : IsOpen V := hU.inter A.open_source
  have hAV : IsOpen (A '' V) := (A.isOpen_image_iff_of_subset_source inter_subset_right).2 hV
  obtain ⟨a, b, c, d, hpC, hC⟩ := q24
    (inter_mem hWp (hAV.mem_nhds (mem_image_of_mem A ⟨hpU, hpA⟩)))
  refine ⟨a, b, c, d, hpC, ?_, ?_⟩
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := (hC hw).2
    exact ⟨A.map_source hq.2, by rw [A.left_inv hq.2]; exact hq.1⟩
  · intro w hw hwJ
    obtain ⟨q, hq, rfl⟩ := (hC hw).2
    rw [A.left_inv hq.2, hA]
    constructor
    · exact fun hs => hs.2
    · intro hqy
      have hw' := (hC hw).1
      rw [hA] at hw'
      have hyB : q.2 ∈ Ioo c₀ d₀ := hw'.2.1
      have hdist : ε < |h (x, q.2) - p.1| := hw'.2.2
      have hintervalB : uIcc p.1 x ⊆ Ioo a₀ b₀ :=
        (isPreconnected_Ioo.ordConnected).uIcc_subset hpX hxB
      have hintervalJ : uIcc p.1 x ⊆ q0 := uIcc_subset_Icc hp.1 (Ioo_subset_Icc_self hxJ)
      have hpair (t : ℝ) (ht : t ∈ uIcc p.1 x) : (t, q.2) ∈ U ∩ A.source :=
        hB ⟨hintervalB ht, hyB⟩
      have hl : h (p.1, q.2) = p.1 := hRim _ hqy (hpair _ left_mem_uIcc).1
      have hrJ : h (x, q.2) ∈ q0 :=
        hJ _ (hpair _ right_mem_uIcc).1 ⟨Ioo_subset_Icc_self hxJ, hqy⟩
      have hval : h q ∈ uIcc (h (p.1, q.2)) (h (x, q.2)) := by
        rw [hl]
        rw [hA] at hwJ
        have hlow : p.1 - ε < h q := hw'.1.1
        have hhigh : h q < p.1 + ε := hw'.1.2
        rcases hx with hp0 | hp1
        · have hge : p.1 ≤ h (x, q.2) := by rw [hp0]; exact hrJ.1
          rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hdist
          rw [uIcc_of_le hge]
          exact ⟨by rw [hp0]; exact hwJ.1, by linarith⟩
        · have hle : h (x, q.2) ≤ p.1 := by rw [hp1]; exact hrJ.2
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
          rw [uIcc_of_ge hle]
          exact ⟨by linarith, by rw [hp1]; exact hwJ.2⟩
      have hc : ContinuousOn (fun t => h (t, q.2)) (uIcc p.1 x) :=
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => (hpair t ht).1)
      obtain ⟨t, ht, htq⟩ := intermediate_value_uIcc hc hval
      have heq : A (t, q.2) = A q := by simp only [hA, htq]
      have hteq := A.injOn (hpair t ht).2 hq.2 heq
      exact hteq ▸ (show (t, q.2) ∈ square from ⟨hintervalJ ht, hqy⟩)

private theorem q26 {c d y : ℝ} (hy : y ∈ Ioo c d) (hyJ : y ∈ q0) :
    ∃ T : Set ℝ, IsOpen T ∧ y ∈ T ∧ T ⊆ Ioo c d ∧ IsPreconnected (T \ q0) ∧
      (y ∈ Ioo 0 1 → T ⊆ q0) ∧ (y = 0 ∨ y = 1 → y ∈ closure (T \ q0)) := by
  by_cases h0 : y = 0
  · subst y
    let T := Ioo c d ∩ Iio (1 : ℝ)
    have hT : T \ q0 = Ioo c 0 := by
      ext x
      change ((c < x ∧ x < d) ∧ x < 1) ∧ ¬ (0 ≤ x ∧ x ≤ 1) ↔ c < x ∧ x < 0
      constructor
      · intro h
        exact ⟨h.1.1.1, lt_of_not_ge (fun hn => h.2 ⟨hn, h.1.2.le⟩)⟩
      · intro h
        exact ⟨⟨⟨h.1, h.2.trans hy.2⟩, h.2.trans zero_lt_one⟩, fun hn => h.2.not_ge hn.1⟩
    refine ⟨T, isOpen_Ioo.inter isOpen_Iio, ⟨hy, by norm_num⟩, inter_subset_left,
      hT ▸ isPreconnected_Ioo, fun h => False.elim (lt_irrefl _ h.1), fun _ => ?_⟩
    rw [hT, closure_Ioo hy.1.ne]
    exact ⟨hy.1.le, le_rfl⟩
  by_cases h1 : y = 1
  · subst y
    let T := Ioo c d ∩ Ioi (0 : ℝ)
    have hT : T \ q0 = Ioo 1 d := by
      ext x
      change ((c < x ∧ x < d) ∧ 0 < x) ∧ ¬ (0 ≤ x ∧ x ≤ 1) ↔ 1 < x ∧ x < d
      constructor
      · intro h
        exact ⟨lt_of_not_ge (fun hn => h.2 ⟨h.1.2.le, hn⟩), h.1.1.2⟩
      · intro h
        exact ⟨⟨⟨hy.1.trans h.1, h.2⟩, zero_lt_one.trans h.1⟩, fun hn => h.1.not_ge hn.2⟩
    refine ⟨T, isOpen_Ioo.inter isOpen_Ioi, ⟨hy, by norm_num⟩, inter_subset_left,
      hT ▸ isPreconnected_Ioo, fun h => False.elim (lt_irrefl _ h.2), fun _ => ?_⟩
    rw [hT, closure_Ioo hy.2.ne]
    exact ⟨le_rfl, hy.2.le⟩
  have hy' : y ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hyJ.1 (Ne.symm h0), lt_of_le_of_ne hyJ.2 h1⟩
  have hSub : Ioo c d ∩ Ioo (0 : ℝ) 1 ⊆ q0 := inter_subset_right.trans Ioo_subset_Icc_self
  refine ⟨Ioo c d ∩ Ioo 0 1, isOpen_Ioo.inter isOpen_Ioo, ⟨hy, hy'⟩, inter_subset_left,
    ?_, fun _ => hSub, fun h => (h.elim h0 h1).elim⟩
  rw [sdiff_eq_empty.mpr hSub]
  exact isPreconnected_empty

private theorem q27 {z : ℂ} {h : ℝ} (hz : ‖z‖ = 1 + h) :
    z ∈ q3 ↔ h ∈ q0 := by
  change ‖z‖ ∈ Icc (1 : ℝ) 2 ↔ h ∈ q0
  rw [hz]
  simp only [q0, mem_Icc]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> exact ⟨by linarith, by linarith⟩

/-- A product description of the exterior gives a connected local side at a free edge. -/
private theorem q28 {f : square → cylinder} {p : square}
    {e : OpenPartialHomeomorph (ℝ × ℝ) ℂ} {k : ℝ × ℝ} {a b c d : ℝ}
    (he : e k = q6 (f p)) (hk : k ∈ Ioo a b ×ˢ Ioo c d)
    (hky : k.2 = p.val.2) (hsrc : Ioo a b ×ˢ Ioo c d ⊆ e.source)
    {H : Set ℝ} (hH : Convex ℝ H) (hkH : k.1 ∈ H)
    (hD : ∀ w ∈ Ioo a b ×ˢ Ioo c d,
      e w ∈ q3 \ range (q6 ∘ f) ↔ w.1 ∈ H ∧ w.2 ∉ q0) :
    ∃ N : Set cylinder, IsOpen N ∧ f p ∈ N ∧ IsPreconnected (N \ range f) ∧
      (p.val.2 ∈ Ioo 0 1 → N ⊆ range f) ∧
      (p.val.2 = 0 ∨ p.val.2 = 1 → f p ∈ closure (range f)ᶜ) := by
  have hkJ : k.2 ∈ q0 := hky ▸ p.property.2
  obtain ⟨T, hTo, hkT, hTsub, hTpc, hTint, hTend⟩ := q26 hk.2 hkJ
  let W := Ioo a b ×ˢ T
  let M := (Ioo a b ∩ H) ×ˢ (T \ q0)
  have hWs : W ⊆ e.source := (prod_mono Subset.rfl hTsub).trans hsrc
  have hMW : M ⊆ W := prod_mono inter_subset_left sdiff_subset
  let N := q6 ⁻¹' (e '' W)
  have hNo : IsOpen N := ((e.isOpen_image_iff_of_subset_source hWs).2
    (isOpen_Ioo.prod hTo)).preimage q9
  have hNp : f p ∈ N := by
    change q6 (f p) ∈ e '' W
    exact ⟨k, ⟨hk.1, hkT⟩, he⟩
  have hEq : q6 '' (N \ range f) = e '' M := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨w, hw, hew⟩ := hr.1
      have hz : e w ∈ q3 \ range (q6 ∘ f) := by
        rw [hew]
        refine ⟨q8 r, ?_⟩
        rintro ⟨q, hq⟩
        exact hr.2 ⟨q, q12.injective hq⟩
      have h := (hD w ⟨hw.1, hTsub hw.2⟩).mp hz
      exact ⟨w, ⟨⟨hw.1, h.1⟩, ⟨hw.2, h.2⟩⟩, hew⟩
    · rintro ⟨w, hw, rfl⟩
      have hwW := hMW hw
      have hwD := (hD w ⟨hwW.1, hTsub hwW.2⟩).mpr ⟨hw.1.2, hw.2.2⟩
      obtain ⟨r, hr⟩ : e w ∈ range q6 := q13.symm ▸ hwD.1
      refine ⟨r, ⟨⟨w, hwW, hr.symm⟩, ?_⟩, hr⟩
      rintro ⟨q, rfl⟩
      exact hwD.2 ⟨q, hr⟩
  refine ⟨N, hNo, hNp, ?_, ?_, ?_⟩
  · apply q12.isInducing.isPreconnected_image.mp
    rw [hEq]
    exact (((convex_Ioo a b).inter hH).isPreconnected.prod hTpc).image e
      (e.continuousOn.mono (hMW.trans hWs))
  · intro hy r hr
    by_contra h
    have hm : q6 r ∈ e '' M := hEq ▸ mem_image_of_mem q6 ⟨hr, h⟩
    obtain ⟨w, hw, _⟩ := hm
    exact hw.2.2 (hTint (hky.symm ▸ hy) hw.2.1)
  · intro hy
    rw [q12.isInducing.closure_eq_preimage_closure_image]
    have hy' : k.2 = 0 ∨ k.2 = 1 := by simpa only [hky] using hy
    have hMk : k ∈ closure M := by
      rw [show M = (Ioo a b ∩ H) ×ˢ (T \ q0) from rfl, closure_prod_eq]
      exact ⟨subset_closure ⟨hk.1, hkH⟩, hTend hy'⟩
    have hlam := mem_closure_image (e.continuousAt (hWs ⟨hk.1, hkT⟩)) hMk
    change q6 (f p) ∈ closure (q6 '' (range f)ᶜ)
    apply closure_mono (image_mono (sdiff_subset_compl N (range f)))
    rwa [hEq, ← he]

private theorem q29 {f : square → cylinder} (hf : IsEmbedding f)
    (hs : smoothImmersion f) (hl : MapsTo f leftEdge lowerRim)
    (hr : MapsTo f rightEdge upperRim)
    (hb : MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior) (p : square) :
    ∃ N : Set cylinder, IsOpen N ∧ f p ∈ N ∧ IsPreconnected (N \ range f) ∧
      (p.val.2 ∈ Ioo 0 1 → N ⊆ range f) ∧
      (p.val.2 = 0 ∨ p.val.2 = 1 → f p ∈ closure (range f)ᶜ) := by
  obtain ⟨g, e, U, hU, hpU, hUs, hg, hgEq, hep, heNorm, heDiff, heInj, heSq⟩ :=
    q21 hf hs p
  have hgAt := hg.contDiffAt (hU.mem_nhds hpU)
  by_cases hx : p.val.1 = 0 ∨ p.val.1 = 1
  · have hRim : ∀ y ∈ q0, (p.val.1, y) ∈ U → (g (p.val.1, y)).1 = p.val.1 := by
      intro y hy hyU
      let q : square := ⟨(p.val.1, y), ⟨p.property.1, hy⟩⟩
      change (g q.val).1 = _
      rw [hgEq q hyU]
      rcases hx with hx | hx
      · rw [hx]
        exact hl (show q ∈ leftEdge from hx)
      · rw [hx]
        exact hr (show q ∈ rightEdge from hx)
    have hNE : e p.val ≠ 0 := by
      rw [hep]
      intro h
      have h' := q7 (f p)
      rw [h, norm_zero] at h'
      linarith [(f p).property.1.1]
    have hD : fderiv ℝ (fun q => (g q).1) p.val ≠ 0 :=
      q22 (hgAt.fst.differentiableAt one_ne_zero)
        (heDiff.differentiableAt one_ne_zero) heInj hNE
        (Filter.Eventually.mono (show ∀ᶠ q in 𝓝 p.val, q ∈ U from hU.mem_nhds hpU) heNorm)
    obtain ⟨A, hpA, hA⟩ :=
      q23 hU hpU p.property.2 hgAt.fst hD hRim
    have hAJ (q : ℝ × ℝ) (hq : q ∈ U) (hsq : q ∈ square) : (g q).1 ∈ q0 := by
      rw [hgEq ⟨q, hsq⟩ hq]
      exact (f ⟨q, hsq⟩).property.1
    obtain ⟨a, b, c, d, hk, hbox, hboxSq⟩ :=
      q25 hU hpU p.property hx hg.continuousOn.fst hAJ hRim hpA
        (congrFun hA)
    let E := A.symm.trans e
    have hE : E (A p.val) = q6 (f p) := by
      change e (A.symm (A p.val)) = _
      rw [A.left_inv hpA, hep]
    have hk₁ : (A p.val).1 ∈ q0 := by rw [congrFun hA]; exact hAJ _ hpU p.property
    have hk₂ : (A p.val).2 = p.val.2 := by rw [congrFun hA]
    refine q28 hE hk hk₂ (fun w hw => ?_) (convex_Icc 0 1) hk₁ (fun w hw => ?_)
    · exact ⟨(hbox w hw).1, hUs (hbox w hw).2⟩
    · obtain ⟨hwA, hwU⟩ := hbox w hw
      have hEq : A (A.symm w) = w := A.right_inv hwA
      rw [congrFun hA] at hEq
      have hh : (g (A.symm w)).1 = w.1 := congrArg Prod.fst hEq
      change (e (A.symm w) ∈ q3 ∧ e (A.symm w) ∉ range (q6 ∘ f)) ↔ _
      rw [q27 (heNorm _ hwU), heSq _ hwU, hh]
      constructor
      · rintro ⟨hwJ, hwN⟩
        exact ⟨hwJ, fun hy => hwN ((hboxSq w hw hwJ).2 hy)⟩
      · rintro ⟨hwJ, hy⟩
        exact ⟨hwJ, fun hwS => hy ((hboxSq w hw hwJ).1 hwS)⟩
  · have hxi : p.val.1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne p.property.1.1 (Ne.symm (fun h => hx (Or.inl h))),
        lt_of_le_of_ne p.property.1.2 (fun h => hx (Or.inr h))⟩
    by_cases hy : p.val.2 ∈ Ioo (0 : ℝ) 1
    · let W := U ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
      let N := q6 ⁻¹' (e '' W)
      have hWs : W ⊆ e.source := inter_subset_left.trans hUs
      have hNopen : IsOpen N := ((e.isOpen_image_iff_of_subset_source hWs).2
        (hU.inter (isOpen_Ioo.prod isOpen_Ioo))).preimage q9
      have hNp : f p ∈ N := ⟨p.val, ⟨hpU, ⟨hxi, hy⟩⟩, hep⟩
      have hSub : N ⊆ range f := by
        intro r hr
        obtain ⟨q, hq, heq⟩ := hr
        have hqS : q ∈ square := ⟨Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩
        obtain ⟨s, hs⟩ := (heSq q hq.1).2 hqS
        exact ⟨s, q12.injective (hs.trans heq)⟩
      refine ⟨N, hNopen, hNp, ?_, fun _ => hSub, ?_⟩
      · rw [sdiff_eq_empty.mpr hSub]
        exact isPreconnected_empty
      · rintro (h | h)
        · exact (hy.1.ne h.symm).elim
        · exact (hy.2.ne h).elim
    · have hpB : p ∈ squareBoundary \ (leftEdge ∪ rightEdge) := by
        refine ⟨?_, hx⟩
        change p.val ∈ frontier square
        have hc : IsClosed square := isClosed_Icc.prod isClosed_Icc
        rw [frontier, hc.closure_eq]
        refine ⟨p.property, ?_⟩
        change p.val ∉ interior (q0 ×ˢ q0)
        rw [interior_prod_eq, interior_Icc]
        exact fun hp => hy hp.2
      have hfI : (f p).val.1 ∈ Ioo (0 : ℝ) 1 := hb hpB
      have hgI : (g p.val).1 ∈ Ioo (0 : ℝ) 1 := by rwa [hgEq p hpU]
      have hG : {q | (g q).1 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 p.val :=
        hgAt.fst.continuousAt (isOpen_Ioo.mem_nhds hgI)
      have hX : {q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 p.val :=
        continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hxi)
      obtain ⟨a, b, c, d, hk, hbox⟩ := q24
        (inter_mem (hU.mem_nhds hpU) (inter_mem hG hX))
      refine q28 hep hk rfl (fun w hw => hUs (hbox hw).1)
        (convex_univ (𝕜 := ℝ)) (mem_univ p.val.1) ?_
      intro w hw
      have h := hbox hw
      have hfJ : (g w).1 ∈ q0 := Ioo_subset_Icc_self h.2.1
      have hwJ : w.1 ∈ q0 := Ioo_subset_Icc_self h.2.2
      change (e w ∈ q3 ∧ e w ∉ range (q6 ∘ f)) ↔ _
      rw [q27 (heNorm _ h.1), heSq _ h.1]
      change ((g w).1 ∈ q0 ∧ ¬ (w.1 ∈ q0 ∧ w.2 ∈ q0)) ↔ _
      simp [hfJ, hwJ]

private theorem q30 : (0 : unitInterval) < 1 :=
  show (0 : ℝ) < 1 from zero_lt_one

private theorem q31 {i : unitInterval → Circle} (hc : Continuous i)
    (hi : Function.Injective i) :
    IsConnected (range i)ᶜ ∧ i 0 ∈ closure (range i)ᶜ ∧ i 1 ∈ closure (range i)ᶜ := by
  let x := i 0
  let y := i 1
  have hxy : x ≠ y := hi.ne q30.ne
  let A := range (Circle.path x y)
  let B := range (Circle.path y x)
  have hA : IsClosed A := (isCompact_range (Circle.path x y).continuous).isClosed
  have hB : IsClosed B := (isCompact_range (Circle.path y x).continuous).isClosed
  have hAB : A ∪ B = univ := Circle.range_path_union_range_path hxy
  have hInt : A ∩ B = {x, y} := Circle.range_path_inter_range_path hxy
  let S := i '' Ioo (0 : unitInterval) 1
  have hS : IsPreconnected S := isPreconnected_Ioo.image i hc.continuousOn
  have hSdis : S ∩ (A ∩ B) = ∅ := by
    rw [hInt]
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro z ⟨⟨t, ht, rfl⟩, hz⟩
    rcases (mem_insert_iff.mp hz) with h | h
    · exact ht.1.ne (hi h).symm
    · exact ht.2.ne (hi (mem_singleton_iff.mp h))
  have hSides := (isPreconnected_iff_subset_of_disjoint_closed.mp hS) A B hA hB
    (hAB.symm ▸ subset_univ S) hSdis
  have hAll {P : Set Circle} (h : S ⊆ P) (hx : x ∈ P) (hy : y ∈ P) : range i ⊆ P := by
    rintro z ⟨t, rfl⟩
    by_cases h0 : t = 0
    · simpa only [h0] using hx
    by_cases h1 : t = 1
    · simpa only [h1] using hy
    have ht : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩
    exact h ⟨t, ht, rfl⟩
  have hArc {u v : Circle} (huv : u ≠ v) (hu : u ∈ range i) (hv : v ∈ range i)
      (hsub : range i ⊆ range (Circle.path u v)) :
      range i = range (Circle.path u v) := by
    let j := Circle.path u v
    have hj := (j.continuous.isClosedEmbedding (Circle.path_injective_of_ne huv)).isEmbedding
    have hEq : j '' (j ⁻¹' range i) = range i := image_preimage_eq_of_subset hsub
    have hPre : IsPreconnected (j ⁻¹' range i) := hj.isInducing.isPreconnected_image.mp
      (hEq.symm ▸ isPreconnected_range hc)
    have h0 : (0 : unitInterval) ∈ j ⁻¹' range i := by
      change j 0 ∈ range i
      rw [j.source]
      exact hu
    have h1 : (1 : unitInterval) ∈ j ⁻¹' range i := by
      change j 1 ∈ range i
      rw [j.target]
      exact hv
    refine hsub.antisymm ?_
    rintro z ⟨t, rfl⟩
    apply hPre.ordConnected.out h0 h1
    rw [← unitInterval.univ_eq_Icc]
    trivial
  have hxA : x ∈ A := (Circle.path x y).source_mem_range
  have hyA : y ∈ A := (Circle.path x y).target_mem_range
  have hxB : x ∈ B := (Circle.path y x).target_mem_range
  have hyB : y ∈ B := (Circle.path y x).source_mem_range
  have hGap {u v : Circle} (huv : u ≠ v) (h : range i = range (Circle.path u v)) :
      IsConnected (range i)ᶜ ∧ u ∈ closure (range i)ᶜ ∧ v ∈ closure (range i)ᶜ := by
    rw [h, Circle.compl_range_path huv]
    have hC := (isConnected_Ioo q30).image _ (Circle.path v u).continuous.continuousOn
    have hClosure₀ : (0 : unitInterval) ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo q30.ne]
      exact ⟨le_rfl, q30.le⟩
    have hClosure₁ : (1 : unitInterval) ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo q30.ne]
      exact ⟨q30.le, le_rfl⟩
    have h₀ := mem_closure_image (Circle.path v u).continuous.continuousAt hClosure₀
    have h₁ := mem_closure_image (Circle.path v u).continuous.continuousAt hClosure₁
    rw [(Circle.path v u).source] at h₀
    rw [(Circle.path v u).target] at h₁
    exact ⟨hC, h₁, h₀⟩
  rcases hSides with ha | hb
  · exact hGap hxy (hArc hxy (mem_range_self 0) (mem_range_self 1) (hAll ha hxA hyA))
  · obtain ⟨h, hy', hx'⟩ := hGap hxy.symm
      (hArc hxy.symm (mem_range_self 1) (mem_range_self 0) (hAll hb hxB hyB))
    exact ⟨h, hx', hy'⟩

private def q32 (x y : unitInterval) : square :=
  ⟨(x.val, y.val), ⟨x.property, y.property⟩⟩

private theorem q33 (y : unitInterval) :
    Continuous (fun x => q32 x y) := by unfold q32; fun_prop

private theorem q34 (x : unitInterval) :
    Continuous (q32 x) := by unfold q32; fun_prop

private def q35 (x : unitInterval) (z : Circle) : cylinder :=
  ⟨(x.val, z.val), ⟨x.property, z.property⟩⟩

private theorem q36 : PreconnectedSpace cylinder := by
  have hc : Continuous (fun p : unitInterval × Circle => q35 p.1 p.2) := by
    unfold q35
    change Continuous (fun p : unitInterval × Circle =>
      (⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩ : cylinder))
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (show Continuous (fun p : unitInterval × Circle => p.2.val) from
        continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hsurj : Function.Surjective (fun p : unitInterval × Circle => q35 p.1 p.2) := by
    intro p
    exact ⟨(⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩), Subtype.ext rfl⟩
  exact ⟨hsurj.range_eq ▸ isPreconnected_range hc⟩

private theorem q37 {f : square → cylinder} (hf : IsEmbedding f)
    (hs : smoothImmersion f) (hr : MapsTo f rightEdge upperRim)
    (hb : MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior)
    {p : square} (hp : (f p).val.1 = 0) : p.val.1 = 0 := by
  by_contra h0
  have h1 : p.val.1 ≠ 1 := by
    intro h
    have hrp : (f p).val.1 = 1 := hr h
    rw [hp] at hrp
    exact zero_ne_one hrp
  have hInt : p.val ∈ interior square := by
    by_contra h
    have hc : IsClosed square := isClosed_Icc.prod isClosed_Icc
    have hbd : p ∈ squareBoundary \ (leftEdge ∪ rightEdge) := by
      refine ⟨?_, fun h' => h'.elim h0 h1⟩
      change p.val ∈ closure square \ interior square
      rw [hc.closure_eq]
      exact ⟨p.property, h⟩
    have hb' : (f p).val.1 ∈ Ioo (0 : ℝ) 1 := hb hbd
    exact hb'.1.ne hp.symm
  obtain ⟨g, e, U, hU, hpU, hUs, _, _, hep, _, _, _, heSq⟩ := q21 hf hs p
  let W := U ∩ interior square
  have hWs : W ⊆ e.source := inter_subset_left.trans hUs
  have hWO : IsOpen (e '' W) := (e.isOpen_image_iff_of_subset_source hWs).2
    (hU.inter isOpen_interior)
  have hWsub : e '' W ⊆ (Metric.ball (0 : ℂ) 1)ᶜ := by
    rintro z ⟨q, hq, rfl⟩
    obtain ⟨r, hr⟩ := (heSq q hq.1).2 (interior_subset hq.2)
    rw [← hr]
    have ha : ‖q6 (f r)‖ ∈ Icc (1 : ℝ) 2 := q8 (f r)
    exact fun h => not_lt_of_ge ha.1 (by simpa [Metric.mem_ball, dist_zero_right] using h)
  have hpW : q6 (f p) ∈ e '' W := ⟨p.val, ⟨hpU, hInt⟩, hep⟩
  have h' := (interior_maximal hWsub hWO) hpW
  rw [interior_compl, closure_ball _ one_ne_zero] at h'
  apply h'
  rw [Metric.mem_closedBall, dist_zero_right, q7, hp, add_zero]

private theorem q38 {f : square → cylinder} (hf : IsEmbedding f) (hs : smoothImmersion f)
    (hl : MapsTo f leftEdge lowerRim) (hr : MapsTo f rightEdge upperRim)
    (hb : MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior) :
    ∃ G : Set cylinder, IsConnected G ∧ G ⊆ (range f)ᶜ ∧
      f (q32 0 0) ∈ closure G ∧ f (q32 0 1) ∈ closure G := by
  let i : unitInterval → Circle := fun t =>
    ⟨(f (q32 0 t)).val.2, (f (q32 0 t)).property.2⟩
  have hiC : Continuous i := by
    exact (continuous_snd.comp (continuous_subtype_val.comp
      (hf.continuous.comp (q34 0)))).subtype_mk _
  have hL (t : unitInterval) : (f (q32 0 t)).val.1 = 0 := hl rfl
  have hiI : Function.Injective i := by
    intro a b hab
    have heq : f (q32 0 a) = f (q32 0 b) :=
      Subtype.ext (Prod.ext ((hL a).trans (hL b).symm) (congrArg Subtype.val hab))
    exact Subtype.ext (congrArg (fun p : square => p.val.2) (hf.injective heq))
  obtain ⟨hC, h₀, h₁⟩ := q31 hiC hiI
  let k := q35 0
  have hk : Continuous k := by
    exact (continuous_const.prodMk (show Continuous (fun z : Circle => z.val) from
      continuous_subtype_val)).subtype_mk _
  have hki (t : unitInterval) : k (i t) = f (q32 0 t) :=
    Subtype.ext (Prod.ext (hL t).symm rfl)
  let G := k '' (range i)ᶜ
  refine ⟨G, hC.image k hk.continuousOn, ?_, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩ ⟨p, hp⟩
    have hp0 : (f p).val.1 = 0 :=
      congrArg (fun r : cylinder => r.val.1) hp
    have hpx := q37 hf hs hr hb hp0
    let t : unitInterval := ⟨p.val.2, p.property.2⟩
    have hq : q32 0 t = p := Subtype.ext (Prod.ext hpx.symm rfl)
    apply hw
    refine ⟨t, Circle.ext ?_⟩
    change (f (q32 0 t)).val.2 = w.val
    rw [hq]
    exact congrArg (fun r : cylinder => r.val.2) hp
  · rw [← hki]
    exact mem_closure_image hk.continuousAt h₀
  · rw [← hki]
    exact mem_closure_image hk.continuousAt h₁

/-- If the common boundary lies on a connected part of the closure of the exterior, and
each boundary point has a single local exterior side, then the exterior is connected. -/
private theorem q39 {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {K Γ : Set X} (hK : IsClosed K) (hKn : K.Nonempty) (hDn : Kᶜ.Nonempty)
    (hLocal : ∀ x ∈ K, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ IsPreconnected (N \ K))
    (hΓ : IsPreconnected Γ) (hΓD : Γ ⊆ closure Kᶜ) (hΓF : K ∩ closure Kᶜ ⊆ Γ) :
    IsConnected Kᶜ := by
  refine ⟨hDn, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V hU hV hCover hDis
  let A := Kᶜ ∩ U
  let B := Kᶜ ∩ V
  have hAo : IsOpen A := hK.isOpen_compl.inter hU
  have hBo : IsOpen B := hK.isOpen_compl.inter hV
  have hAB : A ∪ B = Kᶜ := by
    refine union_subset inter_subset_left inter_subset_left |>.antisymm ?_
    intro x hx
    exact (hCover hx).elim (fun hu => Or.inl ⟨hx, hu⟩) (fun hv => Or.inr ⟨hx, hv⟩)
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hx : x ∈ Kᶜ ∩ (U ∩ V) := ⟨hxA.1, hxA.2, hxB.2⟩
    rw [hDis] at hx
    exact hx
  have hdC : Disjoint (closure A) (closure B) := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    by_cases hxK : x ∈ K
    · obtain ⟨N, hN, hxN, hNP⟩ := hLocal x hxK
      obtain ⟨a, haN, haA⟩ := mem_closure_iff.mp hxa N hN hxN
      obtain ⟨b, hbN, hbB⟩ := mem_closure_iff.mp hxb N hN hxN
      have hsub : N \ K ⊆ A ∪ B := by rw [hAB]; exact sdiff_subset_compl N K
      have h := isPreconnected_iff_subset_of_disjoint.mp hNP A B hAo hBo hsub
        (by rw [hd.inter_eq, inter_empty])
      rcases h with h | h
      · exact Set.disjoint_left.mp hd (h ⟨hbN, hbB.1⟩) hbB
      · exact Set.disjoint_left.mp hd haA (h ⟨haN, haA.1⟩)
    · have h : x ∈ A ∪ B := by rw [hAB]; exact hxK
      rcases h with ha | hb
      · exact Set.disjoint_left.mp (hd.closure_right hAo) ha hxb
      · exact Set.disjoint_left.mp (hd.closure_left hBo) hxa hb
  have hΓCover : Γ ⊆ closure A ∪ closure B := by
    rw [← closure_union, hAB]
    exact hΓD
  have hΓSide := isPreconnected_iff_subset_of_disjoint_closed.mp hΓ _ _
    isClosed_closure isClosed_closure hΓCover (by rw [hdC.inter_eq, inter_empty])
  have vanish {P Q : Set X} (hQo : IsOpen Q) (hQD : Q ⊆ Kᶜ)
      (hPQ : Disjoint (closure P) (closure Q)) (hD : P ∪ Q = Kᶜ)
      (hΓP : Γ ⊆ closure P) : Q = ∅ := by
    have hQsub : closure Q ⊆ Q := by
      intro x hx
      have hxD : x ∉ K := fun hxK =>
        Set.disjoint_left.mp hPQ (hΓP (hΓF ⟨hxK, closure_mono hQD hx⟩)) hx
      have he : x ∈ P ∪ Q := by rw [hD]; exact hxD
      exact he.resolve_left (fun hxP => Set.disjoint_left.mp hPQ (subset_closure hxP) hx)
    have hQc := closure_eq_iff_isClosed.mp (hQsub.antisymm subset_closure)
    rcases isClopen_iff.mp ⟨hQc, hQo⟩ with he | hfull
    · exact he
    · obtain ⟨x, hx⟩ := hKn
      exact (hQD (hfull.symm ▸ mem_univ x) hx).elim
  rcases hΓSide with ha | hb
  · have he := vanish hBo (show B ⊆ Kᶜ from inter_subset_left) hdC hAB ha
    left
    rw [he, union_empty] at hAB
    exact hAB ▸ (show A ⊆ U from inter_subset_right)
  · have he := vanish hAo (show A ⊆ Kᶜ from inter_subset_left) hdC.symm
      (union_comm B A ▸ hAB) hb
    right
    rw [he, empty_union] at hAB
    exact hAB ▸ (show B ⊆ V from inter_subset_right)

private theorem q40 {f : square → cylinder} (hf : IsEmbedding f)
    (hs : smoothImmersion f) (hl : MapsTo f leftEdge lowerRim)
    (hr : MapsTo f rightEdge upperRim)
    (hb : MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior) :
    IsConnected (range f)ᶜ := by
  let : PreconnectedSpace cylinder := q36
  let : CompactSpace square := isCompact_iff_compactSpace.mp q1
  obtain ⟨G, hGC, hGD, hG₀, hG₁⟩ := q38 hf hs hl hr hb
  let E₀ := range (fun t : unitInterval => f (q32 t 0))
  let E₁ := range (fun t : unitInterval => f (q32 t 1))
  let Γ := E₀ ∪ closure G ∪ E₁
  have hE₀ : IsPreconnected E₀ := isPreconnected_range
    (hf.continuous.comp (q33 0))
  have hE₁ : IsPreconnected E₁ := isPreconnected_range
    (hf.continuous.comp (q33 1))
  have hΓ : IsPreconnected Γ :=
    ((hE₀.union (f (q32 0 0)) (mem_range_self 0) hG₀ hGC.2.closure).union
      (f (q32 0 1)) (Or.inr hG₁) (mem_range_self 0) hE₁)
  have hLocal (p : square) := q29 hf hs hl hr hb p
  refine q39 (isCompact_range hf.continuous).isClosed
    ⟨f (q32 0 0), mem_range_self _⟩ (hGC.1.mono hGD)
    (Γ := Γ) ?_ hΓ ?_ ?_
  · rintro x ⟨p, rfl⟩
    obtain ⟨N, hNo, hpN, hN, _⟩ := hLocal p
    exact ⟨N, hNo, hpN, hN⟩
  · apply union_subset (union_subset ?_ (closure_mono hGD)) ?_
    · rintro x ⟨t, rfl⟩
      obtain ⟨_, _, _, _, _, h⟩ := hLocal (q32 t 0)
      exact h (Or.inl rfl)
    · rintro x ⟨t, rfl⟩
      obtain ⟨_, _, _, _, _, h⟩ := hLocal (q32 t 1)
      exact h (Or.inr rfl)
  · rintro x ⟨⟨p, rfl⟩, hp⟩
    have hy : p.val.2 = 0 ∨ p.val.2 = 1 := by
      by_contra! h
      have hy : p.val.2 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne p.property.2.1 h.1.symm, lt_of_le_of_ne p.property.2.2 h.2⟩
      obtain ⟨N, hNo, hpN, _, hNi, _⟩ := hLocal p
      obtain ⟨q, hqN, hq⟩ := mem_closure_iff.mp hp N hNo hpN
      exact hq (hNi hy hqN)
    let t : unitInterval := ⟨p.val.1, p.property.1⟩
    rcases hy with hy | hy
    · have he : q32 t 0 = p := Subtype.ext (Prod.ext rfl hy.symm)
      exact Or.inl (Or.inl ⟨t, congrArg f he⟩)
    · have he : q32 t 1 = p := Subtype.ext (Prod.ext rfl hy.symm)
      exact Or.inr ⟨t, congrArg f he⟩

end OMA.S_mo_479839

open OMA.S_mo_479839

theorem OMA.solution : type_of% @OMA.S_mo_479839.main := by
  intro f
  exact q40 (f := f)
