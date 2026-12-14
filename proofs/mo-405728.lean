import OMAStatements.S_mo_405728

/- Crux: Let B be the closed unit disk in ℂ, let g(z) = exp(1/z) - 1,
   and let X be the pairs (z,w) with z ∈ B, z ≠ 0, and w² = g(z).
   For every bounded continuous f : X → ℂ holomorphic on the inverse
   image of the open disk in the local surface coordinates, and for every
   (z,w) ∈ X, one has f(z,w) = f(z,-w). The square of the difference
   descends, extends across 0, and vanishes at every branch value. -/

open OMA.S_mo_405728 Set Filter Metric
open scoped Topology ContDiff

namespace CoverCounterexample

noncomputable section

private noncomputable def g (z : ℂ) : ℂ := Complex.exp z⁻¹ - 1

private abbrev X := {p : ℂ × ℂ // p.1 ≠ 0 ∧ ‖p.1‖ ≤ 1 ∧ p.2 ^ 2 = g p.1}

private instance : TopologicalSpace X := inferInstanceAs (TopologicalSpace (Subtype _))
private instance : T2Space X := inferInstanceAs (T2Space (Subtype _))
private instance : SecondCountableTopology X :=
  inferInstanceAs (SecondCountableTopology (Subtype _))

private def z (p : X) : ℂ := p.val.1
private def w (p : X) : ℂ := p.val.2
private def interior : Set X := {p | ‖z p‖ < 1}

private theorem z_ne (p : X) : z p ≠ 0 := p.property.1
private theorem z_bound (p : X) : ‖z p‖ ≤ 1 := p.property.2.1
private theorem w_sq (p : X) : w p ^ 2 = g (z p) := p.property.2.2

private theorem cz : Continuous z := continuous_subtype_val.fst
private theorem cw : Continuous w := continuous_subtype_val.snd

private def flip (p : X) : X :=
  ⟨(z p, -w p), z_ne p, z_bound p, by simpa using w_sq p⟩

private theorem cflip : Continuous flip :=
  (cz.prodMk cw.neg).subtype_mk _

private theorem g_analytic {a : ℂ} (ha : a ≠ 0) : AnalyticAt ℂ g a := by
  have he : AnalyticAt ℂ Complex.exp a⁻¹ := analyticAt_cexp
  exact (he.comp ((analyticAt_id : AnalyticAt ℂ id a).inv ha)).sub analyticAt_const

private theorem g_deriv_ne {a : ℂ} (ha : a ≠ 0) : deriv g a ≠ 0 := by
  have h := (Complex.hasDerivAt_exp a⁻¹).comp a (hasDerivAt_inv ha)
  have h' : HasDerivAt g _ a := h.sub_const (1 : ℂ)
  rw [h'.deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr (inv_ne_zero
    (pow_ne_zero _ ha)))

private theorem exists_square (a : ℂ) : ∃ b : ℂ, b ^ 2 = a := by
  exact IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)

private noncomputable def lift (a : ℂ) (ha : a ≠ 0) (hb : ‖a‖ ≤ 1) : X :=
  ⟨(a, (exists_square (g a)).choose), ha, hb, (exists_square (g a)).choose_spec⟩

private theorem same_fiber {p q : X} (h : z p = z q) : q = p ∨ q = flip p := by
  have hsq : (w q - w p) * (w q + w p) = 0 := by
    calc
      _ = w q ^ 2 - w p ^ 2 := by ring
      _ = 0 := by rw [w_sq, w_sq, h, sub_self]
  rcases mul_eq_zero.mp hsq with hs | hs
  · left
    exact Subtype.ext (Prod.ext h.symm (sub_eq_zero.mp hs))
  · right
    exact Subtype.ext (Prod.ext h.symm (eq_neg_of_add_eq_zero_left hs))

private noncomputable def oddSquare (f : X → ℂ) (a : ℂ) : ℂ :=
  if h : a ≠ 0 ∧ ‖a‖ ≤ 1 then
    let p := lift a h.1 h.2
    (f p - f (flip p)) ^ 2
  else 0

private theorem oddSquare_eq (f : X → ℂ) (p : X) :
    oddSquare f (z p) = (f p - f (flip p)) ^ 2 := by
  have hp := And.intro (z_ne p) (z_bound p)
  simp only [oddSquare, dif_pos hp]
  rcases same_fiber (p := p) (q := lift (z p) hp.1 hp.2) rfl with h | h
  · rw [h]
  · rw [h]
    have hh : flip (flip p) = p := Subtype.ext (Prod.ext rfl (neg_neg _))
    rw [hh]
    ring

private noncomputable def branch (k : ℕ) : ℂ :=
  ((k + 1 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I))⁻¹

private theorem branch_ne (k : ℕ) : branch k ≠ 0 := by
  unfold branch
  exact inv_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero))

private theorem branch_zero (k : ℕ) : g (branch k) = 0 := by
  rw [g, branch, inv_inv, sub_eq_zero, Complex.exp_eq_one_iff]
  exact ⟨(k : ℤ) + 1, by push_cast; rfl⟩

private theorem branch_norm (k : ℕ) :
    ‖branch k‖ = (((k : ℝ) + 1) * (2 * Real.pi))⁻¹ := by
  have hk : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    norm_cast
  simp [branch, norm_mul, Complex.norm_real, abs_of_pos Real.pi_pos, hk, ← mul_assoc]

private theorem branch_small (k : ℕ) : ‖branch k‖ < 1 := by
  rw [branch_norm, inv_lt_one₀]
  · nlinarith [Real.pi_gt_three, show 0 ≤ (k : ℝ) by positivity,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) Real.pi_pos.le]
  · positivity

private theorem branch_tendsto : Tendsto branch atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [branch_norm]
  apply tendsto_inv_atTop_zero.comp
  exact Filter.tendsto_atTop.2 fun b => by
    have h : ∀ᶠ k : ℕ in atTop, b ≤ (k : ℝ) :=
      (tendsto_atTop.1 (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) _ _)) b
    filter_upwards [h] with k hk
    have hkn : 0 ≤ (k : ℝ) := by positivity
    nlinarith [Real.pi_gt_three, mul_nonneg hkn (sub_nonneg.mpr Real.pi_gt_three.le)]

private theorem odd_square_zero {f : X → ℂ} {B : ℝ}
    (hB : ∀ p, ‖f p‖ ≤ B) (ha : AnalyticOnNhd ℂ (oddSquare f) (ball 0 1 \ {0})) :
    EqOn (oddSquare f) 0 (ball 0 1 \ {0}) := by
  let F := oddSquare f
  have hbound : ∀ a ∈ ball (0 : ℂ) 1 \ {0}, ‖F a‖ ≤ (B + B) ^ 2 := by
    intro a ha'
    let hp := lift a (by simpa using ha'.2) (by simpa [mem_ball, dist_zero_right] using
      (le_of_lt (show dist a 0 < 1 from ha'.1)))
    change ‖oddSquare f (z hp)‖ ≤ _
    rw [oddSquare_eq, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _))) _
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have hbb : BddAbove (norm ∘ F '' (ball (0 : ℂ) 1 \ {0})) := by
    exact ⟨(B + B) ^ 2, fun _ ⟨a, ha', he⟩ => he ▸ hbound a ha'⟩
  let G := Function.update F 0 ((𝓝[≠] (0 : ℂ)).limUnder F)
  have hG : AnalyticOnNhd ℂ G (ball 0 1) :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).2
      (Complex.differentiableOn_update_limUnder_of_bddAbove hn ha.differentiableOn hbb)
  have hzero : ∀ k, G (branch k) = 0 := by
    intro k
    let p := lift (branch k) (branch_ne k) (branch_small k).le
    have hw : w p = 0 := by
      have hw' := w_sq p
      change w p ^ 2 = g (branch k) at hw'
      rw [branch_zero] at hw'
      by_contra h
      exact pow_ne_zero 2 h hw'
    have hf : flip p = p := Subtype.ext (Prod.ext rfl (by change -w p = w p; simp [hw]))
    rw [show G (branch k) = oddSquare f (z p) by exact Function.update_of_ne (branch_ne k) ..,
      oddSquare_eq, hf, sub_self, zero_pow (by decide)]
  have ht : Tendsto branch atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨branch_tendsto, Eventually.of_forall (by simpa using branch_ne)⟩
  have hfreq : ∃ᶠ a in 𝓝[≠] (0 : ℂ), G a = (0 : ℂ) :=
    ht.frequently (Eventually.of_forall hzero).frequently
  have hG0 := hG.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self zero_lt_one) hfreq
  intro a ha'
  simpa [G, Function.update_of_ne (show a ≠ 0 by simpa using ha'.2)] using hG0 ha'.1

private theorem inverse_germ {L : ℂ → ℂ} {a : ℂ}
    (h : AnalyticAt ℂ L a) (hd : deriv L a ≠ 0) :
    ∃ j : ℂ → ℂ, AnalyticAt ℂ j (L a) ∧ j (L a) = a ∧
      (∀ᶠ t in 𝓝 a, j (L t) = t) ∧ (∀ᶠ t in 𝓝 (L a), L (j t) = t) := by
  let j := HasStrictDerivAt.localInverse L (deriv L a) a h.hasStrictDerivAt hd
  have hl := h.hasStrictDerivAt.eventually_left_inverse hd
  exact ⟨j, h.analyticAt_localInverse hd, hl.self_of_nhds, hl,
    h.hasStrictDerivAt.eventually_right_inverse hd⟩

private theorem g_zero_small {a : ℂ} (ha : a ≠ 0) (hg : g a = 0) : ‖a‖ < 1 := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hg)
  have hk0 : k ≠ 0 := by
    intro he
    simp [he, ha] at hk
  have hki : 1 ≤ |k| := by rcases le_total 0 k with hk' | hk' <;> simp [abs_of_nonneg, abs_of_nonpos, hk'] <;> omega
  have hkn : 1 ≤ |(k : ℝ)| := by exact_mod_cast hki
  have hn : ‖a‖⁻¹ = |(k : ℝ)| * (2 * Real.pi) := by
    simpa [norm_mul, Complex.norm_real, abs_of_pos Real.pi_pos, mul_assoc] using congrArg norm hk
  have hp := Real.pi_gt_three
  have hin : 1 < ‖a‖⁻¹ := by
    rw [hn]
    nlinarith [mul_nonneg (sub_nonneg.mpr hkn) Real.pi_pos.le]
  exact (one_lt_inv₀ (norm_pos_iff.mpr ha)).mp hin

private def pr (b : Bool) (q : ℂ × ℂ) : ℂ := if b then q.1 else q.2
private def pair (b : Bool) (t u : ℂ) : ℂ × ℂ := if b then (t,u) else (u,t)

@[simp] private theorem pr_pair (b : Bool) (t u : ℂ) : pr b (pair b t u) = t := by
  cases b <;> rfl

@[simp] private theorem pair_pr (b : Bool) (q : ℂ × ℂ) :
    pair b (pr b q) (pr (!b) q) = q := by cases b <;> rfl

private theorem pr_cont (b : Bool) : Continuous (pr b) := by
  cases b
  · exact continuous_snd
  · exact continuous_fst

private theorem pair_contAt {b : Bool} {J : ℂ → ℂ} {t : ℂ}
    (h : ContinuousAt J t) : ContinuousAt (fun u => pair b u (J u)) t := by
  cases b
  · exact h.prodMk continuousAt_id
  · exact continuousAt_id.prodMk h

private theorem pr_pair_analytic (b c : Bool) {J : ℂ → ℂ} {t : ℂ}
    (h : AnalyticAt ℂ J t) : AnalyticAt ℂ (fun u => pr c (pair b u (J u))) t := by
  cases b <;> cases c
  · exact analyticAt_id
  · exact h
  · exact h
  · exact analyticAt_id

private theorem local_pair (p : X) :
    ∃ (b : Bool) (J : ℂ → ℂ), (b = true ↔ w p ≠ 0) ∧ AnalyticAt ℂ J (pr b p.val) ∧
      (∀ᶠ q : X in 𝓝 p, J (pr b q.val) = pr (!b) q.val) ∧
      (∀ᶠ t in 𝓝 (pr b p.val),
        let q := pair b t (J t)
        q.1 ≠ 0 ∧ q.2 ^ 2 = g q.1 ∧ (b = false → ‖q.1‖ < 1)) := by
  by_cases hw : w p = 0
  · obtain ⟨j, hj, hjp, hl, hr⟩ := inverse_germ (g_analytic (z_ne p)) (g_deriv_ne (z_ne p))
    have hwp : w p ^ 2 = g (z p) := w_sq p
    have hf : Continuous (fun t : ℂ => t ^ 2) := continuous_id.pow _
    have hj' : AnalyticAt ℂ j (w p ^ 2) := hwp ▸ hj
    have hs : AnalyticAt ℂ (fun t : ℂ => t ^ 2) (w p) :=
      (analyticAt_id : AnalyticAt ℂ id (w p)).pow 2
    have han : AnalyticAt ℂ (fun t : ℂ => j (t ^ 2)) (w p) :=
      AnalyticAt.comp (f := fun t : ℂ => t ^ 2) hj' hs
    have he : j (w p ^ 2) = z p := hwp ▸ hjp
    refine ⟨false, fun t => j (t ^ 2), by simp [hw], han, ?_, ?_⟩
    · filter_upwards [cz.continuousAt (x := p) |>.tendsto.eventually hl] with q hq
      change j (w q ^ 2) = z q
      rw [w_sq, hq]
    · have hr' : ∀ᶠ t in 𝓝 (w p ^ 2), g (j t) = t := hwp ▸ hr
      have h1 : ∀ᶠ t in 𝓝 (w p), j (t ^ 2) ≠ 0 := by
        apply han.continuousAt.eventually_ne
        exact he.symm ▸ z_ne p
      have h2 : ∀ᶠ t in 𝓝 (w p), ‖j (t ^ 2)‖ < 1 := by
        apply han.continuousAt.norm.eventually_lt continuousAt_const
        rw [he]
        apply g_zero_small (z_ne p)
        simpa [hw] using (w_sq p).symm
      filter_upwards [hf.continuousAt (x := w p) |>.tendsto.eventually hr', h1, h2] with t ht h₁ h₂
      exact ⟨h₁, ht.symm, fun _ => h₂⟩
  · have hsq : AnalyticAt ℂ (fun t : ℂ => t ^ 2) (w p) :=
      (analyticAt_id : AnalyticAt ℂ id (w p)).pow 2
    have hsd : deriv (fun t : ℂ => t ^ 2) (w p) ≠ 0 := by
      simp [deriv_pow, hw]
    obtain ⟨j, hj, hjp, hl, hr⟩ := inverse_germ hsq hsd
    have ha := g_analytic (z_ne p)
    have hj' : AnalyticAt ℂ j (g (z p)) := (w_sq p) ▸ hj
    refine ⟨true, j ∘ g, by simp [hw], hj'.comp ha, ?_, ?_⟩
    · filter_upwards [cw.continuousAt (x := p) |>.tendsto.eventually hl] with q hq
      change j (g (z q)) = w q
      rw [← w_sq, hq]
    · have hr' : ∀ᶠ t in 𝓝 (g (z p)), (j t) ^ 2 = t := (w_sq p) ▸ hr
      filter_upwards [ha.continuousAt.tendsto.eventually hr',
        eventually_ne_nhds (z_ne p)] with t ht hne
      exact ⟨hne, ht, by simp⟩

private structure Local where
  b : Bool
  J : ℂ → ℂ
  O : Set (ℂ × ℂ)
  V : Set ℂ
  hO : IsOpen O
  hV : IsOpen V
  analytic : AnalyticOnNhd ℂ J V
  left : ∀ q : X, q.val ∈ O → J (pr b q.val) = pr (!b) q.val
  right : ∀ t ∈ V, let q := pair b t (J t)
    q ∈ O ∧ q.1 ≠ 0 ∧ q.2 ^ 2 = g q.1 ∧ (b = false → ‖q.1‖ < 1)

private theorem exists_local (p : X) :
    ∃ c : Local, (c.b = true ↔ w p ≠ 0) ∧ p.val ∈ c.O ∧ pr c.b p.val ∈ c.V := by
  obtain ⟨b, J, hb, ha, hl, hr⟩ := local_pair p
  obtain ⟨U, hUl, hU, hpU⟩ := _root_.mem_nhds_iff.mp hl
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
  have hp' : pair b (pr b p.val) (J (pr b p.val)) = p.val := by
    rw [hUl hpU, pair_pr]
  have he : ∀ᶠ t in 𝓝 (pr b p.val), pair b t (J t) ∈ O := by
    apply (pair_contAt ha.continuousAt).tendsto.eventually
    exact hO.mem_nhds (by rwa [hp'])
  have hAll : ∀ᶠ t in 𝓝 (pr b p.val),
      (let q := pair b t (J t); q ∈ O ∧ q.1 ≠ 0 ∧ q.2 ^ 2 = g q.1 ∧
        (b = false → ‖q.1‖ < 1)) ∧ AnalyticAt ℂ J t :=
    (he.and hr).and ha.eventually_analyticAt
  obtain ⟨V, hVs, hV, hpV⟩ := _root_.mem_nhds_iff.mp hAll
  exact ⟨⟨b, J, O, V, hO, hV, fun _ ht => (hVs ht).2, fun _ hq => hUl hq,
    fun _ ht => (hVs ht).1⟩, hb, hpU, hpV⟩

private abbrev E := Coordinates 1
private def ev : E →L[ℂ] ℂ := ContinuousLinearMap.proj 0
private def ins : ℂ →L[ℂ] E := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

@[simp] private theorem ev_ins (a : ℂ) : ev (ins a) = a := rfl
@[simp] private theorem ins_ev (v : E) : ins (ev v) = v := by
  ext j
  fin_cases j
  rfl

private def src (c : Local) : Set X := {p | p.val ∈ c.O ∧ pr c.b p.val ∈ c.V}
private def tgt (c : Local) : Set E := {t | ev t ∈ c.V ∧ (c.b = true → ‖ev t‖ ≤ 1)}

private theorem src_open (c : Local) : IsOpen (src c) :=
  (c.hO.preimage continuous_subtype_val).inter
    (c.hV.preimage ((pr_cont c.b).comp continuous_subtype_val))

private def coord (c : Local) (p : X) : E := ins (pr c.b p.val)

private theorem ccoord (c : Local) : Continuous (coord c) :=
  ins.continuous.comp ((pr_cont c.b).comp continuous_subtype_val)

private def raw (c : Local) (t : E) : ℂ × ℂ := pair c.b (ev t) (c.J (ev t))

private theorem raw_contAt {c : Local} {t : E} (ht : ev t ∈ c.V) :
    ContinuousAt (raw c) t :=
  (pair_contAt (c.analytic _ ht).continuousAt).comp ev.continuous.continuousAt

private theorem raw_analytic (b : Bool) {c : Local} {t : E} (ht : ev t ∈ c.V) :
    AnalyticAt ℂ (fun u => pr b (raw c u)) t :=
  (pr_pair_analytic c.b b (c.analytic _ ht)).comp (ev.analyticAt t)

private def point (c : Local) (t : E) (ht : t ∈ tgt c) : X :=
  ⟨raw c t, (c.right _ ht.1).2.1, by
    cases hb : c.b
    · exact ((c.right _ ht.1).2.2.2 hb).le
    · simpa [raw, pair, hb] using ht.2 hb,
    (c.right _ ht.1).2.2.1⟩

private theorem coord_point {c : Local} {t : E} (ht : t ∈ tgt c) :
    coord c (point c t ht) = t := by simp [coord, point, raw]

private theorem coord_mem {c : Local} {p : X} (hp : p ∈ src c) : coord c p ∈ tgt c := by
  refine ⟨by simpa [coord] using hp.2, ?_⟩
  intro h
  simpa [coord, h, pr, z] using z_bound p

private theorem point_mem {c : Local} {t : E} (ht : t ∈ tgt c) : point c t ht ∈ src c := by
  exact ⟨(c.right _ ht.1).1, by simpa [point, raw] using ht.1⟩

private theorem point_coord {c : Local} {p : X} (hp : p ∈ src c) :
    point c (coord c p) (coord_mem hp) = p := by
  apply Subtype.ext
  simp [point, raw, coord, c.left p hp.1]

private noncomputable def base : X := lift 1 (by norm_num) (by simp)

private noncomputable def coordInv (c : Local) (t : E) : X := by
  classical
  exact if h : t ∈ tgt c then point c t h else base

private noncomputable def EquivOf (c : Local) : PartialEquiv X E where
  toFun := coord c
  invFun := coordInv c
  source := src c
  target := tgt c
  map_source' := fun _ => coord_mem
  map_target' := fun _ ht => by simpa [coordInv, ht] using point_mem ht
  left_inv' := fun _ hp => by simpa [coordInv, coord_mem hp] using point_coord hp
  right_inv' := fun _ ht => by simpa [coordInv, ht] using coord_point ht

private theorem inv_cont (c : Local) : ContinuousOn (coordInv c) (tgt c) := by
  intro t ht
  change Tendsto (coordInv c) (𝓝[tgt c] t) (𝓝 (coordInv c t))
  rw [nhds_subtype_eq_comap, tendsto_comap_iff]
  exact (raw_contAt ht.1).continuousWithinAt.congr
    (fun u hu => by simp [coordInv, hu, point]) (by simp [coordInv, ht, point])

private noncomputable def radial (t : E) : ℝ := Complex.normSq (ev t) - 1

private theorem radial_smooth : ContDiff ℝ ∞ radial := by
  let R := Complex.reCLM.comp (ev.restrictScalars ℝ)
  let I := Complex.imCLM.comp (ev.restrictScalars ℝ)
  exact ((R.contDiff.mul R.contDiff).add (I.contDiff.mul I.contDiff)).sub contDiff_const

private theorem radial_deriv (t v : E) :
    fderiv ℝ radial t v =
      2 * ((ev t).re * (ev v).re + (ev t).im * (ev v).im) := by
  let R := Complex.reCLM.comp (ev.restrictScalars ℝ)
  let I := Complex.imCLM.comp (ev.restrictScalars ℝ)
  have h := (((R.hasFDerivAt (x := t)).mul R.hasFDerivAt).add
    (I.hasFDerivAt.mul I.hasFDerivAt)).sub_const (1 : ℝ)
  have h' : HasFDerivAt radial _ t := h
  rw [h'.fderiv]
  simp [R, I, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  ring

private theorem radial_boundary {t : E} (ht : radial t = 0) :
    (ev t).re * (ev t).re + (ev t).im * (ev t).im = 1 := by
  simpa [radial, Complex.normSq_apply, sub_eq_zero] using ht

private theorem radial_regular {t : E} (ht : radial t = 0) : fderiv ℝ radial t ≠ 0 := by
  intro h
  have hh := radial_deriv t t
  rw [h, ContinuousLinearMap.zero_apply, radial_boundary ht] at hh
  norm_num at hh

private theorem radial_tangent {t v : E} (ht : radial t = 0)
    (hv : fderiv ℝ radial t v = 0) (hi : fderiv ℝ radial t (Complex.I • v) = 0) :
    v = 0 := by
  rw [radial_deriv] at hv hi
  simp only [map_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at hi
  have h := radial_boundary ht
  have hR : (ev v).re = 0 := by
    linear_combination (ev t).re / 2 * hv + (ev t).im / 2 * hi - (ev v).re * h
  have hI : (ev v).im = 0 := by
    linear_combination (ev t).im / 2 * hv - (ev t).re / 2 * hi - (ev v).im * h
  have he : ev v = 0 := Complex.ext (by simpa using hR) (by simpa using hI)
  rw [← ins_ev v, he, map_zero]

private noncomputable def defn (c : Local) : E → ℝ :=
  if c.b then radial else fun _ => -1

private theorem radial_le (t : E) : radial t ≤ 0 ↔ ‖ev t‖ ≤ 1 := by
  rw [radial, Complex.normSq_eq_norm_sq, sub_nonpos]
  constructor <;> intro h <;> nlinarith [norm_nonneg (ev t)]

private theorem radial_lt (t : E) : radial t < 0 ↔ ‖ev t‖ < 1 := by
  rw [radial, Complex.normSq_eq_norm_sq, sub_neg]
  constructor <;> intro h <;> nlinarith [norm_nonneg (ev t)]

private noncomputable def chart (c : Local) : BoundaryChart 1 X interior where
  coords := EquivOf c
  source_open := src_open c
  continuous_coords := (ccoord c).continuousOn
  continuous_inverse := inv_cont c
  region := ev ⁻¹' c.V
  region_open := c.hV.preimage ev.continuous
  definingFunction := defn c
  smooth_definingFunction := by
    cases h : c.b
    · simpa [defn, h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (-1 : ℝ))).contDiffOn
    · simpa [defn, h] using radial_smooth.contDiffOn
  target_eq := by
    ext t
    change (ev t ∈ c.V ∧ (c.b = true → ‖ev t‖ ≤ 1)) ↔ (ev t ∈ c.V ∧ defn c t ≤ 0)
    cases h : c.b <;> simp [defn, h, radial_le]
  interior_eq := by
    intro p hp
    have hh := (c.right _ hp.2).2.2.2
    rw [c.left p hp.1, pair_pr] at hh
    cases h : c.b
    · change ‖z p‖ < 1 ↔ defn c (coord c p) < 0
      simpa [defn, h, z] using hh h
    · change ‖z p‖ < 1 ↔ defn c (coord c p) < 0
      simp [interior, defn, h, radial_lt, coord, pr, z]
  regular := by
    intro t _ ht
    cases h : c.b
    · simp [defn, h] at ht
    · simpa [defn, h] using radial_regular (by simpa [defn, h] using ht)
  positive_levi := by
    intro t _ ht v hv h₁ h₂
    cases h : c.b
    · simp [defn, h] at ht
    · exact (hv (radial_tangent (by simpa [defn, h] using ht)
        (by simpa [defn, h] using h₁) (by simpa [defn, h] using h₂))).elim

private noncomputable def atlas : BoundaryAtlas 1 X interior where
  charts := range chart
  covers := by
    intro p
    obtain ⟨c, _, hp, hv⟩ := exists_local p
    exact ⟨chart c, mem_range_self _, hp, hv⟩
  compatible := by
    rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ p hp
    let G : E → E := fun t => ins (pr d.b (raw c t))
    have ha : AnalyticAt ℂ G (coord c p) :=
      (ins.analyticAt _).comp (raw_analytic d.b (by simpa [coord] using hp.1.2))
    refine ⟨G, ?_, (ha.contDiffAt (n := ∞)).restrict_scalars ℝ, fun _ => ha⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change G t = coord d (coordInv c t)
    change t ∈ tgt c at ht
    simp [G, coord, coordInv, ht, point]

private theorem inv_coord {c : Local} {p : X} (hp : p ∈ src c) :
    coordInv c (coord c p) = p := (EquivOf c).left_inv hp

private theorem inv_z {c : Local} (hb : c.b = true) {a : ℂ} (ha : ins a ∈ tgt c) :
    z (coordInv c (ins a)) = a := by simp [coordInv, ha, point, z, raw, pair, hb]

private theorem coord_tendsto {c : Local} {p : X} (hp : p ∈ src c) :
    Tendsto (coord c) (𝓝 p) (𝓝[tgt c] coord c p) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(ccoord c).continuousAt, ?_⟩
  filter_upwards [(src_open c).mem_nhds hp] with q hq
  exact coord_mem hq

private theorem smooth_continuous {f : X → ℂ} (hf : IsSmoothHolomorphic atlas f) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨c, _, hpO, hpV⟩ := exists_local p
  have hp : p ∈ src c := ⟨hpO, hpV⟩
  obtain ⟨F, hF, hs, _⟩ := hf (chart c) (mem_range_self _) p hp
  have h := (coord_tendsto hp).eventually hF
  have he : F ∘ coord c =ᶠ[𝓝 p] f := by
    filter_upwards [h, (src_open c).mem_nhds hp] with q hq hq'
    change F (coord c q) = f (coordInv c (coord c q)) at hq
    simpa [Function.comp_apply, inv_coord hq'] using hq
  have hcont : ContinuousAt (F ∘ coord c) p :=
    hs.continuousAt.comp (ccoord c).continuousAt
  exact hcont.congr he

private theorem target_nhds {c : Local} {p : X}
    (hp : p ∈ src c) (hi : p ∈ interior) : tgt c ∈ 𝓝 (coord c p) := by
  have hV : ∀ᶠ t in 𝓝 (coord c p), ev t ∈ c.V :=
    ev.continuous.continuousAt.tendsto.eventually
      (c.hV.mem_nhds (by simpa [coord] using hp.2))
  by_cases hb : c.b = true
  · have hn : ‖ev (coord c p)‖ < 1 := by simpa [coord, hb, pr, z, interior] using hi
    filter_upwards [hV, ev.continuous.continuousAt.norm.eventually_lt continuousAt_const hn]
      with t ht hn'
    exact ⟨ht, fun _ => hn'.le⟩
  · filter_upwards [hV] with t ht
    exact ⟨ht, fun h => (hb h).elim⟩

private theorem local_f {f : X → ℂ} (hf : IsSmoothHolomorphic atlas f)
    {c : Local} {p : X} (hb : c.b = true) (hp : p ∈ src c) (hi : p ∈ interior) :
    AnalyticAt ℂ (fun a => f (coordInv c (ins a))) (z p) := by
  obtain ⟨F, hF, _, ha⟩ := hf (chart c) (mem_range_self _) p hp
  have he : coord c p = ins (z p) := by simp [coord, pr, z, hb]
  have hF' : F =ᶠ[𝓝 (ins (z p))] fun t => f (coordInv c t) := by
    have h := target_nhds hp hi
    change F =ᶠ[𝓝[tgt c] (coord c p)] fun t => f (coordInv c t) at hF
    rwa [nhdsWithin_eq_nhds.mpr h, he] at hF
  have ha' : AnalyticAt ℂ F (ins (z p)) := he ▸ ha hi
  exact (ha'.comp (ins.analyticAt _)).congr (ins.continuous.continuousAt.tendsto.eventually hF')

private theorem analytic_regular {f : X → ℂ} (hf : IsSmoothHolomorphic atlas f)
    {p : X} (hp : p ∈ interior) (hw : w p ≠ 0) : AnalyticAt ℂ (oddSquare f) (z p) := by
  obtain ⟨c, hc, hpO, hpV⟩ := exists_local p
  obtain ⟨d, hd, hqO, hqV⟩ := exists_local (flip p)
  have hc' := hc.mpr hw
  have hd' := hd.mpr (neg_ne_zero.mpr hw)
  have hp' : p ∈ src c := ⟨hpO, hpV⟩
  have hq' : flip p ∈ src d := ⟨hqO, hqV⟩
  let C := fun a => coordInv c (ins a)
  let D := fun a => coordInv d (ins a)
  have h1 : AnalyticAt ℂ (fun a => f (C a)) (z p) := local_f hf hc' hp' hp
  have h2 : AnalyticAt ℂ (fun a => f (D a)) (z p) :=
    show AnalyticAt ℂ (fun a => f (D a)) (z (flip p)) from
      local_f hf hd' hq' (show flip p ∈ interior from hp)
  have hce : coord c p = ins (z p) := by simp [coord, pr, z, hc']
  have hde : coord d (flip p) = ins (z p) := by simp [coord, pr, z, hd', flip]
  have hcn := target_nhds hp' hp
  have hdn := target_nhds hq' hp
  rw [hce] at hcn
  rw [hde] at hdn
  have hcp : C (z p) = p := by simpa [C, hce] using inv_coord hp'
  have hdp : D (z p) = flip p := by simpa [D, hde] using inv_coord hq'
  have hccont : ContinuousAt C (z p) :=
    ((inv_cont c _ (mem_of_mem_nhds hcn)).continuousAt hcn).comp ins.continuous.continuousAt
  have hdcont : ContinuousAt D (z p) :=
    ((inv_cont d _ (mem_of_mem_nhds hdn)).continuousAt hdn).comp ins.continuous.continuousAt
  have hne : ∀ᶠ a in 𝓝 (z p), w (C a) ≠ w (D a) := by
    have hc0 : ContinuousAt (fun a => w (C a) - w (D a)) (z p) :=
      (cw.continuousAt.comp hccont).sub (cw.continuousAt.comp hdcont)
    apply (hc0.eventually_ne ?_).mono
    · exact fun a h => sub_ne_zero.mp h
    · rw [hcp, hdp]
      change w p - -w p ≠ 0
      intro hh
      apply hw
      linear_combination hh / 2
  have hh : AnalyticAt ℂ (fun a => (f (C a) - f (D a)) ^ 2) (z p) := (h1.sub h2).pow 2
  apply hh.congr
  filter_upwards [ins.continuous.continuousAt.tendsto.eventually hcn,
    ins.continuous.continuousAt.tendsto.eventually hdn, hne] with a hca hda hne'
  have hzC : z (C a) = a := inv_z hc' hca
  have hzD : z (D a) = a := inv_z hd' hda
  rcases same_fiber (hzC.trans hzD.symm) with h | h
  · exact (hne' (congrArg w h.symm)).elim
  · have hval := oddSquare_eq f (C a)
    change (f (C a) - f (D a)) ^ 2 = oddSquare f a
    rw [hzC] at hval
    rw [h, hval]

private noncomputable def sectionOf (a : ℂ) : X := by
  classical
  exact if h : a ≠ 0 ∧ ‖a‖ ≤ 1 then lift a h.1 h.2 else base

private theorem branch_section {a : ℂ} (ha : a ≠ 0) (hi : ‖a‖ < 1) (hg : g a = 0) :
    ContinuousAt sectionOf a := by
  let s := fun t => (exists_square (g t)).choose
  have hn : ∀ t, ‖s t‖ = Real.sqrt ‖g t‖ := by
    intro t
    have h := congrArg norm (exists_square (g t)).choose_spec
    rw [norm_pow] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hs0 : s a = 0 := by simpa [hg] using hn a
  have hs : ContinuousAt s a := by
    rw [ContinuousAt, hs0]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : ContinuousAt (fun x => Real.sqrt ‖g x‖) a :=
      Real.continuous_sqrt.continuousAt.comp (g_analytic ha).continuousAt.norm
    simpa [hn, hg] using hlim.tendsto
  have hgood : ∀ᶠ t in 𝓝 a, t ≠ 0 ∧ ‖t‖ ≤ 1 := by
    filter_upwards [eventually_ne_nhds ha,
      continuousAt_id.norm.eventually_lt continuousAt_const hi] with t ht ht'
    exact ⟨ht, ht'.le⟩
  change Tendsto sectionOf (𝓝 a) (𝓝 (sectionOf a))
  rw [nhds_subtype_eq_comap, tendsto_comap_iff]
  have hval : (fun t => (t, s t)) =ᶠ[𝓝 a] fun t => (sectionOf t).val := by
    filter_upwards [hgood] with t ht
    simp [sectionOf, ht, lift, s]
  exact (continuousAt_id.prodMk hs).congr hval

private theorem odd_analytic {f : X → ℂ} (hf : IsSmoothHolomorphic atlas f) :
    AnalyticOnNhd ℂ (oddSquare f) (ball 0 1 \ {0}) := by
  intro a ha
  have hne : a ≠ 0 := by simpa using ha.2
  have hi : ‖a‖ < 1 := by simpa [mem_ball, dist_zero_right] using ha.1
  by_cases hg : g a = 0
  · obtain ⟨j, _, _, hj, _⟩ := inverse_germ (g_analytic hne) (g_deriv_ne hne)
    have hh : ∀ᶠ t in 𝓝 a, t ≠ 0 ∧ ‖t‖ < 1 ∧ j (g t) = t := by
      filter_upwards [eventually_ne_nhds hne,
        continuousAt_id.norm.eventually_lt continuousAt_const hi, hj] with t h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩
    obtain ⟨U, hUsub, hU, haU⟩ := _root_.mem_nhds_iff.mp hh
    have hc := smooth_continuous hf
    have hs := branch_section hne hi hg
    have hcont : ContinuousAt (oddSquare f) a := by
      have he : (fun t => (f (sectionOf t) - f (flip (sectionOf t))) ^ 2) =ᶠ[𝓝 a]
          oddSquare f := by
        filter_upwards [hh] with t ht
        simp [oddSquare, sectionOf, show t ≠ 0 ∧ ‖t‖ ≤ 1 from ⟨ht.1, ht.2.1.le⟩]
      exact ((hc.continuousAt.comp hs).sub (hc.continuousAt.comp
        (cflip.continuousAt.comp hs))).pow 2 |>.congr he
    have hdiff : DifferentiableOn ℂ (oddSquare f) (U \ {a}) := by
      intro t ht
      obtain ⟨ht₁, ht₂, ht₃⟩ := hUsub ht.1
      have hgt : g t ≠ 0 := by
        intro ht'
        exact ht.2 (show t = a from ht₃.symm.trans
          ((congrArg j (ht'.trans hg.symm)).trans hj.self_of_nhds))
      let p := lift t ht₁ ht₂.le
      have hwp : w p ≠ 0 := fun he => hgt (show g (z p) = 0 by simpa [he] using (w_sq p).symm)
      exact (analytic_regular hf (p := p) ht₂ hwp).differentiableAt.differentiableWithinAt
    exact ((Complex.analyticOnNhd_iff_differentiableOn hU).2
      ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (hU.mem_nhds haU)).mp ⟨hdiff, hcont⟩)) _ haU
  · let p := lift a hne hi.le
    have hwp : w p ≠ 0 := fun he => hg (show g (z p) = 0 by simpa [he] using (w_sq p).symm)
    exact analytic_regular hf (p := p) hi hwp

private theorem base_in_closure : base ∈ closure interior := by
  have hw : w base ≠ 0 := by
    intro h
    have hh := g_zero_small (z_ne base) (by simpa [h] using (w_sq base).symm)
    change ‖(1 : ℂ)‖ < 1 at hh
    simpa using hh
  obtain ⟨c, hc, hO, hV⟩ := exists_local base
  have hb := hc.mpr hw
  have hp : base ∈ src c := ⟨hO, hV⟩
  have hce : coord c base = ins 1 := by simp [coord, hb, pr, base, lift]
  have ht : ins 1 ∈ tgt c := hce ▸ coord_mem hp
  have hcV : (1 : ℂ) ∈ c.V := by simpa using ht.1
  have hcl : (1 : ℂ) ∈ closure (ball 0 1) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    simp [mem_closedBall]
  rw [mem_closure_iff_nhdsWithin_neBot] at hcl ⊢
  letI := hcl
  have htend : Tendsto ins (𝓝[ball (0 : ℂ) 1] 1) (𝓝[tgt c] ins 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ins.continuous.continuousAt.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.hV.mem_nhds hcV),
      self_mem_nhdsWithin] with a ha ha'
    exact ⟨by simpa using ha, fun _ => by
      simpa [mem_ball, dist_zero_right] using (le_of_lt (show dist a 0 < 1 from ha'))⟩
  have hL : Tendsto (fun a => coordInv c (ins a)) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 base) := by
    change Tendsto (coordInv c ∘ ins) _ _
    simpa [← hce, inv_coord hp] using (inv_cont c _ ht).tendsto.comp htend
  have hmem : ∀ᶠ a in 𝓝[ball (0 : ℂ) 1] 1, coordInv c (ins a) ∈ interior := by
    filter_upwards [htend.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with a ha ha'
    change ‖z (coordInv c (ins a))‖ < 1
    simpa [inv_z hb ha, mem_ball, dist_zero_right] using ha'
  exact (tendsto_nhdsWithin_iff.mpr ⟨hL, hmem⟩).neBot

private theorem deriv_smooth {F : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ F x) :
    DifferentiableAt ℝ (fderiv ℝ F) x :=
  (h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)

private theorem eval_second {F : E → ℝ} {x v : E} (h : ContDiffAt ℝ ∞ F x) :
    fderiv ℝ (fun y => fderiv ℝ F y v) x v =
      fderiv ℝ (fderiv ℝ F) x v v := by
  have hh := (deriv_smooth h).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  simp [hh.fderiv]

private theorem levi_add {F G : E → ℝ} {x v : E} (hf : ContDiffAt ℝ ∞ F x)
    (hg : ContDiffAt ℝ ∞ G x) :
    leviForm (F + G) x v = leviForm F x v + leviForm G x v := by
  have h : fderiv ℝ (F + G) =ᶠ[𝓝 x] fderiv ℝ F + fderiv ℝ G := by
    filter_upwards [(hf.of_le (show 1 ≤ ∞ by decide)).eventually (by decide),
      (hg.of_le (show 1 ≤ ∞ by decide)).eventually (by decide)] with y hy hz
    exact fderiv_add (hy.differentiableAt (by decide)) (hz.differentiableAt (by decide))
  simp only [leviForm, h.fderiv_eq, fderiv_add (deriv_smooth hf) (deriv_smooth hg),
    ContinuousLinearMap.add_apply]
  ring

private abbrev S (q : E → ℂ) : E → ℝ := fun y => Complex.normSq (q y)

private theorem S_smooth {q : E → ℂ} {x : E} (h : AnalyticAt ℂ q x) :
    ContDiffAt ℝ ∞ (S q) x := by
  have hc := (h.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hr := Complex.reCLM.contDiff.contDiffAt.comp x hc
  have hi := Complex.imCLM.contDiff.contDiffAt.comp x hc
  exact (hr.mul hr).add (hi.mul hi)

private theorem part_deriv (L : ℂ →L[ℝ] ℝ) {q : E → ℂ} {x : E}
    (h : AnalyticAt ℂ q x) :
    HasFDerivAt (fun y => L (q y)) (L.comp ((fderiv ℂ q x).restrictScalars ℝ)) x :=
  L.hasFDerivAt.comp x (h.differentiableAt.hasFDerivAt.restrictScalars ℝ)

private theorem S_first {q : E → ℂ} {x v : E} (h : AnalyticAt ℂ q x) :
    fderiv ℝ (S q) x v = 2 * ((q x).re * (fderiv ℂ q x v).re +
      (q x).im * (fderiv ℂ q x v).im) := by
  have hr := part_deriv Complex.reCLM h
  have hi := part_deriv Complex.imCLM h
  have hh : HasFDerivAt (S q) _ x := (hr.mul hr).add (hi.mul hi)
  rw [hh.fderiv]
  simp
  ring

private theorem S_second {q : E → ℂ} {x v : E} (h : AnalyticAt ℂ q x) :
    fderiv ℝ (fderiv ℝ (S q)) x v v =
      2 * (Complex.normSq (fderiv ℂ q x v) +
        (q x).re * (fderiv ℂ (fun y => fderiv ℂ q y v) x v).re +
        (q x).im * (fderiv ℂ (fun y => fderiv ℂ q y v) x v).im) := by
  let d := fun y => fderiv ℂ q y v
  have hd : AnalyticAt ℂ d x :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv
  have he : (fun y => fderiv ℝ (S q) y v) =ᶠ[𝓝 x]
      (fun y => 2 * ((q y).re * (d y).re + (q y).im * (d y).im)) := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact S_first hy
  have hr := (part_deriv Complex.reCLM h).mul (part_deriv Complex.reCLM hd)
  have hi := (part_deriv Complex.imCLM h).mul (part_deriv Complex.imCLM hd)
  have hh := (hr.add hi).const_mul 2
  have hh' : HasFDerivAt (fun y => 2 * ((q y).re * (d y).re + (q y).im * (d y).im)) _ x := hh
  rw [← eval_second (S_smooth h), he.fderiv_eq, hh'.fderiv]
  simp [d, Complex.normSq_apply]
  ring

private theorem S_levi {q : E → ℂ} {x v : E} (h : AnalyticAt ℂ q x) :
    leviForm (S q) x v = 4 * Complex.normSq (fderiv ℂ q x v) := by
  let d := fun y => fderiv ℂ q y v
  have hd : AnalyticAt ℂ d x :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv
  have he : (fun y => fderiv ℂ q y (Complex.I • v)) = fun y => Complex.I • d y := by
    funext y
    simp [d]
  have hh : fderiv ℂ (fun y => Complex.I • d y) x = Complex.I • fderiv ℂ d x :=
    (hd.differentiableAt.hasFDerivAt.const_smul Complex.I).fderiv
  simp only [leviForm, S_second h, he, hh]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]
  change _ = 4 * ((d x).re * (d x).re + (d x).im * (d x).im)
  simp [d]
  ring

private abbrev barrier (R : E → ℝ) : E → ℝ := fun y => (1 - R y)⁻¹

private theorem bar_smooth {R : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ R x)
    (hn : R x < 1) : ContDiffAt ℝ ∞ (barrier R) x :=
  (contDiffAt_const.sub h).inv (sub_ne_zero.mpr hn.ne')

private theorem bar_deriv {R : E → ℝ} {x : E} (h : DifferentiableAt ℝ R x)
    (hn : R x < 1) :
    HasFDerivAt (barrier R) ((barrier R x) ^ 2 • fderiv ℝ R x) x := by
  have hd := (hasDerivAt_inv (sub_ne_zero.mpr hn.ne')).hasFDerivAt.comp x
    ((hasFDerivAt_const (1 : ℝ) x).sub h.hasFDerivAt)
  have he : (barrier R x) ^ 2 • fderiv ℝ R x =
      ContinuousLinearMap.toSpanSingleton ℝ (-((1 - R x) ^ 2)⁻¹) ∘L
        (0 - fderiv ℝ R x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [barrier, inv_pow, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  rw [he]
  exact hd

private theorem bar_second {R : E → ℝ} {x v : E} (h : ContDiffAt ℝ ∞ R x)
    (hn : R x < 1) :
    fderiv ℝ (fderiv ℝ (barrier R)) x v v =
      2 * (barrier R x) ^ 3 * (fderiv ℝ R x v) ^ 2 +
        (barrier R x) ^ 2 * fderiv ℝ (fderiv ℝ R) x v v := by
  have he : (fun y => fderiv ℝ (barrier R) y v) =ᶠ[𝓝 x]
      (fun y => (barrier R y) ^ 2 * fderiv ℝ R y v) := by
    filter_upwards [(h.of_le (show 1 ≤ ∞ by decide)).eventually (by decide),
      h.continuousAt.eventually_lt continuousAt_const hn] with y hy hz
    simp [(bar_deriv (hy.differentiableAt (by decide)) hz).fderiv]
  have hB := (bar_deriv (h.differentiableAt (by simp)) hn).pow 2
  have hD := (deriv_smooth h).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hh : HasFDerivAt (fun y => (barrier R y) ^ 2 * fderiv ℝ R y v) _ x := hB.mul hD
  rw [← eval_second (bar_smooth h hn), he.fderiv_eq, hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_apply, zero_add,
    ContinuousLinearMap.flip_apply, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem bar_levi_nonneg {q : E → ℂ} {x v : E} (h : AnalyticAt ℂ q x)
    (hn : S q x < 1) : 0 ≤ leviForm (barrier (S q)) x v := by
  have hb : 0 ≤ barrier (S q) x := inv_nonneg.mpr (sub_nonneg.mpr hn.le)
  have hh : 0 ≤ leviForm (S q) x v := by
    rw [S_levi h]
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  simp only [leviForm, bar_second (S_smooth h) hn]
  change 0 ≤ _ + (barrier (S q) x) ^ 2 * _ + (_ + (barrier (S q) x) ^ 2 * _)
  have he : 0 ≤ (barrier (S q) x) ^ 2 * leviForm (S q) x v := mul_nonneg (sq_nonneg _) hh
  unfold leviForm at he
  nlinarith [mul_nonneg (pow_nonneg hb 3) (sq_nonneg (fderiv ℝ (S q) x v)),
    mul_nonneg (pow_nonneg hb 3) (sq_nonneg (fderiv ℝ (S q) x (Complex.I • v)))]

private def rhoPair (p : ℂ × ℂ) : ℝ :=
  Complex.normSq p.1⁻¹ + Complex.normSq p.2 + (1 - Complex.normSq p.1)⁻¹

private theorem rho_compact (r : ℝ) :
    IsCompact {p ∈ interior | rhoPair p.val ≤ r} := by
  let T := max 2 r
  have hT2 : 2 ≤ T := le_max_left .. 
  have hTr : r ≤ T := le_max_right ..
  have hT : 0 < T := by linarith
  have hTi : 0 < T⁻¹ := inv_pos.mpr hT
  let K : Set (ℂ × ℂ) := {p | T⁻¹ ≤ ‖p.1‖ ∧ Complex.normSq p.1 ≤ 1 - T⁻¹ ∧ ‖p.2‖ ≤ T}
  have hN : Continuous (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_eq_norm_sq]
    fun_prop
  have hz0 : ∀ p ∈ K, p.1 ≠ 0 := by
    intro p hp he
    have := hp.1
    rw [he, norm_zero] at this
    linarith
  have hz1 : ∀ p ∈ K, Complex.normSq p.1 < 1 := fun p hp => by linarith [hp.2.1]
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) T)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst.norm).inter
        ((isClosed_le (hN.comp continuous_fst) continuous_const).inter
          (isClosed_le continuous_snd.norm continuous_const))
    · intro p hp
      have h := hz1 p hp
      rw [Complex.normSq_eq_norm_sq] at h
      exact ⟨by simpa [mem_closedBall, dist_zero_right] using
        (show ‖p.1‖ ≤ 1 by nlinarith [norm_nonneg p.1]),
        by simpa [mem_closedBall, dist_zero_right] using hp.2.2⟩
  letI := isCompact_iff_compactSpace.mp hK
  have hg : ContinuousOn (fun p : ℂ × ℂ => g p.1) K := by
    intro p hp
    exact ((g_analytic (hz0 p hp)).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hR : ContinuousOn rhoPair K := by
    have h1 := continuous_fst.continuousOn.inv₀ hz0
    have h2 := (continuousOn_const.sub ((hN.comp continuous_fst).continuousOn)).inv₀
      (fun p hp => sub_ne_zero.mpr (hz1 p hp).ne')
    exact (hN.comp_continuousOn h1).add ((hN.comp continuous_snd).continuousOn) |>.add h2
  let P : Set K := {p | p.val.2 ^ 2 = g p.val.1 ∧ rhoPair p.val ≤ r}
  have hP : IsCompact P := ((isClosed_eq (continuous_subtype_val.snd.pow 2)
    (continuousOn_iff_continuous_restrict.mp hg)).inter
    (isClosed_le (continuousOn_iff_continuous_restrict.mp hR) continuous_const)).isCompact
  have he : Subtype.val '' {p ∈ interior | rhoPair p.val ≤ r} = Subtype.val '' P := by
    ext a
    constructor
    · rintro ⟨p, ⟨hp, hr⟩, rfl⟩
      change ‖z p‖ < 1 at hp
      have hcz : 0 < ‖z p‖ := norm_pos_iff.mpr (z_ne p)
      have hcz' : Complex.normSq (z p) < 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith
      have hd : 0 < 1 - Complex.normSq (z p) := sub_pos.mpr hcz'
      have hsum : Complex.normSq (z p)⁻¹ + Complex.normSq (w p) +
          (1 - Complex.normSq (z p))⁻¹ ≤ T := hr.trans hTr
      have hB := inv_pos.mpr hd
      have hZn := Complex.normSq_nonneg (z p)⁻¹
      have hWn := Complex.normSq_nonneg (w p)
      have hZI : ‖z p‖⁻¹ ≤ T := by
        have hz' : Complex.normSq (z p)⁻¹ ≤ T := by linarith
        rw [Complex.normSq_eq_norm_sq, norm_inv] at hz'
        nlinarith [inv_nonneg.mpr hcz.le, sq_nonneg (‖z p‖⁻¹ - 1)]
      have hW : ‖w p‖ ≤ T := by
        have hw' : Complex.normSq (w p) ≤ T := by linarith
        rw [Complex.normSq_eq_norm_sq] at hw'
        nlinarith [norm_nonneg (w p), sq_nonneg (‖w p‖ - 1)]
      have hB' : (1 - Complex.normSq (z p))⁻¹ ≤ T := by linarith
      have hk : p.val ∈ K := by
        change T⁻¹ ≤ ‖z p‖ ∧ Complex.normSq (z p) ≤ 1 - T⁻¹ ∧ ‖w p‖ ≤ T
        refine ⟨?_, ?_, hW⟩
        · rwa [← one_div, div_le_iff₀ hT, mul_comm, ← div_le_iff₀ hcz, one_div]
        · have hb' : T⁻¹ ≤ 1 - Complex.normSq (z p) := by
            rwa [← one_div, div_le_iff₀ hT, mul_comm, ← div_le_iff₀ hd, one_div]
          linarith
      exact ⟨⟨p.val, hk⟩, ⟨w_sq p, hr⟩, rfl⟩
    · rintro ⟨p, ⟨hq, hr⟩, rfl⟩
      have h := hz1 p.val p.property
      rw [Complex.normSq_eq_norm_sq] at h
      have hz' : ‖p.val.1‖ < 1 := by nlinarith [norm_nonneg p.val.1]
      exact ⟨⟨p.val, hz0 p.val p.property, hz'.le, hq⟩, ⟨hz', hr⟩, rfl⟩
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (he ▸ hP.image continuous_subtype_val)

private theorem atlas_stein : HasSteinInterior atlas := by
  refine ⟨fun p => rhoPair p.val, rho_compact, ?_⟩
  rintro _ ⟨c, rfl⟩ p hp
  let x := coord c p
  let Z : E → ℂ := fun t => (raw c t).1
  let W : E → ℂ := fun t => (raw c t).2
  have ht : x ∈ tgt c := coord_mem hp.1
  have hP : raw c x = p.val := congrArg Subtype.val (point_coord hp.1)
  have hz : Z x = z p := congrArg Prod.fst hP
  have haZ : AnalyticAt ℂ Z x := raw_analytic true ht.1
  have haW : AnalyticAt ℂ W x := raw_analytic false ht.1
  have haI : AnalyticAt ℂ (fun t => (Z t)⁻¹) x := haZ.inv (hz ▸ z_ne p)
  have hn : S Z x < 1 := by
    have hpI : ‖z p‖ < 1 := hp.2
    rw [show S Z x = Complex.normSq (z p) from congrArg Complex.normSq hz,
      Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z p)]
  refine ⟨rhoPair ∘ raw c, ?_,
    ((S_smooth haI).add (S_smooth haW)).add (bar_smooth (S_smooth haZ) hn), ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    change t ∈ tgt c at ht'
    simp [coordInv, ht', chart, EquivOf, point, Function.comp_apply]
  · intro v hv
    change 0 < leviForm ((S (fun t => (Z t)⁻¹) + S W) + barrier (S Z)) x v
    have hsum : ContDiffAt ℝ ∞ (S (fun t => (Z t)⁻¹) + S W) x :=
      (S_smooth haI).add (S_smooth haW)
    rw [levi_add hsum (bar_smooth (S_smooth haZ) hn),
      levi_add (F := S (fun t => (Z t)⁻¹)) (G := S W) (S_smooth haI) (S_smooth haW),
      S_levi haI, S_levi haW]
    have hb := bar_levi_nonneg (v := v) haZ hn
    have hev : ev v ≠ 0 := fun he => hv (by rw [← ins_ev v, he, map_zero])
    have hpos : 0 < Complex.normSq (fderiv ℂ (fun t => (Z t)⁻¹) x v) +
        Complex.normSq (fderiv ℂ W x v) := by
      cases hC : c.b
      · have hW : W = ev := by funext t; simp [W, raw, pair, hC]
        rw [hW, ev.fderiv]
        exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hev)
      · have hZ : Z = ev := by funext t; simp [Z, raw, pair, hC]
        have hne : ev x ≠ 0 := by rw [← hZ, hz]; exact z_ne p
        have hd : HasFDerivAt (fun t => (ev t)⁻¹) _ x :=
          (hasDerivAt_inv hne).hasFDerivAt.comp x ev.hasFDerivAt
        rw [hZ, hd.fderiv]
        apply add_pos_of_pos_of_nonneg _ (Complex.normSq_nonneg _)
        apply Complex.normSq_pos.mpr
        simpa using mul_ne_zero hev (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hne)))
    linarith

private theorem no_peak {f : X → ℂ} (hf : IsSmoothHolomorphic atlas f)
    (hp : ∀ p : X, p ≠ base → ‖f p‖ < ‖f base‖) : False := by
  have hn : base ∉ interior := by
    change ¬ ‖(1 : ℂ)‖ < 1
    simp
  have hB : ∀ p, ‖f p‖ ≤ ‖f base‖ := fun p => by
    by_cases he : p = base
    · simp [he]
    · exact (hp p he).le
  have hz := odd_square_zero hB (odd_analytic hf)
  have heq : EqOn f (f ∘ flip) interior := by
    intro p hp'
    have hm : z p ∈ ball (0 : ℂ) 1 \ {0} :=
      ⟨by simpa [mem_ball, dist_zero_right, interior] using hp', by simpa using z_ne p⟩
    have hh := hz hm
    rw [oddSquare_eq] at hh
    by_contra hne
    exact pow_ne_zero 2 (sub_ne_zero.mpr hne) hh
  have hc := smooth_continuous hf
  have hh := heq.closure hc (hc.comp cflip) base_in_closure
  have hneq : flip base ≠ base := by
    intro h'
    have hw := congrArg w h'
    change -w base = w base at hw
    have hw' : w base = 0 := by linear_combination -hw / 2
    apply hn
    exact g_zero_small (z_ne base) (by simpa [hw'] using (w_sq base).symm)
  exact (ne_of_lt (hp _ hneq)) (congrArg norm hh.symm)

universe u

private abbrev Y := ULift.{u} X
private def liftD : Set Y := ULift.down ⁻¹' interior

private instance : SecondCountableTopology Y :=
  (Homeomorph.ulift : Y ≃ₜ X).isEmbedding.secondCountableTopology

private def liftChart (c : BoundaryChart 1 X interior) : BoundaryChart 1 Y liftD where
  coords :=
    { toFun := fun p => c.coords p.down
      invFun := fun t => ⟨c.coords.symm t⟩
      source := ULift.down ⁻¹' c.coords.source
      target := c.coords.target
      map_source' := fun p h => c.coords.map_source h
      map_target' := fun _ h => c.coords.map_target h
      left_inv' := fun p h => congrArg ULift.up (c.coords.left_inv h)
      right_inv' := fun _ h => c.coords.right_inv h }
  source_open := c.source_open.preimage continuous_uliftDown
  continuous_coords := c.continuous_coords.comp continuous_uliftDown.continuousOn (fun _ h => h)
  continuous_inverse := continuous_uliftUp.comp_continuousOn c.continuous_inverse
  region := c.region
  region_open := c.region_open
  definingFunction := c.definingFunction
  smooth_definingFunction := c.smooth_definingFunction
  target_eq := c.target_eq
  interior_eq := fun _ h => c.interior_eq _ h
  regular := c.regular
  positive_levi := c.positive_levi

private def liftAtlas : BoundaryAtlas 1 Y liftD where
  charts := liftChart '' atlas.charts
  covers := by
    intro p
    obtain ⟨c, hc, hpc⟩ := atlas.covers p.down
    exact ⟨liftChart c, mem_image_of_mem _ hc, hpc⟩
  compatible := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ p hp
    exact atlas.compatible c hc d hd p.down hp

private theorem liftStein : HasSteinInterior liftAtlas.{u} := by
  obtain ⟨ρ, hρ, hs⟩ := atlas_stein
  refine ⟨ρ ∘ ULift.down, ?_, ?_⟩
  · intro r
    have he : {p : Y | p ∈ liftD ∧ (ρ ∘ ULift.down) p ≤ r} =
        ULift.up '' {p ∈ interior | ρ p ≤ r} := by
      ext p
      constructor
      · exact fun h => ⟨p.down, h, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hq
    rw [he]
    exact (hρ r).image continuous_uliftUp
  · rintro _ ⟨c, hc, rfl⟩ p hp
    exact hs c hc p.down hp

end
end CoverCounterexample

open CoverCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405728.main) := by
  intro h
  have hn : (ULift.up base : Y) ∉ liftD := by
    change ¬ ‖(1 : ℂ)‖ < 1
    simp
  obtain ⟨f, hf, hp⟩ := h liftAtlas liftStein _ hn
  let F := f ∘ ULift.up
  have hF : IsSmoothHolomorphic atlas F := by
    intro c hc p hp'
    exact hf (liftChart c) (mem_image_of_mem _ hc) (ULift.up p) hp'
  exact no_peak hF (fun p hne => hp (ULift.up p) (fun he => hne (congrArg ULift.down he)))
