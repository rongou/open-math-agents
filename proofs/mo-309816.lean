import OMAStatements.S_mo_309816

/-
Crux: For every real Banach space E, every closed bounded nonempty convex
C : Set E such that every closed nonempty A ⊆ C is dentable, every continuous
linear f : E →L[ℝ] ℝ, and every r ε : ℝ with 0 < r and 0 < ε, there exist
g : E →L[ℝ] ℝ and a : ℝ with ‖g - f‖ < r, with some y ∈ C satisfying
a < g y, and with Metric.diam (slice C g a) < ε.
-/

open Set Filter
open scoped Topology

namespace OMA.MO309816

open OMA.S_mo_309816

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem bdd_values {C : Set E} (hb : Bornology.IsBounded C) (f : E →L[ℝ] ℝ) :
    BddAbove (f '' C) := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨‖f‖ * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans <| (f.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg f))

private theorem eval_sub_bound (f g : E →L[ℝ] ℝ) {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) :
    |f x - g x| ≤ ‖f - g‖ * R := by
  simpa only [ContinuousLinearMap.sub_apply, Real.norm_eq_abs] using
    ((f - g).le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg (f - g)))

private theorem slice_closed {C : Set E} (hc : IsClosed C) (f : E →L[ℝ] ℝ) (a : ℝ) :
    IsClosed (slice C f a) :=
  hc.inter (isClosed_le continuous_const f.continuous)

-- Separate the translated hypograph from the open epigraph of the norm penalty.
private theorem slope_support {C : Set E} (hv : Convex ℝ C)
    (f : E →L[ℝ] ℝ) {y : E} (hy : y ∈ C) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ z ∈ C, f z - f y ≤ δ * dist z y) :
    ∃ g : E →L[ℝ] ℝ, ‖g - f‖ ≤ δ ∧ ∀ z ∈ C, g z ≤ g y := by
  let U : Set (E × ℝ) := {p | δ * ‖p.1‖ < p.2}
  let V : Set (E × ℝ) := {p | y + p.1 ∈ C ∧ p.2 ≤ f p.1}
  have hUo : IsOpen U :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd
  have hUv : Convex ℝ U := by
    simpa only [U, mem_univ, true_and, smul_eq_mul] using
      ((convexOn_univ_norm (E := E)).smul hδ.le).convex_strict_epigraph
  have hCv : Convex ℝ {z : E | y + z ∈ C} := by
    intro u hu v hv' a b ha hb hab
    change y + (a • u + b • v) ∈ C
    have hh := hv (show y + u ∈ C from hu) (show y + v ∈ C from hv') ha hb hab
    rw [smul_add, smul_add] at hh
    have hsum : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
    rwa [show a • y + a • u + (b • y + b • v) =
      (a • y + b • y) + (a • u + b • v) by abel, hsum] at hh
  have hVv : Convex ℝ V := (f.toLinearMap.concaveOn hCv).convex_hypograph
  have hUV : Disjoint U V := by
    refine Set.disjoint_left.mpr ?_
    rintro ⟨z, t⟩ (hut : δ * ‖z‖ < t) ⟨hz, htf⟩
    have hh := hs (y + z) hz
    rw [dist_eq_norm, add_sub_cancel_left, map_add, add_sub_cancel_left] at hh
    exact (not_lt_of_ge (htf.trans hh)) hut
  obtain ⟨L, c, hL₁, hL₂⟩ := geometric_hahn_banach_open hUv hUo hVv hUV
  have hboundary (z : E) : L (z, δ * ‖z‖) ≤ c := by
    let T : Set ℝ := {t | L (z, t) ≤ c}
    have hTc : IsClosed T :=
      isClosed_le (L.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
    have hI : Ioi (δ * ‖z‖) ⊆ T := fun t ht => (hL₁ (z, t) ht).le
    have hsub := closure_minimal hI hTc
    rw [closure_Ioi] at hsub
    exact hsub (show δ * ‖z‖ ∈ Ici (δ * ‖z‖) from mem_Ici.mpr le_rfl)
  have hc₀ : c = 0 := by
    apply le_antisymm
    · simpa using hL₂ (0 : E × ℝ) (show (0 : E × ℝ) ∈ V by simpa [V] using hy)
    · have hh := hboundary (0 : E)
      rw [norm_zero, mul_zero] at hh
      change L (0 : E × ℝ) ≤ c at hh
      simpa only [map_zero] using hh
  let k : ℝ := -L (0, 1)
  have hk : 0 < k := by
    have hh := hL₁ (0, 1) (show (0, 1) ∈ U by simp [U])
    rw [hc₀] at hh
    exact neg_pos.mpr hh
  let q : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hsplit (z : E) (t : ℝ) : L (z, t) = q z - k * t := by
    have hh : (z, t) = (z, 0) + t • (0, 1) := by simp
    conv_lhs => rw [hh, map_add, map_smul]
    change q z + t * L (0, 1) = q z - k * t
    dsimp [k]
    ring
  let g : E →L[ℝ] ℝ := f - k⁻¹ • q
  refine ⟨g, ?_, ?_⟩
  · have habs (z : E) : |q z| ≤ k * (δ * ‖z‖) := by
      have hp := hboundary z
      have hm := hboundary (-z)
      rw [hsplit, hc₀] at hp
      rw [hsplit, hc₀, map_neg, norm_neg] at hm
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    apply ContinuousLinearMap.opNorm_le_bound _ hδ.le
    intro z
    have hqz : k⁻¹ * |q z| ≤ δ * ‖z‖ := by
      calc
        k⁻¹ * |q z| ≤ k⁻¹ * (k * (δ * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (habs z) (inv_nonneg.mpr hk.le)
        _ = δ * ‖z‖ := by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    simpa [g, Real.norm_eq_abs, sub_sub_cancel_left, smul_eq_mul, abs_mul,
      abs_of_pos hk] using hqz
  · intro z hz
    have hh := hL₂ (z - y, f (z - y)) (show (z - y, f (z - y)) ∈ V by
      exact ⟨by simpa using hz, le_rfl⟩)
    rw [hc₀, hsplit] at hh
    have hh' : f (z - y) ≤ k⁻¹ * q (z - y) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hk]
      linarith
    have hg : g (z - y) ≤ 0 := by
      simpa [g, smul_eq_mul, sub_nonpos] using hh'
    exact sub_nonpos.mp (by simpa only [map_sub] using hg)

private theorem support_near [CompleteSpace E] {C : Set E}
    (hc : IsClosed C) (hb : Bornology.IsBounded C) (hv : Convex ℝ C)
    (f : E →L[ℝ] ℝ) {x : E} (hx : x ∈ C) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hgap : sSup (f '' C) - f x < δ * η) :
    ∃ (g : E →L[ℝ] ℝ), ∃ y ∈ C, ‖g - f‖ ≤ δ ∧ dist x y < η ∧
      ∀ z ∈ C, g z ≤ g y := by
  -- The order defined by the norm penalty gives nested closed sets.
  let K (v : E) : Set E := {w ∈ C | δ * dist w v ≤ f w - f v}
  have hKself {v : E} (hv : v ∈ C) : v ∈ K v := by
    exact ⟨hv, by simp⟩
  have hKC (v : E) : K v ⊆ C := fun _ hw => hw.1
  have hKc (v : E) : IsClosed (K v) :=
    hc.inter (isClosed_le (continuous_const.mul (continuous_id.dist continuous_const))
      (f.continuous.sub continuous_const))
  have hKsub {v w : E} (hw : w ∈ K v) : K w ⊆ K v := by
    intro z hz
    have h₁ : δ * dist w v ≤ f w - f v := hw.2
    have h₂ : δ * dist z w ≤ f z - f w := hz.2
    have h₃ := mul_le_mul_of_nonneg_left (dist_triangle z w v) hδ.le
    exact ⟨hz.1, by linarith only [h₁, h₂, h₃]⟩
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hstep (v : C) (n : ℕ) :
      ∃ w : C, (w : E) ∈ K v ∧ ∀ z ∈ K w, δ * dist z w ≤ e n := by
    have hne : (K v).Nonempty := ⟨v, hKself v.property⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hnear⟩ := exists_lt_of_lt_csSup (hne.image f)
      (show sSup (f '' K v) - e n < sSup (f '' K v) by linarith [he n])
    refine ⟨⟨w, hKC v hw⟩, hw, ?_⟩
    intro z hz
    have h₁ : δ * dist z w ≤ f z - f w := hz.2
    have h₂ : f z ≤ sSup (f '' K v) :=
      le_csSup (bdd_values (hb.subset (hKC v)) f) ⟨z, hKsub hw hz, rfl⟩
    linarith
  choose next hnK hnD using hstep
  let u : ℕ → C := Nat.rec ⟨x, hx⟩ (fun n v => next v n)
  have huK (n : ℕ) : (u (n + 1)).val ∈ K (u n).val := by
    change (next (u n) n).val ∈ K (u n).val
    exact hnK (u n) n
  let S (n : ℕ) : Set E := K (u (n + 1)).val
  have hanti : Antitone S := antitone_nat_of_succ_le (fun n => hKsub (huK (n + 1)))
  have hSself (n : ℕ) : (u (n + 1)).val ∈ S n := hKself (u (n + 1)).property
  have hSbd (n : ℕ) : Bornology.IsBounded (S n) := hb.subset (hKC (u (n + 1)).val)
  have hSdiam (n : ℕ) : Metric.diam (S n) ≤ (2 / δ) * e n := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro z hz w hw
    have h₁ : δ * dist z (u (n + 1)) ≤ e n := hnD (u n) n z hz
    have h₂ : δ * dist w (u (n + 1)) ≤ e n := hnD (u n) n w hw
    have h₃ := mul_le_mul_of_nonneg_left (dist_triangle_right z w (u (n + 1)).val) hδ.le
    calc
      dist z w ≤ (2 * e n) / δ := by
        apply (le_div_iff₀ hδ).mpr
        linarith only [h₁, h₂, h₃]
      _ = (2 / δ) * e n := by ring
  have hlim : Tendsto (fun n => Metric.diam (S n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => Metric.diam_nonneg) hSdiam
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 / δ)
  obtain ⟨y, hy⟩ := Metric.nonempty_iInter_of_nonempty_biInter
    (fun n => hKc (u (n + 1)).val) hSbd
    (fun N => ⟨u (N + 1), mem_iInter.mpr fun n => mem_iInter.mpr fun hn => hanti hn (hSself N)⟩)
    hlim
  have hyS (n : ℕ) : y ∈ S n := mem_iInter.mp hy n
  have hyx : y ∈ K x := hKsub (huK 0) (hyS 0)
  have hyC := hKC x hyx
  have hdist : dist x y < η := by
    have h₁ : δ * dist y x ≤ f y - f x := hyx.2
    have h₂ : f y ≤ sSup (f '' C) := le_csSup (bdd_values hb f) ⟨y, hyC, rfl⟩
    rw [dist_comm]
    exact lt_of_mul_lt_mul_left (by linarith) hδ.le
  have hs (z : E) (hz : z ∈ C) : f z - f y ≤ δ * dist z y := by
    by_contra! h
    have hzK : z ∈ K y := ⟨hz, h.le⟩
    have hd (n : ℕ) : dist z y ≤ Metric.diam (S n) :=
      Metric.dist_le_diam_of_mem (hSbd n) (hKsub (hyS n) hzK) (hyS n)
    have hzero : dist z y ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hd
    have hzy : z = y := dist_le_zero.mp hzero
    subst z
    simpa using h
  obtain ⟨g, hg, hmax⟩ := slope_support hv f hyC hδ hs
  exact ⟨g, y, hyC, hg, hdist, hmax⟩


private theorem dense_small_slices [CompleteSpace E] {C : Set E}
    (hc : IsClosed C) (hb : Bornology.IsBounded C) (hn : C.Nonempty) (hv : Convex ℝ C)
    (hd : ∀ A : Set E, A ⊆ C → IsClosed A → A.Nonempty → Dentable A)
    (f : E →L[ℝ] ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ (g : E →L[ℝ] ℝ) (a : ℝ), ‖g - f‖ < r ∧
      (∃ y ∈ C, a < g y) ∧ Metric.diam (slice C g a) < ε := by
  -- Close the set of support points for functionals in the prescribed dual ball.
  let S : Set E := {x ∈ C | ∃ g : E →L[ℝ] ℝ, ‖g - f‖ < r ∧ ∀ z ∈ C, g z ≤ g x}
  have hSC : S ⊆ C := fun _ hx => hx.1
  obtain ⟨x₀, hx₀⟩ := hn
  obtain ⟨g₀, y₀, hy₀, hg₀, -, hmax₀⟩ :=
    support_near hc hb hv f hx₀ (half_pos hr)
      (show 0 < (|sSup (f '' C) - f x₀| + 1) / (r / 2) by positivity)
      (by rw [mul_div_cancel₀ _ (half_pos hr).ne']; linarith [le_abs_self (sSup (f '' C) - f x₀)])
  have hSn : S.Nonempty := ⟨y₀, hy₀, g₀, hg₀.trans_lt (half_lt_self hr), hmax₀⟩
  have hAC : closure S ⊆ C := closure_minimal hSC hc
  obtain ⟨h, a, ⟨w, hw, hwa⟩, hdiam⟩ :=
    hd (closure S) hAC isClosed_closure hSn.closure (ε / 2) (half_pos hε)
  have hex : ∃ x ∈ S, a < h x := by
    by_contra! hnone
    exact (not_le_of_gt hwa) (closure_minimal hnone (isClosed_le h.continuous continuous_const) hw)
  obtain ⟨x, ⟨hx, g, hg, hmax⟩, hax⟩ := hex
  let t : ℝ := (r - ‖g - f‖) / (2 * (‖h‖ + 1))
  have ht : 0 < t := div_pos (sub_pos.mpr hg) (by positivity)
  let p : E →L[ℝ] ℝ := g + t • h
  have hpt : ∀ z, p z = g z + t * h z := by intro z; simp [p, smul_eq_mul]
  have hp : ‖p - f‖ < r := by
    have heq : p - f = (g - f) + t • h := by dsimp [p]; abel
    rw [heq]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hteq : t * (2 * (‖h‖ + 1)) = r - ‖g - f‖ := by
      dsimp [t]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith [norm_nonneg h]
  let δ : ℝ := (r - ‖p - f‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hp)
  let η : ℝ := min (ε / 8) ((h x - a) / (4 * (‖h‖ + 1)))
  have hη : 0 < η := lt_min (by positivity) (div_pos (sub_pos.mpr hax) (by positivity))
  have hηd : η ≤ ε / 8 := min_le_left _ _
  have hηh : η * ‖h‖ < (h x - a) / 2 := by
    have hh : η * (4 * (‖h‖ + 1)) ≤ h x - a :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [norm_nonneg h]
  let κ : ℝ := min (δ * η / 2) (t * (h x - a) / 2)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκd : κ < δ * η :=
    (min_le_left _ _).trans_lt (half_lt_self (mul_pos hδ hη))
  have hκh : κ ≤ t * (h x - a) / 2 := min_le_right _ _
  let b : ℝ := sSup (p '' C) - κ
  have hbne : ∃ y ∈ C, b < p y := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hby⟩ :=
      exists_lt_of_lt_csSup ((show C.Nonempty from ⟨x, hx⟩).image p)
        (show b < sSup (p '' C) by dsimp [b]; linarith)
    exact ⟨y, hy, hby⟩
  -- Approximate each point of the new slice by a support point in the small cut.
  have hclose : ∀ z ∈ slice C p b, ∃ y ∈ slice (closure S) h a, dist z y < η := by
    intro z hz
    have hzC : z ∈ C := hz.1
    have hgap : sSup (p '' C) - p z ≤ κ := by
      have hh : sSup (p '' C) - κ ≤ p z := hz.2
      linarith
    obtain ⟨q, y, hy, hq, hzy, hqmax⟩ :=
      support_near hc hb hv p hzC hδ hη (hgap.trans_lt hκd)
    have hqf : ‖q - f‖ < r := by
      rw [show q - f = (q - p) + (p - f) by abel]
      have hh := (norm_add_le (q - p) (p - f)).trans (add_le_add_left hq _)
      dsimp [δ] at hh
      linarith
    have hys : y ∈ closure S := subset_closure ⟨hy, q, hqf, hqmax⟩
    have hpx : p x ≤ sSup (p '' C) := le_csSup (bdd_values hb p) ⟨x, hx, rfl⟩
    have hdiff : t * ((h x + a) / 2) ≤ t * h z := by
      rw [hpt] at hpx
      have hgap' := hgap
      rw [hpt] at hgap'
      linarith [hmax z hzC]
    have hhz : (h x + a) / 2 ≤ h z := le_of_mul_le_mul_left hdiff ht
    have hdist : h z - h y ≤ ‖h‖ * dist z y := by
      have hh := h.le_opNorm (z - y)
      rw [map_sub, Real.norm_eq_abs, ← dist_eq_norm] at hh
      exact (le_abs_self _).trans hh
    refine ⟨y, ⟨hys, ?_⟩, hzy⟩
    have hh := mul_le_mul_of_nonneg_left hzy.le (norm_nonneg h)
    linarith
  refine ⟨p, b, hp, hbne, ?_⟩
  have hbd : Bornology.IsBounded (slice (closure S) h a) :=
    hb.subset (fun _ hy => hAC hy.1)
  have hdle : Metric.diam (slice C p b) ≤ ε / 2 + 2 * η := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro z hz z' hz'
    obtain ⟨y, hy, hzy⟩ := hclose z hz
    obtain ⟨y', hy', hzy'⟩ := hclose z' hz'
    have hh := Metric.dist_le_diam_of_mem hbd hy hy'
    have ht₁ := dist_triangle z y z'
    have ht₂ := dist_triangle y y' z'
    rw [dist_comm y' z'] at ht₂
    linarith
  linarith

private def smallSlices (C : Set E) (ε : ℝ) : Set (E →L[ℝ] ℝ) :=
  {g | ∃ a : ℝ, (∃ y ∈ C, a < g y) ∧ Metric.diam (slice C g a) < ε}

private theorem isOpen_smallSlices {C : Set E} (hb : Bornology.IsBounded C) (ε : ℝ) :
    IsOpen (smallSlices C ε) := by
  obtain ⟨R, hR, hRC⟩ := hb.exists_pos_norm_le
  apply Metric.isOpen_iff.mpr
  rintro f ⟨a, ⟨y, hy, hay⟩, hdiam⟩
  let r : ℝ := (f y - a) / (4 * R)
  have hr : 0 < r := div_pos (sub_pos.mpr hay) (by positivity)
  refine ⟨r, hr, ?_⟩
  intro g hg
  have hgf : ‖g - f‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hg
  have hclose (z : E) (hz : z ∈ C) : |g z - f z| < (f y - a) / 4 := by
    calc
      |g z - f z| ≤ ‖g - f‖ * R := eval_sub_bound g f (hRC z hz)
      _ < r * R := mul_lt_mul_of_pos_right hgf hR
      _ = (f y - a) / 4 := by dsimp [r]; field_simp
  let b : ℝ := (a + f y) / 2
  refine ⟨b, ⟨y, hy, ?_⟩, ?_⟩
  · have hh := (abs_lt.mp (hclose y hy)).1
    dsimp [b]
    linarith
  · refine (Metric.diam_mono ?_ (hb.subset (fun _ hz => hz.1))).trans_lt hdiam
    intro z hz
    have hzC : z ∈ C := hz.1
    have hzb : b ≤ g z := hz.2
    exact ⟨hzC, by dsimp [b] at hzb; linarith [(abs_lt.mp (hclose z hzC)).2]⟩

private theorem maximize_smallSlices [CompleteSpace E] {C : Set E}
    (hc : IsClosed C) (hb : Bornology.IsBounded C) (g : E →L[ℝ] ℝ)
    (hg : ∀ n : ℕ, g ∈ smallSlices C (1 / ((n : ℝ) + 1))) :
    ∃ y ∈ dentingPoints C, y ∈ C ∧ ∀ z ∈ C, g z ≤ g y := by
  choose a ha hd using hg
  let S (n : ℕ) := slice C g (a n)
  have hSbd (n : ℕ) : Bornology.IsBounded (S n) := hb.subset (fun _ hz => hz.1)
  have hmax (N : ℕ) : ∃ k ≤ N, ∀ i ≤ N, a i ≤ a k := by
    induction N with
    | zero =>
      exact ⟨0, le_rfl, fun i hi => by rw [Nat.eq_zero_of_le_zero hi]⟩
    | succ N ih =>
      obtain ⟨k, hk, hm⟩ := ih
      rcases le_total (a k) (a (N + 1)) with h | h
      · refine ⟨N + 1, le_rfl, fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · exact le_rfl
        · exact (hm i (Nat.le_of_lt_succ hi)).trans h
      · refine ⟨k, hk.trans (Nat.le_succ _), fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · exact h
        · exact hm i (Nat.le_of_lt_succ hi)
  have hfin (N : ℕ) : (⋂ n ≤ N, S n).Nonempty := by
    obtain ⟨k, -, hk⟩ := hmax N
    obtain ⟨x, hx, hxa⟩ := ha k
    exact ⟨x, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ⟨hx, (hk i hi).trans hxa.le⟩⟩
  have hlim : Tendsto (fun n => Metric.diam (S n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.diam_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨y, hy⟩ :=
    Metric.nonempty_iInter_of_nonempty_biInter (fun n => slice_closed hc g (a n)) hSbd hfin hlim
  have hyS (n : ℕ) : y ∈ S n := mem_iInter.mp hy n
  refine ⟨y, ?_, (hyS 0).1, ?_⟩
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨g, a n, ha n, hyS n, (hd n).trans hn⟩
  · intro z hz
    by_contra! h
    have hzS (n : ℕ) : z ∈ S n := ⟨hz, (hyS n).2.trans h.le⟩
    have hdist (n : ℕ) : dist z y ≤ Metric.diam (S n) :=
      Metric.dist_le_diam_of_mem (hSbd n) (hzS n) (hyS n)
    have hzero : dist z y ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hdist
    exact h.ne (congrArg g (dist_le_zero.mp hzero)).symm

private theorem denting_in_slice [CompleteSpace E] {C : Set E}
    (hc : IsClosed C) (hb : Bornology.IsBounded C) (hn : C.Nonempty) (hv : Convex ℝ C)
    (hd : ∀ A : Set E, A ⊆ C → IsClosed A → A.Nonempty → Dentable A)
    (f : E →L[ℝ] ℝ) {a : ℝ} {x : E} (hx : x ∈ C) (hax : a < f x) :
    ∃ y ∈ dentingPoints C, a < f y := by
  let G (n : ℕ) := smallSlices C (1 / ((n : ℝ) + 1))
  have hG (n : ℕ) : Dense (G n) := by
    apply dense_iff_inter_open.mpr
    intro U hU hUn
    obtain ⟨p, hp⟩ := hUn
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
    obtain ⟨g, b, hg, hne, hdiam⟩ := dense_small_slices hc hb hn hv hd p (ε := 1 / ((n : ℝ) + 1)) hr (by positivity)
    exact ⟨g, hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm])), b, hne, hdiam⟩
  have hGd : Dense (⋂ n, G n) := dense_iInter_of_isOpen_nat (fun n => isOpen_smallSlices hb _) hG
  obtain ⟨R, hR, hRC⟩ := hb.exists_pos_norm_le
  let r : ℝ := (f x - a) / (3 * R)
  have hr : 0 < r := div_pos (sub_pos.mpr hax) (by positivity)
  obtain ⟨g, hg, hgG⟩ := hGd.inter_open_nonempty (Metric.ball f r) Metric.isOpen_ball
    ⟨f, Metric.mem_ball_self hr⟩
  have hgf : ‖g - f‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hg
  obtain ⟨y, hyd, hyC, hymax⟩ := maximize_smallSlices hc hb g (mem_iInter.mp hgG)
  have hclose (z : E) (hz : z ∈ C) : |g z - f z| < (f x - a) / 3 := by
    calc
      |g z - f z| ≤ ‖g - f‖ * R := eval_sub_bound g f (hRC z hz)
      _ < r * R := mul_lt_mul_of_pos_right hgf hR
      _ = (f x - a) / 3 := by dsimp [r]; field_simp
  exact ⟨y, hyd, by linarith [(abs_lt.mp (hclose x hx)).1, (abs_lt.mp (hclose y hyC)).2, hymax x hx]⟩

end OMA.MO309816

open OMA.S_mo_309816 OMA.MO309816

theorem OMA.solution : type_of% @OMA.S_mo_309816.main := by
  intro E _ _ _ C hc hb hn hv hd
  have hsub : dentingPoints C ⊆ C := by
    intro y hy
    obtain ⟨f, a, -, hya, -⟩ := hy 1 zero_lt_one
    exact hya.1
  apply Set.Subset.antisymm _ (closedConvexHull_min hsub hv hc)
  intro x hx
  by_contra h
  obtain ⟨f, a, hf, hax⟩ :=
    geometric_hahn_banach_closed_point convex_closedConvexHull isClosed_closedConvexHull h
  obtain ⟨y, hy, hay⟩ := denting_in_slice hc hb hn hv hd f hx hax
  exact (not_lt_of_ge hay.le) (hf y (subset_closedConvexHull hy))
