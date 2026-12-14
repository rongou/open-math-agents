import OMAStatements.S_mo_429848

open Set Metric Filter
open scoped Topology

namespace OMA.VeroneseCone

open OMA.S_mo_429848

noncomputable section

private theorem small_perturbation_simple_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (closedBall 0 1))
    (hclose : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z - z‖ < (1 : ℝ) / 8) :
    ∃ z ∈ ball (0 : ℂ) (1 / 4), g z = 0 ∧ deriv g z ≠ 0 := by
  have hzero : ∃ z ∈ closedBall (0 : ℂ) 1, g z = 0 := by
    by_contra! hn
    have hinv : DifferentiableOn ℂ (fun z => (g z)⁻¹) (closedBall 0 1) :=
      hg.inv hn
    have hb : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖(g z)⁻¹‖ ≤ 2 := by
      intro z hz
      have hzs := frontier_ball_subset_sphere hz
      have hzn : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hzs
      have h := hclose z (sphere_subset_closedBall hzs)
      have ht := norm_sub_norm_le z (g z)
      rw [norm_sub_rev, hzn] at ht
      have hlow : 1 / 2 ≤ ‖g z‖ := by linarith
      rw [norm_inv, inv_eq_one_div]
      exact (div_le_iff₀ (by linarith)).2 (by linarith)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hinv.diffContOnCl_ball subset_rfl) hb
      (subset_closure (mem_ball_self (by norm_num : (0 : ℝ) < 1)))
    have h0 : ‖g 0‖ < (1 : ℝ) / 8 := by
      simpa using hclose 0 (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))
    have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr
      (hn 0 (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1)))
    rw [norm_inv, inv_eq_one_div] at hmax
    have := (div_le_iff₀ hpos).mp hmax
    linarith
  obtain ⟨z, hz, hgz⟩ := hzero
  have hzn : ‖z‖ < (1 : ℝ) / 8 := by simpa [hgz] using hclose z hz
  have hball : closedBall z (1 / 2) ⊆ closedBall (0 : ℂ) 1 := by
    intro w hw
    rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hw
    have ht := norm_add_le (w - z) z
    rw [sub_add_cancel] at ht
    linarith
  let e : ℂ → ℂ := fun w => g w - w
  have he : DifferentiableOn ℂ e (closedBall z (1 / 2)) :=
    (hg.mono hball).sub differentiableOn_id
  have hcauchy := he.deriv_eq_smul_circleIntegral (by norm_num : (0 : ℝ) < 1 / 2)
  have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c := z) (R := 1 / 2) (C := 1 / 2) (f := fun w => (1 / (w - z) ^ 2) • e w)
    (by norm_num) (by
      intro w hw
      have hdist : ‖w - z‖ = 1 / 2 := by simpa [mem_sphere, dist_eq_norm] using hw
      rw [norm_smul, norm_div, norm_one, norm_pow, hdist]
      have hh := hclose w (hball (sphere_subset_closedBall hw))
      change ‖e w‖ < (1 : ℝ) / 8 at hh
      norm_num
      linarith)
  rw [hcauchy, inv_smul_smul₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])] at hbound
  have hgz' : DifferentiableAt ℂ g z :=
    hg.differentiableAt (mem_of_superset
      (closedBall_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)) hball)
  have hder : deriv e z = deriv g z - 1 := by
    exact (hgz'.hasDerivAt.sub (hasDerivAt_id z)).deriv
  refine ⟨z, ?_, hgz, ?_⟩
  · simpa [mem_ball, dist_zero_right] using (show ‖z‖ < (1 : ℝ) / 4 by linarith)
  · intro heq
    rw [hder, heq, zero_sub, norm_neg, norm_one] at hbound
    norm_num at hbound

private theorem chart_mk {ι : Type*} (c : ι) (v : ι → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Chart c ↔ v c ≠ 0 := by
  constructor
  · rintro ⟨w, hw, he, hne⟩ hc
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' ℂ w v hw hv).mp he
    exact hne (by simpa [hc] using (congrFun hu c).symm)
  · exact fun hc => ⟨v, hv, rfl, hc⟩

private theorem scale_rank {n : ℕ} {A : Mat n} (h : RankOneSym A) (c : ℂ) :
    RankOneSym (c • A) := by
  refine ⟨fun i j => ?_, fun i j k l => ?_⟩
  · change c * A i j = c * A j i
    rw [h.1]
  · change (c * A i k) * (c * A j l) = (c * A i l) * (c * A j k)
    calc
      _ = c ^ 2 * (A i k * A j l) := by ring
      _ = c ^ 2 * (A i l * A j k) := by rw [h.2]
      _ = _ := by ring

private theorem normalized_entry {ι : Type*} (c d : ι) (v : ι → ℂ) (hv : v ≠ 0) :
    normalized c (Projectivization.mk ℂ v hv) d = v d / v c := rfl

private theorem diagLift_pivot {n : ℕ} (k : Fin n) (z : ℂ)
    (w : {i : Fin n // i ≠ k} → ℂ) : diagLift k z w (some (k, k)) = 1 := by
  simp [diagLift, homogeneous]

private theorem diagLift_col {n : ℕ} (k : Fin n) (z : ℂ)
    (w : {i : Fin n // i ≠ k} → ℂ) (i : {i : Fin n // i ≠ k}) :
    diagLift k z w (some (i.val, k)) = w i := by
  simp [diagLift, homogeneous, i.property]

private theorem no_diag_at_vertex {n : ℕ} (p : Y n) :
    p ≠ vertex n ↔ ∃ k : Fin n, p.val ∈ Chart (some (k, k)) := by
  rcases p with ⟨p, v, hv, rfl, hr⟩
  constructor
  · intro hne
    by_contra! hdiag
    have hdiag' (k : Fin n) : entry v k k = 0 :=
      not_ne_iff.mp (fun h => hdiag k ((chart_mk _ _ _).2 h))
    have hall (i j : Fin n) : entry v i j = 0 := by
      have he := hr.2 i j i j
      rw [hdiag', zero_mul, hr.1 j i] at he
      exact (mul_eq_zero.mp he.symm).elim id id
    have hnone : v none ≠ 0 := by
      intro h
      apply hv
      funext d
      cases d with
      | none => exact h
      | some ij => exact hall ij.1 ij.2
    apply hne
    apply Subtype.ext
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨v none, ?_⟩
    funext d
    cases d with
    | none => simp [affineLift, homogeneous]
    | some ij =>
      change v none * 0 = entry v ij.1 ij.2
      rw [mul_zero, hall]
  · rintro ⟨k, hk⟩ he
    rw [he] at hk
    exact (chart_mk _ _ _).1 hk rfl

private theorem diag_chart {n : ℕ} (k : Fin n) (p : Y n) :
    p.val ∈ Chart (some (k, k)) ↔
      ∃! d : ℂ × ({i : Fin n // i ≠ k} → ℂ),
        ∃ hv : diagLift k d.1 d.2 ≠ 0, Projectivization.mk ℂ _ hv = p.val := by
  rcases p with ⟨p, v, hv, rfl, hr⟩
  constructor
  · intro hc
    set r := entry v k k
    have hne : r ≠ 0 := (chart_mk _ _ _).1 hc
    let d : ℂ × ({i : Fin n // i ≠ k} → ℂ) :=
      ⟨v none / r, fun i => entry v i.val k / r⟩
    have hp : diagLift k d.1 d.2 ≠ 0 := fun he => by
      have := congrFun he (some (k, k))
      simp [diagLift_pivot] at this
    have hd : diagLift k d.1 d.2 = r⁻¹ • v := by
      funext c
      cases c with
      | none => simp [diagLift, homogeneous, d, div_eq_mul_inv, mul_comm]
      | some ij =>
        obtain ⟨i, j⟩ := ij
        have hu (i : Fin n) :
            (if h : i = k then 1 else d.2 ⟨i, h⟩) = entry v i k / r := by
          split_ifs with h
          · subst i
            exact (div_self hne).symm
          · rfl
        change (if h : i = k then 1 else d.2 ⟨i, h⟩) *
          (if h : j = k then 1 else d.2 ⟨j, h⟩) = r⁻¹ * entry v i j
        rw [hu, hu, div_mul_div_comm, hr.1 j k, ← hr.2 i k j k]
        change (entry v i j * r) / (r * r) = _
        field_simp
    have he : Projectivization.mk ℂ _ hp = Projectivization.mk ℂ _ hv :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, hd.symm⟩
    refine ⟨d, ⟨hp, he⟩, ?_⟩
    rintro e ⟨hq, hqeq⟩
    have hnorm (c : Coord n) := congrArg (fun p => normalized (some (k, k)) p c)
      (hqeq.trans he.symm)
    apply Prod.ext
    · simpa [normalized_entry, diagLift_pivot, diagLift, homogeneous] using hnorm none
    · funext i
      simpa only [normalized_entry, diagLift_pivot, diagLift_col, div_one] using
        hnorm (some (i.val, k))
  · rintro ⟨d, ⟨hd, he⟩, -⟩
    rw [← he, chart_mk, diagLift_pivot]
    exact one_ne_zero

private theorem rank_closed (n : ℕ) : IsClosed {A : Mat n | RankOneSym A} := by
  rw [show {A : Mat n | RankOneSym A} = (⋂ i, ⋂ j, {A : Mat n | A i j = A j i}) ∩
      (⋂ i, ⋂ j, ⋂ k, ⋂ l, {A : Mat n | A i k * A j l = A i l * A j k}) by
        ext A
        simp [RankOneSym]]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop)
    (by fun_prop)).inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun k => isClosed_iInter fun l => isClosed_eq (by fun_prop) (by fun_prop))

private theorem velocity_rank {n : ℕ} {A : Mat n} (h : Velocity A) : RankOneSym A := by
  obtain ⟨g, hg0, hg', hg⟩ := h
  apply (rank_closed n).mem_of_tendsto hg'.tendsto_slope
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds] with z hz
  simpa [slope, hg0] using scale_rank hz z⁻¹

private theorem velocity_axis {n : ℕ} (a : Fin n) : Velocity (axis a 1) := by
  refine ⟨fun z => z • axis a 1, zero_smul _ _, ?_, ?_⟩
  · simpa using (hasDerivAt_id (0 : ℂ)).smul_const (axis a 1)
  · exact Eventually.of_forall fun z => scale_rank (axisMatrix a 1).property z

private theorem diagonal_sum_not_velocity {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ¬ Velocity (axis a 1 + axis b 1) := by
  intro h
  have hr := (velocity_rank h).2 a b a b
  simp [axis, hab, hab.symm] at hr

private theorem ruling_eq_vertex {n : ℕ} (a : Fin n) (z : ℂ) :
    ruling a z = vertex n ↔ z = 0 := by
  constructor
  · intro h
    have he := congrArg (fun p : Y n => normalized none p.val (some (a, a))) h
    simpa [ruling, vertex, affinePoint, normalized_entry, homogeneous, affineLift, axisMatrix, axis] using he
  · rintro rfl
    have ha : axis a 0 = 0 := by ext i j; simp [axis]
    change affinePoint (axis a 0) _ = affinePoint 0 _
    congr

private theorem isOpen_chart {ι : Type*} (c : ι) : IsOpen (Chart c) := by
  change IsOpen ((Projectivization.mk' ℂ) ⁻¹' Chart c)
  have heval : Continuous (fun v : {v : ι → ℂ // v ≠ 0} => v.val c) :=
    (continuous_apply c).comp continuous_subtype_val
  convert (isClosed_eq heval (continuous_const (y := (0 : ℂ)))).isOpen_compl using 1
  ext v
  exact chart_mk c v.val v.property

private theorem ratio_continuousOn {ι : Type*} (c d : ι) :
    ContinuousOn (ratio c d) (Chart d) := by
  rw [continuousOn_open_iff (isOpen_chart d)]
  intro U hU
  change IsOpen ((Projectivization.mk' ℂ) ⁻¹' (Chart d ∩ ratio c d ⁻¹' U))
  let V := {v : {v : ι → ℂ // v ≠ 0} | v.val d ≠ 0}
  have heval : Continuous (fun v : {v : ι → ℂ // v ≠ 0} => v.val d) :=
    (continuous_apply d).comp continuous_subtype_val
  have hV : IsOpen V := (isClosed_eq heval continuous_const).isOpen_compl
  have hdiv : ContinuousOn (fun v : {v : ι → ℂ // v ≠ 0} => v.val c / v.val d) V :=
    ((continuous_apply c).comp continuous_subtype_val).continuousOn.div
      ((continuous_apply d).comp continuous_subtype_val).continuousOn (fun _ h => h)
  convert hdiv.isOpen_inter_preimage hV hU using 1
  ext v
  exact and_congr (chart_mk d v.val v.property) Iff.rfl

private theorem ruling_continuous {n : ℕ} (a : Fin n) : Continuous (ruling a) := by
  apply Continuous.subtype_mk
  let lift (z : ℂ) : {v : Vec n // v ≠ 0} :=
    affineLift (axis a z)
  have hl : Continuous lift := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro c
    cases c with
    | none => exact continuous_const
    | some ij =>
      change Continuous (fun z : ℂ => if ij.1 = a ∧ ij.2 = a then z else 0)
      split_ifs <;> fun_prop
  exact continuous_coinduced_rng.comp hl

private theorem ruling_chart {n : ℕ} (a : Fin n) (z : ℂ) : (ruling a z).val ∈ Chart none :=
  (chart_mk _ _ _).2 one_ne_zero

private theorem ruling_ratio {n : ℕ} (a : Fin n) (z : ℂ) :
    ratio (some (a, a)) none (ruling a z).val = z := by
  change axis a z a a / 1 = z
  simp [axis]

private theorem normalized_rank {n : ℕ} (p : Y n) :
    RankOneSym (entry (normalized none p.val)) := by
  rcases p with ⟨p, v, hv, rfl, hr⟩
  have h := scale_rank hr (v none)⁻¹
  convert h using 1
  funext i j
  rw [show entry (normalized none (Projectivization.mk ℂ v hv)) i j =
    v (some (i, j)) / v none from rfl]
  simp [entry, div_eq_mul_inv, mul_comm]

private theorem scalar_chart_detects_vertex {n : ℕ} (p : Y n)
    (hc : p.val ∈ Chart none)
    (hzero : entry (normalized none p.val) = 0) : p = vertex n := by
  rcases p with ⟨p, v, hv, rfl, hr⟩
  have hn := (chart_mk _ _ _).1 hc
  apply Subtype.ext
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨v none, ?_⟩
  funext c
  cases c with
  | none => simp [affineLift, homogeneous]
  | some ij =>
    have hh : v (some ij) / v none = 0 := congrFun (congrFun hzero ij.1) ij.2
    have hh' := (div_eq_zero_iff.mp hh).resolve_right hn
    simp [affineLift, homogeneous, hh']

private theorem simple_zero_hits_vertex {n : ℕ} (a : Fin n) (u : C(ℂ, Y n))
    (hu : HolomorphicInScalarChart u)
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, (u z).val ∈ Chart none)
    (hclose : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖ratio (some (a, a)) none (u z).val - z‖ < (1 : ℝ) / 8) :
    ∃ z ∈ closedBall (0 : ℂ) 1, u z = vertex n := by
  let A (z : ℂ) := entry (normalized none (u z).val)
  let g (z : ℂ) := A z a a
  have dg (i j : Fin n) : DifferentiableOn ℂ (fun z => A z i j) (closedBall 0 1) :=
    (hu i j).mono hc
  obtain ⟨z, hz, hgz, hd⟩ := small_perturbation_simple_zero (dg a a) hclose
  change g z = 0 at hgz
  change deriv g z ≠ 0 at hd
  have hzb : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  have hn := closedBall_mem_nhds_of_mem hzb
  have hda (i j : Fin n) := (dg i j).differentiableAt hn
  have hr (w : ℂ) : RankOneSym (A w) := normalized_rank (u w)
  have hminor (i j : Fin n) (w : ℂ) : A w i i * A w j j = A w i j * A w i j := by
    calc
      _ = A w i j * A w j i := (hr w).2 i j i j
      _ = _ := congrArg (A w i j * ·) ((hr w).1 j i)
  have hzdiag (i : Fin n) : A z i i = 0 := by
    have ha : A z a i = 0 := by
      have h := hminor a i z
      change A z a a = 0 at hgz
      rw [hgz, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).elim id id
    have h1 := (hda a a).hasDerivAt.mul (hda i i).hasDerivAt
    have h2 := (hda a i).hasDerivAt.mul (hda a i).hasDerivAt
    have he := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall (hminor a i)))
    change A z a a = 0 at hgz
    rw [hgz, ha] at he
    simp only [zero_mul, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  refine ⟨z, ball_subset_closedBall hzb,
    scalar_chart_detects_vertex _ (hc z (ball_subset_closedBall hzb)) ?_⟩
  change A z = 0
  funext i j
  have hh := hminor i j z
  rw [hzdiag, zero_mul] at hh
  exact (mul_eq_zero.mp hh.symm).elim id id

private theorem ruling_polynomial {n : ℕ} (a : Fin n) : HasPolynomialLift (ruling a) := by
  let P : Coord n → Polynomial ℂ
    | none => 1
    | some (i, j) => if i = a ∧ j = a then Polynomial.X else 0
  refine ⟨P, fun z => ?_⟩
  have hp : (fun c => (P c).eval z) = homogeneous 1 (axis a z) := by
    funext c
    cases c with
    | none => simp [P, homogeneous]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simp only [P, homogeneous, axis]
      split_ifs <;> simp
  refine ⟨fun hz => (affineLift (axis a z)).property (hp.symm.trans hz), ?_⟩
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨1, ?_⟩
  change 1 • homogeneous 1 (axis a z) = _
  rw [one_smul, hp]

private theorem ruling_tube {n : ℕ} (a : Fin n) (f : C(ℂ, Y n))
    (hf : ∀ z, f z = ruling a z) : GraphNeighborhoodObstruction f := by
  let S : Set (ℂ × Y n) := {p | p.2.val ∈ Chart none}
  have hs : IsOpen S := (isOpen_chart none).preimage
    (continuous_subtype_val.comp continuous_snd)
  let err (p : ℂ × Y n) := ratio (some (a, a)) none p.2.val - p.1
  have herr : ContinuousOn err S := by
    exact ((ratio_continuousOn _ _).comp
      (continuous_subtype_val.comp continuous_snd).continuousOn (fun _ hp => hp)).sub
        continuous_fst.continuousOn
  let U := S ∩ err ⁻¹' ball 0 (1 / 8)
  have hU : IsOpen U := herr.isOpen_inter_preimage hs isOpen_ball
  refine ⟨U, hU, ?_, ?_⟩
  · intro z _
    change (z, f z) ∈ U
    rw [hf]
    refine ⟨ruling_chart a z, ?_⟩
    change ratio (some (a, a)) none (ruling a z).val - z ∈ ball 0 (1 / 8)
    rw [ruling_ratio, sub_self]
    exact mem_ball_self (by norm_num)
  · intro g hg hm
    exact simple_zero_hits_vertex a g hg (fun z h => (hm h).1) (fun z h => by
      have hz := (hm h).2
      change err (z, g z) ∈ ball 0 (1 / 8) at hz
      rwa [mem_ball, dist_zero_right] at hz)

private theorem no_moving_graphs {n : ℕ} (a : Fin n) :
    ∃ f : C(ℂ, Y n), (∀ z, f z = ruling a z) ∧ HasPolynomialLift f ∧
      GraphNeighborhoodObstruction f ∧
      ¬ ∃ u : ℕ → C(ℂ, Y n), (∀ m, HolomorphicInScalarChart (u m)) ∧
        (∀ m z, u m z ≠ vertex n) ∧ Tendsto u atTop (𝓝 f) := by
  let f : C(ℂ, Y n) := ⟨ruling a, ruling_continuous a⟩
  have htube := ruling_tube a f (fun _ => rfl)
  refine ⟨f, fun _ => rfl, ruling_polynomial a, htube, ?_⟩
  rintro ⟨u, hu, hav, hlim⟩
  obtain ⟨U, hU, hf, hhit⟩ := htube
  let G (g : C(ℂ, Y n)) : C(ℂ, ℂ × Y n) := (ContinuousMap.id ℂ).prodMk g
  have hG : Continuous G := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(ℂ, Y n) × ℂ => (p.2, p.1 p.2))
    exact continuous_snd.prodMk continuous_eval
  have hev : ∀ᶠ m in atTop, MapsTo (G (u m)) (closedBall 0 1) U :=
    (hG.tendsto f).comp hlim
      (ContinuousMap.eventually_mapsTo (isCompact_closedBall 0 1) hU hf)
  obtain ⟨m, hm⟩ := hev.exists
  obtain ⟨z, _, hz⟩ := hhit (u m) (hu m) hm
  exact hav m z hz

private theorem chart_exists {ι : Type*} (p : CoordProj ι) : ∃ i, p ∈ Chart i := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact ⟨i, (chart_mk i v hv).2 hi⟩

private theorem normalized_scale {ι : Type*} (i : ι) (v : ι → ℂ) (hv : v ≠ 0) :
    normalized i (Projectivization.mk ℂ v hv) = (v i)⁻¹ • v := by
  funext c
  change v c / v i = (v i)⁻¹ * v c
  rw [div_eq_mul_inv, mul_comm]

private theorem normalized_pivot {ι : Type*} {i : ι} {p : CoordProj ι}
    (h : p ∈ Chart i) : normalized i p i = 1 := by
  obtain ⟨v, hv, rfl, hi⟩ := h
  exact div_self hi

private theorem pair_smul_right {n : ℕ} (l w : Covector n) (c : ℂ) :
    pairing l (c • w) = c * pairing l w := by
  simp only [pairing, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  congr 1
  funext i
  ring

private theorem segre_smul {n : ℕ} (s t c : ℂ) (v : Vec n) :
    segre s t (c • v) = c • segre s t v := by
  funext i
  simp only [segre, Pi.smul_apply, smul_eq_mul]
  ring

private theorem chowEval_smul {n d : ℕ} (v : ChowIndex n d → ℂ)
    (l r : Covector n) (c : ℂ) :
    chowEval (c • v) l r = c * chowEval v l r := by
  simp only [chowEval, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

private def adjust {n : ℕ} (i : SegreCoord n) (w l : Covector n) : Covector n :=
  fun j => l j - if j = i then pairing l w else 0

private theorem pairing_adjust {n : ℕ} (i : SegreCoord n) (w l v : Covector n) :
    pairing (adjust i w l) v = pairing l v - pairing l w * v i := by
  classical
  simp only [pairing, adjust, sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ j : SegreCoord n,
    (if j = i then ∑ k, l k * w k else 0) * v j) = (∑ k, l k * w k) * v i by
      rw [Finset.sum_eq_single i] <;> simp_all]

private theorem adjust_eq {n : ℕ} (i : SegreCoord n) (w l : Covector n)
    (h : pairing l w = 0) : adjust i w l = l := by
  funext j
  simp [adjust, h]

private theorem incidence_iff_adjusted {n d : ℕ}
    (F : ChowCoords n d) (z : ℂ) (p : Y n) :
    Incident F z p ↔
      ∀ i : Coord n, p.val ∈ Chart i → ∀ j : ChowIndex n d, F ∈ Chart j →
        ∀ l r : Covector n, let w := segre 1 z (normalized i p.val)
          chowEval (normalized j F) (adjust (0, i) w l) (adjust (0, i) w r) = 0 := by
  constructor
  · intro h i hi j hj l r
    have hw : segre 1 z (normalized i p.val) (0, i) = 1 := by
      simp [segre, normalized_pivot hi]
    apply h i hi j hj
    · rw [pairing_adjust, hw, mul_one, sub_self]
    · rw [pairing_adjust, hw, mul_one, sub_self]
  · intro h i hi j hj l r w hl hr
    dsimp only [w] at hl hr
    simpa only [adjust_eq _ _ _ hl, adjust_eq _ _ _ hr] using h i hi j hj l r

private theorem continuousOn_incidenceTest {n d : ℕ} (i : Coord n) (j : ChowIndex n d)
    (l r : Covector n) :
    ContinuousOn (fun q : ChowCoords n d × (ℂ × Y n) =>
      let w := segre 1 q.2.1 (normalized i q.2.2.val)
      chowEval (normalized j q.1) (adjust (0, i) w l) (adjust (0, i) w r))
      {q | q.2.2.val ∈ Chart i ∧ q.1 ∈ Chart j} := by
  let D : Set (ChowCoords n d × (ℂ × Y n)) :=
    {q | q.2.2.val ∈ Chart i ∧ q.1 ∈ Chart j}
  have hp (c : Coord n) :
      ContinuousOn (fun q : ChowCoords n d × (ℂ × Y n) => normalized i q.2.2.val c) D :=
    (ratio_continuousOn c i).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousOn
      (fun _ h => h.1)
  have hF (c : ChowIndex n d) :
      ContinuousOn (fun q : ChowCoords n d × (ℂ × Y n) => normalized j q.1 c) D :=
    (ratio_continuousOn c j).comp continuous_fst.continuousOn (fun _ h => h.2)
  have hw (c : SegreCoord n) :
      ContinuousOn (fun q : ChowCoords n d × (ℂ × Y n) =>
        segre 1 q.2.1 (normalized i q.2.2.val) c) D := by
    unfold segre
    split_ifs <;> fun_prop
  have ha (a : Covector n) (c : SegreCoord n) :
      ContinuousOn (fun q : ChowCoords n d × (ℂ × Y n) =>
        adjust (0, i) (segre 1 q.2.1 (normalized i q.2.2.val)) a c) D := by
    unfold adjust pairing
    split_ifs <;> fun_prop
  unfold chowEval
  exact continuousOn_finsetSum _ fun e _ =>
    ((hF e).mul (continuousOn_finsetProd _ fun k _ => (ha l k).pow _)).mul
      (continuousOn_finsetProd _ fun k _ => (ha r k).pow _)

private theorem closed_incidence {n d : ℕ} :
    IsClosed {q : ChowCoords n d × (ℂ × Y n) | Incident q.1 q.2.1 q.2.2} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  change ¬ Incident q.1 q.2.1 q.2.2 at hq
  rw [incidence_iff_adjusted] at hq
  push Not at hq
  obtain ⟨i, hi, j, hj, l, r, hn⟩ := hq
  let D : Set (ChowCoords n d × (ℂ × Y n)) :=
    {q | q.2.2.val ∈ Chart i ∧ q.1 ∈ Chart j}
  let test (q : ChowCoords n d × (ℂ × Y n)) :=
    let w := segre 1 q.2.1 (normalized i q.2.2.val)
    chowEval (normalized j q.1) (adjust (0, i) w l) (adjust (0, i) w r)
  have hD : IsOpen D :=
    ((isOpen_chart i).preimage (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))).inter ((isOpen_chart j).preimage continuous_fst)
  have hopen : IsOpen (D ∩ test ⁻¹' ({0} : Set ℂ)ᶜ) :=
    (continuousOn_incidenceTest i j l r).isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
  apply mem_of_superset (hopen.mem_nhds (show q ∈ D ∩ test ⁻¹' ({0} : Set ℂ)ᶜ from
    ⟨⟨hi, hj⟩, hn⟩))
  rintro x ⟨⟨hxi, hxj⟩, hx⟩ hinc
  exact hx ((incidence_iff_adjusted _ _ _).1 hinc i hxi j hxj l r)

private theorem graph_incident {n d : ℕ} {F : ChowCoords n d} {S : Set (Covector n)}
    {g : C(ℂ, Y n)} (hF : IsChowForm F S) (hg : IsGraphSupport S g) (z : ℂ) :
    Incident F z (g z) := by
  obtain ⟨v, hv, hF, hmeet⟩ := hF
  obtain ⟨u, hu, c, hu', hc, hS⟩ := hg z
  intro i hi j hj l r w hl hr
  dsimp only [w] at hl hr
  rw [← hF, normalized_scale, chowEval_smul]
  have hni : u i ≠ 0 := (chart_mk _ _ _).1 (hu' ▸ hi)
  have hp (a : Covector n) (ha : pairing a (segre 1 z (normalized i (g z).val)) = 0) :
      pairing a (c • segre 1 z u) = 0 := by
    rw [← hu', normalized_scale, segre_smul, pair_smul_right] at ha
    rw [pair_smul_right, (mul_eq_zero.mp ha).resolve_left (inv_ne_zero hni), mul_zero]
  rw [(hmeet _ _).2 ⟨_, hS, hp l hl, hp r hr⟩, mul_zero]


private def coordForm {n : ℕ} (i : SegreCoord n) : Covector n :=
  fun j => if j = i then 1 else 0

private theorem pairing_coordForm {n : ℕ} (i : SegreCoord n) (w : Covector n) :
    pairing (coordForm i) w = w i := by
  classical
  unfold pairing
  rw [Finset.sum_eq_single i] <;> simp_all [coordForm]

private theorem pairing_sub_left {n : ℕ} (l r w : Covector n) :
    pairing (l - r) w = pairing l w - pairing r w := by
  simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem pairing_smul_left {n : ℕ} (l w : Covector n) (c : ℂ) :
    pairing (c • l) w = c * pairing l w := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem ruling_separation {n : ℕ} (a : Fin n) (z : ℂ) (p : Y n)
    (u : Vec n) (hu : u ≠ 0) (he : Projectivization.mk ℂ u hu = p.val)
    (hp : p ≠ ruling a z) :
    ∃ D : Covector n, pairing D (segre 1 z u) ≠ 0 ∧
      ∀ w ∈ rulingGraph a, pairing D w = 0 := by
  let c : Coord n := some (a, a)
  by_cases h : ∃ j : Coord n, j ≠ none ∧ j ≠ c ∧ u j ≠ 0
  · obtain ⟨j, hj, hjc, hju⟩ := h
    refine ⟨coordForm (0, j), ?_, ?_⟩
    · simpa [pairing_coordForm, segre] using hju
    · rintro w ⟨s, t, -, rfl⟩
      cases j with
      | none => exact (hj rfl).elim
      | some ij =>
        obtain ⟨i, j⟩ := ij
        have hn : ¬ (i = a ∧ j = a) := by
          rintro ⟨rfl, rfl⟩
          exact hjc rfl
        simp [pairing_coordForm, segre, homogeneous, axis, hn]
  · push Not at h
    refine ⟨coordForm (0, c) - coordForm (1, none), ?_, ?_⟩
    · rw [pairing_sub_left, pairing_coordForm, pairing_coordForm]
      simp only [segre, ite_true, one_mul]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ite_false, ne_eq]
      intro hz
      have hc : u c = z * u none := sub_eq_zero.mp hz
      apply hp
      apply Subtype.ext
      rw [← he]
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      refine ⟨u none, ?_⟩
      funext j
      cases j with
      | none => simp [affineLift, homogeneous]
      | some ij =>
        obtain ⟨i, j⟩ := ij
        change u none * axis a z i j = u (some (i, j))
        by_cases hj : i = a ∧ j = a
        · obtain ⟨rfl, rfl⟩ := hj
          simpa [axis, c, mul_comm] using hc.symm
        · have hn : (some (i, j) : Coord n) ≠ c := by simpa [c] using hj
          simp [axis, hj, h _ (by simp) hn]
    · rintro w ⟨s, t, -, rfl⟩
      rw [pairing_sub_left, pairing_coordForm, pairing_coordForm]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [segre, homogeneous, c, axis, h10, mul_comm]

private theorem ruling_incident_only {n d : ℕ} (a : Fin n) (F : ChowCoords n d)
    (hF : IsChowForm F (rulingGraph a)) {z : ℂ} {p : Y n}
    (hi : Incident F z p) : p = ruling a z := by
  by_contra hne
  obtain ⟨i, u, hu, he, hui⟩ := chart_exists p.val
  obtain ⟨j, hj⟩ := chart_exists F
  obtain ⟨v, hv, hFe, hmeet⟩ := hF
  have hvj : v j ≠ 0 := (chart_mk _ _ _).1 (hFe ▸ hj)
  obtain ⟨D, hD, hD0⟩ := ruling_separation a z p u hu he hne
  let w := segre 1 z u
  let shift (L : Covector n) := L - (pairing L w / pairing D w) • D
  let l : Covector n := shift (coordForm (0, none))
  let r : Covector n := shift (coordForm (1, some (a, a)))
  have hshift (L : Covector n) : pairing (shift L) w = 0 := by
    dsimp only [shift]
    rw [pairing_sub_left, pairing_smul_left, div_mul_cancel₀ _ hD, sub_self]
  have hthrough (L : Covector n) :
      pairing (shift L) (segre 1 z (normalized i p.val)) = 0 := by
    rw [← he, normalized_scale, segre_smul, pair_smul_right, hshift, mul_zero]
  have hvanish := hi i ⟨u, hu, he, hui⟩ j hj l r (hthrough _) (hthrough _)
  rw [← hFe, normalized_scale, chowEval_smul] at hvanish
  obtain ⟨x, hx, hl, hr⟩ := (hmeet l r).1
    ((mul_eq_zero.mp hvanish).resolve_left (inv_ne_zero hvj))
  have hshiftx (L : Covector n) : pairing (shift L) x = pairing L x := by
    dsimp only [shift]
    rw [pairing_sub_left, pairing_smul_left, hD0 x hx, mul_zero, sub_zero]
  change pairing (shift _) x = 0 at hl hr
  rw [hshiftx, pairing_coordForm] at hl hr
  obtain ⟨s, t, hst, rfl⟩ := hx
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [segre, homogeneous] at hl
  simp [segre, homogeneous, axis, h10] at hr
  exact hst.elim (fun hs => hs hl) (fun ht => ht hr)

private theorem compact_target (n : ℕ) : IsCompact (univ : Set (Y n)) := by
  let K : Set (Vec n) := sphere 0 1 ∩ {v | ConeVector v}
  have he : Continuous (entry : Vec n → Mat n) := by
    unfold entry
    exact continuous_pi fun i => continuous_pi fun j => continuous_apply _
  have hK : IsCompact K :=
    (isCompact_sphere (0 : Vec n) 1).of_isClosed_subset
      (isClosed_sphere.inter ((rank_closed n).preimage he)) inter_subset_left
  let mk (v : K) : Y n := by
    have hv : v.val ≠ 0 := by
      have h : ‖v.val‖ = 1 := by simpa [mem_sphere, dist_zero_right] using v.property.1
      exact norm_ne_zero_iff.mp (h ▸ one_ne_zero)
    exact ⟨Projectivization.mk ℂ v.val hv, ⟨v.val, hv, rfl, v.property.2⟩⟩
  have hm : Continuous mk := by
    apply Continuous.subtype_mk
    exact continuous_coinduced_rng.comp (continuous_subtype_val.subtype_mk _)
  have hsurj : Function.Surjective mk := by
    intro p
    obtain ⟨v, hv, hproj, hr⟩ := p.property
    let c : ℂ := (‖v‖ : ℂ)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hv)
    have hn : ‖c • v‖ = 1 := by
      rw [norm_smul]
      simp [c, Complex.norm_real, hv]
    have hcone : ConeVector (c • v) := scale_rank hr c
    let u : K := ⟨c • v, ⟨by simpa [mem_sphere, dist_zero_right] using hn, hcone⟩⟩
    refine ⟨u, Subtype.ext (?_ : (mk u).val = p.val)⟩
    rw [← hproj]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      ⟨c, rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [← hsurj.range_eq]
  exact isCompact_range hm

private theorem supports_eventually_in_tube {n d : ℕ} (a : Fin n)
    {F : ChowCoords n d} (hF : IsChowForm F (rulingGraph a))
    {U : Set (ℂ × Y n)} (hU : IsOpen U)
    (hr : MapsTo (fun z => (z, ruling a z)) (closedBall 0 1) U) :
    ∀ᶠ G in 𝓝 F, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, Incident G z p → (z, p) ∈ U := by
  let K : Set (ℂ × Y n) := (closedBall 0 1 ×ˢ univ) ∩ Uᶜ
  let W : Set (ChowCoords n d × (ℂ × Y n)) :=
    {q | Incident q.1 q.2.1 q.2.2}ᶜ
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod (compact_target n)).of_isClosed_subset
    (isClosed_closedBall.prod isClosed_univ |>.inter hU.isClosed_compl) inter_subset_left
  have hW : IsOpen W := closed_incidence.isOpen_compl
  have hsub : {F} ×ˢ K ⊆ W := by
    rintro ⟨G, z, p⟩ ⟨hG, ⟨⟨hz, -⟩, hbad⟩⟩ hi
    have : G = F := hG
    subst G
    apply hbad
    change (z, p) ∈ U
    have heq : p = ruling a z := ruling_incident_only a F hF hi
    rw [heq]
    exact hr hz
  have hw : W ∈ 𝓝ˢ ({F} ×ˢ K) := hW.mem_nhdsSet.mpr hsub
  rw [isCompact_singleton.nhdsSet_prod_eq hK, nhdsSet_singleton] at hw
  obtain ⟨V, hV, T, hT, hVT⟩ := mem_prod_iff.1 hw
  filter_upwards [hV] with G hG z hz p hi
  by_contra hbad
  have hzp : (z, p) ∈ K := ⟨⟨hz, mem_univ _⟩, hbad⟩
  have hmem : (G, z, p) ∈ V ×ˢ T := ⟨hG, subset_of_mem_nhdsSet hT hzp⟩
  exact hVT hmem hi

private theorem no_moving_chow_graphs {n : ℕ} (a : Fin n) : NoMovingChowGraphs a := by
  intro d F hF
  rintro ⟨Fseq, g, S, hg, ht⟩
  let f : C(ℂ, Y n) := ⟨ruling a, ruling_continuous a⟩
  obtain ⟨U, hU, hf, hhit⟩ := ruling_tube a f (fun _ => rfl)
  have hev : ∀ᶠ m in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p,
      Incident (Fseq m) z p → (z, p) ∈ U :=
    ht (supports_eventually_in_tube a hF hU hf)
  obtain ⟨m, hm⟩ := hev.exists
  obtain ⟨z, _, hz⟩ := hhit (g m) (hg m).2.2.1
    (fun z hz => hm z hz (g m z) (graph_incident (hg m).1 (hg m).2.1 z))
  exact (hg m).2.2.2 z hz

private theorem no_scalar_retract {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ¬ ScalarChartRetract (n := n) := by
  rintro ⟨R, hR, hmaps, hfix⟩
  have hR0 : R 0 = 0 := hfix.self_of_nhds ⟨by simp, by simp⟩
  let L := fderiv ℂ R 0
  have hDL : HasFDerivAt R L 0 := hR.hasFDerivAt
  have hvel (A : Mat n) : Velocity (L A) := by
    have hline : HasDerivAt (fun z : ℂ => z • A) A 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const A
    have hcompose := (show HasFDerivAt R L ((fun z : ℂ => z • A) 0) by
      simpa using hDL).comp_hasDerivAt 0 hline
    refine ⟨fun z => R (z • A), by simpa using hR0, hcompose, ?_⟩
    have hcont : Tendsto (fun z : ℂ => z • A) (𝓝 0) (𝓝 0) := by
      have ht := hline.continuousAt.tendsto
      simpa only [zero_smul] using ht
    exact hcont hmaps
  have hfixaxis (i : Fin n) : L (axis i 1) = axis i 1 := by
    obtain ⟨g, hg0, hdg, hrg⟩ := velocity_axis i
    have hd : HasDerivAt (R ∘ g) (L (axis i 1)) 0 :=
      (show HasFDerivAt R L (g 0) by rwa [hg0]).comp_hasDerivAt 0 hdg
    have hcont : Tendsto g (𝓝 0) (𝓝 0) := hg0 ▸ hdg.continuousAt
    have he : R ∘ g =ᶠ[𝓝 0] g := by
      filter_upwards [hcont hfix, hrg] with z hf hr using hf hr
    exact hd.unique (hdg.congr_of_eventuallyEq he)
  apply diagonal_sum_not_velocity hab
  simpa [L.map_add, hfixaxis] using hvel (axis a 1 + axis b 1)

private theorem diag_dimension {n : ℕ} (k : Fin n) :
    Module.finrank ℂ (ℂ × ({i : Fin n // i ≠ k} → ℂ)) = n := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi]
  have hn := k.isLt
  simp
  omega


private theorem diag_lift_rank {n : ℕ} (k : Fin n) (s : ℂ)
    (u : {i : Fin n // i ≠ k} → ℂ) :
    ConeVector (diagLift k s u) := by
  let v (i : Fin n) := if h : i = k then 1 else u ⟨i, h⟩
  change RankOneSym (fun i j => v i * v j)
  constructor
  · intro i j
    ring
  · intro i j k l
    ring

private theorem differentiable_entry {n : ℕ} : Differentiable ℂ (entry : Vec n → Mat n) := by
  unfold entry
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  exact differentiable_apply _

private theorem differentiable_affine {n : ℕ} :
    Differentiable ℂ (homogeneous 1 : Mat n → Vec n) := by
  apply differentiable_pi.mpr
  intro i
  cases i with
  | none => exact differentiable_const 1
  | some ij =>
    change Differentiable ℂ (fun A : Mat n => A ij.1 ij.2)
    have hrow : Differentiable ℂ (fun A : Mat n => A ij.1) := differentiable_apply _
    have hcol : Differentiable ℂ (fun u : Fin n → ℂ => u ij.2) := differentiable_apply _
    exact hcol.comp hrow

private theorem smooth_of_diag {n : ℕ} {p : Y n} (k : Fin n)
    (hp : p.val ∈ Chart (some (k, k))) : AnalyticallySmoothAt p := by
  let R (v : Vec n) := diagLift k (v none) (fun i => entry v i.val k)
  refine ⟨some (k, k), hp, R, univ, isOpen_univ, mem_univ _, ?_,
    Eventually.of_forall fun v => ⟨diag_lift_rank _ _ _, diagLift_pivot _ _ _⟩, ?_⟩
  · apply Differentiable.differentiableOn
    apply differentiable_pi.mpr
    intro i
    cases i with
    | none => exact differentiable_apply none
    | some ij =>
      dsimp [R, diagLift, homogeneous]
      have hd (j : Fin n) : Differentiable ℂ
          (fun v : Vec n => if _ : j = k then 1 else entry v j k) := by
        split_ifs
        · exact differentiable_const 1
        · exact differentiable_apply _
      exact (hd ij.1).mul (hd ij.2)
  · exact Eventually.of_forall fun v ⟨hr, hv⟩ => by
      funext c
      cases c with
      | none => rfl
      | some ij =>
        obtain ⟨i, j⟩ := ij
        have hcol (l : Fin n) :
            (if _ : l = k then 1 else entry v l k) = entry v l k := by
          split_ifs with he
          · subst l
            exact hv.symm
          · rfl
        change (if _ : i = k then 1 else entry v i k) *
          (if _ : j = k then 1 else entry v j k) = entry v i j
        rw [hcol, hcol, hr.1 j k, ← hr.2 i k j k]
        change entry v i j * v (some (k, k)) = entry v i j
        rw [hv, mul_one]

private theorem scalar_retract_of_smooth_vertex {n : ℕ}
    (hs : AnalyticallySmoothAt (vertex n)) : ScalarChartRetract (n := n) := by
  obtain ⟨i, hi, R, U, hU, hu, hd, him, hfix⟩ := hs
  have hi0 : i = none := by
    cases i with
    | none => rfl
    | some ij => exact ((chart_mk _ _ _).1 hi rfl).elim
  subst i
  have hnorm : normalized none (vertex n).val = homogeneous 1 0 := by
    funext c
    change homogeneous 1 (0 : Mat n) c / 1 = _
    exact div_one _
  rw [hnorm] at hu him hfix
  have hdiff : DifferentiableAt ℂ R (homogeneous 1 (0 : Mat n)) :=
    hd.differentiableAt (hU.mem_nhds hu)
  have hlim : Tendsto (homogeneous 1 : Mat n → Vec n) (𝓝 0) (𝓝 (homogeneous 1 0)) :=
    differentiable_affine.continuous.continuousAt
  have him' : ∀ᶠ A in 𝓝 (0 : Mat n), ConeVector (R (homogeneous 1 A)) ∧
      R (homogeneous 1 A) none = 1 := hlim him
  refine ⟨fun A => entry (R (homogeneous 1 A)),
    differentiable_entry.differentiableAt.comp 0 (hdiff.comp 0 differentiable_affine.differentiableAt),
    him'.mono fun _ h => h.1, ?_⟩
  filter_upwards [hlim hfix] with A h hA
  exact congrArg (entry : Vec n → Mat n) (h ⟨hA, rfl⟩)

private theorem singular_locus {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    singularLocus n = {vertex n} := by
  ext p
  by_cases hp : p = vertex n
  · subst p
    exact iff_of_true (fun h => no_scalar_retract hab (scalar_retract_of_smooth_vertex h)) rfl
  · obtain ⟨k, hk⟩ := (no_diag_at_vertex p).1 hp
    exact iff_of_false (not_not_intro (smooth_of_diag k hk)) hp


private theorem vertex_in_closure {n : ℕ} (a : Fin n) :
    vertex n ∈ closure ({vertex n} : Set (Y n))ᶜ := by
  have h0 : ruling a 0 = vertex n := (ruling_eq_vertex a 0).2 rfl
  have ht : Tendsto (ruling a) (𝓝[≠] (0 : ℂ)) (𝓝 (vertex n)) := by
    rw [← h0]
    exact (ruling_continuous a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact subset_closure (fun he => hz ((ruling_eq_vertex a z).1 he))

private theorem polynomial_lift_holomorphic {n : ℕ} (f : ℂ → Y n)
    (hf : HasPolynomialLift f) : HolomorphicInScalarChart f := by
  obtain ⟨P, hP⟩ := hf
  intro i j
  have hratio (z : ℂ) : ratio (some (i, j)) none (f z).val =
      (P (some (i, j))).eval z / (P none).eval z := by
    obtain ⟨hv, he⟩ := hP z
    rw [← he]
    rfl
  simp only [hratio]
  apply DifferentiableOn.div
  · exact (P (some (i, j))).differentiable.differentiableOn
  · exact (P none).differentiable.differentiableOn
  · intro z hz
    obtain ⟨hv, he⟩ := hP z
    exact (chart_mk _ _ hv).1 (he ▸ hz)

private theorem target_parametrization {n : ℕ} (p : Y n) :
    ∃ (s : ℂ) (w : Fin n → ℂ) (hv : homogeneous s (fun i j => w i * w j) ≠ 0),
      Projectivization.mk ℂ _ hv = p.val := by
  by_cases hp : p = vertex n
  · subst p
    refine ⟨1, 0, ?_, ?_⟩
    · intro hz
      exact one_ne_zero (congrFun hz none)
    · apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      refine ⟨1, ?_⟩
      rw [one_smul]
      change homogeneous 1 (0 : Mat n) =
        homogeneous 1 (fun i j => (0 : Fin n → ℂ) i * (0 : Fin n → ℂ) j)
      congr 1
      funext i j
      simp
  · obtain ⟨k, hk⟩ := (no_diag_at_vertex p).1 hp
    obtain ⟨d, ⟨hv, he⟩, -⟩ := (diag_chart k p).1 hk
    exact ⟨d.1, (fun i => if h : i = k then 1 else d.2 ⟨i, h⟩), hv, he⟩

private theorem ruling_graph_support {n : ℕ} (a : Fin n) (f : C(ℂ, Y n))
    (hf : ∀ z, f z = ruling a z) : IsGraphSupport (rulingGraph a) f := by
  intro z
  refine ⟨homogeneous 1 (axis a z), (affineLift (axis a z)).property, 1, ?_,
    one_ne_zero, ?_⟩
  · rw [hf]
    rfl
  · rw [one_smul]
    exact ⟨1, z, Or.inl one_ne_zero, rfl⟩


end
end OMA.VeroneseCone

open OMA.S_mo_429848 OMA.VeroneseCone in
theorem OMA.solution : type_of% @OMA.S_mo_429848.main := by
  intro n hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [a, b] at this
  have hsing := singular_locus hab
  refine ⟨a, target_parametrization, no_diag_at_vertex, diag_chart, diag_dimension, hsing,
    hsing ▸ vertex_in_closure a, polynomial_lift_holomorphic,
    fun _ => closed_incidence, fun _ _ hF _ hU hmap => supports_eventually_in_tube a hF hU hmap,
    no_moving_chow_graphs a, ?_⟩
  obtain ⟨f, hf, hp, ht, hn⟩ := no_moving_graphs a
  rw [hsing]
  refine ⟨f, hf, hp, polynomial_lift_holomorphic f hp, ?_, ruling_graph_support a f hf,
    ?_, ht, hn⟩
  · ext z
    change f z = vertex n ↔ z = 0
    rw [hf, ruling_eq_vertex]
  · intro d F hF z p
    constructor
    · intro h
      rw [hf]
      exact ruling_incident_only a F hF h
    · rintro rfl
      exact graph_incident hF (ruling_graph_support a f hf) z
