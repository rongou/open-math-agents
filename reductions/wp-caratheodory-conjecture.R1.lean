import OMAStatements.S_wp_caratheodory_conjecture

-- Reduction wp-caratheodory-conjecture.R1 of wp-caratheodory-conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Caratheodory Conjecture on Umbilical Points of Closed Convex `C²` Surfaces in `ℝ³`:
Frontier Topology, Rigid-Motion Equivariance, Antipodal Pairing, and Symmetry Split

Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

This reduction proves unconditional topological, differential-geometric, and Euclidean-symmetry
theorems for `OMA.S_wp_caratheodory_conjecture`, normalizes arbitrary compact convex bodies `K`
with nonempty interior so that `0 ∈ interior K`, and splits into origin-symmetric vs asymmetric
convex bodies:

1. **Chart basepoint and boundary topology (`chartPoint_zero`, `isCompact_frontier_of_isCompact`,
   `exists_ray_frontier_pos`, `exists_two_frontier_points`)**:
   `chartPoint p Φ h 0 = p` whenever `h 0 = 0`, `frontier K` is compact whenever `K` is compact,
   and every compact `K ⊆ ℝ³` with `(interior K).Nonempty` contains at least two distinct boundary
   points (constructed via opposite unit rays exiting `K`).
2. **Translation and orthogonal linear-isometry equivariance (`graphChart_addLeft_iff`,
   `isUmbilic_addLeft_iff`, `graphChart_linearIsometry`, `isUmbilic_linearIsometry_iff`)**:
   translations `y ↦ v + y` and linear isometries `Ψ : ℝ³ ≃ₗᵢ[ℝ] ℝ³` preserve `frontier`,
   `interior`, `GraphChart`, and `IsUmbilic`, allowing translation normalization to `0 ∈ interior K`.
3. **Antipodal umbilical pairing (`antipodal_umbilic_of_symmetric`)**:
   for any origin-symmetric body `K` with `0 ∈ interior K`, central inversion `x ↦ -x` pairs every
   umbilical point `p ∈ frontier K` with a distinct antipodal umbilical point `-p ∈ frontier K`.
4. **2-way symmetry split (`0 ∈ interior K`)**:
   - `H1`: origin-symmetric compact convex bodies (`∀ x ∈ K, -x ∈ K`).
   - `H2`: origin-asymmetric compact convex bodies (`∃ x ∈ K, -x ∉ K`).
-/

namespace OMA.R_wp_caratheodory_conjecture_R1

open OMA.S_wp_caratheodory_conjecture
open scoped Classical

private lemma chartPoint_zero (p : EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh0 : h 0 = 0) :
    chartPoint p Φ h 0 = p := by
  unfold chartPoint
  simp [hh0]

private lemma isCompact_frontier_of_isCompact {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) : IsCompact (frontier K) := by
  have hsub : frontier K ⊆ K := by
    rw [frontier, hK.isClosed.closure_eq]
    exact Set.sdiff_subset
  exact hK.of_isClosed_subset isClosed_frontier hsub

private lemma exists_ray_frontier_pos {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) {x₀ v : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ interior K) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ frontier K := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let T : ℝ := (|M| + ‖x₀‖ + 1) / ‖v‖
  have hT_pos : 0 < T := by positivity
  have hTV_notMem : x₀ + T • v ∉ K := by
    intro hmem
    have hle : ‖x₀ + T • v‖ ≤ M := hM (x₀ + T • v) hmem
    have hnorm_Tv : ‖T • v‖ = |M| + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT_pos]
      exact div_mul_cancel₀ (|M| + ‖x₀‖ + 1) (ne_of_gt hv_pos)
    have htri : ‖T • v‖ ≤ ‖x₀ + T • v‖ + ‖x₀‖ := by
      calc
        ‖T • v‖ = ‖(x₀ + T • v) + (-x₀)‖ := by abel_nf
        _ ≤ ‖x₀ + T • v‖ + ‖-x₀‖ := norm_add_le _ _
        _ = ‖x₀ + T • v‖ + ‖x₀‖ := by rw [norm_neg]
    have habs : M ≤ |M| := le_abs_self M
    linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => x₀ + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let A : Set ℝ := Set.Icc 0 T ∩ γ ⁻¹' K
  have hA_closed : IsClosed A := isClosed_Icc.inter (hK.isClosed.preimage hγ_cont)
  have h0_mem : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_refl 0, le_of_lt hT_pos⟩, ?_⟩
    simpa [γ] using interior_subset hx₀
  have hA_bdd : BddAbove A := ⟨T, fun t ht => ht.1.2⟩
  let tstar : ℝ := sSup A
  have ht_mem : tstar ∈ A := hA_closed.csSup_mem ⟨0, h0_mem⟩ hA_bdd
  have ht_lt_T : tstar < T := by
    refine lt_of_le_of_ne ht_mem.1.2 fun heq => ?_
    apply hTV_notMem
    have hK_mem : γ tstar ∈ K := ht_mem.2
    rwa [heq] at hK_mem
  have h_not_int : γ tstar ∉ interior K := by
    intro hint
    have hopen : IsOpen (γ ⁻¹' interior K) := isOpen_interior.preimage hγ_cont
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen tstar hint
    let δ : ℝ := min (ε / 2) (T - tstar)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hdist : tstar + δ ∈ Metric.ball tstar ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      have hle : δ ≤ ε / 2 := min_le_left _ _
      linarith
    have hnext_K : γ (tstar + δ) ∈ K := interior_subset (hball hdist)
    have hδ_le : δ ≤ T - tstar := min_le_right _ _
    have hnext_A : tstar + δ ∈ A := ⟨⟨by linarith [ht_mem.1.1], by linarith⟩, hnext_K⟩
    have hle_sup : tstar + δ ≤ tstar := le_csSup hA_bdd hnext_A
    linarith
  have ht_ne_zero : tstar ≠ 0 := by
    intro h0
    apply h_not_int
    simpa [γ, h0] using hx₀
  have ht_pos : 0 < tstar := lt_of_le_of_ne ht_mem.1.1 ht_ne_zero.symm
  exact ⟨tstar, ht_pos, subset_closure ht_mem.2, h_not_int⟩

private lemma exists_two_frontier_points {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hne : (interior K).Nonempty) :
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q := by
  obtain ⟨x₀, hx₀⟩ := hne
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he0 : e.ofLp 0 = 1 := by simp [e]
  have he_ne : e ≠ 0 := fun h => by
    rw [h] at he0
    norm_num at he0
  have hne_neg : -e ≠ 0 := neg_ne_zero.mpr he_ne
  obtain ⟨t₁, ht₁_pos, hp⟩ := exists_ray_frontier_pos hK hx₀ he_ne
  obtain ⟨t₂, ht₂_pos, hq⟩ := exists_ray_frontier_pos hK hx₀ hne_neg
  refine ⟨x₀ + t₁ • e, hp, x₀ + t₂ • (-e), hq, ?_⟩
  intro heq
  have hsum : (t₁ + t₂) • e = 0 := by
    calc
      (t₁ + t₂) • e = (x₀ + t₁ • e) - (x₀ + t₂ • (-e)) := by module
      _ = 0 := sub_eq_zero.mpr heq
  rcases smul_eq_zero.mp hsum with ht0 | he0'
  · linarith
  · exact he_ne he0'

private lemma chartPoint_addLeft (v p : EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    chartPoint (v + p) Φ h x = v + chartPoint p Φ h x := by
  unfold chartPoint
  abel

private lemma image_neg_add_cancel (v : EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (fun y => -v + y) '' ((fun y => v + y) '' S) = S := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨v + y, ⟨y, hy, rfl⟩, by abel⟩

private lemma frontier_addLeft (v : EuclideanSpace ℝ (Fin 3))
    (K : Set (EuclideanSpace ℝ (Fin 3))) :
    (fun y => v + y) '' frontier K = frontier ((fun y => v + y) '' K) := by
  let tr : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := {
    toFun := fun y => v + y
    invFun := fun y => -v + y
    left_inv := fun y => neg_add_cancel_left v y
    right_inv := fun y => add_neg_cancel_left v y
    continuous_toFun := continuous_const.add continuous_id
    continuous_invFun := continuous_const.add continuous_id
  }
  exact tr.image_frontier K

private lemma interior_addLeft (v : EuclideanSpace ℝ (Fin 3))
    (K : Set (EuclideanSpace ℝ (Fin 3))) :
    (fun y => v + y) '' interior K = interior ((fun y => v + y) '' K) := by
  let tr : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := {
    toFun := fun y => v + y
    invFun := fun y => -v + y
    left_inv := fun y => neg_add_cancel_left v y
    right_inv := fun y => add_neg_cancel_left v y
    continuous_toFun := continuous_const.add continuous_id
    continuous_invFun := continuous_const.add continuous_id
  }
  exact tr.image_interior K

private lemma isCompact_addLeft (v : EuclideanSpace ℝ (Fin 3))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    IsCompact ((fun y => v + y) '' K) :=
  hK.image (continuous_const.add continuous_id)

private lemma convex_addLeft (v : EuclideanSpace ℝ (Fin 3))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K) :
    Convex ℝ ((fun y => v + y) '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  calc
    v + (a • x + b • y) = (a + b) • v + (a • x + b • y) := by rw [hab, one_smul]
    _ = a • (v + x) + b • (v + y) := by module

private lemma graphChart_addLeft (v : EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hGC : GraphChart S p Φ h) :
    GraphChart ((fun y => v + y) '' S) (v + p) Φ h := by
  rcases hGC with ⟨hc2, hh0, hdf0, U, V, hUo, h0U, hVo, hpV, hSV⟩
  let tr : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := {
    toFun := fun y => v + y
    invFun := fun y => -v + y
    left_inv := fun y => neg_add_cancel_left v y
    right_inv := fun y => add_neg_cancel_left v y
    continuous_toFun := continuous_const.add continuous_id
    continuous_invFun := continuous_const.add continuous_id
  }
  refine ⟨hc2, hh0, hdf0, U, (fun y => v + y) '' V, hUo, h0U, tr.isOpenMap V hVo,
    ⟨p, hpV, rfl⟩, ?_⟩
  rw [← Set.image_inter (add_right_injective v), hSV, ← Set.image_comp]
  refine congrArg (fun f => f '' U) (funext fun x => ?_)
  exact (chartPoint_addLeft v p Φ h x).symm

private lemma graphChart_addLeft_iff (v : EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} :
    GraphChart ((fun y => v + y) '' S) (v + p) Φ h ↔ GraphChart S p Φ h := by
  constructor
  · intro htr
    have hback := graphChart_addLeft (-v) htr
    have hp_eq : -v + (v + p) = p := neg_add_cancel_left v p
    rwa [image_neg_add_cancel v S, hp_eq] at hback
  · exact graphChart_addLeft v

private lemma isUmbilic_addLeft_iff (v : EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)} :
    IsUmbilic ((fun y => v + y) '' S) (v + p) ↔ IsUmbilic S p := by
  unfold IsUmbilic
  constructor
  · rintro ⟨Φ, h, hGC, c, hc⟩
    exact ⟨Φ, h, (graphChart_addLeft_iff v).mp hGC, c, hc⟩
  · rintro ⟨Φ, h, hGC, c, hc⟩
    exact ⟨Φ, h, (graphChart_addLeft_iff v).mpr hGC, c, hc⟩

private lemma chartPoint_linearIsometry
    (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Ψ (chartPoint p Φ h x) = chartPoint (Ψ p) (Φ.trans Ψ) h x := by
  unfold chartPoint
  rw [map_add, LinearIsometryEquiv.trans_apply]

private lemma graphChart_linearIsometry
    (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hGC : GraphChart S p Φ h) :
    GraphChart (Ψ '' S) (Ψ p) (Φ.trans Ψ) h := by
  rcases hGC with ⟨hc2, hh0, hdf0, U, V, hUo, h0U, hVo, hpV, hSV⟩
  refine ⟨hc2, hh0, hdf0, U, Ψ '' V, hUo, h0U, Ψ.toHomeomorph.isOpenMap V hVo,
    ⟨p, hpV, rfl⟩, ?_⟩
  rw [← Set.image_inter Ψ.injective, hSV, ← Set.image_comp]
  refine congrArg (fun f => f '' U) (funext fun x => ?_)
  exact chartPoint_linearIsometry Ψ p Φ h x

private lemma isUmbilic_linearIsometry_iff
    (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)} :
    IsUmbilic (Ψ '' S) (Ψ p) ↔ IsUmbilic S p := by
  constructor
  · rintro ⟨Φ, h, hGC, c, hc⟩
    have hback := graphChart_linearIsometry Ψ.symm hGC
    have hset : (⇑Ψ.symm) '' ((⇑Ψ) '' S) = S := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨Ψ y, ⟨y, hy, rfl⟩, Ψ.symm_apply_apply y⟩
    rw [hset, Ψ.symm_apply_apply p] at hback
    exact ⟨Φ.trans Ψ.symm, h, hback, c, hc⟩
  · rintro ⟨Φ, h, hGC, c, hc⟩
    exact ⟨Φ.trans Ψ, h, graphChart_linearIsometry Ψ hGC, c, hc⟩

private lemma antipodal_umbilic_of_symmetric {K : Set (EuclideanSpace ℝ (Fin 3))}
    (h0_int : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K)
    (hsymm : ∀ x ∈ K, -x ∈ K)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ frontier K)
    (humb : IsUmbilic (frontier K) p) :
    -p ∈ frontier K ∧ p ≠ -p ∧ IsUmbilic (frontier K) (-p) := by
  let negIso : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := {
    toFun := fun x => -x
    map_add' := fun x y => neg_add x y
    map_smul' := fun r x => by simp
    invFun := fun x => -x
    left_inv := fun x => neg_neg x
    right_inv := fun x => neg_neg x
    norm_map' := fun x => norm_neg x
  }
  have hK_eq : (⇑negIso) '' K = K := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hsymm x hx
    · intro hy
      exact ⟨-y, hsymm y hy, neg_neg y⟩
  have hf_eq : (⇑negIso) '' frontier K = frontier K := by
    have himg := negIso.toHomeomorph.image_frontier K
    have hcoe : (⇑negIso.toHomeomorph) = ⇑negIso := rfl
    rw [hcoe, hK_eq] at himg
    exact himg
  have hnp_front : -p ∈ frontier K := by
    rw [← hf_eq]
    exact ⟨p, hp, rfl⟩
  have hp_ne_zero : p ≠ 0 := fun hp0 => by
    rw [hp0] at hp
    exact hp.2 h0_int
  have hp_ne_neg : p ≠ -p := fun heq => by
    have h2p : (2 : ℝ) • p = 0 := by
      calc
        (2 : ℝ) • p = p + p := two_smul ℝ p
        _ = p + (-p) := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel p
    rcases smul_eq_zero.mp h2p with h20 | hp0
    · norm_num at h20
    · exact hp_ne_zero hp0
  have hnp_umb : IsUmbilic (frontier K) (-p) := by
    have hiff := @isUmbilic_linearIsometry_iff negIso (frontier K) p
    rw [hf_eq] at hiff
    exact hiff.mpr humb
  exact ⟨hnp_front, hp_ne_neg, hnp_umb⟩

/-- Caratheodory conjecture for origin-symmetric compact convex bodies (`0 ∈ interior K`,
`∀ x ∈ K, -x ∈ K`) with `C²` boundary in `ℝ³`. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
    IsCompact K → Convex ℝ K → (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K →
    (∀ x ∈ K, -x ∈ K) →
    (∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) →
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q

/-- Caratheodory conjecture for origin-asymmetric compact convex bodies (`0 ∈ interior K`,
`∃ x ∈ K, -x ∉ K`) with `C²` boundary in `ℝ³`. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
    IsCompact K → Convex ℝ K → (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K →
    (∃ x ∈ K, -x ∉ K) →
    (∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) →
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q

theorem main : H1 → H2 → type_of% @OMA.S_wp_caratheodory_conjecture.main := by
  intro h1 h2 K hK_comp hK_conv hne hsmooth
  obtain ⟨x₀, hx₀⟩ := hne
  let K' : Set (EuclideanSpace ℝ (Fin 3)) := (fun y => -x₀ + y) '' K
  have hK'_comp : IsCompact K' := isCompact_addLeft (-x₀) hK_comp
  have hK'_conv : Convex ℝ K' := convex_addLeft (-x₀) hK_conv
  have h0_int : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K' := by
    rw [← interior_addLeft (-x₀) K]
    exact ⟨x₀, hx₀, neg_add_cancel x₀⟩
  have hsmooth' : ∀ p' ∈ frontier K', ∃ Φ h, GraphChart (frontier K') p' Φ h := by
    intro p' hp'
    rw [← frontier_addLeft (-x₀) K] at hp'
    rcases hp' with ⟨p, hp, rfl⟩
    obtain ⟨Φ, h, hGC⟩ := hsmooth p hp
    refine ⟨Φ, h, ?_⟩
    rw [← frontier_addLeft (-x₀) K]
    exact (graphChart_addLeft_iff (-x₀)).mpr hGC
  have hres' : ∃ p' ∈ frontier K', ∃ q' ∈ frontier K', p' ≠ q' ∧
      IsUmbilic (frontier K') p' ∧ IsUmbilic (frontier K') q' := by
    by_cases hsymm : ∀ x ∈ K', -x ∈ K'
    · exact h1 K' hK'_comp hK'_conv h0_int hsymm hsmooth'
    · have hasym : ∃ x ∈ K', -x ∉ K' := by
        by_contra hall_not
        apply hsymm
        intro x hxK'
        by_contra hnx
        exact hall_not ⟨x, hxK', hnx⟩
      exact h2 K' hK'_comp hK'_conv h0_int hasym hsmooth'
  rcases hres' with ⟨p', hp'_f, q', hq'_f, hpq'_ne, hp'_umb, hq'_umb⟩
  have hback_K : (fun y => x₀ + y) '' K' = K := by
    have h := image_neg_add_cancel (-x₀) K
    simpa only [neg_neg] using h
  have hback_f : (fun y => x₀ + y) '' frontier K' = frontier K := by
    rw [frontier_addLeft x₀ K', hback_K]
  refine ⟨x₀ + p', ?_, x₀ + q', ?_, ?_, ?_, ?_⟩
  · rw [← hback_f]
    exact ⟨p', hp'_f, rfl⟩
  · rw [← hback_f]
    exact ⟨q', hq'_f, rfl⟩
  · exact fun heq => hpq'_ne (add_right_injective x₀ heq)
  · rw [← hback_f]
    exact (isUmbilic_addLeft_iff x₀).mpr hp'_umb
  · rw [← hback_f]
    exact (isUmbilic_addLeft_iff x₀).mpr hq'_umb

end OMA.R_wp_caratheodory_conjecture_R1
