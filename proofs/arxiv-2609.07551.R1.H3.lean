import OMAReductions.R_arxiv_2609_07551_R1
import Mathlib

/-! Orthogonal quotient of a midpoint-invariant cubic connection tensor along a fixed
ideal summand, preserving smoothness, cubic symmetry, and local midpoint invariance,
and transferring constancy of the quotient to stationarity at the center. -/

open OMA.S_arxiv_2609_07551 OMA.R_arxiv_2609_07551_R1
open Set Metric
open scoped ContDiff InnerProductSpace

namespace OMA.P_arxiv_2609_07551_R1_H3

private lemma orthogonal_closed_of_ideal {d : ℕ} {T : ConnectionTensor d}
    (hsym : CubicSymmetric T) {D : Submodule ℝ (Space d)}
    (hideal : ∀ z ∈ D, ∀ v : Space d, T z v ∈ D)
    {u v : Space d} (hv : v ∈ Dᗮ) :
    T u v ∈ Dᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  have h1 : inner ℝ z (T u v) = inner ℝ (T u v) z := real_inner_comm _ _
  have h2 : inner ℝ (T u v) z = inner ℝ (T u z) v := (hsym u v z).2
  have h3 : inner ℝ (T u z) v = inner ℝ (T z u) v := (hsym u z v).1
  rw [h1, h2, h3]
  exact (Submodule.mem_orthogonal D v).mp hv (T z u) (hideal z hz u)

private lemma hasDerivAt_eval_line_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {K : E → (E →L[ℝ] E →L[ℝ] E)}
    (hΩ : IsOpen Ω) (hK : ContDiffOn ℝ ∞ K Ω) {p : E} (hp : p ∈ Ω)
    (l u v : E) :
    HasDerivAt (fun t : ℝ => K (p + t • l) u v) (fderiv ℝ K p l u v) 0 := by
  have hdiff : DifferentiableAt ℝ K p :=
    (hK.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hp)
  have h1 := hdiff.hasFDerivAt
  have h2 := h1.clm_apply (hasFDerivAt_const u p)
  have h3 := h2.clm_apply (hasFDerivAt_const v p)
  have hline : HasDerivAt (fun t : ℝ => p + t • l) l 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const l).const_add p
  have h0 : p + (0 : ℝ) • l = p := by simp
  have hcomp := (h0.symm ▸ h3).comp_hasDerivAt 0 hline
  rw [h0] at hcomp
  have hval : (((K p u).comp (0 : E →L[ℝ] E) +
      ((K p).comp (0 : E →L[ℝ] E) + (fderiv ℝ K p).flip u).flip v) l) = fderiv ℝ K p l u v := by
    simp
  rw [hval] at hcomp
  exact hcomp

private lemma contDiffOn_conj_tensor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {S : Set F} {K : E → (E →L[ℝ] E →L[ℝ] E)}
    (hK : ContDiffOn ℝ ∞ K Ω) (p : E)
    (ι : F →L[ℝ] E) (π : E →L[ℝ] F)
    (hmaps : Set.MapsTo (fun w : F => p + ι w) S Ω) :
    ContDiffOn ℝ ∞ (fun w : F =>
      ((ContinuousLinearMap.compL ℝ F E F π).comp
        ((ContinuousLinearMap.compL ℝ F E E).flip ι)).comp
        ((K (p + ι w)).comp ι)) S := by
  have haff : ContDiffOn ℝ ∞ (fun w : F => p + ι w) S :=
    (contDiff_const.add ι.contDiff).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun w : F => (K (p + ι w)).comp ι) S :=
    (hK.comp haff hmaps).clm_comp contDiffOn_const
  exact contDiffOn_const.clm_comp h1

private lemma fderiv_cubicSymmetric_gen {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {K : E → (E →L[ℝ] E →L[ℝ] E)}
    (hΩ : IsOpen Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (hsym : ∀ x ∈ Ω, ∀ u v w : E,
      inner ℝ (K x u v) w = inner ℝ (K x v u) w ∧ inner ℝ (K x u v) w = inner ℝ (K x u w) v)
    {p : E} (hp : p ∈ Ω) (l : E) :
    ∀ u v w : E,
      inner ℝ (fderiv ℝ K p l u v) w = inner ℝ (fderiv ℝ K p l v u) w ∧
      inner ℝ (fderiv ℝ K p l u v) w = inner ℝ (fderiv ℝ K p l u w) v := by
  have heval (u v w : E) :
      HasDerivAt (fun t : ℝ => inner ℝ (K (p + t • l) u v) w)
        (inner ℝ (fderiv ℝ K p l u v) w) 0 := by
    have h2 := hasDerivAt_eval_line_gen hΩ hK hp l u v
    simpa using (h2.inner ℝ (hasDerivAt_const (0 : ℝ) w))
  have hmem : ∀ᶠ t : ℝ in nhds (0 : ℝ), p + t • l ∈ Ω := by
    have hc : ContinuousAt (fun t : ℝ => p + t • l) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact hc.eventually (by simpa using hΩ.mem_nhds hp)
  intro u v w
  constructor
  · have heq : (fun t : ℝ => inner ℝ (K (p + t • l) u v) w) =ᶠ[nhds 0]
        fun t : ℝ => inner ℝ (K (p + t • l) v u) w := by
      filter_upwards [hmem] with t ht
      exact (hsym _ ht u v w).1
    exact ((heval u v w).congr_of_eventuallyEq heq.symm).unique (heval v u w)
  · have heq : (fun t : ℝ => inner ℝ (K (p + t • l) u v) w) =ᶠ[nhds 0]
        fun t : ℝ => inner ℝ (K (p + t • l) u w) v := by
      filter_upwards [hmem] with t ht
      exact (hsym _ ht u v w).2
    exact ((heval u v w).congr_of_eventuallyEq heq.symm).unique (heval u w v)

private lemma vanish_of_const_line_gen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {K : E → (E →L[ℝ] E →L[ℝ] E)}
    (hΩ : IsOpen Ω) (hK : ContDiffOn ℝ ∞ K Ω) {p : E} (hp : p ∈ Ω)
    (π : E →L[ℝ] F) (l u v : E) (c : F)
    (hconst : (fun t : ℝ => π (K (p + t • l) u v)) =ᶠ[nhds (0 : ℝ)] fun _ => c) :
    π (fderiv ℝ K p l u v) = 0 := by
  have hline := hasDerivAt_eval_line_gen hΩ hK hp l u v
  have hπline : HasDerivAt (fun t : ℝ => π (K (p + t • l) u v))
      (π (fderiv ℝ K p l u v)) 0 :=
    π.hasFDerivAt.comp_hasDerivAt 0 hline
  have hzero : HasDerivAt (fun t : ℝ => π (K (p + t • l) u v)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hconst
  exact hπline.unique hzero

private theorem project_summand : H3 := by
  intro d Ω K hΩ hK hsym hmid p hp s hs hsub D hD hblock
  let m : ℕ := Module.finrank ℝ Dᗮ
  have hD_pos : 0 < Module.finrank ℝ D := by
    by_contra h0
    have h0' : Module.finrank ℝ D = 0 := by omega
    exact hD (Submodule.finrank_eq_zero.mp h0')
  have hrank : Module.finrank ℝ D + m = d := by
    have h1 := Submodule.finrank_add_finrank_orthogonal D
    simpa [m, Space, finrank_euclideanSpace_fin] using h1
  have hm_lt : m < d := by omega
  let b : OrthonormalBasis (Fin m) ℝ Dᗮ := stdOrthonormalBasis ℝ Dᗮ
  let e : Space m ≃ₗᵢ[ℝ] Dᗮ := b.repr.symm
  let ι : Space m →ₗᵢ[ℝ] Space d := Dᗮ.subtypeₗᵢ.comp e.toLinearIsometry
  let π : Space d →L[ℝ] Space m := e.symm.toContinuousLinearMap.comp Dᗮ.orthogonalProjectionOnto
  have hι_mem (w : Space m) : ι w ∈ Dᗮ := (e w).2
  have hιπ {u : Space d} (hu : u ∈ Dᗮ) : ι (π u) = u := by
    change (e (e.symm (Dᗮ.orthogonalProjectionOnto u)) : Space d) = u
    rw [e.apply_symm_apply]
    have := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨u, hu⟩ : Dᗮ)
    exact congrArg Subtype.val this
  have hinner_π (x : Space d) (w : Space m) : inner ℝ (π x) w = inner ℝ x (ι w) := by
    have h1 : inner ℝ (π x) w = inner ℝ (Dᗮ.orthogonalProjectionOnto x) (e w) := by
      change inner ℝ (e.symm (Dᗮ.orthogonalProjectionOnto x)) w = _
      have := e.inner_map_map (e.symm (Dᗮ.orthogonalProjectionOnto x)) w
      simpa using this.symm
    rw [h1]
    change inner ℝ (Dᗮ.starProjection x) (e w : Space d) = inner ℝ x (e w : Space d)
    have hdecomp : x = D.starProjection x + Dᗮ.starProjection x :=
      (Submodule.starProjection_add_starProjection_orthogonal x).symm
    conv_rhs => rw [hdecomp]
    rw [inner_add_left]
    have horth : inner ℝ (D.starProjection x) (e w : Space d) = 0 :=
      (Submodule.mem_orthogonal D (e w : Space d)).mp (e w).2 _ (Submodule.starProjection_apply_mem D x)
    rw [horth, zero_add]
  let L : Space m → ConnectionTensor m := fun w =>
    ((ContinuousLinearMap.compL ℝ (Space m) (Space d) (Space m) π).comp
      ((ContinuousLinearMap.compL ℝ (Space m) (Space d) (Space d)).flip
        ι.toContinuousLinearMap)).comp
      ((K (p + ι w)).comp ι.toContinuousLinearMap)
  have hL_apply (w u v : Space m) : L w u v = π (K (p + ι w) (ι u) (ι v)) := rfl
  have hmaps : Set.MapsTo (fun w : Space m => p + ι w) (ball 0 s) (ball p s) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ι.norm_map]
    exact hw
  have hι_L {w : Space m} (hw : w ∈ ball 0 s) (u v : Space m) :
      ι (L w u v) = K (p + ι w) (ι u) (ι v) := by
    rw [hL_apply]
    have hmem_ball : p + ι w ∈ ball p s := hmaps hw
    have hmem_Ω : p + ι w ∈ Ω := hsub hmem_ball
    have hclosed : K (p + ι w) (ι u) (ι v) ∈ Dᗮ :=
      orthogonal_closed_of_ideal (hsym _ hmem_Ω) (fun z hz v' => (hblock _ hmem_ball z hz).2.2 v')
        (hι_mem v)
    exact hιπ hclosed
  refine ⟨m, hm_lt, rfl, L, ?_, ?_, ?_, ?_⟩
  · -- Smoothness of L on ball 0 s
    exact contDiffOn_conj_tensor (hK.mono hsub) p ι.toContinuousLinearMap π hmaps
  · -- Cubic symmetry of L on ball 0 s
    intro w hw u v z
    have hmem_Ω : p + ι w ∈ Ω := hsub (hmaps hw)
    rw [hL_apply, hL_apply, hL_apply, hinner_π, hinner_π, hinner_π]
    exact hsym _ hmem_Ω (ι u) (ι v) (ι z)
  · -- Midpoint invariance of L on ball 0 s
    intro w hw
    have hmem_Ω : p + ι w ∈ Ω := hsub (hmaps hw)
    obtain ⟨δ, r, hδ, hr, hmidK⟩ := hmid (p + ι w) hmem_Ω
    refine ⟨δ, r, hδ, hr, ?_⟩
    intro γ η hγ hη hγ0 h0 h1 hderivγ hderivη
    let Γ : ℝ → Space d := fun t => p + ι (γ t)
    let Η : ℝ → Space d := fun t => p + ι (η t)
    have hderiv_lift (f : ℝ → Space m) (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f t) :
        (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun u => p + ι (f u)) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, deriv (fun u => p + ι (f u)) t = ι (deriv f t)) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv (fun u => p + ι (f u))) t = ι (deriv (deriv f) t)) := by
      have hcd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun u => p + ι (f u)) t := fun t ht =>
        contDiffAt_const.add (ι.toContinuousLinearMap.contDiff.contDiffAt.comp t (hf t ht))
      have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun u => p + ι (f u)) t = ι (deriv f t) := fun t ht => by
        have hdf : HasDerivAt f (deriv f t) t := ((hf t ht).differentiableAt (by norm_num)).hasDerivAt
        have hcomp : HasDerivAt (fun u => p + ι (f u)) (ι (deriv f t)) t := by
          simpa using (ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdf).const_add p
        exact hcomp.deriv
      have hd2 : ∀ t ∈ Ioo (0 : ℝ) 1,
          deriv (deriv (fun u => p + ι (f u))) t = ι (deriv (deriv f) t) := fun t ht => by
        have hnhds : Ioo (0 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ht
        have heq : deriv (fun u => p + ι (f u)) =ᶠ[nhds t] fun u => ι (deriv f u) := by
          filter_upwards [hnhds] with u hu
          exact hd1 u (Ioo_subset_Icc_self hu)
        rw [heq.deriv_eq]
        have hf1 : ContDiffAt ℝ 1 (deriv f) t := by
          have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) t := (hf t (Ioo_subset_Icc_self ht)).fderiv_right (by norm_num)
          have heq1 : deriv f = fun u => fderiv ℝ f u 1 :=
            funext fun u => (fderiv_apply_one_eq_deriv (f := f) (x := u)).symm
          rw [heq1]
          exact ((ContinuousLinearMap.apply ℝ (Space m) (1 : ℝ)).contDiff.contDiffAt).comp t hfd
        have hdd : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
          (hf1.differentiableAt (by norm_num)).hasDerivAt
        exact (ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdd).deriv
      exact ⟨hcd, hd1, hd2⟩
    obtain ⟨hΓ_cd, hΓ_d1, hΓ_d2⟩ := hderiv_lift γ hγ.2.1
    obtain ⟨hΗ_cd, hΗ_d1, hΗ_d2⟩ := hderiv_lift η hη.2.1
    have hΓ_geo : Geodesic Ω K Γ := by
      refine ⟨fun t ht => hsub (hmaps (hγ.1 ht)), hΓ_cd, fun t ht => ?_⟩
      have htcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      rw [hΓ_d2 t ht, hΓ_d1 t htcc]
      change ι (deriv (deriv γ) t) + K (p + ι (γ t)) (ι (deriv γ t)) (ι (deriv γ t)) = 0
      rw [← hι_L (hγ.1 htcc) (deriv γ t) (deriv γ t), ← map_add, hγ.2.2 t ht, map_zero]
    have hΗ_geo : Geodesic Ω (-K) Η := by
      refine ⟨fun t ht => hsub (hmaps (hη.1 ht)), hΗ_cd, fun t ht => ?_⟩
      have htcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      rw [hΗ_d2 t ht, hΗ_d1 t htcc]
      change ι (deriv (deriv η) t) + (-K (p + ι (η t))) (ι (deriv η t)) (ι (deriv η t)) = 0
      have hneg : (-K (p + ι (η t))) (ι (deriv η t)) (ι (deriv η t)) =
          -(K (p + ι (η t)) (ι (deriv η t)) (ι (deriv η t))) := rfl
      rw [hneg, ← hι_L (hη.1 htcc) (deriv η t) (deriv η t), ← map_neg, ← map_add]
      have hηeq : deriv (deriv η) t + -(L (η t) (deriv η t) (deriv η t)) = 0 := hη.2.2 t ht
      rw [hηeq, map_zero]
    have hΓ0 : Γ 0 ∈ ball (p + ι w) δ := by
      rw [mem_ball, dist_eq_norm] at hγ0 ⊢
      have hsub_eq : Γ 0 - (p + ι w) = ι (γ 0 - w) := by
        dsimp [Γ]; rw [map_sub]; abel
      rw [hsub_eq, ι.norm_map]
      exact hγ0
    have hΓeq0 : Γ 0 = Η 0 := by dsimp [Γ, Η]; rw [h0]
    have hΓeq1 : Γ 1 = Η 1 := by dsimp [Γ, Η]; rw [h1]
    have hΓd0 : ‖deriv Γ 0‖ < r := by
      rw [hΓ_d1 0 ⟨le_rfl, zero_le_one⟩, ι.norm_map]; exact hderivγ
    have hΗd0 : ‖deriv Η 0‖ < r := by
      rw [hΗ_d1 0 ⟨le_rfl, zero_le_one⟩, ι.norm_map]; exact hderivη
    have hmid_eq := hmidK Γ Η hΓ_geo hΗ_geo hΓ0 hΓeq0 hΓeq1 hΓd0 hΗd0
    have hι_eq : ι (γ (1 / 2) + η (1 / 2)) = ι (γ 0 + γ 1) := by
      rw [map_add, map_add]
      dsimp [Γ, Η] at hmid_eq
      have hadd : p + p + (ι (γ (1 / 2)) + ι (η (1 / 2))) = p + p + (ι (γ 0) + ι (γ 1)) := by
        calc p + p + (ι (γ (1 / 2)) + ι (η (1 / 2)))
            = (p + ι (γ (1 / 2))) + (p + ι (η (1 / 2))) := by abel
          _ = (p + ι (γ 0)) + (p + ι (γ 1)) := hmid_eq
          _ = p + p + (ι (γ 0) + ι (γ 1)) := by abel
      exact add_left_cancel hadd
    exact ι.injective hι_eq
  · -- Constancy of L implies fderiv K p = 0
    intro hconst
    have horth_vanish : ∀ l u v w : Space d, l ∈ Dᗮ → u ∈ Dᗮ → v ∈ Dᗮ → w ∈ Dᗮ →
        inner ℝ (fderiv ℝ K p l u v) w = 0 := by
      intro l u v w hl hu hv hw
      have hconst_line : (fun t : ℝ => π (K (p + t • l) u v)) =ᶠ[nhds (0 : ℝ)]
          fun _ => L 0 (π u) (π v) := by
        have hopen : ∀ᶠ t : ℝ in nhds (0 : ℝ), t • π l ∈ ball (0 : Space m) s := by
          have hc : ContinuousAt (fun t : ℝ => t • π l) 0 :=
            continuousAt_id.smul continuousAt_const
          have hball : ball (0 : Space m) s ∈ nhds ((0 : ℝ) • π l) := by
            rw [zero_smul]
            exact isOpen_ball.mem_nhds (mem_ball_self hs)
          exact hc.eventually hball
        filter_upwards [hopen] with t ht
        have hl_eq : t • l = ι (t • π l) := by rw [map_smul, hιπ hl]
        calc π (K (p + t • l) u v)
            = π (K (p + ι (t • π l)) (ι (π u)) (ι (π v))) := by rw [hl_eq, hιπ hu, hιπ hv]
          _ = L (t • π l) (π u) (π v) := rfl
          _ = L 0 (π u) (π v) := by rw [hconst _ ht 0 (mem_ball_self hs)]
      have hπ0 : π (fderiv ℝ K p l u v) = 0 :=
        vanish_of_const_line_gen hΩ hK hp π l u v (L 0 (π u) (π v)) hconst_line
      have h2 := congrArg (fun x => inner ℝ x (π w)) hπ0
      rw [inner_zero_left, hinner_π, hιπ hw] at h2
      exact h2
    have hblock_p := hblock p (mem_ball_self hs)
    refine ContinuousLinearMap.ext fun l => ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    change fderiv ℝ K p l u v = 0
    have hall_inner (w : Space d) : inner ℝ (fderiv ℝ K p l u v) w = 0 := by
      have hl_decomp : l = D.starProjection l + Dᗮ.starProjection l :=
        (Submodule.starProjection_add_starProjection_orthogonal l).symm
      have hu_decomp : u = D.starProjection u + Dᗮ.starProjection u :=
        (Submodule.starProjection_add_starProjection_orthogonal u).symm
      have hv_decomp : v = D.starProjection v + Dᗮ.starProjection v :=
        (Submodule.starProjection_add_starProjection_orthogonal v).symm
      have hw_decomp : w = D.starProjection w + Dᗮ.starProjection w :=
        (Submodule.starProjection_add_starProjection_orthogonal w).symm
      have hl0 : fderiv ℝ K p l u v = fderiv ℝ K p (Dᗮ.starProjection l) u v := by
        conv_lhs => rw [hl_decomp]
        rw [map_add]
        change fderiv ℝ K p (D.starProjection l) u v + fderiv ℝ K p (Dᗮ.starProjection l) u v = _
        rw [(hblock_p _ (Submodule.starProjection_apply_mem D l)).1]
        simp
      rw [hl0]
      let T : ConnectionTensor d := fderiv ℝ K p (Dᗮ.starProjection l)
      have hTsym : CubicSymmetric T :=
        fderiv_cubicSymmetric_gen hΩ hK hsym hp (Dᗮ.starProjection l)
      have hTD : ∀ z ∈ D, ∀ x : Space d, T z x = 0 := fun z hz x =>
        (hblock_p z hz).2.1 (Dᗮ.starProjection l) x
      have hTu : T u v = T (Dᗮ.starProjection u) v := by
        conv_lhs => rw [hu_decomp]
        rw [map_add]
        change T (D.starProjection u) v + T (Dᗮ.starProjection u) v = _
        rw [hTD _ (Submodule.starProjection_apply_mem D u) v, zero_add]
      rw [hTu]
      have hTv : inner ℝ (T (Dᗮ.starProjection u) v) w =
          inner ℝ (T (Dᗮ.starProjection u) (Dᗮ.starProjection v)) w := by
        conv_lhs => rw [hv_decomp]
        rw [map_add, inner_add_left]
        have hzero : inner ℝ (T (Dᗮ.starProjection u) (D.starProjection v)) w = 0 := by
          rw [(hTsym _ _ _).1, hTD _ (Submodule.starProjection_apply_mem D v) _, inner_zero_left]
        rw [hzero, zero_add]
      rw [hTv]
      conv_lhs => rw [hw_decomp]
      rw [inner_add_right]
      have hzero : inner ℝ (T (Dᗮ.starProjection u) (Dᗮ.starProjection v)) (D.starProjection w) = 0 := by
        rw [(hTsym _ _ _).2, (hTsym _ _ _).1,
          hTD _ (Submodule.starProjection_apply_mem D w) _, inner_zero_left]
      rw [hzero, zero_add]
      exact horth_vanish _ _ _ _
        (Submodule.starProjection_apply_mem Dᗮ l)
        (Submodule.starProjection_apply_mem Dᗮ u)
        (Submodule.starProjection_apply_mem Dᗮ v)
        (Submodule.starProjection_apply_mem Dᗮ w)
    exact inner_self_eq_zero.mp (hall_inner (fderiv ℝ K p l u v))

end OMA.P_arxiv_2609_07551_R1_H3

theorem OMA.solution : OMA.R_arxiv_2609_07551_R1.H3 :=
  OMA.P_arxiv_2609_07551_R1_H3.project_summand
