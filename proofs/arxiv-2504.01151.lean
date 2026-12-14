import OMAStatements.S_arxiv_2504_01151
import Mathlib

open OMA.S_arxiv_2504_01151

private noncomputable def northPole : S2 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private lemma northPole_norm : ‖(northPole : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  norm_eq_of_mem_sphere northPole

private lemma neg_northPole_norm : ‖(-(northPole : EuclideanSpace ℝ (Fin 3)))‖ = 1 :=
  norm_eq_of_mem_sphere (-northPole)

private lemma northPole_ne_neg : northPole ≠ -northPole := by
  intro h
  have := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 0) h
  norm_num [northPole] at this

private lemma exists_lift_compl (v : S2) (f : C(S2, Circle)) :
    ∃ h : S2 → ℝ, ContinuousOn h {v}ᶜ ∧ ∀ x : S2, x ≠ v → Circle.exp (h x) = f x := by
  let hv := norm_eq_of_mem_sphere v
  let s := stereographic hv
  have hs_symm_cont : Continuous s.symm := by
    rw [← continuousOn_univ, ← stereographic_target hv]
    exact s.symm.continuousOn
  let f₁ : C((ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ, Circle) :=
    f.comp ⟨s.symm, hs_symm_cont⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f₁ 0)
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f₁ 0 e₀ he₀
  refine ⟨fun x => g (s x), ?_, fun x hx => ?_⟩
  · refine g.continuous.comp_continuousOn ?_
    rw [← stereographic_source hv]
    exact s.continuousOn
  · have hmem : x ∈ s.source := by
      rw [stereographic_source hv]
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hx
    have hcomp := congrFun hg (s x)
    dsimp [f₁] at hcomp
    rw [s.left_inv hmem] at hcomp
    exact hcomp

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_01151.main := by
  intro f
  obtain ⟨h₁, hh₁_cont, hg₁⟩ := exists_lift_compl northPole f
  obtain ⟨h₂, hh₂_cont, hg₂⟩ := exists_lift_compl (-northPole) f
  let U : Set S2 := {northPole}ᶜ ∩ {-northPole}ᶜ
  have hU_open : IsOpen U := isOpen_compl_singleton.inter isOpen_compl_singleton
  have hU_conn : IsConnected U := by
    have hrank : 1 < Module.rank ℝ (ℝ ∙ (northPole : EuclideanSpace ℝ (Fin 3)))ᗮ := by
      have hne : (northPole : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
        intro h0
        have := northPole_norm
        rw [h0, norm_zero] at this
        norm_num at this
      have hfin : Module.finrank ℝ (ℝ ∙ (northPole : EuclideanSpace ℝ (Fin 3)))ᗮ = 2 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal
          (ℝ ∙ (northPole : EuclideanSpace ℝ (Fin 3)))
        rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hsum
        omega
      rw [← Module.finrank_eq_rank, hfin]
      norm_num
    have hc0 : IsConnected ({0}ᶜ : Set (ℝ ∙ (northPole : EuclideanSpace ℝ (Fin 3)))ᗮ) :=
      isConnected_compl_singleton_of_one_lt_rank hrank 0
    have hs_symm_cont : Continuous (stereographic northPole_norm).symm := by
      rw [← continuousOn_univ, ← stereographic_target northPole_norm]
      exact (stereographic northPole_norm).symm.continuousOn
    have himg : (stereographic northPole_norm).symm '' ({0}ᶜ) = U := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, U, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hy0, rfl⟩
        have hmem : (stereographic northPole_norm).symm y ∈
            (stereographic northPole_norm).source :=
          (stereographic northPole_norm).map_target (by simp [stereographic_target])
        rw [stereographic_source] at hmem
        refine ⟨hmem, fun hneg => hy0 ?_⟩
        have h1 := congrArg (stereographic northPole_norm) hneg
        rw [(stereographic northPole_norm).right_inv (by simp [stereographic_target]),
          stereographic_apply_neg] at h1
        exact h1
      · rintro ⟨hx1, hx2⟩
        refine ⟨stereographic northPole_norm x, fun h0 => hx2 ?_, ?_⟩
        · have hmem : x ∈ (stereographic northPole_norm).source := by
            rw [stereographic_source]
            exact hx1
          have h1 := congrArg (stereographic northPole_norm).symm h0
          rw [(stereographic northPole_norm).left_inv hmem, ← stereographic_apply_neg northPole,
            (stereographic northPole_norm).left_inv] at h1
          · exact h1
          · rw [stereographic_source]
            exact northPole_ne_neg.symm
        · exact (stereographic northPole_norm).left_inv (by rw [stereographic_source]; exact hx1)
    rw [← himg]
    exact hc0.image _ hs_symm_cont.continuousOn
  have hdiff_int : ∀ x ∈ U, ∃ k : ℤ, h₁ x - h₂ x = k * (2 * Real.pi) := by
    intro x ⟨hx1, hx2⟩
    have hexp : Circle.exp (h₁ x) = Circle.exp (h₂ x) := by
      rw [hg₁ x hx1, hg₂ x hx2]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
    refine ⟨k, ?_⟩
    linarith
  obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty
  obtain ⟨k₀, hk₀⟩ := hdiff_int x₀ hx₀
  let S : Set S2 := {x ∈ U | h₁ x - h₂ x = k₀ * (2 * Real.pi)}
  have hU_sub_S : U ⊆ S := by
    let d : S2 → ℝ := fun x => h₁ x - h₂ x
    have hd_cont : ContinuousOn d U :=
      (hh₁_cont.mono Set.inter_subset_left).sub (hh₂_cont.mono Set.inter_subset_right)
    have hS_eq_ball : S = U ∩ d ⁻¹' Metric.ball (k₀ * (2 * Real.pi)) Real.pi := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball,
        Real.dist_eq]
      constructor
      · rintro ⟨hxU, hdx⟩
        refine ⟨hxU, ?_⟩
        dsimp [d]
        rw [hdx, sub_self, abs_zero]
        exact Real.pi_pos
      · rintro ⟨hxU, hball⟩
        refine ⟨hxU, ?_⟩
        obtain ⟨k, hk⟩ := hdiff_int x hxU
        dsimp [d] at hball
        rw [hk] at hball
        have hk_eq : k = k₀ := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(k : ℝ) - k₀| := by
            rw [← Int.cast_sub, ← Int.cast_abs]
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
          have h2 : |(k : ℝ) * (2 * Real.pi) - k₀ * (2 * Real.pi)| =
              |(k : ℝ) - k₀| * (2 * Real.pi) := by
            rw [← sub_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
          rw [h2] at hball
          nlinarith [Real.pi_pos]
        rw [hk, hk_eq]
    have hS_open : IsOpen S := by
      rw [hS_eq_ball]
      exact hd_cont.isOpen_inter_preimage hU_open Metric.isOpen_ball
    have hUS_open : IsOpen (U \ S) := by
      have hUS_eq : U \ S = U ∩ d ⁻¹' {k₀ * (2 * Real.pi)}ᶜ := by
        ext x
        simp [S, d]
      rw [hUS_eq]
      exact hd_cont.isOpen_inter_preimage hU_open isClosed_singleton.isOpen_compl
    exact hU_conn.isPreconnected.subset_left_of_subset_union hS_open hUS_open
      disjoint_sdiff_self_right (fun x hx => by by_cases hxS : x ∈ S <;> [left; right] <;> simp_all)
      ⟨x₀, hx₀, hx₀, hk₀⟩
  let g : S2 → ℝ := fun x => if x = northPole then h₂ x + k₀ * (2 * Real.pi) else h₁ x
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ]
    have huniv : (Set.univ : Set S2) = {northPole}ᶜ ∪ {-northPole}ᶜ := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, true_iff]
      by_cases h : x = northPole
      · right; rw [h]; exact northPole_ne_neg
      · left; exact h
    rw [huniv, continuousOn_union_iff_of_isOpen isOpen_compl_singleton isOpen_compl_singleton]
    constructor
    · refine hh₁_cont.congr fun x hx => ?_
      simp [g, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      simp [hx]
    · refine (hh₂_cont.add (continuousOn_const (c := (k₀ : ℝ) * (2 * Real.pi)))).congr fun x hx => ?_
      simp only [g]
      split_ifs with h
      · rfl
      · have hxU : x ∈ U := ⟨h, hx⟩
        have hxS := hU_sub_S hxU
        simp only [S, Set.mem_ofPred_eq] at hxS
        dsimp
        linarith
  refine ⟨⟨fun x => g x / (2 * Real.pi), hg_cont.div_const _⟩, fun x => ?_⟩
  have h2pi : 2 * Real.pi * (g x / (2 * Real.pi)) = g x := by
    field_simp [Real.pi_ne_zero]
  change f x = Circle.exp (2 * Real.pi * (g x / (2 * Real.pi)))
  rw [h2pi]
  dsimp [g]
  split_ifs with h
  · rw [add_comm, Circle.exp_add]
    have hper : Circle.exp (k₀ * (2 * Real.pi)) = 1 := by
      rw [← Circle.exp_zero]
      exact Circle.exp_eq_exp.mpr ⟨k₀, by ring⟩
    rw [hper, one_mul, hg₂ x (by rw [h]; exact northPole_ne_neg)]
  · exact (hg₁ x h).symm
