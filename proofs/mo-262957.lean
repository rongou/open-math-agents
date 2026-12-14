import OMAStatements.S_mo_262957

open Set

namespace OMA.Helper
open OMA.S_mo_262957

universe u v

lemma target_sub {X : Type u} (c : Chart.{u,v} X) : c.coordinates.target ⊆ quadrant c := by
  obtain ⟨U, _, h⟩ := c.targetOpen
  intro x hx
  rw [h] at hx
  exact hx.1

lemma overlap_sub {X : Type u} (c d : Chart.{u,v} X) : overlap c d ⊆ quadrant c :=
  fun _ hx => target_sub c hx.1

lemma openIn_of_local {E : Type*} [TopologicalSpace E] {Q S : Set E} (hS : S ⊆ Q)
    (h : ∀ y ∈ S, ∃ U, IsOpen U ∧ y ∈ U ∧ Q ∩ U ⊆ S) : OpenIn Q S := by
  refine ⟨⋃₀ {U | IsOpen U ∧ Q ∩ U ⊆ S}, isOpen_sUnion (fun U hU => hU.1), ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨U, hU, hyU, hQU⟩ := h y hy
    exact ⟨hS hy, U, ⟨hU, hQU⟩, hyU⟩
  · rintro ⟨hyQ, U, ⟨hU, hQU⟩, hyU⟩
    exact hQU ⟨hyQ, hyU⟩

lemma key {X : Type u} (k : ℕ) (A : Set (Chart.{u,v} X))
    (hA : ∀ x : X, ∃ a ∈ A, x ∈ a.coordinates.source) (c d : Chart.{u,v} X)
    (hc : ∀ a ∈ A, directedCompatible k c a) (hd : ∀ a ∈ A, directedCompatible k a d) :
    ∀ y ∈ overlap c d, ∃ u, IsOpen u ∧ y ∈ u ∧ quadrant c ∩ u ⊆ overlap c d ∧
      ContDiffOn ℝ k (transition c d) (quadrant c ∩ u) := by
  intro y hy
  obtain ⟨a, haA, hya⟩ := hA (c.coordinates.symm y)
  obtain ⟨⟨U1, hU1, hU1eq⟩, hT1⟩ := hc a haA
  obtain ⟨⟨V, hV, hVeq⟩, hT2⟩ := hd a haA
  have hcont : ContinuousOn (transition c a) (overlap c a) := hT1.continuousOn
  obtain ⟨W, hW, hWeq⟩ := (continuousOn_iff'.mp hcont) V hV
  have hya' : y ∈ overlap c a := ⟨hy.1, hya⟩
  have hsub : quadrant c ∩ (W ∩ U1) ⊆ overlap c a ∩ transition c a ⁻¹' V := by
    rintro z ⟨hzQ, hzW, hzU⟩
    have hz : z ∈ overlap c a := by rw [hU1eq]; exact ⟨hzQ, hzU⟩
    have : z ∈ W ∩ overlap c a := ⟨hzW, hz⟩
    rw [← hWeq] at this
    exact ⟨hz, this.1⟩
  have hmaps : ∀ z ∈ overlap c a ∩ transition c a ⁻¹' V,
      transition c a z ∈ overlap a d ∧ z ∈ overlap c d := by
    rintro z ⟨hz, hzV⟩
    have h1 : transition c a z ∈ a.coordinates.target := a.coordinates.map_source hz.2
    have h2 : transition c a z ∈ overlap a d := by
      rw [hVeq]; exact ⟨target_sub a h1, hzV⟩
    refine ⟨h2, hz.1, ?_⟩
    have h3 := h2.2
    simp only [mem_preimage, transition] at h3
    rwa [a.coordinates.left_inv hz.2] at h3
  refine ⟨W ∩ U1, hW.inter hU1, ⟨?_, ?_⟩, fun z hz => (hmaps z (hsub hz)).2, ?_⟩
  · have : y ∈ transition c a ⁻¹' V ∩ overlap c a := by
      refine ⟨?_, hya'⟩
      have h1 : transition c a y ∈ a.coordinates.target := a.coordinates.map_source hya
      have h2 : transition c a y ∈ overlap a d := by
        refine ⟨h1, ?_⟩
        simp only [mem_preimage, transition]
        rw [a.coordinates.left_inv hya]; exact hy.2
      rw [hVeq] at h2; exact h2.2
    rw [hWeq] at this; exact this.1
  · rw [hU1eq] at hya'; exact hya'.2
  · have hT : ContDiffOn ℝ k (transition a d ∘ transition c a) (quadrant c ∩ (W ∩ U1)) :=
      hT2.comp (hT1.mono (fun z hz => (hsub hz).1)) (fun z hz => (hmaps z (hsub hz)).1)
    refine hT.congr ?_
    intro z hz
    simp only [Function.comp, transition]
    rw [a.coordinates.left_inv (hsub hz).1.2]

lemma dir {X : Type u} (k : ℕ) (A : Set (Chart.{u,v} X))
    (hA : ∀ x : X, ∃ a ∈ A, x ∈ a.coordinates.source) (c d : Chart.{u,v} X)
    (hc : ∀ a ∈ A, directedCompatible k c a) (hd : ∀ a ∈ A, directedCompatible k a d) :
    directedCompatible k c d := by
  have h := key k A hA c d hc hd
  refine ⟨openIn_of_local (overlap_sub c d) (fun y hy => ?_), ?_⟩
  · obtain ⟨u, hu, hyu, hsub, -⟩ := h y hy
    exact ⟨u, hu, hyu, hsub⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro y hy
    obtain ⟨u, hu, hyu, -, hT⟩ := h y hy
    exact ⟨u, hu, hyu, hT.mono (inter_subset_inter_left _ (overlap_sub c d))⟩

lemma surj_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (φ : Fin n → E →L[ℝ] ℝ) (hφ : LinearIndependent ℝ φ) : ∃ v : E, ∀ i, φ i v = 1 := by
  let Φ : E →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun i => (φ i : E →ₗ[ℝ] ℝ))
  by_cases hr : LinearMap.range Φ = ⊤
  · obtain ⟨v, hv⟩ : (fun _ => (1:ℝ)) ∈ LinearMap.range Φ := by rw [hr]; trivial
    exact ⟨v, fun i => congrFun hv i⟩
  · obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hr)
    exfalso
    apply hf0
    have hsum : ∑ i, f (fun j => if i = j then 1 else 0) • φ i = 0 := by
      refine ContinuousLinearMap.ext fun e => ?_
      have h1 : f (Φ e) = 0 := hf ⟨e, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      rw [ContinuousLinearMap.sum_apply]
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    have h0 := Fintype.linearIndependent_iff.mp hφ _ hsum
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [h0]

lemma small_part {X : Type u} (c : Chart.{u,v} X) (hne : c.coordinates.source.Nonempty) :
    Small.{u} c.E := by
  obtain ⟨p, hp⟩ := hne
  have hx0 : c.coordinates p ∈ c.coordinates.target := c.coordinates.map_source hp
  obtain ⟨U, hU, hUeq⟩ := c.targetOpen
  obtain ⟨v, hv⟩ := surj_vec c.constraint c.independent
  have hx0U : c.coordinates p ∈ U := by rw [hUeq] at hx0; exact hx0.2
  have hx0Q : ∀ i, 0 ≤ c.constraint i (c.coordinates p) := by rw [hUeq] at hx0; exact hx0.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU _ hx0U
  set t := δ / (‖v‖ + 1) with ht_def
  have ht : 0 < t := by positivity
  set z := c.coordinates p + t • v with hz_def
  have hzU : z ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [hz_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [ht_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hWo : IsOpen (U ∩ {y : c.E | ∀ i, 0 < c.constraint i y}) := by
    refine hU.inter ?_
    have : {y : c.E | ∀ i, 0 < c.constraint i y} = ⋂ i, {y | 0 < c.constraint i y} := by
      ext; simp
    rw [this]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (c.constraint i).continuous)
  have hzW : z ∈ U ∩ {y : c.E | ∀ i, 0 < c.constraint i y} := by
    refine ⟨hzU, fun i => ?_⟩
    simp only [hz_def, map_add, map_smul, hv, smul_eq_mul, mul_one]
    linarith [hx0Q i]
  have hWt : U ∩ {y : c.E | ∀ i, 0 < c.constraint i y} ⊆ c.coordinates.target := by
    rintro y ⟨hyU, hy⟩
    rw [hUeq]
    exact ⟨fun i => (hy i).le, hyU⟩
  obtain ⟨r, hr, hballW⟩ := Metric.isOpen_iff.mp hWo z hzW
  have : Small.{u} c.coordinates.target :=
    small_of_injective (f := fun y : c.coordinates.target => c.coordinates.symm y.1)
      (fun a b h => Subtype.ext (c.coordinates.symm.injOn a.2 b.2 h))
  refine small_of_surjective (f := fun q : ℕ × c.coordinates.target => (q.1:ℝ) • (q.2.1 - z)) ?_
  intro e
  obtain ⟨n, hn⟩ := exists_nat_gt (‖e‖ / r)
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hmem : z + (n:ℝ)⁻¹ • e ∈ c.coordinates.target := by
    apply hWt; apply hballW
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn0), inv_mul_eq_div, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hr] at hn
    linarith
  refine ⟨(n, ⟨_, hmem⟩), ?_⟩
  simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]

end OMA.Helper

open OMA.S_mo_262957 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_262957.main := by
  intro X
  refine ⟨fun c hc => small_part c hc, ?_⟩
  intro k A hA
  set B := {c : Chart X | ∀ a ∈ A, Compatible k c a} with hBdef
  have hAB : A ⊆ B := fun c hc a ha => hA.2 c hc a ha
  have hBat : IsAtlas k B := by
    refine ⟨fun x => ?_, fun c hc d hd => ?_⟩
    · obtain ⟨a, ha, hx⟩ := hA.1 x
      exact ⟨a, hAB ha, hx⟩
    · exact ⟨dir k A hA.1 c d (fun a ha => (hc a ha).1) (fun a ha => (hd a ha).2),
             dir k A hA.1 d c (fun a ha => (hd a ha).1) (fun a ha => (hc a ha).2)⟩
  have hBmax : ∀ D, IsAtlas k D → A ⊆ D → D ⊆ B :=
    fun D hD hAD c hc a ha => hD.2 c hc a (hAD ha)
  refine ⟨B, ⟨hBat, hAB, fun D hD hBD => Subset.antisymm (hBmax D hD (hAB.trans hBD)) hBD⟩, ?_⟩
  rintro B' ⟨hB'at, hAB', hB'max⟩
  exact (hB'max B hBat (hBmax B' hB'at hAB')).symm
