import OMAReductions.R_mo_93601_R1

/-!
# Proof of H1 for MO 93601 (countable plane-direction regime)

Credit: @bigdegenenergy

We prove that no Borel partition of Euclidean 3-space into unit circles can have all of its
circles supported on translates of a countable family of 2-dimensional subspaces.

Outline:
1. Two unit circles in the same affine 2-plane with center distance in `(0, 2)` intersect.
2. For each 2-plane `P`, the locus `A_P` of points whose circle has direction `P` is Borel
   measurable by the Lusin-Souslin theorem (`MeasurableSet.image_of_continuousOn_injOn`),
   using antipodal and quarter-turn points to recover the center and plane uniquely.
3. Fix any 2-plane `P₀` and any basepoint `c₀`. For every 2-plane `P`, the intersection
   `P₀ ∩ P` has dimension at least `1`. Along every line in `c₀ + P₀` parallel to a unit
   vector in `P₀ ∩ P`, all hitting circles of direction `P` lie in a single affine translate
   of `P`, hence have center distances at least `2` and pairwise disjoint unit center-balls.
   By separability of `Space`, only countably many such circles hit the line, each in at most
   two points, so every 1D slice is countable.
4. By Tonelli (`Measure.prod_apply_symm`) and linear change of coordinates
   (`Measure.addHaar_preimage_linearEquiv`), each `A_P` pulls back to a Lebesgue-null subset
   of the coordinate plane `ℝ × ℝ` of `c₀ + P₀`. Covering `(0, 1) × (0, 1)` by countably many
   null sets yields a contradiction.
-/

namespace OMA.P_mo_93601_R1_H1

open MeasureTheory
open scoped RealInnerProductSpace

abbrev Space := OMA.S_mo_93601.Space

private lemma norm_sq_orthonormal_comb {u₁ u₂ : Space}
    (hn₁ : ‖u₁‖ = 1) (hn₂ : ‖u₂‖ = 1) (ho : ⟪u₁, u₂⟫ = 0) (a b : ℝ) :
    ‖a • u₁ + b • u₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hn₁, hn₂, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    ho, mul_zero, mul_zero, mul_zero, add_zero]

private lemma exists_ortho_unit_in_plane {P : Submodule ℝ Space}
    (hP : Module.finrank ℝ P = 2) {u : Space} (hu_mem : u ∈ P) (hu_norm : ‖u‖ = 1) :
    ∃ w : Space, w ∈ P ∧ ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 := by
  let uP : P := ⟨u, hu_mem⟩
  have huP_ne : uP ≠ 0 := by
    intro h0
    have : u = 0 := congrArg Subtype.val h0
    rw [this, norm_zero] at hu_norm
    norm_num at hu_norm
  let L : Submodule ℝ P := Submodule.span ℝ ({uP} : Set P)
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton huP_ne
  have horth : Module.finrank ℝ Lᗮ = 1 :=
    Submodule.finrank_add_finrank_orthogonal' (by omega)
  have hne_bot : Lᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_val_ne : (v : Space) ≠ 0 := by
    intro h0
    exact hv_ne (Subtype.ext h0)
  have hv_norm_ne : ‖(v : Space)‖ ≠ 0 := norm_ne_zero_iff.mpr hv_val_ne
  let w : Space := ‖(v : Space)‖⁻¹ • (v : Space)
  have hw_mem : w ∈ P := P.smul_mem _ v.2
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm_ne]
  have huv : ⟪u, (v : Space)⟫ = 0 := by
    have hmem_orth : ⟪uP, v⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp
        (by simpa [L] using hv_mem)
    simpa [uP] using hmem_orth
  have hw_orth : ⟪u, w⟫ = 0 := by
    rw [inner_smul_right, huv, mul_zero]
  exact ⟨w, hw_mem, hw_norm, hw_orth⟩

private lemma exists_orthonormal_pair_in_plane {P : Submodule ℝ Space}
    (hP : Module.finrank ℝ P = 2) :
    ∃ u₁ u₂ : Space, u₁ ∈ P ∧ u₂ ∈ P ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫ = 0 := by
  have hne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hP
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  let u₁ : Space := ‖v‖⁻¹ • v
  have hu₁_mem : u₁ ∈ P := P.smul_mem _ hv_mem
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm_ne]
  obtain ⟨u₂, hu₂_mem, hu₂_norm, ho⟩ := exists_ortho_unit_in_plane hP hu₁_mem hu₁_norm
  exact ⟨u₁, u₂, hu₁_mem, hu₂_mem, hu₁_norm, hu₂_norm, ho⟩

private lemma span_eq_of_orthonormal_pair {P : Submodule ℝ Space}
    (hP : Module.finrank ℝ P = 2) {u₁ u₂ : Space}
    (h₁ : u₁ ∈ P) (h₂ : u₂ ∈ P) (hn₁ : ‖u₁‖ = 1) (hn₂ : ‖u₂‖ = 1) (ho : ⟪u₁, u₂⟫ = 0) :
    Submodule.span ℝ ({u₁, u₂} : Set Space) = P := by
  have hle : Submodule.span ℝ ({u₁, u₂} : Set Space) ≤ P := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  have hne : u₁ ≠ u₂ := by
    intro heq
    rw [heq, real_inner_self_eq_norm_sq, hn₂] at ho
    norm_num at ho
  let f : Fin 2 → Space := ![u₁, u₂]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • u₁ + g 1 • u₂ = 0 := by
      simpa [f, Fin.sum_univ_two] using hg
    have hsq := norm_sq_orthonormal_comb hn₁ hn₂ ho (g 0) (g 1)
    rw [hsum, norm_zero] at hsq
    have h0 : g 0 = 0 := by nlinarith
    have h1 : g 1 = 0 := by nlinarith
    fin_cases i
    · exact h0
    · exact h1
  have hrange : Set.range f = ({u₁, u₂} : Set Space) := by
    ext x
    simp [f, eq_comm, or_comm]
  have hfin : Module.finrank ℝ (Submodule.span ℝ ({u₁, u₂} : Set Space)) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hP.symm)

private lemma eq_coord_sum_of_orthonormal_pair {P : Submodule ℝ Space}
    (hP : Module.finrank ℝ P = 2) {u₁ u₂ : Space}
    (h₁ : u₁ ∈ P) (h₂ : u₂ ∈ P) (hn₁ : ‖u₁‖ = 1) (hn₂ : ‖u₂‖ = 1) (ho : ⟪u₁, u₂⟫ = 0)
    {z : Space} (hz : z ∈ P) :
    z = ⟪z, u₁⟫ • u₁ + ⟪z, u₂⟫ • u₂ := by
  have hspan := span_eq_of_orthonormal_pair hP h₁ h₂ hn₁ hn₂ ho
  rw [← hspan, Submodule.mem_span_pair] at hz
  obtain ⟨a, b, rfl⟩ := hz
  have ha : ⟪a • u₁ + b • u₂, u₁⟫ = a := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm, ho, hn₁]
    ring
  have hb : ⟪a • u₁ + b • u₂, u₂⟫ = b := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ho, hn₂]
    ring
  rw [ha, hb]

private lemma unit_circles_intersect_of_dist_lt_two {P : Submodule ℝ Space}
    (hP : Module.finrank ℝ P = 2) {c₁ c₂ : Space}
    (hmem : c₂ - c₁ ∈ P) (hpos : 0 < dist c₁ c₂) (hlt : dist c₁ c₂ < 2) :
    ∃ y : Space, (y - c₁ ∈ P ∧ dist y c₁ = 1) ∧ (y - c₂ ∈ P ∧ dist y c₂ = 1) := by
  let d : ℝ := dist c₁ c₂
  have hd_pos : 0 < d := hpos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hnorm_diff : ‖c₂ - c₁‖ = d := by
    dsimp [d]
    rw [← dist_eq_norm, dist_comm]
  let u : Space := d⁻¹ • (c₂ - c₁)
  have hu_mem : u ∈ P := P.smul_mem _ hmem
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, hnorm_diff, inv_mul_cancel₀ hd_ne]
  obtain ⟨w, hw_mem, hw_norm, ho⟩ := exists_ortho_unit_in_plane hP hu_mem hu_norm
  let a : ℝ := d / 2
  have ha_sq : a ^ 2 < 1 := by
    have : a < 1 := by dsimp [a]; linarith
    have : 0 < a := by dsimp [a]; linarith
    nlinarith
  let b : ℝ := Real.sqrt (1 - a ^ 2)
  have hb_sq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  let y : Space := c₁ + a • u + b • w
  have hy1_sub : y - c₁ = a • u + b • w := by
    dsimp [y]
    abel
  have hy1_mem : y - c₁ ∈ P := by
    rw [hy1_sub]
    exact P.add_mem (P.smul_mem _ hu_mem) (P.smul_mem _ hw_mem)
  have hy1_dist : dist y c₁ = 1 := by
    rw [dist_eq_norm]
    have hsq : ‖y - c₁‖ ^ 2 = 1 := by
      rw [hy1_sub, norm_sq_orthonormal_comb hu_norm hw_norm ho, hb_sq]
      ring
    nlinarith [norm_nonneg (y - c₁)]
  have hdiff_eq : c₂ - c₁ = d • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
  have hy2_sub : y - c₂ = (-a) • u + b • w := by
    calc
      y - c₂ = (y - c₁) - (c₂ - c₁) := by abel
      _ = (a • u + b • w) - d • u := by rw [hy1_sub, hdiff_eq]
      _ = (a - d) • u + b • w := by rw [sub_smul]; abel
      _ = (-a) • u + b • w := by
        have : a - d = -a := by dsimp [a]; ring
        rw [this]
  have hy2_mem : y - c₂ ∈ P := by
    rw [hy2_sub]
    exact P.add_mem (P.smul_mem _ hu_mem) (P.smul_mem _ hw_mem)
  have hy2_dist : dist y c₂ = 1 := by
    rw [dist_eq_norm]
    have hsq : ‖y - c₂‖ ^ 2 = 1 := by
      rw [hy2_sub, norm_sq_orthonormal_comb hu_norm hw_norm ho, hb_sq]
      ring
    nlinarith [norm_nonneg (y - c₂)]
  exact ⟨y, ⟨hy1_mem, hy1_dist⟩, ⟨hy2_mem, hy2_dist⟩⟩

private def planeLocus (parts : Set (Set Space)) (P : Submodule ℝ Space) : Set Space :=
  {x : Space | ∃ s ∈ parts, x ∈ s ∧ ∃ c : Space, s = {y | y - c ∈ P ∧ dist y c = 1}}

private lemma measurableSet_planeLocus {parts : Set (Set Space)}
    (hparts : OMA.S_mo_93601.IsBorelUnitCirclePartition parts)
    {P : Submodule ℝ Space} (hP : Module.finrank ℝ P = 2) :
    MeasurableSet (planeLocus parts P) := by
  obtain ⟨u₁, u₂, hu₁_mem, hu₂_mem, hu₁_norm, hu₂_norm, ho⟩ :=
    exists_orthonormal_pair_in_plane hP
  let E : Set (Space × Space) := {xy | ∃ s ∈ parts, xy.1 ∈ s ∧ xy.2 ∈ s}
  have hE : MeasurableSet E := hparts.2.2
  let v : ℝ × ℝ → Space := fun ab => ab.1 • u₁ + ab.2 • u₂
  let vPerp : ℝ × ℝ → Space := fun ab => (-ab.2) • u₁ + ab.1 • u₂
  let f₁ : Space × (ℝ × ℝ) → Space × Space := fun p => (p.1, p.1 - (2 : ℝ) • v p.2)
  let f₂ : Space × (ℝ × ℝ) → Space × Space := fun p => (p.1, p.1 - v p.2 + vPerp p.2)
  have hv_cont : Continuous v := by
    fun_prop
  have hvPerp_cont : Continuous vPerp := by
    fun_prop
  have hf₁_cont : Continuous f₁ := by
    fun_prop
  have hf₂_cont : Continuous f₂ := by
    fun_prop
  let B : Set (Space × (ℝ × ℝ)) :=
    {p | p.2.1 ^ 2 + p.2.2 ^ 2 = 1} ∩ (f₁ ⁻¹' E) ∩ (f₂ ⁻¹' E)
  have hB_meas : MeasurableSet B := by
    have hcirc : MeasurableSet {p : Space × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 = 1} := by
      have hcont : Continuous (fun p : Space × (ℝ × ℝ) => p.2.1 ^ 2 + p.2.2 ^ 2) := by
        fun_prop
      exact (isClosed_singleton.preimage hcont).measurableSet
    exact (hcirc.inter (hE.preimage hf₁_cont.measurable)).inter
      (hE.preimage hf₂_cont.measurable)
  have hkey : ∀ (x : Space) (ab : ℝ × ℝ), (x, ab) ∈ B →
      ∀ (s : Set Space) (c' : Space) (P' : Submodule ℝ Space),
        s ∈ parts → x ∈ s → Module.finrank ℝ P' = 2 →
        s = {y | y - c' ∈ P' ∧ dist y c' = 1} →
        c' = x - v ab ∧ P' = P := by
    intro x ab hmem s c' P' hs hxs hP' hs_eq
    rcases hmem with ⟨⟨hunit, hE1⟩, hE2⟩
    have hunit' : ab.1 ^ 2 + ab.2 ^ 2 = 1 := hunit
    have ho' : ⟪u₂, u₁⟫ = 0 := by
      rw [real_inner_comm]
      exact ho
    have hv_norm : ‖v ab‖ = 1 := by
      have hsq : ‖v ab‖ ^ 2 = 1 := by
        dsimp [v]
        rw [norm_sq_orthonormal_comb hu₁_norm hu₂_norm ho, hunit']
      nlinarith [norm_nonneg (v ab)]
    have hvPerp_norm : ‖vPerp ab‖ = 1 := by
      have hsq : ‖vPerp ab‖ ^ 2 = 1 := by
        dsimp [vPerp]
        rw [norm_sq_orthonormal_comb hu₁_norm hu₂_norm ho]
        nlinarith [hunit']
      nlinarith [norm_nonneg (vPerp ab)]
    have hv_orth : ⟪v ab, vPerp ab⟫ = 0 := by
      dsimp [v, vPerp]
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ho, ho', hu₁_norm, hu₂_norm]
      ring
    have huniq := hparts.2.1 x
    have hx1 : x - (2 : ℝ) • v ab ∈ s := by
      rcases hE1 with ⟨s₁, hs₁, hxs₁, hx1s₁⟩
      have heq : s₁ = s := (huniq.unique ⟨hs₁, hxs₁⟩ ⟨hs, hxs⟩)
      rwa [← heq]
    have hx2 : x - v ab + vPerp ab ∈ s := by
      rcases hE2 with ⟨s₂, hs₂, hxs₂, hx2s₂⟩
      have heq : s₂ = s := (huniq.unique ⟨hs₂, hxs₂⟩ ⟨hs, hxs⟩)
      rwa [← heq]
    rw [hs_eq] at hxs hx1 hx2
    rcases hxs with ⟨hxP', hx_dist⟩
    rcases hx1 with ⟨_, hx1_dist⟩
    rcases hx2 with ⟨hx2P', _⟩
    let p : Space := x - c'
    let q : Space := (x - (2 : ℝ) • v ab) - c'
    have hp : ‖p‖ = 1 := by simpa [p, dist_eq_norm] using hx_dist
    have hq : ‖q‖ = 1 := by simpa [q, dist_eq_norm] using hx1_dist
    have hpq_sub : p - q = (2 : ℝ) • v ab := by
      dsimp [p, q]
      abel
    have hpq_norm : ‖p - q‖ = 2 := by
      rw [hpq_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        hv_norm, mul_one]
    have hpara := parallelogram_law_with_norm (𝕜 := ℝ) p q
    rw [hp, hq, hpq_norm] at hpara
    have hpq_zero : p + q = 0 := by
      have hnorm0 : ‖p + q‖ = 0 := by nlinarith [norm_nonneg (p + q)]
      exact norm_eq_zero.mp hnorm0
    have hc' : c' = x - v ab := by
      have h2 : (2 : ℝ) • (x - v ab - c') = 0 := by
        calc
          (2 : ℝ) • (x - v ab - c') = p + q := by
            dsimp [p, q]
            module
          _ = 0 := hpq_zero
      have hsub0 : x - v ab - c' = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
      exact (sub_eq_zero.mp hsub0).symm
    have hv_in_P' : v ab ∈ P' := by
      have : x - c' = v ab := by rw [hc']; abel
      rwa [← this]
    have hvPerp_in_P' : vPerp ab ∈ P' := by
      have : x - v ab + vPerp ab - c' = vPerp ab := by rw [hc']; abel
      rwa [← this]
    have hv_in_P : v ab ∈ P := P.add_mem (P.smul_mem _ hu₁_mem) (P.smul_mem _ hu₂_mem)
    have hvPerp_in_P : vPerp ab ∈ P := P.add_mem (P.smul_mem _ hu₁_mem) (P.smul_mem _ hu₂_mem)
    have hP'_eq : P' = P := by
      rw [← span_eq_of_orthonormal_pair hP' hv_in_P' hvPerp_in_P' hv_norm hvPerp_norm hv_orth,
        span_eq_of_orthonormal_pair hP hv_in_P hvPerp_in_P hv_norm hvPerp_norm hv_orth]
    exact ⟨hc', hP'_eq⟩
  have hinj : Set.InjOn Prod.fst B := by
    rintro ⟨x₁, ab₁⟩ h₁ ⟨x₂, ab₂⟩ h₂ hfst
    dsimp at hfst
    subst hfst
    obtain ⟨s, ⟨hs, hxs⟩, _⟩ := hparts.2.1 x₁
    obtain ⟨c', P', hP', hs_eq⟩ := hparts.1 s hs
    have hc1 := (hkey x₁ ab₁ h₁ s c' P' hs hxs hP' hs_eq).1
    have hc2 := (hkey x₁ ab₂ h₂ s c' P' hs hxs hP' hs_eq).1
    have hv_eq : v ab₁ = v ab₂ := by
      have : x₁ - v ab₁ = x₁ - v ab₂ := hc1.symm.trans hc2
      exact sub_right_inj.mp this
    have ho' : ⟪u₂, u₁⟫ = 0 := by
      rw [real_inner_comm]
      exact ho
    have ha : ab₁.1 = ab₂.1 := by
      have h := congrArg (fun z => ⟪z, u₁⟫) hv_eq
      dsimp [v] at h
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        ho', hu₁_norm, one_pow, mul_one, mul_zero, add_zero] at h
      exact h
    have hb : ab₁.2 = ab₂.2 := by
      have h := congrArg (fun z => ⟪z, u₂⟫) hv_eq
      dsimp [v] at h
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        ho, hu₂_norm, one_pow, mul_one, mul_zero, zero_add] at h
      exact h
    exact Prod.ext rfl (Prod.ext ha hb)
  have himage : Prod.fst '' B = planeLocus parts P := by
    ext x
    constructor
    · rintro ⟨⟨x', ab⟩, hmem, rfl⟩
      obtain ⟨s, ⟨hs, hxs⟩, _⟩ := hparts.2.1 x'
      obtain ⟨c', P', hP', hs_eq⟩ := hparts.1 s hs
      obtain ⟨_, hP'_eq⟩ := hkey x' ab hmem s c' P' hs hxs hP' hs_eq
      refine ⟨s, hs, hxs, c', ?_⟩
      rwa [hP'_eq] at hs_eq
    · rintro ⟨s, hs, hxs, c, hs_eq⟩
      have hx_mem : x - c ∈ P ∧ dist x c = 1 := by
        rw [hs_eq] at hxs
        exact hxs
      let a : ℝ := ⟪x - c, u₁⟫
      let b : ℝ := ⟪x - c, u₂⟫
      have hxc : x - c = v (a, b) := by
        dsimp [v, a, b]
        exact eq_coord_sum_of_orthonormal_pair hP hu₁_mem hu₂_mem hu₁_norm hu₂_norm ho hx_mem.1
      have hunit : a ^ 2 + b ^ 2 = 1 := by
        have hsq := norm_sq_orthonormal_comb hu₁_norm hu₂_norm ho a b
        have : ‖x - c‖ = 1 := by simpa [dist_eq_norm] using hx_mem.2
        have hnorm : ‖v (a, b)‖ = 1 := by rw [← hxc, this]
        dsimp [v] at hnorm
        rw [hnorm, one_pow] at hsq
        exact hsq.symm
      have hx1_in : x - (2 : ℝ) • v (a, b) ∈ s := by
        rw [hs_eq]
        have hsub : x - (2 : ℝ) • v (a, b) - c = -v (a, b) := by
          calc
            x - (2 : ℝ) • v (a, b) - c = (x - c) - (2 : ℝ) • v (a, b) := by abel
            _ = v (a, b) - (2 : ℝ) • v (a, b) := by rw [hxc]
            _ = -v (a, b) := by module
        refine ⟨?_, ?_⟩
        · rw [hsub]
          exact P.neg_mem (P.add_mem (P.smul_mem _ hu₁_mem) (P.smul_mem _ hu₂_mem))
        · rw [dist_eq_norm, hsub, norm_neg, ← hxc, ← dist_eq_norm]
          exact hx_mem.2
      have hx2_in : x - v (a, b) + vPerp (a, b) ∈ s := by
        rw [hs_eq]
        have hsub : x - v (a, b) + vPerp (a, b) - c = vPerp (a, b) := by
          calc
            x - v (a, b) + vPerp (a, b) - c = (x - c) - v (a, b) + vPerp (a, b) := by abel
            _ = v (a, b) - v (a, b) + vPerp (a, b) := by rw [hxc]
            _ = vPerp (a, b) := by abel
        refine ⟨?_, ?_⟩
        · rw [hsub]
          exact P.add_mem (P.smul_mem _ hu₁_mem) (P.smul_mem _ hu₂_mem)
        · rw [dist_eq_norm, hsub]
          have hsq : ‖vPerp (a, b)‖ ^ 2 = 1 := by
            dsimp [vPerp]
            rw [norm_sq_orthonormal_comb hu₁_norm hu₂_norm ho]
            nlinarith [hunit]
          nlinarith [norm_nonneg (vPerp (a, b))]
      refine ⟨(x, (a, b)), ?_, rfl⟩
      exact ⟨⟨hunit, ⟨s, hs, hxs, hx1_in⟩⟩, ⟨s, hs, hxs, hx2_in⟩⟩
  rw [← himage]
  exact hB_meas.image_of_continuousOn_injOn continuous_fst.continuousOn hinj

private lemma exists_unit_inter {P₀ P : Submodule ℝ Space}
    (hP₀ : Module.finrank ℝ P₀ = 2) (hP : Module.finrank ℝ P = 2) :
    ∃ w : Space, w ∈ P₀ ∧ w ∈ P ∧ ‖w‖ = 1 := by
  have hspace : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P₀ P
  have hsup : Module.finrank ℝ (P₀ ⊔ P : Submodule ℝ Space) ≤ 3 := by
    simpa [hspace] using Submodule.finrank_le (P₀ ⊔ P)
  have hinf_pos : 0 < Module.finrank ℝ (P₀ ⊓ P : Submodule ℝ Space) := by
    omega
  have hne_bot : (P₀ ⊓ P : Submodule ℝ Space) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  let w : Space := ‖v‖⁻¹ • v
  have hw_mem : w ∈ P₀ ⊓ P := (P₀ ⊓ P).smul_mem _ hv_mem
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm_ne]
  exact ⟨w, hw_mem.1, hw_mem.2, hw_norm⟩

private lemma countable_line_inter_sphere (x₀ w c : Space) (hw : ‖w‖ = 1) :
    Set.Countable {s : ℝ | dist (x₀ + s • w) c = 1} := by
  let α : ℝ := ⟪x₀ - c, w⟫
  let β : ℝ := 1 - ‖x₀ - c‖ ^ 2 + α ^ 2
  have hsub : {s : ℝ | dist (x₀ + s • w) c = 1} ⊆ ({-α + Real.sqrt β, -α - Real.sqrt β} : Set ℝ) := by
    intro s hs
    have hnorm : ‖(x₀ - c) + s • w‖ = 1 := by
      have : x₀ + s • w - c = (x₀ - c) + s • w := by abel
      rw [← this, ← dist_eq_norm]
      exact hs
    have hsq : ‖(x₀ - c) + s • w‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs,
      real_inner_smul_right] at hsq
    have hquad : (s + α) ^ 2 = β := by
      dsimp [α, β]
      linarith
    have hβ_nonneg : 0 ≤ β := by
      rw [← hquad]
      exact sq_nonneg _
    have hsq_eq : (s + α) ^ 2 = (Real.sqrt β) ^ 2 := by
      rw [hquad, Real.sq_sqrt hβ_nonneg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by simp; linarith)
  exact (Set.toFinite _).countable.mono hsub

private lemma countable_line_slice {parts : Set (Set Space)}
    (hparts : OMA.S_mo_93601.IsBorelUnitCirclePartition parts)
    {P : Submodule ℝ Space} (hP : Module.finrank ℝ P = 2)
    (x₀ w : Space) (hw_mem : w ∈ P) (hw_norm : ‖w‖ = 1) :
    Set.Countable {s : ℝ | x₀ + s • w ∈ planeLocus parts P} := by
  let ℱ : Set (Set Space) :=
    {C | C ∈ parts ∧ (∃ c : Space, C = {y | y - c ∈ P ∧ dist y c = 1}) ∧
      ∃ s : ℝ, x₀ + s • w ∈ C}
  have hℱ_count : ℱ.Countable := by
    classical
    let centerOf : Set Space → Space := fun C =>
      if h : ∃ c : Space, C = {y | y - c ∈ P ∧ dist y c = 1} then h.choose else 0
    have hcenter_spec : ∀ C ∈ ℱ, C = {y | y - centerOf C ∈ P ∧ dist y (centerOf C) = 1} := by
      intro C hC
      dsimp [centerOf]
      rw [dif_pos hC.2.1]
      exact hC.2.1.choose_spec
    have hdisj : ℱ.PairwiseDisjoint (fun C => Metric.ball (centerOf C) 1) := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      have hdist_lt : dist (centerOf C₁) (centerOf C₂) < 2 := by
        have h1 : dist (centerOf C₁) z < 1 := by
          rw [dist_comm]
          exact Metric.mem_ball.mp hz₁
        have h2 : dist z (centerOf C₂) < 1 := Metric.mem_ball.mp hz₂
        linarith [dist_triangle (centerOf C₁) z (centerOf C₂)]
      have h1eq := hcenter_spec C₁ hC₁
      have h2eq := hcenter_spec C₂ hC₂
      have hc_ne : centerOf C₁ ≠ centerOf C₂ := by
        intro heq
        apply hne
        rw [h1eq, h2eq, heq]
      have hdist_pos : 0 < dist (centerOf C₁) (centerOf C₂) := dist_pos.mpr hc_ne
      obtain ⟨s₁, hs₁⟩ := hC₁.2.2
      obtain ⟨s₂, hs₂⟩ := hC₂.2.2
      rw [h1eq] at hs₁
      rw [h2eq] at hs₂
      have hc1_mem : x₀ - centerOf C₁ ∈ P := by
        have : x₀ - centerOf C₁ = (x₀ + s₁ • w - centerOf C₁) - s₁ • w := by abel
        rw [this]
        exact P.sub_mem hs₁.1 (P.smul_mem _ hw_mem)
      have hc2_mem : x₀ - centerOf C₂ ∈ P := by
        have : x₀ - centerOf C₂ = (x₀ + s₂ • w - centerOf C₂) - s₂ • w := by abel
        rw [this]
        exact P.sub_mem hs₂.1 (P.smul_mem _ hw_mem)
      have hdiff_mem : centerOf C₂ - centerOf C₁ ∈ P := by
        have : centerOf C₂ - centerOf C₁ = (x₀ - centerOf C₁) - (x₀ - centerOf C₂) := by abel
        rw [this]
        exact P.sub_mem hc1_mem hc2_mem
      obtain ⟨y, hy₁, hy₂⟩ :=
        unit_circles_intersect_of_dist_lt_two hP hdiff_mem hdist_pos hdist_lt
      have hyC₁ : y ∈ C₁ := by rwa [h1eq]
      have hyC₂ : y ∈ C₂ := by rwa [h2eq]
      exact hne ((hparts.2.1 y).unique ⟨hC₁.1, hyC₁⟩ ⟨hC₂.1, hyC₂⟩)
    exact hdisj.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.nonempty_ball.mpr zero_lt_one)
  have hsub : {s : ℝ | x₀ + s • w ∈ planeLocus parts P} ⊆
      ⋃ C ∈ ℱ, {s : ℝ | x₀ + s • w ∈ C} := by
    intro s hs
    rcases hs with ⟨C, hC_parts, hxC, c, hC_eq⟩
    exact Set.mem_biUnion ⟨hC_parts, ⟨c, hC_eq⟩, ⟨s, hxC⟩⟩ hxC
  refine (hℱ_count.biUnion ?_).mono hsub
  intro C hC
  obtain ⟨c, hC_eq⟩ := hC.2.1
  refine (countable_line_inter_sphere x₀ w c hw_norm).mono ?_
  intro s hs
  rw [hC_eq] at hs
  exact hs.2

private lemma volume_preimage_planeLocus_eq_zero {parts : Set (Set Space)}
    (hparts : OMA.S_mo_93601.IsBorelUnitCirclePartition parts)
    {P₀ P : Submodule ℝ Space} (hP₀ : Module.finrank ℝ P₀ = 2) (hP : Module.finrank ℝ P = 2)
    (c₀ e₁ e₂ : Space)
    (he₁_mem : e₁ ∈ P₀) (he₂_mem : e₂ ∈ P₀)
    (he₁_norm : ‖e₁‖ = 1) (he₂_norm : ‖e₂‖ = 1) (he_orth : ⟪e₁, e₂⟫ = 0) :
    volume ((fun p : ℝ × ℝ => c₀ + p.1 • e₁ + p.2 • e₂) ⁻¹' planeLocus parts P) = 0 := by
  obtain ⟨w₁, hw₁_P₀, hw₁_P, hw₁_norm⟩ := exists_unit_inter hP₀ hP
  obtain ⟨w₂, hw₂_P₀, hw₂_norm, hw_orth⟩ := exists_ortho_unit_in_plane hP₀ hw₁_P₀ hw₁_norm
  let φ₀ : ℝ × ℝ → Space := fun p => c₀ + p.1 • e₁ + p.2 • e₂
  let φP : ℝ × ℝ → Space := fun p => c₀ + p.1 • w₁ + p.2 • w₂
  have hA_meas : MeasurableSet (planeLocus parts P) := measurableSet_planeLocus hparts hP
  have hφP_cont : Continuous φP := by fun_prop
  have hSP_meas : MeasurableSet (φP ⁻¹' planeLocus parts P) :=
    hA_meas.preimage hφP_cont.measurable
  have hSP_zero : volume (φP ⁻¹' planeLocus parts P) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hSP_meas]
    have hslice_zero : ∀ t : ℝ,
        volume ((fun s : ℝ => (s, t)) ⁻¹' (φP ⁻¹' planeLocus parts P)) = 0 := by
      intro t
      have heq : (fun s : ℝ => (s, t)) ⁻¹' (φP ⁻¹' planeLocus parts P) =
          {s : ℝ | (c₀ + t • w₂) + s • w₁ ∈ planeLocus parts P} := by
        ext s
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, φP]
        have hadd : c₀ + s • w₁ + t • w₂ = c₀ + t • w₂ + s • w₁ := by abel
        rw [hadd]
      rw [heq]
      exact (countable_line_slice hparts hP (c₀ + t • w₂) w₁ hw₁_P hw₁_norm).measure_zero volume
    simp [hslice_zero]
  have hw₁_exp : w₁ = ⟪w₁, e₁⟫ • e₁ + ⟪w₁, e₂⟫ • e₂ :=
    eq_coord_sum_of_orthonormal_pair hP₀ he₁_mem he₂_mem he₁_norm he₂_norm he_orth hw₁_P₀
  have hw₂_exp : w₂ = ⟪w₂, e₁⟫ • e₁ + ⟪w₂, e₂⟫ • e₂ :=
    eq_coord_sum_of_orthonormal_pair hP₀ he₁_mem he₂_mem he₁_norm he₂_norm he_orth hw₂_P₀
  have he₁_exp : e₁ = ⟪e₁, w₁⟫ • w₁ + ⟪e₁, w₂⟫ • w₂ :=
    eq_coord_sum_of_orthonormal_pair hP₀ hw₁_P₀ hw₂_P₀ hw₁_norm hw₂_norm hw_orth he₁_mem
  have he₂_exp : e₂ = ⟪e₂, w₁⟫ • w₁ + ⟪e₂, w₂⟫ • w₂ :=
    eq_coord_sum_of_orthonormal_pair hP₀ hw₁_P₀ hw₂_P₀ hw₁_norm hw₂_norm hw_orth he₂_mem
  let Lfun : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 * ⟪w₁, e₁⟫ + p.2 * ⟪w₂, e₁⟫, p.1 * ⟪w₁, e₂⟫ + p.2 * ⟪w₂, e₂⟫)
  let Linv : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 * ⟪e₁, w₁⟫ + p.2 * ⟪e₂, w₁⟫, p.1 * ⟪e₁, w₂⟫ + p.2 * ⟪e₂, w₂⟫)
  have hcomp_eq : ∀ p : ℝ × ℝ, φ₀ (Lfun p) = φP p := by
    intro ⟨s, t⟩
    dsimp [φ₀, φP, Lfun]
    conv_rhs => rw [hw₁_exp, hw₂_exp]
    module
  have hcomp_inv : ∀ p : ℝ × ℝ, φP (Linv p) = φ₀ p := by
    intro ⟨x, y⟩
    dsimp [φ₀, φP, Linv]
    conv_rhs => rw [he₁_exp, he₂_exp]
    module
  have hφ₀_inj : Function.Injective φ₀ := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    dsimp [φ₀] at h
    have hdiff : (x₁ - x₂) • e₁ + (y₁ - y₂) • e₂ = 0 := by
      have h1 : (c₀ + x₁ • e₁ + y₁ • e₂) - (c₀ + x₂ • e₁ + y₂ • e₂) = 0 := sub_eq_zero.mpr h
      calc
        (x₁ - x₂) • e₁ + (y₁ - y₂) • e₂ =
            (c₀ + x₁ • e₁ + y₁ • e₂) - (c₀ + x₂ • e₁ + y₂ • e₂) := by module
        _ = 0 := h1
    have hsq := norm_sq_orthonormal_comb he₁_norm he₂_norm he_orth (x₁ - x₂) (y₁ - y₂)
    rw [hdiff, norm_zero] at hsq
    exact Prod.ext (by nlinarith) (by nlinarith)
  have hφP_inj : Function.Injective φP := by
    intro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
    dsimp [φP] at h
    have hdiff : (s₁ - s₂) • w₁ + (t₁ - t₂) • w₂ = 0 := by
      have h1 : (c₀ + s₁ • w₁ + t₁ • w₂) - (c₀ + s₂ • w₁ + t₂ • w₂) = 0 := sub_eq_zero.mpr h
      calc
        (s₁ - s₂) • w₁ + (t₁ - t₂) • w₂ =
            (c₀ + s₁ • w₁ + t₁ • w₂) - (c₀ + s₂ • w₁ + t₂ • w₂) := by module
        _ = 0 := h1
    have hsq := norm_sq_orthonormal_comb hw₁_norm hw₂_norm hw_orth (s₁ - s₂) (t₁ - t₂)
    rw [hdiff, norm_zero] at hsq
    exact Prod.ext (by nlinarith) (by nlinarith)
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := Lfun
      invFun := Linv
      map_add' := fun p q => by
        ext <;> dsimp [Lfun] <;> ring
      map_smul' := fun r p => by
        ext <;> dsimp [Lfun] <;> ring
      left_inv := fun p => hφP_inj (by rw [hcomp_inv, hcomp_eq])
      right_inv := fun p => hφ₀_inj (by rw [hcomp_eq, hcomp_inv]) }
  have hpre : φ₀ ⁻¹' planeLocus parts P = L.symm ⁻¹' (φP ⁻¹' planeLocus parts P) := by
    ext p
    simp only [Set.mem_preimage]
    change φ₀ p ∈ planeLocus parts P ↔ φP (Linv p) ∈ planeLocus parts P
    rw [hcomp_inv]
  change volume (φ₀ ⁻¹' planeLocus parts P) = 0
  rw [hpre, Measure.addHaar_preimage_linearEquiv volume L.symm, hSP_zero, mul_zero]

end OMA.P_mo_93601_R1_H1

theorem OMA.solution : OMA.R_mo_93601_R1.H1 := by
  open MeasureTheory OMA.P_mo_93601_R1_H1 in
  rintro ⟨parts, planes, hplanes_count, hparts, hplanes_cover⟩
  obtain ⟨C₀, ⟨hC₀_parts, _⟩, _⟩ := hparts.2.1 0
  obtain ⟨c₀, P₀, _, hP₀_fin, _⟩ := hplanes_cover C₀ hC₀_parts
  obtain ⟨e₁, e₂, he₁_mem, he₂_mem, he₁_norm, he₂_norm, he_orth⟩ :=
    exists_orthonormal_pair_in_plane hP₀_fin
  let φ₀ : ℝ × ℝ → OMA.S_mo_93601.Space := fun p => c₀ + p.1 • e₁ + p.2 • e₂
  let Q : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  let planes' : Set (Submodule ℝ OMA.S_mo_93601.Space) :=
    {P ∈ planes | Module.finrank ℝ P = 2}
  have hplanes'_count : planes'.Countable :=
    hplanes_count.mono (fun _ h => h.1)
  have hQ_sub : Q ⊆ ⋃ P ∈ planes', φ₀ ⁻¹' planeLocus parts P := by
    intro p _
    obtain ⟨C, ⟨hC_parts, hxC⟩, _⟩ := hparts.2.1 (φ₀ p)
    obtain ⟨c, P, hP_planes, hP_fin, hC_eq⟩ := hplanes_cover C hC_parts
    refine Set.mem_biUnion ⟨hP_planes, hP_fin⟩ ?_
    exact ⟨C, hC_parts, hxC, c, hC_eq⟩
  have hQ_zero : volume Q = 0 := by
    refine measure_mono_null hQ_sub ((measure_biUnion_null_iff hplanes'_count).mpr ?_)
    intro P hP
    exact volume_preimage_planeLocus_eq_zero hparts hP₀_fin hP.2
      c₀ e₁ e₂ he₁_mem he₂_mem he₁_norm he₂_norm he_orth
  have hQ_ne : volume Q ≠ 0 := by
    dsimp [Q]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp
  exact hQ_ne hQ_zero
