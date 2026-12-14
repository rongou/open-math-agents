import OMAReductions.R_mo_211376_R1

namespace OMA.P_mo_211376_R1_H3

open OMA.S_mo_211376 Affine NormedSpace Set Module
open scoped RealInnerProductSpace BigOperators

private noncomputable def facetNormal {d : ℕ} [NeZero d] (t : Simplex ℝ (Space d) d)
    (i : Fin (d + 1)) : Space d :=
  -normalize (t.points i -ᵥ
    EuclideanGeometry.orthogonalProjection
      (affineSpan ℝ (t.points '' ({i}ᶜ : Set (Fin (d + 1))))) (t.points i))

private lemma facetNormal_norm {d : ℕ} [NeZero d] (t : Simplex ℝ (Space d) d)
    (i : Fin (d + 1)) : ‖facetNormal t i‖ = 1 := by
  dsimp only [facetNormal]
  rw [norm_neg, norm_normalize_eq_one_iff]
  have hh := t.signedInfDist_apply_self (i := i)
  have hp := t.height_pos i
  rw [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub] at hp
  intro hz
  simp only [Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply,
    hz, NormedSpace.normalize_zero_eq_zero, inner_zero_left] at hh
  linarith

private lemma facetNormal_offset {d : ℕ} [NeZero d] (t : Simplex ℝ (Space d) d)
    (ht : t.incenter = 0) (i : Fin (d + 1)) (x : Space d) :
    t.signedInfDist i x = t.inradius - inner ℝ (facetNormal t i) x := by
  have hh := t.signedInfDist_incenter i
  rw [ht] at hh
  rw [← hh]
  have diff : t.signedInfDist i x - t.signedInfDist i 0 = -inner ℝ (facetNormal t i) x := by
    simp only [Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply,
      vsub_eq_sub, facetNormal, inner_neg_left, neg_neg, inner_sub_right, inner_zero_right]
    ring
  linarith

private lemma mem_closedInterior_iff_inner {d : ℕ} [NeZero d] (t : Simplex ℝ (Space d) d)
    (ht : t.incenter = 0) (x : Space d) :
    x ∈ t.closedInterior ↔ ∀ i : Fin (d + 1), inner ℝ (facetNormal t i) x ≤ t.inradius := by
  rw [OMA.R_mo_211376_R1.closed_iff]
  simp_rw [facetNormal_offset t ht, sub_nonneg]

private lemma closedInterior_convex_comb {d : ℕ} [NeZero d] (t : Simplex ℝ (Space d) d)
    {x : Space d} (hx : x ∈ t.closedInterior) :
    ∃ w : Fin (d + 1) → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      x = ∑ i, w i • t.points i := by
  have hspan : x ∈ affineSpan ℝ (Set.range t.points) := by
    rw [t.span_eq_top (by simp [Space])]
    trivial
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
  have hmem := (Simplex.affineCombination_mem_closedInterior_iff hw).mp hx
  refine ⟨w, hw, hmem, ?_⟩
  exact Finset.affineCombination_eq_linear_combination Finset.univ t.points w hw

private lemma closedInterior_norm_bound {d : ℕ} [NeZero d] (t : Simplex ℝ (Space d) d)
    {x : Space d} (hx : x ∈ t.closedInterior) :
    ‖x‖ ≤ ∑ i : Fin (d + 1), ‖t.points i‖ := by
  obtain ⟨w, _, hw, rfl⟩ := closedInterior_convex_comb t hx
  calc ‖∑ i, w i • t.points i‖
      ≤ ∑ i, ‖w i • t.points i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖t.points i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw i).2

private lemma perp_all_facets_eq_zero {d : ℕ} [NeZero d] (t : Simplex ℝ (Space d) d)
    (ht : t.incenter = 0) {y : Space d}
    (hy : ∀ i : Fin (d + 1), inner ℝ (facetNormal t i) y = 0) : y = 0 := by
  by_contra hne
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hne
  let B : ℝ := ∑ i : Fin (d + 1), ‖t.points i‖
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  let c : ℝ := (B + 1) / ‖y‖
  have hc_pos : 0 < c := div_pos (by linarith) hy_pos
  have hmem : c • y ∈ t.closedInterior := by
    rw [mem_closedInterior_iff_inner t ht]
    intro i
    rw [inner_smul_right, hy i, mul_zero]
    exact t.inradius_pos.le
  have hbd : ‖c • y‖ ≤ B := closedInterior_norm_bound t hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos] at hbd
  have hcy : c * ‖y‖ = B + 1 := div_mul_cancel₀ (B + 1) hy_pos.ne'
  linarith

private lemma regular_facetNormal_properties {d : ℕ} [NeZero d] (s : Simplex ℝ (Space d) d)
    (heq : s.Equilateral) (hinc : s.incenter = 0) :
    let u := facetNormal s
    (∀ i, ‖u i‖ = 1) ∧
    (∀ i j, i ≠ j → inner ℝ (u i) (u j) = -(1 / (d : ℝ))) ∧
    (∀ i, s.points i = -((d : ℝ) * s.inradius) • u i) := by
  have hd_pos_nat : 0 < d := Nat.pos_of_neZero d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
  let p : Fin (d + 1) → Space d := s.points
  obtain ⟨r, hr⟩ := heq
  have h01_ne : (0 : Fin (d + 1)) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have hr_pos : 0 < r := by
    rw [← hr 0 ⟨1, by omega⟩ h01_ne]
    exact dist_pos.mpr (s.independent.injective.ne h01_ne)
  let c : Space d := ((d : ℝ) + 1)⁻¹ • ∑ k : Fin (d + 1), p k
  let v : Fin (d + 1) → Space d := fun i => p i - c
  have hv_sum : ∑ k : Fin (d + 1), v k = 0 := by
    ext j
    simp only [v, c, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hv_sub : ∀ i j : Fin (d + 1), v i - v j = p i - p j := by
    intro i j; dsimp only [v]; abel
  have hv_dist_sq : ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ ^ 2 = r ^ 2 := by
    intro i j hij; rw [hv_sub, ← dist_eq_norm, hr i j hij]
  have hrow_sum : ∀ i : Fin (d + 1),
      (d : ℝ) * r ^ 2 = ((d : ℝ) + 1) * ‖v i‖ ^ 2 + ∑ k : Fin (d + 1), ‖v k‖ ^ 2 := by
    intro i
    have hlhs : ∑ k : Fin (d + 1), ‖v i - v k‖ ^ 2 = (d : ℝ) * r ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      have hcongr : ∀ k ∈ Finset.univ.erase i, ‖v i - v k‖ ^ 2 = r ^ 2 :=
        fun k hk => hv_dist_sq i k (Finset.ne_of_mem_erase hk).symm
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul]
    have hrhs : ∑ k : Fin (d + 1), ‖v i - v k‖ ^ 2 =
        ((d : ℝ) + 1) * ‖v i‖ ^ 2 + ∑ k : Fin (d + 1), ‖v k‖ ^ 2 := by
      have hexp : ∀ k : Fin (d + 1),
          ‖v i - v k‖ ^ 2 = (‖v i‖ ^ 2 - 2 * inner ℝ (v i) (v k)) + ‖v k‖ ^ 2 :=
        fun k => norm_sub_sq_real (v i) (v k)
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← Finset.mul_sum, ← inner_sum, hv_sum, inner_zero_right, mul_zero, sub_zero]
    linarith
  have htotal_sq : ∑ k : Fin (d + 1), ‖v k‖ ^ 2 = (d : ℝ) * r ^ 2 / 2 := by
    have hsum_rows : ∑ i : Fin (d + 1), ((d : ℝ) * r ^ 2) =
        ∑ i : Fin (d + 1), (((d : ℝ) + 1) * ‖v i‖ ^ 2 + ∑ k : Fin (d + 1), ‖v k‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ => hrow_sum i
    rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hsum_rows
    have hcancel := mul_left_cancel₀ hd1_ne
      (show ((d : ℝ) + 1) * (2 * ∑ k : Fin (d + 1), ‖v k‖ ^ 2) =
        ((d : ℝ) + 1) * ((d : ℝ) * r ^ 2) by linarith)
    linarith
  have hv_norm_sq : ∀ i : Fin (d + 1),
      ‖v i‖ ^ 2 = (d : ℝ) * r ^ 2 / (2 * ((d : ℝ) + 1)) := by
    intro i
    have h1 := hrow_sum i
    rw [htotal_sq] at h1
    rw [eq_div_iff (by positivity : 2 * ((d : ℝ) + 1) ≠ 0)]
    linarith
  have hv_norm_pos : ∀ i : Fin (d + 1), 0 < ‖v i‖ := by
    intro i
    have hsq_pos : 0 < ‖v i‖ ^ 2 := by rw [hv_norm_sq i]; positivity
    by_contra hle
    have h0 : ‖v i‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hsq_pos
    norm_num at hsq_pos
  have hv_inner : ∀ i j : Fin (d + 1), i ≠ j →
      inner ℝ (v i) (v j) = -(r ^ 2 / (2 * ((d : ℝ) + 1))) := by
    intro i j hij
    have hsub := norm_sub_sq_real (v i) (v j)
    rw [hv_dist_sq i j hij, hv_norm_sq i, hv_norm_sq j] at hsub
    have hmul : 2 * inner ℝ (v i) (v j) =
        2 * ((d : ℝ) * r ^ 2 / (2 * ((d : ℝ) + 1))) - r ^ 2 := by linarith
    have hcalc : 2 * ((d : ℝ) * r ^ 2 / (2 * ((d : ℝ) + 1))) - r ^ 2 =
        -(r ^ 2 / ((d : ℝ) + 1)) := by field_simp; ring
    rw [hcalc] at hmul
    calc inner ℝ (v i) (v j) = (2 * inner ℝ (v i) (v j)) / 2 := by ring
      _ = -(r ^ 2 / ((d : ℝ) + 1)) / 2 := by rw [hmul]
      _ = -(r ^ 2 / (2 * ((d : ℝ) + 1))) := by field_simp
  let S : Fin (d + 1) → AffineSubspace ℝ (Space d) :=
    fun i => affineSpan ℝ (p '' ({i}ᶜ : Set (Fin (d + 1))))
  have hproj : ∀ i : Fin (d + 1),
      p i -ᵥ EuclideanGeometry.orthogonalProjection (S i) (p i) =
        (((d : ℝ) + 1) / (d : ℝ)) • v i := by
    intro i
    let q : Space d := (d : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, p k
    have hq_mem : q ∈ S i := by
      let Sub := {k : Fin (d + 1) // k ≠ i}
      let p' : Sub → Space d := fun k => p k.1
      let w : Sub → ℝ := fun _ => (d : ℝ)⁻¹
      have hcard_sub : Fintype.card Sub = d := by
        have h1 : Fintype.card Sub = (Finset.univ.erase i).card := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun (k : Sub) _ => k.1)
            (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]
      have hw_sum : ∑ k ∈ (Finset.univ : Finset Sub), w k = 1 := by
        simp only [w, Finset.sum_const, Finset.card_univ, hcard_sub, nsmul_eq_mul,
          mul_inv_cancel₀ hd_ne]
      have hmem := affineCombination_mem_affineSpan hw_sum p'
      have hrange : Set.range p' = p '' ({i}ᶜ : Set (Fin (d + 1))) := by
        ext x
        simp only [p', Set.mem_range, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.2, hk⟩, fun ⟨k, hk_ne, hk⟩ => ⟨⟨k, hk_ne⟩, hk⟩⟩
      rw [hrange] at hmem
      have hcomb : (Finset.univ : Finset Sub).affineCombination ℝ p' w = q := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
        dsimp only [q, w, p']
        rw [Finset.smul_sum]
        refine Finset.sum_bij (fun (k : Sub) _ => k.1)
          (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rwa [hcomb] at hmem
    have hpq : p i - q = (((d : ℝ) + 1) / (d : ℝ)) • v i := by
      have herase : ∑ k ∈ Finset.univ.erase i, p k = ((d : ℝ) + 1) • c - p i := by
        have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
        have hc_eq : ((d : ℝ) + 1) • c = ∑ k : Fin (d + 1), p k := by
          dsimp only [c]; rw [smul_smul, mul_inv_cancel₀ hd1_ne, one_smul]
        rw [← hc_eq] at h1
        exact eq_sub_of_add_eq' h1
      dsimp only [q, v]
      rw [herase, smul_sub, smul_smul]
      have hcoeff1 : (d : ℝ)⁻¹ * ((d : ℝ) + 1) = 1 + (d : ℝ)⁻¹ := by field_simp
      rw [hcoeff1, add_smul, one_smul]
      ext j
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
    have hpq_orth : p i -ᵥ q ∈ (S i).directionᗮ := by
      rw [vsub_eq_sub, hpq, Submodule.mem_orthogonal']
      intro w hw
      rw [direction_affineSpan, vectorSpan_def] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro z ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
        dsimp only
        rw [vsub_eq_sub, ← hv_sub a b, inner_smul_left, inner_sub_right,
          hv_inner i a (Ne.symm ha), hv_inner i b (Ne.symm hb)]
        simp
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro t x _ hx; rw [inner_smul_right, hx, mul_zero]
    let π : Space d := (EuclideanGeometry.orthogonalProjection (S i) (p i) : Space d)
    have hπ_mem : π ∈ S i := EuclideanGeometry.orthogonalProjection_mem (p i)
    have hπ_orth : p i -ᵥ π ∈ (S i).directionᗮ :=
      EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal (S i) (p i)
    have hdiff_dir : q -ᵥ π ∈ (S i).direction := AffineSubspace.vsub_mem_direction hq_mem hπ_mem
    have hdiff_orth : q -ᵥ π ∈ (S i).directionᗮ := by
      have hsub_eq : q -ᵥ π = (p i -ᵥ π) - (p i -ᵥ q) := by simp only [vsub_eq_sub]; abel
      rw [hsub_eq]; exact (S i).directionᗮ.sub_mem hπ_orth hpq_orth
    have hq_eq_π : q = π := by
      have h0 : inner ℝ (q -ᵥ π) (q -ᵥ π) = 0 :=
        (Submodule.mem_orthogonal' (S i).direction (q -ᵥ π)).mp hdiff_orth _ hdiff_dir
      exact sub_eq_zero.mp (by simpa only [vsub_eq_sub] using inner_self_eq_zero.mp h0)
    change p i -ᵥ π = (((d : ℝ) + 1) / (d : ℝ)) • v i
    rw [← hq_eq_π, vsub_eq_sub, hpq]
  let u := facetNormal s
  have hu_eq : ∀ i : Fin (d + 1), u i = -(‖v i‖⁻¹ • v i) := by
    intro i
    change -normalize (p i -ᵥ EuclideanGeometry.orthogonalProjection (S i) (p i)) = _
    rw [hproj i]
    congr 1
    unfold NormedSpace.normalize
    set α : ℝ := ((d : ℝ) + 1) / (d : ℝ)
    have hα_pos : 0 < α := div_pos hd1_pos hd_pos
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le, smul_smul]
    congr 1
    field_simp [hα_pos.ne', (hv_norm_pos i).ne']
  have hu_norm : ∀ i, ‖u i‖ = 1 := facetNormal_norm s
  have hu_inner : ∀ i j, i ≠ j → inner ℝ (u i) (u j) = -(1 / (d : ℝ)) := by
    intro i j hij
    rw [hu_eq i, hu_eq j, inner_neg_left, inner_neg_right, neg_neg,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hv_inner i j hij]
    have hnorm_eq : ‖v j‖ = ‖v i‖ := by
      have hsq : ‖v j‖ ^ 2 = ‖v i‖ ^ 2 := by rw [hv_norm_sq i, hv_norm_sq j]
      nlinarith [norm_nonneg (v i), norm_nonneg (v j)]
    rw [hnorm_eq]
    have hprod : ‖v i‖⁻¹ * (‖v i‖⁻¹ * -(r ^ 2 / (2 * ((d : ℝ) + 1)))) =
        -(r ^ 2 / (2 * ((d : ℝ) + 1))) / (‖v i‖ ^ 2) := by
      field_simp [(hv_norm_pos i).ne']
    rw [hprod, hv_norm_sq i]
    field_simp [hr_pos.ne']
  have hu_sum : ∑ i : Fin (d + 1), u i = 0 := by
    have hsq0 : ‖∑ i : Fin (d + 1), u i‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hterm (i : Fin (d + 1)) : inner ℝ (u i) (∑ j : Fin (d + 1), u j) = 0 := by
        rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hself : inner ℝ (u i) (u i) = 1 := by
          rw [real_inner_self_eq_norm_sq, hu_norm i]; norm_num
        have hrest : ∑ j ∈ Finset.univ.erase i, inner ℝ (u i) (u j) =
            (d : ℝ) * (-(1 / (d : ℝ))) := by
          have hc : ∀ j ∈ Finset.univ.erase i, inner ℝ (u i) (u j) = -(1 / (d : ℝ)) :=
            fun j hj => hu_inner i j (Finset.ne_of_mem_erase hj).symm
          rw [Finset.sum_congr rfl hc, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel, nsmul_eq_mul]
        rw [hself, hrest]
        field_simp [hd_ne]
        ring
      simp [hterm]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  refine ⟨hu_norm, hu_inner, fun i => ?_⟩
  have hperp : ∀ k : Fin (d + 1),
      inner ℝ (u k) (s.points i - (-((d : ℝ) * s.inradius) • u i)) = 0 := by
    intro k
    rw [inner_sub_right, inner_smul_right]
    by_cases hki : k = i
    · subst hki
      have hsum_k : inner ℝ (∑ j : Fin (d + 1), u j) (s.points k) = 0 := by
        rw [hu_sum, inner_zero_left]
      rw [sum_inner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum_k
      have hrest : ∑ j ∈ Finset.univ.erase k, inner ℝ (u j) (s.points k) =
          (d : ℝ) * s.inradius := by
        have hc : ∀ j ∈ Finset.univ.erase k, inner ℝ (u j) (s.points k) = s.inradius := by
          intro j hj
          have hoff := facetNormal_offset s hinc j (s.points k)
          rw [s.signedInfDist_apply_of_ne (Finset.ne_of_mem_erase hj).symm] at hoff
          linarith
        rw [Finset.sum_congr rfl hc, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hrest] at hsum_k
      have hself : inner ℝ (u k) (u k) = 1 := by
        rw [real_inner_self_eq_norm_sq, hu_norm k]; norm_num
      rw [hself]
      linarith
    · have hoff := facetNormal_offset s hinc k (s.points i)
      rw [s.signedInfDist_apply_of_ne (Ne.symm hki)] at hoff
      have hki_in : inner ℝ (u k) (s.points i) = s.inradius := by linarith
      rw [hki_in, hu_inner k i hki]
      field_simp [hd_ne]
      ring
  exact sub_eq_zero.mp (perp_all_facets_eq_zero s hinc hperp)

private noncomputable def householder {d : ℕ} (w : Space d) : Space d ≃ₗᵢ[ℝ] Space d :=
  (ℝ ∙ w)ᗮ.reflection

private lemma householder_apply {d : ℕ} (w x : Space d) :
    householder w x = x - (2 : ℝ) • ((inner ℝ w x / ‖w‖ ^ 2) • w) := by
  dsimp only [householder]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [two_smul, RCLike.ofReal_real_eq_id, id_eq]
  abel

private lemma householder_det {d : ℕ} {w : Space d} (hw : w ≠ 0) :
    LinearMap.det (householder w).toLinearEquiv.toLinearMap = -1 := by
  have h1 : LinearMap.det (householder w).toLinearEquiv.toLinearMap =
      (-1 : ℝ) ^ finrank ℝ ((ℝ ∙ w)ᗮ)ᗮ :=
    Submodule.det_reflection (K := (ℝ ∙ w)ᗮ)
  rw [h1, Submodule.orthogonal_orthogonal, finrank_span_singleton hw, pow_one]

private lemma det_trans {d : ℕ} (U₁ U₂ : Space d ≃ₗᵢ[ℝ] Space d) :
    LinearMap.det (U₁.trans U₂).toLinearEquiv.toLinearMap =
      LinearMap.det U₂.toLinearEquiv.toLinearMap *
        LinearMap.det U₁.toLinearEquiv.toLinearMap := by
  exact LinearMap.det_comp U₂.toLinearEquiv.toLinearMap U₁.toLinearEquiv.toLinearMap

private lemma det_isometry_sq {d : ℕ} (V : Space d ≃ₗᵢ[ℝ] Space d) :
    LinearMap.det V.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det V.toLinearEquiv.toLinearMap = -1 := by
  let e : OrthonormalBasis (Fin d) ℝ (Space d) := EuclideanSpace.basisFun (Fin d) ℝ
  let e' : OrthonormalBasis (Fin d) ℝ (Space d) := e.map V
  have hdet : e.toBasis.det e' = LinearMap.det V.toLinearEquiv.toLinearMap := by
    change e.toBasis.det (V.toLinearEquiv.toLinearMap ∘ e.toBasis) = _
    rw [Basis.det_comp, Basis.det_self, mul_one]
  rw [← hdet]
  exact e.det_to_matrix_orthonormalBasis_real e'

private lemma det_symm_of_det_eq_one {d : ℕ} (V : Space d ≃ₗᵢ[ℝ] Space d)
    (h : LinearMap.det V.toLinearEquiv.toLinearMap = 1) :
    LinearMap.det V.symm.toLinearEquiv.toLinearMap = 1 := by
  have hcomp : LinearMap.det (V.symm.trans V).toLinearEquiv.toLinearMap = 1 := by
    have hrefl : V.symm.trans V = LinearIsometryEquiv.refl ℝ (Space d) := by
      ext x; simp
    rw [hrefl]
    exact LinearMap.det_id
  rw [det_trans, h, one_mul] at hcomp
  exact hcomp

private lemma exists_perp_ne_zero {d : ℕ} (hd2 : 2 ≤ d) (y : Space d) :
    ∃ w : Space d, w ≠ 0 ∧ inner ℝ w y = 0 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  by_cases hy01 : y i0 = 0 ∧ y i1 = 0
  · let w : Space d := EuclideanSpace.single i0 (1 : ℝ)
    refine ⟨w, ?_, ?_⟩
    · intro hz
      have := congrArg (fun z : Space d => z i0) hz
      simp [w] at this
    · simp [w, EuclideanSpace.inner_single_left, hy01.1]
  · let w : Space d :=
      WithLp.toLp 2 (fun k : Fin d => if k = i0 then -(y i1) else if k = i1 then y i0 else 0)
    refine ⟨w, ?_, ?_⟩
    · intro hz
      apply hy01
      have h0 := congrArg (fun z : Space d => z i0) hz
      have h1 := congrArg (fun z : Space d => z i1) hz
      change -(y i1) = 0 at h0
      change (if i1 = i0 then -(y i1) else y i0) = 0 at h1
      rw [if_neg h01.symm] at h1
      exact ⟨h1, by linarith⟩
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi1_er : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_er]
      have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1, y k * w k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hwk : w k = 0 := by
          change (if k = i0 then -(y i1) else if k = i1 then y i0 else 0) = 0
          simp [hk0, hk1]
        rw [hwk, mul_zero]
      have hw0 : w i0 = -(y i1) := rfl
      have hw1 : w i1 = y i0 := by
        change (if i1 = i0 then -(y i1) else if i1 = i1 then y i0 else 0) = y i0
        simp [h01.symm]
      rw [hrest, add_zero, hw0, hw1]
      ring

private lemma exists_so_eq_of_norm_eq {d : ℕ} (hd2 : 2 ≤ d) {x y : Space d}
    (hnorm : ‖x‖ = ‖y‖) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d,
      LinearMap.det U.toLinearEquiv.toLinearMap = 1 ∧ U x = y := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨LinearIsometryEquiv.refl ℝ (Space d), LinearMap.det_id, rfl⟩
  · let w₁ : Space d := x - y
    have hw₁_ne : w₁ ≠ 0 := sub_ne_zero.mpr hxy
    have hw₁_pos : 0 < ‖w₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₁_ne)
    let H₁ := householder w₁
    have hH₁x : H₁ x = y := by
      dsimp only [H₁]
      rw [householder_apply]
      have hsq : ‖w₁‖ ^ 2 = 2 * inner ℝ w₁ x := by
        dsimp only [w₁]
        rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
          real_inner_comm y x, hnorm]
        ring
      have hdiv : inner ℝ w₁ x / ‖w₁‖ ^ 2 = (1 : ℝ) / 2 := by
        rw [div_eq_iff hw₁_pos.ne', hsq]; ring
      rw [hdiv, smul_smul]
      norm_num
      dsimp only [w₁]
      abel
    obtain ⟨w₂, hw₂_ne, hw₂_perp⟩ := exists_perp_ne_zero hd2 y
    let H₂ := householder w₂
    have hH₂y : H₂ y = y := by
      dsimp only [H₂]
      rw [householder_apply, hw₂_perp, zero_div, zero_smul, smul_zero, sub_zero]
    refine ⟨H₁.trans H₂, ?_, ?_⟩
    · rw [det_trans, householder_det hw₂_ne, householder_det hw₁_ne]
      norm_num
    · change H₂ (H₁ x) = y
      rw [hH₁x, hH₂y]

private lemma equiangular_sum_zero {d : ℕ} [NeZero d] {b : Fin (d + 1) → Space d}
    (hb_norm : ∀ i, ‖b i‖ = 1)
    (hb_inner : ∀ i j, i ≠ j → inner ℝ (b i) (b j) = -(1 / (d : ℝ))) :
    ∑ i : Fin (d + 1), b i = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsq0 : ‖∑ i : Fin (d + 1), b i‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hterm (i : Fin (d + 1)) : inner ℝ (b i) (∑ j : Fin (d + 1), b j) = 0 := by
      rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hself : inner ℝ (b i) (b i) = 1 := by
        rw [real_inner_self_eq_norm_sq, hb_norm i]; norm_num
      have hrest : ∑ j ∈ Finset.univ.erase i, inner ℝ (b i) (b j) =
          (d : ℝ) * (-(1 / (d : ℝ))) := by
        have hc : ∀ j ∈ Finset.univ.erase i, inner ℝ (b i) (b j) = -(1 / (d : ℝ)) :=
          fun j hj => hb_inner i j (Finset.ne_of_mem_erase hj).symm
        rw [Finset.sum_congr rfl hc, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hself, hrest]
      field_simp [hd_ne]
      ring
    simp [hterm]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma equiangular_succ_li {d : ℕ} [NeZero d] {b : Fin (d + 1) → Space d}
    (hb_norm : ∀ i, ‖b i‖ = 1)
    (hb_inner : ∀ i j, i ≠ j → inner ℝ (b i) (b j) = -(1 / (d : ℝ))) :
    LinearIndependent ℝ (fun k : Fin d => b k.succ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have h0 : inner ℝ (b 0) (∑ k : Fin d, c k • b k.succ) = 0 := by
    rw [hc, inner_zero_right]
  rw [inner_sum] at h0
  have h0_eval : (∑ k : Fin d, inner ℝ (b 0) (c k • b k.succ)) =
      -(1 / (d : ℝ)) * ∑ k : Fin d, c k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [inner_smul_right, hb_inner 0 k.succ (Fin.succ_ne_zero k).symm, mul_comm]
  rw [h0_eval] at h0
  have hcsum : ∑ k : Fin d, c k = 0 := by
    have hne : -(1 / (d : ℝ)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hd_ne)
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hm : inner ℝ (b m.succ) (∑ k : Fin d, c k • b k.succ) = 0 := by
    rw [hc, inner_zero_right]
  rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)] at hm
  have hself : inner ℝ (b m.succ) (c m • b m.succ) = c m := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hb_norm m.succ]; ring
  have hrest : ∑ k ∈ Finset.univ.erase m, inner ℝ (b m.succ) (c k • b k.succ) =
      -(1 / (d : ℝ)) * (-c m) := by
    have hc_er : ∀ k ∈ Finset.univ.erase m,
        inner ℝ (b m.succ) (c k • b k.succ) = -(1 / (d : ℝ)) * c k := by
      intro k hk
      have hne : m.succ ≠ k.succ := (Fin.succ_injective _).ne (Finset.ne_of_mem_erase hk).symm
      rw [inner_smul_right, hb_inner m.succ k.succ hne, mul_comm]
    rw [Finset.sum_congr rfl hc_er, ← Finset.mul_sum]
    have her : ∑ k ∈ Finset.univ.erase m, c k = -c m := by
      have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ m)
      linarith
    rw [her]
  rw [hself, hrest] at hm
  have hfactor : (1 + 1 / (d : ℝ)) * c m = 0 := by linarith
  exact (mul_eq_zero.mp hfactor).resolve_left (by positivity)

private lemma dim_one_case (s t : Simplex ℝ (Space 1) 1)
    (hs : s.incenter = 0) (ht : t.incenter = 0) (hr : s.inradius = t.inradius) :
    s.closedInterior ⊆ (LinearIsometryEquiv.refl ℝ (Space 1)) ⁻¹' t.closedInterior := by
  let e₀ : Space 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hunit (v : Space 1) (hv : ‖v‖ = 1) : v = e₀ ∨ v = -e₀ := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
    rcases sq_eq_one_iff.mp hsq with hv0 | hv0
    · left
      ext i; fin_cases i; simp [e₀, hv0]
    · right
      ext i; fin_cases i; simp [e₀, hv0]
  have hpair (q : Simplex ℝ (Space 1) 1) (hq : q.incenter = 0) :
      (facetNormal q 0 = e₀ ∧ facetNormal q 1 = -e₀) ∨
      (facetNormal q 0 = -e₀ ∧ facetNormal q 1 = e₀) := by
    have h0 := hunit (facetNormal q 0) (facetNormal_norm q 0)
    have h1 := hunit (facetNormal q 1) (facetNormal_norm q 1)
    have hne : facetNormal q 0 ≠ facetNormal q 1 := by
      intro heq
      let B : ℝ := ∑ i : Fin 2, ‖q.points i‖
      have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
      let y : Space 1 := -((B + 1) • facetNormal q 0)
      have hmem : y ∈ q.closedInterior := by
        rw [mem_closedInterior_iff_inner q hq]
        intro i
        have hfi : facetNormal q i = facetNormal q 0 := by
          fin_cases i
          · rfl
          · exact heq.symm
        rw [hfi]
        dsimp only [y]
        rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, facetNormal_norm]
        linarith [q.inradius_pos]
      have hbd := closedInterior_norm_bound q hmem
      dsimp only [y] at hbd
      rw [norm_neg, norm_smul, facetNormal_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < B + 1)] at hbd
      linarith
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact False.elim (hne (h0.trans h1.symm))
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact False.elim (hne (h0.trans h1.symm))
  intro x hx
  change x ∈ t.closedInterior
  rw [mem_closedInterior_iff_inner s hs] at hx
  rw [mem_closedInterior_iff_inner t ht, ← hr]
  have hs_both : inner ℝ e₀ x ≤ s.inradius ∧ inner ℝ (-e₀) x ≤ s.inradius := by
    rcases hpair s hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨h0 ▸ hx 0, h1 ▸ hx 1⟩
    · exact ⟨h1 ▸ hx 1, h0 ▸ hx 0⟩
  intro i
  rcases hpair t ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · fin_cases i
    · change inner ℝ (facetNormal t 0) x ≤ s.inradius; rw [h0]; exact hs_both.1
    · change inner ℝ (facetNormal t 1) x ≤ s.inradius; rw [h1]; exact hs_both.2
  · fin_cases i
    · change inner ℝ (facetNormal t 0) x ≤ s.inradius; rw [h0]; exact hs_both.2
    · change inner ℝ (facetNormal t 1) x ≤ s.inradius; rw [h1]; exact hs_both.1

theorem h3_proof :
    ∀ (d : ℕ) [NeZero d] (s t : Simplex ℝ (Space d) d),
    s.Equilateral → s.incenter = 0 → t.incenter = 0 → s.inradius = t.inradius →
    (∃ U : (Space d ≃ₗᵢ[ℝ] Space d),
      LinearMap.det U.toLinearEquiv.toLinearMap = 1 ∧
      s.closedInterior ⊆ U ⁻¹' t.closedInterior) ∨
    ∃ (R : ℝ) (k : ℕ) (U : Fin k → (Space d ≃ₗᵢ[ℝ] Space d)),
      (∀ j, LinearMap.det (U j).toLinearEquiv.toLinearMap = 1) ∧
      s.closedInterior ⊆ Metric.closedBall 0 R ∧
      Metric.closedBall 0 R ⊆ ⋃ j, U j ⁻¹' t.closedInterior := by
  intro d hd_inst s t heq hs ht hr
  have hd_pos_nat : 0 < d := Nat.pos_of_neZero d
  by_cases hd1 : d = 1
  · subst hd1
    exact Or.inl ⟨LinearIsometryEquiv.refl ℝ (Space 1), LinearMap.det_id, dim_one_case s t hs ht hr⟩
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let r : ℝ := s.inradius
  have hr_pos : 0 < r := s.inradius_pos
  obtain ⟨hu_norm, hu_inner, hs_pts⟩ := regular_facetNormal_properties s heq hs
  let u := facetNormal s
  let b := facetNormal t
  have hs_norm_le : ∀ x ∈ s.closedInterior, ‖x‖ ≤ (d : ℝ) * r := by
    intro x hx
    obtain ⟨w, hw1, hw_bd, rfl⟩ := closedInterior_convex_comb s hx
    calc ‖∑ i, w i • s.points i‖
        ≤ ∑ i, ‖w i • s.points i‖ := norm_sum_le _ _
      _ = ∑ i, w i * ((d : ℝ) * r) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_bd i).1, hs_pts i,
            norm_smul, hu_norm i, mul_one, Real.norm_eq_abs, abs_neg,
            abs_of_pos (mul_pos hd_pos hr_pos)]
      _ = (d : ℝ) * r := by
          rw [← Finset.sum_mul, hw1, one_mul]
  by_cases hex : ∃ i₀ : Fin (d + 1), (d : ℝ) * r < ‖t.points i₀‖
  · classical
    obtain ⟨i₀, hi₀⟩ := hex
    let M : ℝ := ‖t.points i₀‖
    have hM_gt : (d : ℝ) * r < M := hi₀
    have hM_pos : 0 < M := lt_trans (mul_pos hd_pos hr_pos) hM_gt
    let R : ℝ := ((d : ℝ) * r + M) / 2
    have hR_lo : (d : ℝ) * r < R := by dsimp only [R]; linarith
    have hR_hi : R < M := by dsimp only [R]; linarith
    have hsR : s.closedInterior ⊆ Metric.closedBall 0 R := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hs_norm_le x hx).trans hR_lo.le
    let α : ℝ := (R + M) / (2 * M)
    have hα_pos : 0 < α := div_pos (by linarith [hR_lo, mul_pos hd_pos hr_pos, hM_pos]) (by positivity)
    have hα_lt1 : α < 1 := by
      dsimp only [α]
      rw [div_lt_one (by positivity)]
      linarith
    let z₀ : Space d := α • t.points i₀
    have hz₀_norm : ‖z₀‖ = (R + M) / 2 := by
      dsimp only [z₀, α]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      change (R + M) / (2 * M) * M = (R + M) / 2
      field_simp [hM_pos.ne']
    have hz₀_gt_R : R < ‖z₀‖ := by rw [hz₀_norm]; linarith
    have hz₀_pos : 0 < ‖z₀‖ := lt_trans (lt_trans (mul_pos hd_pos hr_pos) hR_lo) hz₀_gt_R
    have hpt_mem : t.points i₀ ∈ t.closedInterior := by
      rw [OMA.R_mo_211376_R1.closed_iff]
      intro j
      by_cases hji : i₀ = j
      · subst hji
        rw [t.signedInfDist_apply_self]
        exact norm_nonneg _
      · rw [t.signedInfDist_apply_of_ne hji]
    rw [mem_closedInterior_iff_inner t ht, ← hr] at hpt_mem
    let W : Set (Space d) := ⋂ j : Fin (d + 1), {x | inner ℝ (b j) x < r}
    have hW_open : IsOpen W :=
      isOpen_iInter_of_finite fun j => isOpen_lt ((innerSL ℝ (b j)).continuous) continuous_const
    have hW_sub : W ⊆ t.closedInterior := by
      intro x hx
      rw [mem_closedInterior_iff_inner t ht, ← hr]
      intro j
      exact le_of_lt (Set.mem_iInter.mp hx j)
    have hseg_W : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c • z₀ ∈ W := by
      intro c hc0 hc1
      rw [Set.mem_iInter]
      intro j
      change inner ℝ (b j) (c • (α • t.points i₀)) < r
      rw [inner_smul_right, inner_smul_right]
      have hbj : inner ℝ (b j) (t.points i₀) ≤ r := hpt_mem j
      have hca0 : 0 ≤ c * α := mul_nonneg hc0 hα_pos.le
      have hca1 : c * α < 1 := by nlinarith
      by_cases hsign : inner ℝ (b j) (t.points i₀) ≤ 0
      · have : c * (α * inner ℝ (b j) (t.points i₀)) ≤ 0 := by
          rw [← mul_assoc]
          exact mul_nonpos_of_nonneg_of_nonpos hca0 hsign
        linarith
      · push Not at hsign
        calc c * (α * inner ℝ (b j) (t.points i₀))
            = (c * α) * inner ℝ (b j) (t.points i₀) := (mul_assoc _ _ _).symm
          _ ≤ (c * α) * r := mul_le_mul_of_nonneg_left hbj hca0
          _ < 1 * r := mul_lt_mul_of_pos_right hca1 hr_pos
          _ = r := one_mul r
    let Rot := {U : Space d ≃ₗᵢ[ℝ] Space d // LinearMap.det U.toLinearEquiv.toLinearMap = 1}
    have hcover_all : Metric.closedBall (0 : Space d) R ⊆ ⋃ g : Rot, g.val ⁻¹' W := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      let c : ℝ := ‖x‖ / ‖z₀‖
      have hc0 : 0 ≤ c := div_nonneg (norm_nonneg x) hz₀_pos.le
      have hc1 : c ≤ 1 := div_le_one_of_le₀ (hx.trans hz₀_gt_R.le) hz₀_pos.le
      have hnorm_eq : ‖x‖ = ‖c • z₀‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        dsimp only [c]
        exact (div_mul_cancel₀ ‖x‖ hz₀_pos.ne').symm
      obtain ⟨U, hU_det, hUx⟩ := exists_so_eq_of_norm_eq hd2 hnorm_eq
      refine Set.mem_iUnion.mpr ⟨⟨U, hU_det⟩, ?_⟩
      change U x ∈ W
      rw [hUx]
      exact hseg_W c hc0 hc1
    obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : Space d) R).elim_finite_subcover
      (fun g : Rot => g.val ⁻¹' W) (fun g => hW_open.preimage g.val.continuous) hcover_all
    let e : Fin F.card ≃ F := F.equivFin.symm
    refine Or.inr ⟨R, F.card, fun j => (e j).val.val, fun j => (e j).val.property, hsR, ?_⟩
    intro x hx
    have hxF := hF hx
    simp only [Set.mem_iUnion] at hxF ⊢
    obtain ⟨g, hgF, hgx⟩ := hxF
    refine ⟨e.symm ⟨g, hgF⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hW_sub hgx
  · push Not at hex
    let w : Fin (d + 1) → ℝ := t.excenterWeights ∅
    have hw_sum : ∑ i, w i = 1 := t.excenterExists_empty.sum_excenterWeights_eq_one
    have hw_pos : ∀ i, 0 < w i := t.excenterWeights_empty_pos
    have hr_wh : ∀ i : Fin (d + 1), r = w i * t.height i := by
      intro i
      have h1 : t.signedInfDist i t.incenter = t.inradius := t.signedInfDist_incenter i
      rw [t.incenter_eq_affineCombination, t.signedInfDist_affineCombination i hw_sum] at h1
      have h2 : ‖t.points i -ᵥ (t.faceOpposite i).orthogonalProjectionSpan (t.points i)‖ =
          t.height i := by
        simp [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub]
      rw [h2, ← hr] at h1
      exact h1.symm
    have hheight_le : ∀ i : Fin (d + 1), t.height i ≤ ((d : ℝ) + 1) * r := by
      intro i
      have hoff := facetNormal_offset t ht i (t.points i)
      rw [t.signedInfDist_apply_self] at hoff
      have hht : ‖t.points i -ᵥ (t.faceOpposite i).orthogonalProjectionSpan (t.points i)‖ =
          t.height i := by
        simp [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub]
      rw [hht, ← hr] at hoff
      have hcs : inner ℝ (-b i) (t.points i) ≤ ‖-b i‖ * ‖t.points i‖ :=
        real_inner_le_norm (-b i) (t.points i)
      rw [inner_neg_left, norm_neg, facetNormal_norm t i, one_mul] at hcs
      have hpt_le : ‖t.points i‖ ≤ (d : ℝ) * r := hex i
      linarith
    have hw_ge : ∀ i : Fin (d + 1), 1 / ((d : ℝ) + 1) ≤ w i := by
      intro i
      have h1 : r ≤ w i * (((d : ℝ) + 1) * r) := by
        calc r = w i * t.height i := hr_wh i
          _ ≤ w i * (((d : ℝ) + 1) * r) :=
              mul_le_mul_of_nonneg_left (hheight_le i) (hw_pos i).le
      have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
      rw [div_le_iff₀ hd1_pos]
      have h2 : 1 * r ≤ (w i * ((d : ℝ) + 1)) * r := by linarith
      exact le_of_mul_le_mul_right h2 hr_pos
    have hw_eq : ∀ i : Fin (d + 1), w i = 1 / ((d : ℝ) + 1) := by
      intro i
      by_contra hne
      have hlt : 1 / ((d : ℝ) + 1) < w i := lt_of_le_of_ne (hw_ge i) (Ne.symm hne)
      have hsum_lt : ∑ _k : Fin (d + 1), (1 / ((d : ℝ) + 1)) < ∑ k : Fin (d + 1), w k :=
        Finset.sum_lt_sum (fun k _ => hw_ge k) ⟨i, Finset.mem_univ i, hlt⟩
      have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
      have hconst : ∑ _k : Fin (d + 1), (1 / ((d : ℝ) + 1)) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [hd1_ne]
      rw [hconst, hw_sum] at hsum_lt
      exact lt_irrefl 1 hsum_lt
    have hheight_eq : ∀ i : Fin (d + 1), t.height i = ((d : ℝ) + 1) * r := by
      intro i
      have h1 := hr_wh i
      rw [hw_eq i] at h1
      have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hd1_ne] at h1
      linarith
    have ht_pts : ∀ i : Fin (d + 1), t.points i = -((d : ℝ) * r) • b i := by
      intro i
      have hoff := facetNormal_offset t ht i (t.points i)
      rw [t.signedInfDist_apply_self] at hoff
      have hht : ‖t.points i -ᵥ (t.faceOpposite i).orthogonalProjectionSpan (t.points i)‖ =
          t.height i := by
        simp [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub]
      rw [hht, ← hr, hheight_eq i] at hoff
      have hin : inner ℝ (b i) (t.points i) = -((d : ℝ) * r) := by linarith
      have hsq_le : ‖t.points i - (-((d : ℝ) * r) • b i)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (b i) (t.points i),
          hin, norm_smul, facetNormal_norm t i, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_pos (mul_pos hd_pos hr_pos)]
        have hpt_sq : ‖t.points i‖ ^ 2 ≤ ((d : ℝ) * r) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (t.points i), mul_pos hd_pos hr_pos]) (hex i)
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm hsq_le (sq_nonneg _))))
    have hb_norm : ∀ i, ‖b i‖ = 1 := facetNormal_norm t
    have hb_inner : ∀ i j, i ≠ j → inner ℝ (b i) (b j) = -(1 / (d : ℝ)) := by
      intro i j hij
      have hoff := facetNormal_offset t ht i (t.points j)
      rw [t.signedInfDist_apply_of_ne hij.symm, ← hr, ht_pts j, neg_smul,
        inner_neg_right, inner_smul_right] at hoff
      have h1 : ((d : ℝ) * r) * inner ℝ (b i) (b j) = -r := by linarith
      rw [eq_neg_iff_add_eq_zero]
      have hdr_ne : (d : ℝ) * r ≠ 0 := mul_ne_zero hd_ne hr_pos.ne'
      apply mul_left_cancel₀ hdr_ne
      rw [mul_add, h1, mul_zero]
      field_simp [hd_ne]
      ring
    have hu_sum : ∑ i : Fin (d + 1), u i = 0 := equiangular_sum_zero hu_norm hu_inner
    have hb_sum : ∑ i : Fin (d + 1), b i = 0 := equiangular_sum_zero hb_norm hb_inner
    have hu_li : LinearIndependent ℝ (fun k : Fin d => u k.succ) :=
      equiangular_succ_li hu_norm hu_inner
    have hb_li : LinearIndependent ℝ (fun k : Fin d => b k.succ) :=
      equiangular_succ_li hb_norm hb_inner
    have hfinrank : Fintype.card (Fin d) = finrank ℝ (Space d) := by
      simp [Space]
    let uBasis : Basis (Fin d) ℝ (Space d) :=
      basisOfLinearIndependentOfCardEqFinrank hu_li hfinrank
    let bBasis : Basis (Fin d) ℝ (Space d) :=
      basisOfLinearIndependentOfCardEqFinrank hb_li hfinrank
    have huBasis_apply (k : Fin d) : uBasis k = u k.succ := by
      simp [uBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hbBasis_apply (k : Fin d) : bBasis k = b k.succ := by
      simp [bBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    let L : Space d ≃ₗ[ℝ] Space d := uBasis.equiv bBasis (Equiv.refl (Fin d))
    have hL_succ (k : Fin d) : L (u k.succ) = b k.succ := by
      rw [← huBasis_apply k]
      simp [L, hbBasis_apply]
    have hL_all (i : Fin (d + 1)) : L (u i) = b i := by
      refine Fin.cases ?_ hL_succ i
      have hu0 : u 0 = -∑ k : Fin d, u k.succ := by
        have := hu_sum
        rw [Fin.sum_univ_succ] at this
        exact eq_neg_of_add_eq_zero_left this
      have hb0 : b 0 = -∑ k : Fin d, b k.succ := by
        have := hb_sum
        rw [Fin.sum_univ_succ] at this
        exact eq_neg_of_add_eq_zero_left this
      rw [hu0, hb0, map_neg, map_sum]
      simp [hL_succ]
    have hgram_succ (k l : Fin d) :
        inner ℝ (b k.succ) (b l.succ) = inner ℝ (u k.succ) (u l.succ) := by
      by_cases hkl : k = l
      · subst hkl
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb_norm, hu_norm]
      · have hne : k.succ ≠ l.succ := (Fin.succ_injective _).ne hkl
        rw [hb_inner _ _ hne, hu_inner _ _ hne]
    have hL_norm (x : Space d) : ‖L x‖ = ‖x‖ := by
      have hx_rep : x = ∑ k : Fin d, (uBasis.repr x k) • u k.succ := by
        conv_lhs => rw [← uBasis.sum_repr x]
        simp [huBasis_apply]
      have hLx_rep : L x = ∑ k : Fin d, (uBasis.repr x k) • b k.succ := by
        conv_lhs => rw [hx_rep]
        rw [map_sum]
        simp [map_smul, hL_succ]
      have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        conv_lhs => rw [hLx_rep]
        conv_rhs => rw [hx_rep]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, hgram_succ]
      nlinarith [norm_nonneg (L x), norm_nonneg x]
    let V₀ : Space d ≃ₗᵢ[ℝ] Space d := { L with norm_map' := hL_norm }
    have hV₀_all (i : Fin (d + 1)) : V₀ (u i) = b i := hL_all i
    rcases det_isometry_sq V₀ with hdet1 | hdet_neg1
    · refine Or.inl ⟨V₀, hdet1, ?_⟩
      intro x hx
      change V₀ x ∈ t.closedInterior
      rw [mem_closedInterior_iff_inner s hs] at hx
      rw [mem_closedInterior_iff_inner t ht, ← hr]
      intro i
      change inner ℝ (b i) (V₀ x) ≤ s.inradius
      rw [← hV₀_all i, V₀.inner_map_map (u i) x]
      exact hx i
    · let i1 : Fin (d + 1) := ⟨1, by omega⟩
      have h01 : (0 : Fin (d + 1)) ≠ i1 := by
        intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
      let w₀ : Space d := u 0 - u i1
      have hw₀_sq : ‖w₀‖ ^ 2 = 2 * (1 + 1 / (d : ℝ)) := by
        dsimp only [w₀]
        rw [norm_sub_sq_real, hu_norm 0, hu_norm i1, hu_inner 0 i1 h01]
        ring
      have hw₀_pos : 0 < ‖w₀‖ ^ 2 := by rw [hw₀_sq]; positivity
      have hw₀_ne : w₀ ≠ 0 := by
        intro hz; rw [hz, norm_zero] at hw₀_pos; norm_num at hw₀_pos
      let S₀ := householder w₀
      have hS₀_swap (i : Fin (d + 1)) : S₀ (u (Equiv.swap 0 i1 i)) = u i := by
        by_cases hi0 : i = 0
        · subst hi0
          rw [Equiv.swap_apply_left]
          dsimp only [S₀]
          rw [householder_apply]
          have hin : inner ℝ w₀ (u i1) = -(1 + 1 / (d : ℝ)) := by
            dsimp only [w₀]
            rw [inner_sub_left, hu_inner 0 i1 h01, real_inner_self_eq_norm_sq, hu_norm i1]
            ring
          have hdiv : inner ℝ w₀ (u i1) / ‖w₀‖ ^ 2 = -((1 : ℝ) / 2) := by
            rw [hin, hw₀_sq]
            field_simp [(show 1 + 1 / (d : ℝ) ≠ 0 by positivity)]
          rw [hdiv, smul_smul]
          norm_num
          dsimp only [w₀]
          abel
        · by_cases hi1 : i = i1
          · subst hi1
            rw [Equiv.swap_apply_right]
            dsimp only [S₀]
            rw [householder_apply]
            have hin : inner ℝ w₀ (u 0) = 1 + 1 / (d : ℝ) := by
              dsimp only [w₀]
              rw [inner_sub_left, real_inner_self_eq_norm_sq, hu_norm 0,
                hu_inner i1 0 h01.symm]
              ring
            have hdiv : inner ℝ w₀ (u 0) / ‖w₀‖ ^ 2 = (1 : ℝ) / 2 := by
              rw [hin, hw₀_sq]
              field_simp [(show 1 + 1 / (d : ℝ) ≠ 0 by positivity)]
            rw [hdiv, smul_smul]
            norm_num
            dsimp only [w₀]
            abel
          · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
            dsimp only [S₀]
            rw [householder_apply]
            have hin : inner ℝ w₀ (u i) = 0 := by
              dsimp only [w₀]
              rw [inner_sub_left, hu_inner 0 i (Ne.symm hi0), hu_inner i1 i (Ne.symm hi1),
                sub_self]
            rw [hin, zero_div, zero_smul, smul_zero, sub_zero]
      let V₁ : Space d ≃ₗᵢ[ℝ] Space d := S₀.trans V₀
      have hV₁_det : LinearMap.det V₁.toLinearEquiv.toLinearMap = 1 := by
        dsimp only [V₁]
        rw [det_trans, hdet_neg1, householder_det hw₀_ne]
        norm_num
      refine Or.inl ⟨V₁, hV₁_det, ?_⟩
      intro x hx
      change V₁ x ∈ t.closedInterior
      rw [mem_closedInterior_iff_inner s hs] at hx
      rw [mem_closedInterior_iff_inner t ht, ← hr]
      intro i
      have hV₁_map : V₁ (u (Equiv.swap 0 i1 i)) = b i := by
        change V₀ (S₀ (u (Equiv.swap 0 i1 i))) = b i
        rw [hS₀_swap i, hV₀_all i]
      change inner ℝ (b i) (V₁ x) ≤ s.inradius
      rw [← hV₁_map, V₁.inner_map_map (u (Equiv.swap 0 i1 i)) x]
      exact hx (Equiv.swap 0 i1 i)

end OMA.P_mo_211376_R1_H3

theorem OMA.solution : OMA.R_mo_211376_R1.H3 :=
  OMA.P_mo_211376_R1_H3.h3_proof
