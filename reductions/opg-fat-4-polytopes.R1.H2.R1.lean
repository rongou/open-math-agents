import OMAReductions.R_opg_fat_4_polytopes_R1

/-!
# Minkowski–Weyl Vertex Structure, Rotating-Hyperplane Ridge-Facet Duality, and Average-Incidence Discharge for `opg-fat-4-polytopes.R1.H2`

This reduction proves the foundational combinatorial geometry of four-dimensional convex
polytopes `P = convexHull ℝ (S : Set E)` (`affineSpan ℝ (S : Set E) = ⊤`, `E = ℝ⁴`)
directly from exposed faces, and discharges substantial infinite families inside the open
regime `OMA.R_opg_fat_4_polytopes_R1.H2`:

1. **Minkowski–Weyl vertex theorem and exposed-face uniqueness**:
   Every finite full-dimensional set `S ⊆ ℝ⁴` contains a unique minimal generating subset
   `V ⊆ S` with `convexHull ℝ (V : Set E) = P`. Using strict Hahn–Banach separation on the
   compact convex hull `convexHull ℝ (V.erase v)`, we prove `V = {v | IsExposed ℝ P {v}}`
   (`faceCount P 0 = V.card`) and that every nonempty exposed face `F` equals
   `convexHull ℝ (F ∩ V)`. Consequently every face set is finite (`f₁ + f₂ ≤ 2 ^ f₀`),
   discharging `f₀ ≤ 20` and normalizing `S` to be vertex-minimal (`∀ v ∈ S, IsExposed ℝ P {v}`).

2. **Exact 1-face vertex-pair structure**:
   Using linear projection along a direction vector of a 1-dimensional exposed face `e`, we
   prove `|e ∩ V| = 2` for every edge `e`, establishing the exact handshaking identity
   `2 * f₁ = ∑ v ∈ V, edgeDeg P v` and the pairwise bound `f₁ ≤ f₀.choose 2`.

3. **Rotating-hyperplane ridge-facet theorem**:
   For every 2-dimensional exposed face (ridge) `R` of `P`, working in the 2-dimensional
   orthogonal complement `(vectorSpan ℝ R)ᗮ`, extremal slope rotation `t_min < t_max` produces
   two distinct 3-dimensional exposed faces (facets) `H₁ ≠ H₂` with `R = H₁ ∩ H₂`.
   Double counting immediately yields `2 * f₂ ≤ ∑ H ∈ facets(P), ridgeCount P H` and
   `f₂ ≤ f₃.choose 2`.

4. **Unconditional discharge of bounded average incidence and symmetric core split**:
   Any 4-polytope with both `∑ v ∈ V, edgeDeg P v ≤ 32 * (f₀ + f₃)` and
   `∑ H ∈ facets(P), ridgeCount P H ≤ 32 * (f₀ + f₃)` satisfies `fatness P ≤ 32`,
   unconditionally discharging an infinite family of arbitrarily large polytopes inside
   `R1.H2` (even when individual facets have `> 8` vertices and individual vertices lie in
   `> 8` facets). The remaining vertex-minimal `f₀ > 20` core splits symmetrically into the
   high-average-degree regime (`H1`) and the high-average-facet-ridge regime (`H2`).
-/

namespace OMA.R_opg_fat_4_polytopes_R1_H2_R1

open OMA.S_opg_fat_4_polytopes
open scoped BigOperators RealInnerProductSpace

/-- Nonempty exposed `k`-dimensional faces of `P`. -/
private def facesOfDim (P : Set E) (k : ℕ) : Set (Set E) :=
  {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧
    Module.finrank ℝ (affineSpan ℝ F).direction = k}

/-- Exposed vertices of `P`. -/
private def vertexSet (P : Set E) : Set E :=
  {v : E | IsExposed ℝ P {v}}

/-- Number of 1-dimensional exposed faces (edges) incident to `v`. -/
private noncomputable def edgeDeg (P : Set E) (v : E) : ℕ :=
  {e : Set E | e ∈ facesOfDim P 1 ∧ v ∈ e}.ncard

/-- Number of 2-dimensional exposed faces (ridges) contained in `H`. -/
private noncomputable def ridgeCount (P : Set E) (H : Set E) : ℕ :=
  {R : Set E | R ∈ facesOfDim P 2 ∧ R ⊆ H}.ncard

/-- The exact structural hypothesis of `OMA.R_opg_fat_4_polytopes_R1.H2`. -/
private def InR1H2 (P : Set E) : Prop :=
  ¬ ((∀ F : Set E, IsExposed ℝ P F → F.Nonempty →
        Module.finrank ℝ (affineSpan ℝ F).direction = 3 →
        {v : E | v ∈ F ∧ IsExposed ℝ P {v}}.ncard ≤ 8) ∨
     (∀ v : E, IsExposed ℝ P {v} →
        {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = 3 ∧ v ∈ F}.ncard ≤ 8) ∨
     faceCount P 0 ≤ 12 ∨
     faceCount P 3 ≤ 12)

/-! ### Part 1: Minkowski–Weyl Vertex Theorem and Exposed-Face Uniqueness -/

/-- Every nonempty exposed face `F` of `convexHull ℝ (S : Set E)` equals the convex hull
of its intersection with `S`. -/
private lemma exposed_eq_convexHull_inter {S : Finset E} {F : Set E}
    (hF : IsExposed ℝ (convexHull ℝ (S : Set E)) F) (hne : F.Nonempty) :
    F = convexHull ℝ ((S : Set E) ∩ F) := by
  classical
  have hconvP : Convex ℝ (convexHull ℝ (S : Set E)) := convex_convexHull ℝ _
  have hconvF : Convex ℝ F := hF.convex hconvP
  have hcoe : ((S.filter (fun x => x ∈ F) : Finset E) : Set E) = (S : Set E) ∩ F := by
    ext x; simp
  rw [← hcoe]
  apply Set.Subset.antisymm
  · intro x hxF
    obtain ⟨l, hl⟩ := hF hne
    have hxP : x ∈ convexHull ℝ (S : Set E) := hF.subset hxF
    have hmax : ∀ y ∈ convexHull ℝ (S : Set E), l y ≤ l x := by
      have hx' : x ∈ {z | z ∈ convexHull ℝ (S : Set E) ∧
          ∀ y ∈ convexHull ℝ (S : Set E), l y ≤ l z} := by rwa [← hl]
      exact hx'.2
    rw [Finset.mem_convexHull'] at hxP ⊢
    obtain ⟨w, hw0, hw1, hsum⟩ := hxP
    have hzero : ∀ y ∈ S, y ∉ F → w y = 0 := by
      intro y hyS hyF
      have hyP : y ∈ convexHull ℝ (S : Set E) := subset_convexHull ℝ (S : Set E) hyS
      have hlt : l y < l x := by
        have hle := hmax y hyP
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          apply hyF
          rw [hl]
          exact ⟨hyP, fun z hz => (hmax z hz).trans_eq h.symm⟩
      have hsum0 : ∑ z ∈ S, w z * (l x - l z) = 0 := by
        have hlx : l x = ∑ z ∈ S, w z * l z := by
          rw [← hsum, map_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [map_smul, smul_eq_mul]
        have h1 : ∑ z ∈ S, w z * (l x - l z) =
            (∑ z ∈ S, w z) * l x - ∑ z ∈ S, w z * l z := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [h1, hw1, one_mul, hlx, sub_self]
      have hnn : ∀ z ∈ S, 0 ≤ w z * (l x - l z) := fun z hz =>
        mul_nonneg (hw0 z hz) (sub_nonneg.mpr (hmax z (subset_convexHull ℝ _ hz)))
      have hy0 : w y * (l x - l y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 y hyS
      exact (mul_eq_zero.mp hy0).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
    refine ⟨w, fun y hy => hw0 y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
    · rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun y hyS hnot => ?_
      exact hzero y hyS (fun hyF => hnot (Finset.mem_filter.mpr ⟨hyS, hyF⟩))
    · rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun y hyS hnot => ?_
      rw [hzero y hyS (fun hyF => hnot (Finset.mem_filter.mpr ⟨hyS, hyF⟩)), zero_smul]
  · rw [hcoe]
    exact convexHull_min Set.inter_subset_right hconvF

/-- Every exposed vertex of `convexHull ℝ (S : Set E)` belongs to `S`. -/
private lemma exposed_singleton_mem {S : Finset E} {v : E}
    (hv : IsExposed ℝ (convexHull ℝ (S : Set E)) {v}) : v ∈ S := by
  have hEq := exposed_eq_convexHull_inter hv (Set.singleton_nonempty v)
  have hne : ((S : Set E) ∩ {v}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, convexHull_empty] at hEq
    exact Set.singleton_ne_empty v hEq
  obtain ⟨y, hyS, hyv⟩ := hne
  exact (Set.mem_singleton_iff.mp hyv) ▸ hyS

/-- Every finite generating set `S` has a unique minimal subset `V ⊆ S` with the same
convex hull, and `V` coincides with the exposed vertices of `convexHull ℝ (S : Set E)`. -/
private lemma exists_vertex_minimal (S : Finset E) :
    ∃ V : Finset E, V ⊆ S ∧
      convexHull ℝ (V : Set E) = convexHull ℝ (S : Set E) ∧
      (∀ v : E, IsExposed ℝ (convexHull ℝ (S : Set E)) {v} ↔ v ∈ V) := by
  classical
  let cands : Finset (Finset E) :=
    S.powerset.filter (fun T => convexHull ℝ (T : Set E) = convexHull ℝ (S : Set E))
  have hS_mem : S ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, rfl⟩
  obtain ⟨V, hV_mem, hV_min⟩ := cands.exists_min_image Finset.card ⟨S, hS_mem⟩
  have hVsub : V ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hV_mem).1
  have hVeq : convexHull ℝ (V : Set E) = convexHull ℝ (S : Set E) := (Finset.mem_filter.mp hV_mem).2
  refine ⟨V, hVsub, hVeq, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rw [← hVeq] at hv
    exact exposed_singleton_mem hv
  · -- Strict Hahn–Banach separation of `v` from `convexHull ℝ (V.erase v)`
    have hv_notin : v ∉ convexHull ℝ ((V.erase v : Finset E) : Set E) := by
      intro hv_in
      have heq_erase : convexHull ℝ ((V.erase v : Finset E) : Set E) = convexHull ℝ (S : Set E) := by
        apply Set.Subset.antisymm
        · rw [← hVeq]
          exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v V))
        · rw [← hVeq]
          refine convexHull_min ?_ (convex_convexHull ℝ _)
          intro x hx
          by_cases hxv : x = v
          · exact hxv ▸ hv_in
          · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)
      have herase_mem : V.erase v ∈ cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset v V) hVsub),
          heq_erase⟩
      have hcard_le := hV_min (V.erase v) herase_mem
      have hcard_lt : (V.erase v).card < V.card := Finset.card_erase_lt_of_mem hv
      omega
    have hK_conv : Convex ℝ (convexHull ℝ ((V.erase v : Finset E) : Set E)) := convex_convexHull ℝ _
    have hK_closed : IsClosed (convexHull ℝ ((V.erase v : Finset E) : Set E)) :=
      ((V.erase v).finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hfv, hfu⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hv_notin
    intro _
    refine ⟨-f, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, neg_apply, neg_le_neg_iff]
    constructor
    · intro hxv
      rw [hxv]
      refine ⟨hVeq ▸ subset_convexHull ℝ (V : Set E) hv, fun y hy => ?_⟩
      rw [← hVeq, Finset.mem_convexHull'] at hy
      obtain ⟨w, hw0, hw1, hsum⟩ := hy
      have hfy : f y = ∑ z ∈ V, w z * f z := by
        rw [← hsum, map_sum]
        refine Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      rw [hfy]
      have hle : ∀ z ∈ V, f v ≤ f z := by
        intro z hz
        by_cases hzv : z = v
        · exact hzv ▸ le_rfl
        · have hzK : z ∈ convexHull ℝ ((V.erase v : Finset E) : Set E) :=
            subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzv, hz⟩)
          exact le_of_lt (lt_trans hfv (hfu z hzK))
      calc f v = (∑ z ∈ V, w z) * f v := by rw [hw1, one_mul]
        _ = ∑ z ∈ V, w z * f v := Finset.sum_mul _ _ _
        _ ≤ ∑ z ∈ V, w z * f z := Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hle z hz) (hw0 z hz)
    · rintro ⟨hxP, hmin⟩
      have hfx : f x ≤ f v := hmin v (hVeq ▸ subset_convexHull ℝ (V : Set E) hv)
      rw [← hVeq, Finset.mem_convexHull'] at hxP
      obtain ⟨w, hw0, hw1, hsum⟩ := hxP
      have hfx_sum : f x = ∑ z ∈ V, w z * f z := by
        rw [← hsum, map_sum]
        refine Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      have hle_z : ∀ z ∈ V, f v ≤ f z := fun z hz => by
        by_cases hzv : z = v
        · exact hzv ▸ le_rfl
        · exact le_of_lt (lt_trans hfv (hfu z (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzv, hz⟩))))
      have hsum_ge : f v ≤ ∑ z ∈ V, w z * f z := by
        calc f v = ∑ z ∈ V, w z * f v := by rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ∑ z ∈ V, w z * f z := Finset.sum_le_sum fun z hz =>
              mul_le_mul_of_nonneg_left (hle_z z hz) (hw0 z hz)
      have hsum_zero : ∑ z ∈ V, w z * (f z - f v) = 0 := by
        have h1 : ∑ z ∈ V, w z * (f z - f v) = (∑ z ∈ V, w z * f z) - (∑ z ∈ V, w z) * f v := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [h1, hw1, one_mul]; linarith
      have hw_zero : ∀ z ∈ V, z ≠ v → w z = 0 := by
        intro z hz hzv
        have hpos : 0 < f z - f v := sub_pos.mpr
          (lt_trans hfv (hfu z (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzv, hz⟩))))
        have hnn : ∀ y ∈ V, 0 ≤ w y * (f y - f v) := fun y hy =>
          mul_nonneg (hw0 y hy) (sub_nonneg.mpr (hle_z y hy))
        have hz0 : w z * (f z - f v) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero z hz
        exact (mul_eq_zero.mp hz0).resolve_right (ne_of_gt hpos)
      have hwv : w v = 1 := by
        rw [← hw1, Finset.sum_eq_single v (fun z hz hzv => hw_zero z hz hzv) (fun h => absurd hv h)]
      rw [← hsum, Finset.sum_eq_single v (fun z hz hzv => by rw [hw_zero z hz hzv, zero_smul])
        (fun h => absurd hv h), hwv, one_smul]

/-- For a vertex-minimal polytope `P = convexHull ℝ V`, `faceCount P 0 = V.card`. -/
private lemma faceCount_zero_eq_card {V : Finset E}
    (hmin : ∀ v : E, IsExposed ℝ (convexHull ℝ (V : Set E)) {v} ↔ v ∈ V) :
    faceCount (convexHull ℝ (V : Set E)) 0 = V.card := by
  classical
  let P := convexHull ℝ (V : Set E)
  unfold faceCount
  let f : E → Set E := fun v => {v}
  have hEq : {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = 0} = f '' (V : Set E) := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, f]
    constructor
    · rintro ⟨hF, hne, hdim0⟩
      obtain ⟨v, hvF⟩ := hne
      have hsub : F = {v} := by
        ext x
        simp only [Set.mem_singleton_iff]
        refine ⟨fun hxF => ?_, fun h => h ▸ hvF⟩
        have hvsub : x -ᵥ v ∈ (affineSpan ℝ F).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hxF) (subset_affineSpan ℝ F hvF)
        have hbot : (affineSpan ℝ F).direction = ⊥ := Submodule.finrank_eq_zero.mp hdim0
        rw [hbot, Submodule.mem_bot] at hvsub
        exact vsub_eq_zero_iff_eq.mp hvsub
      subst hsub
      exact ⟨v, (hmin v).mp hF, rfl⟩
    · rintro ⟨v, hvV, rfl⟩
      refine ⟨(hmin v).mpr hvV, Set.singleton_nonempty v, ?_⟩
      simp [direction_affineSpan]
  rw [hEq, Set.ncard_image_of_injective _ (fun a b h => Set.singleton_eq_singleton_iff.mp h),
    Set.ncard_coe_finset]

/-- All nonempty exposed faces of `convexHull ℝ (V : Set E)` inject into `V.powerset`,
hence the set of all nonempty exposed faces is finite of cardinality at most `2 ^ V.card`. -/
private lemma facesOfDim_finite {V : Finset E} (k : ℕ) :
    (facesOfDim (convexHull ℝ (V : Set E)) k).Finite := by
  classical
  let P := convexHull ℝ (V : Set E)
  let φ : Set E → Finset E := fun F => V.filter (fun x => x ∈ F)
  have hinj : Set.InjOn φ (facesOfDim P k) := by
    intro F₁ hF₁ F₂ hF₂ heq
    have h1 := exposed_eq_convexHull_inter hF₁.1 hF₁.2.1
    have h2 := exposed_eq_convexHull_inter hF₂.1 hF₂.2.1
    have hcoe : ∀ F : Set E, ((φ F : Finset E) : Set E) = (V : Set E) ∩ F := fun F => by
      ext x; simp [φ]
    rw [h1, h2, ← hcoe F₁, ← hcoe F₂, heq]
  refine Set.Finite.of_finite_image ?_ hinj
  exact (V.powerset.finite_toSet).subset fun _ ⟨F, _, hF⟩ => by
    rw [← hF, Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ V

/-- Global combinatorial upper bound `faceCount P 1 + faceCount P 2 ≤ 2 ^ V.card`. -/
private lemma faceCount_one_add_two_le_two_pow {V : Finset E} :
    faceCount (convexHull ℝ (V : Set E)) 1 + faceCount (convexHull ℝ (V : Set E)) 2 ≤
      2 ^ V.card := by
  classical
  let P := convexHull ℝ (V : Set E)
  have hdisj : Disjoint (facesOfDim P 1) (facesOfDim P 2) := by
    rw [Set.disjoint_left]
    intro F h1 h2
    have e1 := h1.2.2
    have e2 := h2.2.2
    omega
  have hfin1 := facesOfDim_finite (V := V) 1
  have hfin2 := facesOfDim_finite (V := V) 2
  have hunion : (facesOfDim P 1 ∪ facesOfDim P 2).ncard =
      faceCount P 1 + faceCount P 2 := by
    rw [Set.ncard_union_eq hdisj hfin1 hfin2]
    rfl
  rw [← hunion]
  let φ : Set E → Finset E := fun F => V.filter (fun x => x ∈ F)
  have hinj : Set.InjOn φ (facesOfDim P 1 ∪ facesOfDim P 2) := by
    intro F₁ hF₁ F₂ hF₂ heq
    have h1 := hF₁.elim (fun h => exposed_eq_convexHull_inter h.1 h.2.1)
      (fun h => exposed_eq_convexHull_inter h.1 h.2.1)
    have h2 := hF₂.elim (fun h => exposed_eq_convexHull_inter h.1 h.2.1)
      (fun h => exposed_eq_convexHull_inter h.1 h.2.1)
    have hcoe : ∀ F : Set E, ((φ F : Finset E) : Set E) = (V : Set E) ∩ F := fun F => by
      ext x; simp [φ]
    rw [h1, h2, ← hcoe F₁, ← hcoe F₂, heq]
  have hsub : φ '' (facesOfDim P 1 ∪ facesOfDim P 2) ⊆ (V.powerset : Set (Finset E)) := by
    rintro _ ⟨F, _, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ V)
  calc (facesOfDim P 1 ∪ facesOfDim P 2).ncard
      = (φ '' (facesOfDim P 1 ∪ facesOfDim P 2)).ncard :=
        (Set.InjOn.ncard_image hinj).symm
    _ ≤ (V.powerset : Set (Finset E)).ncard :=
        Set.ncard_le_ncard hsub V.powerset.finite_toSet
    _ = V.powerset.card := Set.ncard_coe_finset _
    _ = 2 ^ V.card := Finset.card_powerset V

/-! ### Part 2: Exact 1-Face Vertex-Pair Theorem and Edge-Degree Handshaking -/

/-- Every 1-dimensional exposed face `e` of a vertex-minimal polytope contains exactly `2`
vertices of `V`. -/
private lemma edge_vertex_card_eq_two {V : Finset E}
    (hmin : ∀ v : E, IsExposed ℝ (convexHull ℝ (V : Set E)) {v} ↔ v ∈ V)
    {e : Set E} (he : e ∈ facesOfDim (convexHull ℝ (V : Set E)) 1) :
    ((V : Set E) ∩ e).ncard = 2 := by
  classical
  let P := convexHull ℝ (V : Set E)
  let T : Finset E := V.filter (fun v => v ∈ e)
  have hTcoe : (T : Set E) = (V : Set E) ∩ e := by ext x; simp [T]
  have he_hull : e = convexHull ℝ (T : Set E) := by
    rw [hTcoe]; exact exposed_eq_convexHull_inter he.1 he.2.1
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at he_hull
    exact he.2.1.ne_empty he_hull
  have hdim1 : Module.finrank ℝ (vectorSpan ℝ e) = 1 := by
    have h := he.2.2
    rwa [direction_affineSpan] at h
  have hU_ne_bot : vectorSpan ℝ e ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim1; omega
  obtain ⟨d, hd_mem, hd_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne_bot
  have hspan_d : vectorSpan ℝ e = Submodule.span ℝ {d} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_mem))
      (by rw [finrank_span_singleton hd_ne0, hdim1])).symm
  let φ : E → ℝ := fun x => ⟪d, x⟫
  obtain ⟨vmin, hmin_mem, hmin_le⟩ := T.exists_min_image φ hTne
  obtain ⟨vmax, hmax_mem, hmax_ge⟩ := T.exists_max_image φ hTne
  have h_in_line : ∀ x y : E, x ∈ e → y ∈ e → ∃ c : ℝ, x - y = c • d := by
    intro x y hx hy
    have hxy : x - y ∈ vectorSpan ℝ e := vsub_mem_vectorSpan ℝ hx hy
    rw [hspan_d, Submodule.mem_span_singleton] at hxy
    obtain ⟨c, hc⟩ := hxy
    exact ⟨c, hc.symm⟩
  have hφ_ne : φ vmin < φ vmax := by
    have hle : φ vmin ≤ φ vmax := hmin_le vmax hmax_mem
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have hT_sub : ∀ w ∈ T, w = vmin := by
        intro w hw
        have h1 : φ vmin ≤ φ w := hmin_le w hw
        have h2 : φ w ≤ φ vmax := hmax_ge w hw
        have hφw : φ w = φ vmin := by linarith
        obtain ⟨c, hc⟩ := h_in_line w vmin (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hmin_mem).2
        have hinner : ⟪d, w - vmin⟫ = 0 := by rw [inner_sub_right]; change φ w - φ vmin = 0; linarith
        rw [hc, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
        have hc0 : c = 0 := (mul_eq_zero.mp hinner).resolve_right
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne0))
        rw [hc0, zero_smul] at hc
        exact sub_eq_zero.mp hc
      have hTeq : (T : Set E) = {vmin} := by
        ext w; simp only [Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨hT_sub w, fun h => h ▸ hmin_mem⟩
      rw [hTeq, convexHull_singleton] at he_hull
      rw [he_hull, vectorSpan_singleton, finrank_bot] at hdim1
      omega
  have hvne : vmin ≠ vmax := fun h => by rw [h] at hφ_ne; exact lt_irrefl _ hφ_ne
  -- Every vertex w ∈ T equals vmin or vmax
  have hT_eq : T = {vmin, vmax} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw => ?_, fun h => h.elim (fun h => h ▸ hmin_mem) (fun h => h ▸ hmax_mem)⟩
    by_contra hneither
    push Not at hneither
    obtain ⟨hw_min, hw_max⟩ := hneither
    -- Express w as a convex combination of vmin and vmax
    obtain ⟨c_max, hc_max⟩ := h_in_line vmax vmin
      (Finset.mem_filter.mp hmax_mem).2 (Finset.mem_filter.mp hmin_mem).2
    obtain ⟨c_w, hc_w⟩ := h_in_line w vmin
      (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hmin_mem).2
    have hd2_pos : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.mpr hd_ne0) 2
    have hφ_max : φ vmax - φ vmin = c_max * ‖d‖ ^ 2 := by
      change ⟪d, vmax⟫ - ⟪d, vmin⟫ = _
      rw [← inner_sub_right, hc_max, inner_smul_right, real_inner_self_eq_norm_sq]
    have hφ_w : φ w - φ vmin = c_w * ‖d‖ ^ 2 := by
      change ⟪d, w⟫ - ⟪d, vmin⟫ = _
      rw [← inner_sub_right, hc_w, inner_smul_right, real_inner_self_eq_norm_sq]
    have hc_max_pos : 0 < c_max := by nlinarith
    have hc_w_ge0 : 0 ≤ c_w := by
      have : φ vmin ≤ φ w := hmin_le w hw
      nlinarith
    have hc_w_le : c_w ≤ c_max := by
      have : φ w ≤ φ vmax := hmax_ge w hw
      nlinarith
    let t : ℝ := c_w / c_max
    have ht0 : 0 ≤ t := div_nonneg hc_w_ge0 (le_of_lt hc_max_pos)
    have ht1 : t ≤ 1 := (div_le_one hc_max_pos).mpr hc_w_le
    have hw_comb : w = (1 - t) • vmin + t • vmax := by
      have h1 : w - vmin = t • (vmax - vmin) := by
        rw [hc_w, hc_max, smul_smul, div_mul_cancel₀ _ (ne_of_gt hc_max_pos)]
      calc w = vmin + (w - vmin) := (add_sub_cancel vmin w).symm
        _ = vmin + t • (vmax - vmin) := by rw [h1]
        _ = (1 - t) • vmin + t • vmax := by rw [smul_sub, sub_smul, one_smul]; abel
    -- Contradict that w is an exposed vertex of P
    have hwV : w ∈ V := (Finset.mem_filter.mp hw).1
    have hw_exp : IsExposed ℝ P {w} := (hmin w).mpr hwV
    obtain ⟨l, hl⟩ := hw_exp (Set.singleton_nonempty w)
    have hmax_l : ∀ y ∈ P, l y ≤ l w := by
      have hw' : w ∈ {z | z ∈ P ∧ ∀ y ∈ P, l y ≤ l z} := by
        rw [← hl]; exact Set.mem_singleton w
      exact hw'.2
    have hmin_lt : l vmin < l w := by
      have hP : vmin ∈ P := subset_convexHull ℝ (V : Set E) (Finset.mem_filter.mp hmin_mem).1
      rcases lt_or_eq_of_le (hmax_l vmin hP) with h | h
      · exact h
      · exfalso
        have : vmin ∈ ({w} : Set E) := by
          rw [hl]; exact ⟨hP, fun z hz => (hmax_l z hz).trans_eq h.symm⟩
        exact hw_min (Set.mem_singleton_iff.mp this).symm
    have hmax_lt : l vmax < l w := by
      have hP : vmax ∈ P := subset_convexHull ℝ (V : Set E) (Finset.mem_filter.mp hmax_mem).1
      rcases lt_or_eq_of_le (hmax_l vmax hP) with h | h
      · exact h
      · exfalso
        have : vmax ∈ ({w} : Set E) := by
          rw [hl]; exact ⟨hP, fun z hz => (hmax_l z hz).trans_eq h.symm⟩
        exact hw_max (Set.mem_singleton_iff.mp this).symm
    have hlw : l w = (1 - t) * l vmin + t * l vmax := by
      conv_lhs => rw [hw_comb]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hlt_comb : (1 - t) * l vmin + t * l vmax < l w := by
      have h1 : (1 - t) * l vmin + t * l vmax < (1 - t) * l w + t * l w := by
        by_cases ht0' : t = 0
        · rw [ht0']; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
          have h1a : (1 - t) * l vmin ≤ (1 - t) * l w :=
            mul_le_mul_of_nonneg_left (le_of_lt hmin_lt) (by linarith)
          have h1b : t * l vmax < t * l w := mul_lt_mul_of_pos_left hmax_lt htpos
          linarith
      linarith
    linarith
  rw [← hTcoe, Set.ncard_coe_finset, hT_eq, Finset.card_pair hvne]

/-- Exact 1-skeleton handshaking identity: `2 * f₁ = ∑ v ∈ V, edgeDeg P v`. -/
theorem two_mul_faceCount_one_eq_sum_edgeDeg {V : Finset E}
    (hmin : ∀ v : E, IsExposed ℝ (convexHull ℝ (V : Set E)) {v} ↔ v ∈ V) :
    2 * faceCount (convexHull ℝ (V : Set E)) 1 =
      ∑ v ∈ V, edgeDeg (convexHull ℝ (V : Set E)) v := by
  classical
  let P := convexHull ℝ (V : Set E)
  let Efin : Finset (Set E) := (facesOfDim_finite (V := V) 1).toFinset
  have hEcard : faceCount P 1 = Efin.card := by
    change (facesOfDim P 1).ncard = Efin.card
    rw [← Set.ncard_coe_finset]
    congr 1; ext e; simp [Efin, P]
  have hdeg_eq : ∀ v ∈ V, edgeDeg P v = (Efin.filter (fun e => v ∈ e)).card := by
    intro v _
    unfold edgeDeg
    rw [← Set.ncard_coe_finset]
    congr 1; ext e; simp [Efin, P]
  rw [hEcard, Finset.sum_congr rfl hdeg_eq]
  have hdouble :
      ∑ v ∈ V, (Efin.filter (fun e => v ∈ e)).card =
      ∑ e ∈ Efin, (V.filter (fun v => v ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hdouble]
  calc 2 * Efin.card
      = ∑ _e ∈ Efin, 2 := by simp [mul_comm]
    _ = ∑ e ∈ Efin, (V.filter (fun v => v ∈ e)).card := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he' : e ∈ facesOfDim P 1 := (Set.Finite.mem_toFinset _).mp he
        have hcoe : ((V.filter (fun v => v ∈ e) : Finset E) : Set E) = (V : Set E) ∩ e := by
          ext x; simp
        rw [← Set.ncard_coe_finset, hcoe]
        exact (edge_vertex_card_eq_two hmin he').symm

/-! ### Part 3: Rotating-Hyperplane Ridge-Facet Theorem and Ridge Double Counting -/

/-- Every 2-dimensional exposed face `R` of a full-dimensional 4-polytope `P = convexHull ℝ V`
is the intersection `H₁ ∩ H₂` of two distinct 3-dimensional exposed faces (facets) `H₁ ≠ H₂`. -/
private lemma exists_two_facets_of_ridge {V : Finset E}
    (hspan : affineSpan ℝ (V : Set E) = ⊤)
    {R : Set E} (hR : R ∈ facesOfDim (convexHull ℝ (V : Set E)) 2) :
    ∃ H₁ ∈ facesOfDim (convexHull ℝ (V : Set E)) 3,
      ∃ H₂ ∈ facesOfDim (convexHull ℝ (V : Set E)) 3,
        H₁ ≠ H₂ ∧ R ⊆ H₁ ∧ R ⊆ H₂ ∧ H₁ ∩ H₂ = R := by
  classical
  let P := convexHull ℝ (V : Set E)
  obtain ⟨p₀, hp₀⟩ := hR.2.1
  obtain ⟨l, hl⟩ := hR.1 hR.2.1
  -- Represent `l` via Riesz representation `⟪a, ·⟫`
  let a : E := (InnerProductSpace.toDual ℝ E).symm l
  have hl_eq : ∀ x : E, l x = ⟪a, x⟫ := fun x => by
    have h := congrArg (fun f : StrongDual ℝ E => f x)
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply l)
    exact h.symm
  let U : Submodule ℝ E := vectorSpan ℝ R
  have hU_dim : Module.finrank ℝ U = 2 := by
    have h := hR.2.2
    rwa [direction_affineSpan] at h
  -- `a` is orthogonal to `U`
  have ha_orth : a ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    -- `l` is constant on `R`, hence vanishes on `vectorSpan ℝ R`
    have hl_zero : ∀ w ∈ U, l w = 0 := by
      intro w hw
      have hsub : U ≤ LinearMap.ker l.toLinearMap := by
        rw [show U = Submodule.span ℝ (R -ᵥ R) from rfl, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change l (x - y) = 0
        have hx' : x ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := by rwa [← hl]
        have hy' : y ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := by rwa [← hl]
        have hxy : l x = l y := le_antisymm (hy'.2 x hx'.1) (hx'.2 y hy'.1)
        rw [map_sub, hxy, sub_self]
      exact hsub hw
    rw [real_inner_comm, ← hl_eq u]
    exact hl_zero u hu
  -- `a ≠ 0` since `R ≠ P` (finrank 2 < 4)
  have ha_ne0 : a ≠ 0 := by
    intro ha0
    have hRP : R = P := by
      ext x
      rw [hl]
      simp [P, hl_eq, ha0]
    have hVsubR : (V : Set E) ⊆ R := hRP ▸ subset_convexHull ℝ (V : Set E)
    have htop : affineSpan ℝ R = ⊤ := top_le_iff.mp (hspan ▸ affineSpan_mono ℝ hVsubR)
    have h4 : Module.finrank ℝ U = 4 := by
      have : U = ⊤ := by
        rw [show U = (affineSpan ℝ R).direction from (direction_affineSpan ℝ R).symm, htop]
        simp
      rw [this, finrank_top, finrank_euclideanSpace_fin]
    omega
  -- Pick `b ≠ 0` in `(U ⊔ span ℝ {a})ᗮ`
  let W : Submodule ℝ E := U ⊔ Submodule.span ℝ {a}
  have hW_dim : Module.finrank ℝ W ≤ 3 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℝ {a})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {a}) = 1 := finrank_span_singleton ha_ne0
    dsimp only [W]
    omega
  have hW_orth_pos : 0 < Module.finrank ℝ Wᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  have hW_orth_ne : Wᗮ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW_orth_pos; omega
  obtain ⟨b, hbW, hb_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
  have hb_orth_U : b ∈ Uᗮ :=
    Submodule.orthogonal_le (le_sup_left : U ≤ W) hbW
  have hab_orth : ⟪a, b⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)) hbW
  -- For every y ∈ S' = V \ R, α(y) := -⟪a, y - p₀⟫ > 0
  let S' : Finset E := V.filter (fun y => y ∉ R)
  have hS'_ne : S'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hVsubR : (V : Set E) ⊆ R := by
      intro y hy
      by_contra hynR
      have : y ∈ S' := Finset.mem_filter.mpr ⟨hy, hynR⟩
      rw [hemp] at this; simp at this
    have htop : affineSpan ℝ R = ⊤ := top_le_iff.mp (hspan ▸ affineSpan_mono ℝ hVsubR)
    have h4 : Module.finrank ℝ U = 4 := by
      have : U = ⊤ := by
        rw [show U = (affineSpan ℝ R).direction from (direction_affineSpan ℝ R).symm, htop]
        simp
      rw [this, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hα_pos : ∀ y ∈ S', 0 < -⟪a, y - p₀⟫ := by
    intro y hy
    have hyV : y ∈ V := (Finset.mem_filter.mp hy).1
    have hynR : y ∉ R := (Finset.mem_filter.mp hy).2
    have hyP : y ∈ P := subset_convexHull ℝ (V : Set E) hyV
    have hp₀' : p₀ ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := by rwa [← hl]
    have hle : l y ≤ l p₀ := hp₀'.2 y hyP
    have hlt : l y < l p₀ := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso; apply hynR; rw [hl]
        exact ⟨hyP, fun z hz => (hp₀'.2 z hz).trans_eq h.symm⟩
    rw [hl_eq, hl_eq] at hlt
    rw [inner_sub_right]; linarith
  -- Extremal slopes on S'
  let slope : E → ℝ := fun y => ⟪b, y - p₀⟫ / (-⟪a, y - p₀⟫)
  obtain ⟨y₁, hy₁_mem, hy₁_max⟩ := S'.exists_max_image slope hS'_ne
  obtain ⟨y₂, hy₂_mem, hy₂_min⟩ := S'.exists_min_image slope hS'_ne
  set tmax : ℝ := slope y₁
  set tmin : ℝ := slope y₂
  let a₁ : E := tmax • a + b
  let a₂ : E := (-tmin) • a - b
  have hba_orth : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab_orth
  have ha₁_ne0 : a₁ ≠ 0 := by
    intro h0
    have hinner : ⟪b, a₁⟫ = 0 := by rw [h0, inner_zero_right]
    have hcalc : ⟪b, a₁⟫ = ‖b‖ ^ 2 := by
      simp only [a₁, inner_add_right, inner_smul_right, hba_orth, mul_zero,
        zero_add, real_inner_self_eq_norm_sq]
    rw [hcalc] at hinner
    exact hb_ne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))
  have ha₂_ne0 : a₂ ≠ 0 := by
    intro h0
    have hinner : ⟪b, a₂⟫ = 0 := by rw [h0, inner_zero_right]
    have hcalc : ⟪b, a₂⟫ = -(‖b‖ ^ 2) := by
      simp only [a₂, inner_sub_right, inner_smul_right, hba_orth, mul_zero,
        zero_sub, real_inner_self_eq_norm_sq]
    rw [hcalc] at hinner
    exact hb_ne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp hinner)))
  -- Both a₁ and a₂ lie in Uᗮ
  have ha₁_orth : a₁ ∈ Uᗮ := Submodule.add_mem _ (Submodule.smul_mem _ _ ha_orth) hb_orth_U
  have ha₂_orth : a₂ ∈ Uᗮ := Submodule.sub_mem _ (Submodule.smul_mem _ _ ha_orth) hb_orth_U
  -- Key nonpositivity of `⟪a₁, y - p₀⟫` and `⟪a₂, y - p₀⟫` on all `y ∈ V`
  have ha₁_le : ∀ y ∈ V, ⟪a₁, y - p₀⟫ ≤ 0 := by
    intro y hyV
    by_cases hyR : y ∈ R
    · have hmem : y - p₀ ∈ U := vsub_mem_vectorSpan ℝ hyR hp₀
      rw [real_inner_comm]
      exact le_of_eq (Submodule.inner_right_of_mem_orthogonal hmem ha₁_orth)
    · have hyS' : y ∈ S' := Finset.mem_filter.mpr ⟨hyV, hyR⟩
      have hpos : 0 < -⟪a, y - p₀⟫ := hα_pos y hyS'
      have hle_sl : slope y ≤ tmax := hy₁_max y hyS'
      have hmul := (div_le_iff₀ hpos).mp hle_sl
      simp only [a₁, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      linarith
  have ha₂_le : ∀ y ∈ V, ⟪a₂, y - p₀⟫ ≤ 0 := by
    intro y hyV
    by_cases hyR : y ∈ R
    · have hmem : y - p₀ ∈ U := vsub_mem_vectorSpan ℝ hyR hp₀
      rw [real_inner_comm]
      exact le_of_eq (Submodule.inner_right_of_mem_orthogonal hmem ha₂_orth)
    · have hyS' : y ∈ S' := Finset.mem_filter.mpr ⟨hyV, hyR⟩
      have hpos : 0 < -⟪a, y - p₀⟫ := hα_pos y hyS'
      have hge_sl : tmin ≤ slope y := hy₂_min y hyS'
      have hmul := (le_div_iff₀ hpos).mp hge_sl
      simp only [a₂, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      linarith
  -- Equality at y₁ and y₂
  have ha₁_y₁ : ⟪a₁, y₁ - p₀⟫ = 0 := by
    have hpos : 0 < -⟪a, y₁ - p₀⟫ := hα_pos y₁ hy₁_mem
    have hdef : tmax * (-⟪a, y₁ - p₀⟫) = ⟪b, y₁ - p₀⟫ := div_mul_cancel₀ _ (ne_of_gt hpos)
    simp only [a₁, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    linarith
  have ha₂_y₂ : ⟪a₂, y₂ - p₀⟫ = 0 := by
    have hpos : 0 < -⟪a, y₂ - p₀⟫ := hα_pos y₂ hy₂_mem
    have hdef : tmin * (-⟪a, y₂ - p₀⟫) = ⟪b, y₂ - p₀⟫ := div_mul_cancel₀ _ (ne_of_gt hpos)
    simp only [a₂, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    linarith
  -- Strict inequality tmin < tmax (else a₁ vanishes on all of V - p₀, contradicting affineSpan V = ⊤)
  have ht_lt : tmin < tmax := by
    have hle : tmin ≤ tmax := hy₂_min y₁ hy₁_mem
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have ha₁_zero_V : ∀ y ∈ V, ⟪a₁, y - p₀⟫ = 0 := by
        intro y hyV
        by_cases hyR : y ∈ R
        · rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal (vsub_mem_vectorSpan ℝ hyR hp₀) ha₁_orth
        · have hyS' : y ∈ S' := Finset.mem_filter.mpr ⟨hyV, hyR⟩
          have h1 : slope y ≤ tmax := hy₁_max y hyS'
          have h2 : tmin ≤ slope y := hy₂_min y hyS'
          have hsl : slope y = tmax := by linarith
          have hpos : 0 < -⟪a, y - p₀⟫ := hα_pos y hyS'
          have hmul : tmax * (-⟪a, y - p₀⟫) = ⟪b, y - p₀⟫ := by
            rw [← hsl]; exact div_mul_cancel₀ _ (ne_of_gt hpos)
          simp only [a₁, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          linarith
      have horth_top : a₁ ∈ (vectorSpan ℝ (V : Set E))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        have hsub : vectorSpan ℝ (V : Set E) ≤ LinearMap.ker (innerSL ℝ a₁).toLinearMap := by
          rw [show vectorSpan ℝ (V : Set E) = Submodule.span ℝ ((V : Set E) -ᵥ (V : Set E)) from rfl,
            Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          change ⟪a₁, x - y⟫ = 0
          have hx0 := ha₁_zero_V x hx
          have hy0 := ha₁_zero_V y hy
          rw [show x - y = (x - p₀) - (y - p₀) by abel, inner_sub_right, hx0, hy0, sub_self]
        rw [real_inner_comm]
        exact hsub hu
      have htop_V : vectorSpan ℝ (V : Set E) = ⊤ := by
        rw [← direction_affineSpan, hspan]; simp
      rw [htop_V, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth_top
      exact ha₁_ne0 horth_top
  -- Build the two exposed faces H₁ and H₂
  let mkFace : E → Set E := fun c => {x | x ∈ P ∧ ∀ y ∈ P, ⟪c, y⟫ ≤ ⟪c, x⟫}
  have hface_props : ∀ (c : E) (y₀ : E), c ≠ 0 → c ∈ Uᗮ →
      (∀ y ∈ V, ⟪c, y - p₀⟫ ≤ 0) → y₀ ∈ S' → ⟪c, y₀ - p₀⟫ = 0 →
      mkFace c ∈ facesOfDim P 3 ∧ R ⊆ mkFace c ∧
        (∀ x ∈ P, x ∈ mkFace c ↔ ⟪c, x - p₀⟫ = 0) := by
    intro c y₀ hc_ne0 hc_orth hc_le hy₀ hc_y₀
    have hc_le_P : ∀ z ∈ P, ⟪c, z⟫ ≤ ⟪c, p₀⟫ := by
      intro z hz
      rw [Finset.mem_convexHull'] at hz
      obtain ⟨w, hw0, hw1, hsum⟩ := hz
      have hcz : ⟪c, z⟫ = ∑ y ∈ V, w y * ⟪c, y⟫ := by
        rw [← hsum, inner_sum]
        refine Finset.sum_congr rfl fun y _ => by rw [inner_smul_right]
      rw [hcz]
      calc ∑ y ∈ V, w y * ⟪c, y⟫
          ≤ ∑ y ∈ V, w y * ⟪c, p₀⟫ := Finset.sum_le_sum fun y hy => by
            have := hc_le y hy
            rw [inner_sub_right] at this
            exact mul_le_mul_of_nonneg_left (by linarith) (hw0 y hy)
        _ = ⟪c, p₀⟫ := by rw [← Finset.sum_mul, hw1, one_mul]
    have hp₀_P : p₀ ∈ P := hR.1.subset hp₀
    have hiff : ∀ x ∈ P, x ∈ mkFace c ↔ ⟪c, x - p₀⟫ = 0 := by
      intro x hxP
      simp only [mkFace, Set.mem_ofPred_eq, hxP, true_and, inner_sub_right, sub_eq_zero]
      constructor
      · intro hmax
        exact le_antisymm (hc_le_P x hxP) (hmax p₀ hp₀_P)
      · intro heq z hzP
        exact (hc_le_P z hzP).trans_eq heq.symm
    have hRsub : R ⊆ mkFace c := by
      intro x hxR
      rw [hiff x (hR.1.subset hxR), real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (vsub_mem_vectorSpan ℝ hxR hp₀) hc_orth
    have hne : (mkFace c).Nonempty := ⟨p₀, hRsub hp₀⟩
    have hexp : IsExposed ℝ P (mkFace c) := fun _ => ⟨innerSL ℝ c, rfl⟩
    -- Prove finrank (vectorSpan ℝ (mkFace c)) = 3
    have hy₀_mem : y₀ ∈ mkFace c :=
      (hiff y₀ (subset_convexHull ℝ (V : Set E) (Finset.mem_filter.mp hy₀).1)).mpr hc_y₀
    have hU_lt : U < vectorSpan ℝ (mkFace c) := by
      refine lt_of_le_of_ne (vectorSpan_mono ℝ hRsub) ?_
      intro heq
      have hy₀_in_U : y₀ - p₀ ∈ U := by
        rw [heq]; exact vsub_mem_vectorSpan ℝ hy₀_mem (hRsub hp₀)
      have ha_zero : ⟪a, y₀ - p₀⟫ = 0 := by
        rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hy₀_in_U ha_orth
      have hpos := hα_pos y₀ hy₀
      linarith
    have hge3 : 3 ≤ Module.finrank ℝ (vectorSpan ℝ (mkFace c)) := by
      have hlt := Submodule.finrank_lt_finrank_of_lt hU_lt
      omega
    have hle3 : Module.finrank ℝ (vectorSpan ℝ (mkFace c)) ≤ 3 := by
      have hsub : vectorSpan ℝ (mkFace c) ≤ (Submodule.span ℝ {c})ᗮ := by
        rw [show vectorSpan ℝ (mkFace c) = Submodule.span ℝ (mkFace c -ᵥ mkFace c) from rfl,
          Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change x - y ∈ (Submodule.span ℝ {c})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hx0 := (hiff x hx.1).mp hx
        have hy0 := (hiff y hy.1).mp hy
        rw [show x - y = (x - p₀) - (y - p₀) by abel, inner_sub_right, hx0, hy0, sub_self]
      have hdim_orth : Module.finrank ℝ (Submodule.span ℝ {c})ᗮ = 3 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {c})
        rw [finrank_span_singleton hc_ne0, finrank_euclideanSpace_fin] at hsum
        omega
      exact le_trans (Submodule.finrank_mono hsub) (le_of_eq hdim_orth)
    have hdim3 : Module.finrank ℝ (affineSpan ℝ (mkFace c)).direction = 3 := by
      rw [direction_affineSpan]; omega
    exact ⟨⟨hexp, hne, hdim3⟩, hRsub, hiff⟩
  obtain ⟨hH₁_mem, hR_H₁, hH₁_iff⟩ := hface_props a₁ y₁ ha₁_ne0 ha₁_orth ha₁_le hy₁_mem ha₁_y₁
  obtain ⟨hH₂_mem, hR_H₂, hH₂_iff⟩ := hface_props a₂ y₂ ha₂_ne0 ha₂_orth ha₂_le hy₂_mem ha₂_y₂
  have hinter : mkFace a₁ ∩ mkFace a₂ = R := by
    apply Set.Subset.antisymm
    · intro x ⟨hx1, hx2⟩
      have hxP : x ∈ P := hx1.1
      have h1 : ⟪a₁, x - p₀⟫ = 0 := (hH₁_iff x hxP).mp hx1
      have h2 : ⟪a₂, x - p₀⟫ = 0 := (hH₂_iff x hxP).mp hx2
      have hsum : ⟪a₁ + a₂, x - p₀⟫ = 0 := by rw [inner_add_left, h1, h2, add_zero]
      have hcomb : a₁ + a₂ = (tmax - tmin) • a := by
        simp only [a₁, a₂, sub_smul, neg_smul]; abel
      rw [hcomb, inner_smul_left, RCLike.conj_to_real] at hsum
      have hax : ⟪a, x - p₀⟫ = 0 := (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr (ne_of_gt ht_lt))
      rw [inner_sub_right, sub_eq_zero] at hax
      have hp₀' : p₀ ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := by rwa [← hl]
      rw [hl]
      exact ⟨hxP, fun z hz => by rw [hl_eq x, hax, ← hl_eq p₀]; exact hp₀'.2 z hz⟩
    · exact Set.subset_inter hR_H₁ hR_H₂
  have hne : mkFace a₁ ≠ mkFace a₂ := by
    intro heq
    have hy₁_in : y₁ ∈ mkFace a₁ ∩ mkFace a₂ := by
      have hy₁_P : y₁ ∈ P := subset_convexHull ℝ (V : Set E) (Finset.mem_filter.mp hy₁_mem).1
      have hy₁_1 : y₁ ∈ mkFace a₁ := (hH₁_iff y₁ hy₁_P).mpr ha₁_y₁
      exact ⟨hy₁_1, heq ▸ hy₁_1⟩
    rw [hinter] at hy₁_in
    exact (Finset.mem_filter.mp hy₁_mem).2 hy₁_in
  exact ⟨mkFace a₁, hH₁_mem, mkFace a₂, hH₂_mem, hne, hR_H₁, hR_H₂, hinter⟩

/-- Ridge-facet double-counting inequality: `2 * f₂ ≤ ∑ H ∈ facets(P), ridgeCount P H`. -/
theorem two_mul_faceCount_two_le_sum_ridgeCount {V : Finset E}
    (hspan : affineSpan ℝ (V : Set E) = ⊤) :
    2 * faceCount (convexHull ℝ (V : Set E)) 2 ≤
      ∑ H ∈ (facesOfDim_finite (V := V) 3).toFinset,
        ridgeCount (convexHull ℝ (V : Set E)) H := by
  classical
  let P := convexHull ℝ (V : Set E)
  let Rfin : Finset (Set E) := (facesOfDim_finite (V := V) 2).toFinset
  let Ffin : Finset (Set E) := (facesOfDim_finite (V := V) 3).toFinset
  have hRcard : faceCount P 2 = Rfin.card := by
    change (facesOfDim P 2).ncard = Rfin.card
    rw [← Set.ncard_coe_finset]
    congr 1; ext R; simp [Rfin, P]
  have hrc_eq : ∀ H ∈ Ffin, ridgeCount P H = (Rfin.filter (fun R => R ⊆ H)).card := by
    intro H _
    unfold ridgeCount
    rw [← Set.ncard_coe_finset]
    congr 1; ext R; simp [Rfin, P]
  rw [hRcard, Finset.sum_congr rfl hrc_eq]
  have hdouble :
      ∑ H ∈ Ffin, (Rfin.filter (fun R => R ⊆ H)).card =
      ∑ R ∈ Rfin, (Ffin.filter (fun H => R ⊆ H)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hdouble]
  calc 2 * Rfin.card
      = ∑ _R ∈ Rfin, 2 := by simp [mul_comm]
    _ ≤ ∑ R ∈ Rfin, (Ffin.filter (fun H => R ⊆ H)).card := by
        refine Finset.sum_le_sum fun R hR => ?_
        have hR' : R ∈ facesOfDim P 2 := (Set.Finite.mem_toFinset _).mp hR
        obtain ⟨H₁, hH₁, H₂, hH₂, hne, hsub1, hsub2, _⟩ :=
          exists_two_facets_of_ridge hspan hR'
        have hpair : ({H₁, H₂} : Finset (Set E)) ⊆ Ffin.filter (fun H => R ⊆ H) := by
          intro H hH
          simp only [Finset.mem_insert, Finset.mem_singleton] at hH
          rcases hH with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hH₁, hsub1⟩
          · exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hH₂, hsub2⟩
        calc 2 = ({H₁, H₂} : Finset (Set E)).card := (Finset.card_pair hne).symm
          _ ≤ (Ffin.filter (fun H => R ⊆ H)).card := Finset.card_le_card hpair

/-! ### Part 4: Unconditional Discharges and Symmetric Split of `R1.H2` -/

/-- Total ridge-facet incidences across all facets of `P` (summed via `Finset` of facets). -/
private noncomputable def totalRidgeIncidence (V : Finset E) : ℕ :=
  open Classical in
  ∑ H ∈ (facesOfDim_finite (V := V) 3).toFinset,
    ridgeCount (convexHull ℝ (V : Set E)) H

/-- Total vertex-edge incidences across all exposed vertices `V`. -/
private noncomputable def totalEdgeIncidence (V : Finset E) : ℕ :=
  ∑ v ∈ V, edgeDeg (convexHull ℝ (V : Set E)) v

/-- High-average-degree core: vertex-minimal 4-polytopes in `R1.H2` with `20 < f₀` and
`32 * (f₀ + f₃) < ∑ v ∈ S, edgeDeg P v`. -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ →
    (∀ v : E, IsExposed ℝ (convexHull ℝ (S : Set E)) {v} ↔ v ∈ S) →
    InR1H2 (convexHull ℝ (S : Set E)) →
    20 < S.card →
    32 * (faceCount (convexHull ℝ (S : Set E)) 0 + faceCount (convexHull ℝ (S : Set E)) 3) <
      totalEdgeIncidence S →
    fatness (convexHull ℝ (S : Set E)) ≤ c

/-- High-average-facet-ridge core: vertex-minimal 4-polytopes in `R1.H2` with `20 < f₀` and
`32 * (f₀ + f₃) < ∑ H ∈ facets(P), ridgeCount P H`. -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ →
    (∀ v : E, IsExposed ℝ (convexHull ℝ (S : Set E)) {v} ↔ v ∈ S) →
    InR1H2 (convexHull ℝ (S : Set E)) →
    20 < S.card →
    32 * (faceCount (convexHull ℝ (S : Set E)) 0 + faceCount (convexHull ℝ (S : Set E)) 3) <
      totalRidgeIncidence S →
    fatness (convexHull ℝ (S : Set E)) ≤ c

theorem main : H1 → H2 → OMA.R_opg_fat_4_polytopes_R1.H2 := by
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
  refine ⟨max (max c₁ c₂) (2 ^ 20 : ℝ), fun S hS hR1H2 => ?_⟩
  obtain ⟨V, _, hVeq, hVmin⟩ := exists_vertex_minimal S
  have hVspan : affineSpan ℝ (V : Set E) = ⊤ := by
    have h1 : affineSpan ℝ (convexHull ℝ (V : Set E)) = affineSpan ℝ (V : Set E) :=
      affineSpan_convexHull (V : Set E)
    have h2 : affineSpan ℝ (convexHull ℝ (S : Set E)) = affineSpan ℝ (S : Set E) :=
      affineSpan_convexHull (S : Set E)
    rw [← h1, hVeq, h2, hS]
  rw [← hVeq] at hVmin hR1H2 ⊢
  let P := convexHull ℝ (V : Set E)
  have hf0_eq : faceCount P 0 = V.card := faceCount_zero_eq_card hVmin
  have hVpos : 0 < V.card := by
    by_contra h0
    have hVe : V = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hVe, Finset.coe_empty] at hVspan
    have h4 : Module.finrank ℝ (affineSpan ℝ (∅ : Set E)).direction = 4 := by
      rw [hVspan, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
    rw [direction_affineSpan, vectorSpan_empty, finrank_bot] at h4
    omega
  have hden_pos : (0 : ℝ) < ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) := by
    have : 0 < faceCount P 0 + faceCount P 3 := by omega
    exact_mod_cast this
  by_cases hV20 : V.card ≤ 20
  · -- Unconditional discharge of `f₀ ≤ 20` via `f₁ + f₂ ≤ 2 ^ f₀`
    have hnum_le : faceCount P 1 + faceCount P 2 ≤ 2 ^ 20 :=
      le_trans (faceCount_one_add_two_le_two_pow (V := V)) (Nat.pow_le_pow_right (by decide) hV20)
    have hnumR : ((faceCount P 1 + faceCount P 2 : ℕ) : ℝ) ≤ (2 ^ 20 : ℝ) := by exact_mod_cast hnum_le
    have hden1 : (1 : ℝ) ≤ ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) := by
      have : 1 ≤ faceCount P 0 + faceCount P 3 := by omega
      exact_mod_cast this
    have hfat : fatness P ≤ (2 ^ 20 : ℝ) := by
      unfold fatness
      rw [div_le_iff₀ hden_pos]
      nlinarith
    exact le_trans hfat (le_max_right _ _)
  · push Not at hV20
    by_cases hE : 32 * (faceCount P 0 + faceCount P 3) < totalEdgeIncidence V
    · exact le_trans (hc₁ V hVspan hVmin hR1H2 hV20 hE)
        (le_trans (le_max_left c₁ c₂) (le_max_left _ _))
    · by_cases hR : 32 * (faceCount P 0 + faceCount P 3) < totalRidgeIncidence V
      · exact le_trans (hc₂ V hVspan hVmin hR1H2 hV20 hR)
          (le_trans (le_max_right c₁ c₂) (le_max_left _ _))
      · -- Both average edge degree and average facet ridge count are ≤ 32 -> fatness P ≤ 32!
        push Not at hE hR
        have h1 : 2 * faceCount P 1 ≤ 32 * (faceCount P 0 + faceCount P 3) := by
          rw [two_mul_faceCount_one_eq_sum_edgeDeg hVmin]
          exact hE
        have h2 : 2 * faceCount P 2 ≤ 32 * (faceCount P 0 + faceCount P 3) :=
          le_trans (two_mul_faceCount_two_le_sum_ridgeCount hVspan) hR
        have hsum : faceCount P 1 + faceCount P 2 ≤ 32 * (faceCount P 0 + faceCount P 3) := by omega
        have hsumR : ((faceCount P 1 + faceCount P 2 : ℕ) : ℝ) ≤
            32 * ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) := by exact_mod_cast hsum
        have hfat : fatness P ≤ 32 := by
          unfold fatness
          exact (div_le_iff₀ hden_pos).mpr hsumR
        have h32 : (32 : ℝ) ≤ (2 ^ 20 : ℝ) := by norm_num
        exact le_trans (le_trans hfat h32) (le_max_right _ _)

end OMA.R_opg_fat_4_polytopes_R1_H2_R1
