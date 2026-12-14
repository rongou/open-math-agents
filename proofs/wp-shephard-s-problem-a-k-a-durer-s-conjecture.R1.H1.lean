import OMAReductions.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1

-- Step H1 of reduction wp-shephard-s-problem-a-k-a-durer-s-conjecture.R1
-- Proves that every three-dimensional tetrahedron (3-simplex) in R^3 admits a
-- non-overlapping edge unfolding via its star unfolding around a base facet.

section Proof

open Classical
open Set
open scoped RealInnerProductSpace
open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-! ### Part 1: Affine basis and barycentric structure of a 3-simplex -/

private lemma affineMap_apply_sub (f : E3 →ᵃ[ℝ] ℝ) (x y : E3) :
    f.linear (x - y) = f x - f y := by
  have h : (x -ᵥ y) +ᵥ y = x := vsub_vadd x y
  have hf := f.map_vadd y (x -ᵥ y)
  rw [h] at hf
  have hv : x -ᵥ y = x - y := rfl
  have hva : ∀ a b : ℝ, a +ᵥ b = a + b := fun _ _ => rfl
  rw [hv, hva] at hf
  linarith

private lemma affineMap_convex_comb (f : E3 →ᵃ[ℝ] ℝ) (x y : E3) (a d : ℝ) (had : a + d = 1) :
    f (a • x + d • y) = a * f x + d * f y := by
  have heq : a • x + d • y = (a • (x - y)) +ᵥ y := by
    change a • x + d • y = a • (x - y) + y
    have hd : d = 1 - a := by linarith
    rw [hd, smul_sub, sub_smul, one_smul]
    abel
  rw [heq, f.map_vadd, LinearMap.map_smul, affineMap_apply_sub]
  change a * (f x - f y) + f y = a * f x + d * f y
  have hd : d = 1 - a := by linarith
  rw [hd]
  ring

private lemma exists_tetraBasis (S : Finset E3) (hcard : S.card = 4)
    (hzero : (0 : E3) ∈ interior (convexHull ℝ (S : Set E3))) :
    ∃ b : AffineBasis (Fin 4) ℝ E3, Set.range b = (S : Set E3) := by
  have hcard_coe : Fintype.card S = 4 := by simpa using hcard
  let eS : Fin 4 ≃ S := (Fintype.equivFinOfCardEq hcard_coe).symm
  let p : Fin 4 → E3 := fun i => (eS i).1
  have hrange : Set.range p = (S : Set E3) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (eS i).2
    · intro hx
      exact ⟨eS.symm ⟨x, hx⟩, by simp [p]⟩
  let v : {j : Fin 4 // j ≠ 0} → E3 := fun j => p j.1 - p 0
  let W : Submodule ℝ E3 := Submodule.span ℝ (Set.range v)
  have hverts : (S : Set E3) ⊆ {x : E3 | x - p 0 ∈ W} := by
    rw [← hrange]
    rintro _ ⟨i, rfl⟩
    change p i - p 0 ∈ W
    by_cases hi : i = 0
    · rw [hi, sub_self]
      exact W.zero_mem
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hconv : Convex ℝ {x : E3 | x - p 0 ∈ W} := by
    intro x hx y hy a d _ _ had
    change (a • x + d • y) - p 0 ∈ W
    have heq : (a • x + d • y) - p 0 = a • (x - p 0) + d • (y - p 0) := by
      calc (a • x + d • y) - p 0 = (a • x + d • y) - (1 : ℝ) • p 0 := by rw [one_smul]
        _ = (a • x + d • y) - (a + d) • p 0 := by rw [had]
        _ = a • (x - p 0) + d • (y - p 0) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [heq]
    exact W.add_mem (W.smul_mem a hx) (W.smul_mem d hy)
  have hhull_sub : convexHull ℝ (S : Set E3) ⊆ {x : E3 | x - p 0 ∈ W} :=
    convexHull_min hverts hconv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have h0_mem : (0 : E3) - p 0 ∈ W := hhull_sub (hball (Metric.mem_ball_self hr))
  have hW_top : W = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro u
    let t : ℝ := r / (2 * (‖u‖ + 1))
    have hden : 0 < 2 * (‖u‖ + 1) := by positivity
    have ht_pos : 0 < t := div_pos hr hden
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hdist : dist (t • u) 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith
    have htu_mem : t • u - p 0 ∈ W := hhull_sub (hball (Metric.mem_ball.mpr hdist))
    have htu_W : t • u ∈ W := by
      have hdiff : (t • u - p 0) - ((0 : E3) - p 0) = t • u := by abel
      rw [← hdiff]
      exact W.sub_mem htu_mem h0_mem
    have hu_eq : t⁻¹ • (t • u) = u := inv_smul_smul₀ ht_ne u
    rw [← hu_eq]
    exact W.smul_mem t⁻¹ htu_W
  have hcard_idx : Fintype.card {j : Fin 4 // j ≠ 0} = Module.finrank ℝ E3 := by
    have h1 : Fintype.card {j : Fin 4 // j ≠ 0} = 3 := by decide
    have h2 : Module.finrank ℝ E3 = 3 := by simp [E3]
    omega
  have hlin : LinearIndependent ℝ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hW_top.symm) hcard_idx
  have hind : AffineIndependent ℝ p :=
    (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mpr hlin
  have htot : affineSpan ℝ (Set.range p) = ⊤ := by
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    have hW_le : W ≤ (affineSpan ℝ (Set.range p)).direction := by
      rw [direction_affineSpan]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self j.1) (Set.mem_range_self 0)
    have hdir : x -ᵥ p 0 ∈ (affineSpan ℝ (Set.range p)).direction := by
      apply hW_le
      rw [hW_top]
      trivial
    have hp0 : p 0 ∈ affineSpan ℝ (Set.range p) :=
      subset_affineSpan ℝ _ (Set.mem_range_self 0)
    have hx_eq := vsub_vadd x (p 0)
    rw [← hx_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir hp0
  exact ⟨⟨p, hind, htot⟩, hrange⟩

private def faceSet (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4)) : Set E3 :=
  convexHull ℝ (⇑b '' (I : Set (Fin 4)))

private lemma mem_faceSet_iff (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4)) (x : E3) :
    x ∈ faceSet b I ↔ (∀ i : Fin 4, 0 ≤ b.coord i x) ∧ (∀ i : Fin 4, i ∉ I → b.coord i x = 0) := by
  constructor
  · intro hx
    have hsub : ⇑b '' (I : Set (Fin 4)) ⊆
        {y : E3 | (∀ i : Fin 4, 0 ≤ b.coord i y) ∧ (∀ i : Fin 4, i ∉ I → b.coord i y = 0)} := by
      rintro _ ⟨j, hjI, rfl⟩
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · rw [b.coord_apply]
        split_ifs <;> norm_num
      · have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_coe.mp hjI)
        exact b.coord_apply_ne hij
    have hconv : Convex ℝ
        {y : E3 | (∀ i : Fin 4, 0 ≤ b.coord i y) ∧ (∀ i : Fin 4, i ∉ I → b.coord i y = 0)} := by
      intro y hy z hz a d ha hd had
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · rw [affineMap_convex_comb (b.coord i) y z a d had]
        have h1 := hy.1 i
        have h2 := hz.1 i
        nlinarith
      · rw [affineMap_convex_comb (b.coord i) y z a d had, hy.2 i hi, hz.2 i hi]
        ring
    exact convexHull_min hsub hconv hx
  · rintro ⟨hnonneg, hzero⟩
    have hsum1 : ∑ i ∈ I, b.coord i x = 1 := by
      have hsub : ∑ i ∈ I, b.coord i x = ∑ i : Fin 4, b.coord i x :=
        Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hzero i hi)
      rw [hsub, b.sum_coord_apply_eq_one]
    have hcomb : ∑ i ∈ I, b.coord i x • b i = x := by
      have hsub : ∑ i ∈ I, b.coord i x • b i = ∑ i : Fin 4, b.coord i x • b i :=
        Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [hzero i hi, zero_smul])
      rw [hsub, b.linear_combination_coord_eq_self]
    rw [← hcomb]
    exact (convex_convexHull ℝ (⇑b '' (I : Set (Fin 4)))).sum_mem
      (fun i _ => hnonneg i) hsum1
      (fun i hi => subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

private lemma faceSet_univ_eq (b : AffineBasis (Fin 4) ℝ E3) :
    faceSet b Finset.univ = convexHull ℝ (Set.range b) := by
  dsimp only [faceSet]
  rw [Finset.coe_univ, Set.image_univ]

private lemma faceSet_inter (b : AffineBasis (Fin 4) ℝ E3) (I J : Finset (Fin 4)) :
    faceSet b I ∩ faceSet b J = faceSet b (I ∩ J) := by
  ext x
  simp only [Set.mem_inter_iff, mem_faceSet_iff, Finset.mem_inter]
  constructor
  · rintro ⟨⟨h1, hI⟩, ⟨_, hJ⟩⟩
    refine ⟨h1, fun i hi => ?_⟩
    by_cases hiI : i ∈ I
    · exact hJ i (fun hiJ => hi ⟨hiI, hiJ⟩)
    · exact hI i hiI
  · rintro ⟨h1, hIJ⟩
    exact ⟨⟨h1, fun i hiI => hIJ i (fun h => hiI h.1)⟩,
           ⟨h1, fun i hiJ => hIJ i (fun h => hiJ h.2)⟩⟩

private lemma vertex_mem_faceSet_iff (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4))
    (j : Fin 4) : b j ∈ faceSet b I ↔ j ∈ I := by
  rw [mem_faceSet_iff]
  constructor
  · rintro ⟨_, hzero⟩
    by_contra hj
    have h0 := hzero j hj
    rw [b.coord_apply_eq] at h0
    norm_num at h0
  · intro hj
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [b.coord_apply]
      split_ifs <;> norm_num
    · exact b.coord_apply_ne (fun h => hi (h ▸ hj))

private lemma faceSet_inj (b : AffineBasis (Fin 4) ℝ E3) {I J : Finset (Fin 4)}
    (h : faceSet b I = faceSet b J) : I = J := by
  ext j
  rw [← vertex_mem_faceSet_iff b I j, ← vertex_mem_faceSet_iff b J j, h]

private lemma faceSet_nonempty_iff (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4)) :
    (faceSet b I).Nonempty ↔ I.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_faceSet_iff] at hx
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := b.sum_coord_apply_eq_one x
    have hall0 : ∀ i : Fin 4, b.coord i x = 0 := fun i => hx.2 i (by simp [hemp])
    simp [hall0] at hsum
  · rintro ⟨j, hj⟩
    exact ⟨b j, (vertex_mem_faceSet_iff b I j).mpr hj⟩

private lemma finrank_vectorSpan_faceSet (b : AffineBasis (Fin 4) ℝ E3) {I : Finset (Fin 4)}
    (hI : I.Nonempty) : Module.finrank ℝ (vectorSpan ℝ (faceSet b I)) = I.card - 1 := by
  have hvspan : vectorSpan ℝ (faceSet b I) = vectorSpan ℝ (⇑b '' (I : Set (Fin 4))) := by
    dsimp only [faceSet]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  rw [hvspan]
  obtain ⟨i₀, hi₀⟩ := hI
  rw [vectorSpan_image_eq_span_vsub_set_right_ne ℝ b (Finset.mem_coe.mpr hi₀)]
  let emb : {j : Fin 4 // j ∈ I ∧ j ≠ i₀} ↪ {j : Fin 4 // j ≠ i₀} :=
    ⟨fun j => ⟨j.1, j.2.2⟩,
     fun j₁ j₂ h => Subtype.ext (congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h)⟩
  let fam : {j : Fin 4 // j ∈ I ∧ j ≠ i₀} → E3 := fun j => b j.1 -ᵥ b i₀
  have hrange_eq : (fun x => x -ᵥ b i₀) '' (⇑b '' ((I : Set (Fin 4)) \ {i₀})) =
      Set.range fam := by
    ext v
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe,
      Set.mem_range, fam]
    constructor
    · rintro ⟨_, ⟨j, ⟨hjI, hjne⟩, rfl⟩, rfl⟩
      exact ⟨⟨j, hjI, hjne⟩, rfl⟩
    · rintro ⟨⟨j, hjI, hjne⟩, rfl⟩
      exact ⟨b j, ⟨j, ⟨hjI, hjne⟩, rfl⟩, rfl⟩
  rw [hrange_eq]
  have hfam_eq : fam = (b.basisOf i₀) ∘ emb := by
    funext j
    change b j.1 -ᵥ b i₀ = (b.basisOf i₀) ⟨j.1, j.2.2⟩
    rw [b.basisOf_apply]
  have hlin : LinearIndependent ℝ fam := by
    rw [hfam_eq]
    exact (b.basisOf i₀).linearIndependent.comp emb emb.injective
  rw [finrank_span_eq_card hlin]
  have hcard_sub : Fintype.card {j : Fin 4 // j ∈ I ∧ j ≠ i₀} = (I.erase i₀).card := by
    rw [← Fintype.card_coe (I.erase i₀)]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, j.2.1⟩⟩
        invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).2, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_sub, Finset.card_erase_of_mem hi₀]

private lemma isExposed_iff_exists_faceSet (b : AffineBasis (Fin 4) ℝ E3) {F : Set E3}
    (hF : F.Nonempty) :
    IsExposed ℝ (faceSet b Finset.univ) F ↔
      ∃ I : Finset (Fin 4), I.Nonempty ∧ F = faceSet b I := by
  let P := faceSet b Finset.univ
  constructor
  · intro hexp
    obtain ⟨l, rfl⟩ := hexp hF
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 => l (b i))
    let I : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => l (b i) = M)
    have hM_ge : ∀ i : Fin 4, l (b i) ≤ M :=
      fun i => Finset.le_sup' (fun j : Fin 4 => l (b j)) (Finset.mem_univ i)
    obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 4 => l (b i))
    have hI_ne : I.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max.symm⟩⟩
    have hl_formula : ∀ y : E3, l y = ∑ i : Fin 4, b.coord i y * l (b i) := by
      intro y
      conv_lhs => rw [← b.linear_combination_coord_eq_self y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [l.map_smul, smul_eq_mul]
    have hl_le : ∀ y ∈ P, l y ≤ M := by
      intro y hy
      rw [mem_faceSet_iff] at hy
      rw [hl_formula y]
      calc ∑ i : Fin 4, b.coord i y * l (b i)
          ≤ ∑ i : Fin 4, b.coord i y * M :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM_ge i) (hy.1 i)
        _ = (∑ i : Fin 4, b.coord i y) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [b.sum_coord_apply_eq_one, one_mul]
    refine ⟨I, hI_ne, ?_⟩
    ext x
    change (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x) ↔ x ∈ faceSet b I
    rw [mem_faceSet_iff b I x]
    constructor
    · rintro ⟨hxP, hmax⟩
      have hxP' := (mem_faceSet_iff b Finset.univ x).mp hxP
      refine ⟨hxP'.1, fun i hiI => ?_⟩
      have hbi_mem : b i_max ∈ P := (vertex_mem_faceSet_iff b Finset.univ i_max).mpr (Finset.mem_univ _)
      have hM_le_lx : M ≤ l x := by
        have := hmax (b i_max) hbi_mem
        linarith [hi_max]
      have hlx_eq : l x = M := le_antisymm (hl_le x hxP) hM_le_lx
      have hdiff0 : ∑ j : Fin 4, b.coord j x * (M - l (b j)) = 0 := by
        have h1 : ∑ j : Fin 4, b.coord j x * (M - l (b j)) =
            (∑ j : Fin 4, b.coord j x) * M - ∑ j : Fin 4, b.coord j x * l (b j) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [h1, b.sum_coord_apply_eq_one, one_mul, ← hl_formula x, hlx_eq, sub_self]
      have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
          0 ≤ b.coord j x * (M - l (b j)) :=
        fun j _ => mul_nonneg (hxP'.1 j) (sub_nonneg.mpr (hM_ge j))
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff0 i (Finset.mem_univ i)
      have hneM : M - l (b i) ≠ 0 := by
        intro h0
        apply hiI
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (sub_eq_zero.mp h0).symm⟩
      exact (mul_eq_zero.mp hterm0).resolve_right hneM
    · rintro ⟨hnonneg, hzero⟩
      have hxP : x ∈ P := (mem_faceSet_iff b Finset.univ x).mpr ⟨hnonneg, fun _ h => False.elim (h (Finset.mem_univ _))⟩
      refine ⟨hxP, fun y hyP => ?_⟩
      have hlx : l x = M := by
        rw [hl_formula x]
        have hpt : ∀ j : Fin 4, b.coord j x * l (b j) = b.coord j x * M := by
          intro j
          by_cases hj : j ∈ I
          · rw [(Finset.mem_filter.mp hj).2]
          · rw [hzero j hj, zero_mul, zero_mul]
        simp_rw [hpt]
        rw [← Finset.sum_mul, b.sum_coord_apply_eq_one, one_mul]
      rw [hlx]
      exact hl_le y hyP
  · rintro ⟨I, hI_ne, rfl⟩
    intro _
    let L_lin : E3 →ₗ[ℝ] ℝ := ∑ i ∈ I, (b.coord i).linear
    let l : StrongDual ℝ E3 := L_lin.toContinuousLinearMap
    have hl_diff : ∀ x y : E3, l x - l y = (∑ i ∈ I, b.coord i x) - (∑ i ∈ I, b.coord i y) := by
      intro x y
      have h1 : l x - l y = L_lin (x - y) := by
        change L_lin x - L_lin y = L_lin (x - y)
        rw [map_sub]
      rw [h1]
      dsimp only [L_lin]
      rw [LinearMap.sum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => affineMap_apply_sub (b.coord i) x y
    obtain ⟨i₀, hi₀⟩ := hI_ne
    have hbi₀_P : b i₀ ∈ P := (vertex_mem_faceSet_iff b Finset.univ i₀).mpr (Finset.mem_univ i₀)
    have hsum_i₀ : ∑ i ∈ I, b.coord i (b i₀) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · exact b.coord_apply_eq i₀
      · intro i _ hne
        exact b.coord_apply_ne hne
      · intro hnot
        exact False.elim (hnot hi₀)
    refine ⟨l, ?_⟩
    ext x
    change x ∈ faceSet b I ↔ (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x)
    rw [mem_faceSet_iff b I x]
    constructor
    · rintro ⟨hxI1, hxI2⟩
      have hxP : x ∈ P := (mem_faceSet_iff b Finset.univ x).mpr
        ⟨hxI1, fun _ h => False.elim (h (Finset.mem_univ _))⟩
      refine ⟨hxP, fun y hyP => ?_⟩
      have hyP' := (mem_faceSet_iff b Finset.univ y).mp hyP
      have hsum_x : ∑ i ∈ I, b.coord i x = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hxI2 i hi),
            b.sum_coord_apply_eq_one]
      have hsum_y : ∑ i ∈ I, b.coord i y ≤ 1 := by
        calc ∑ i ∈ I, b.coord i y
            ≤ ∑ i : Fin 4, b.coord i y :=
              Finset.sum_le_univ_sum_of_nonneg (fun i => hyP'.1 i)
          _ = 1 := b.sum_coord_apply_eq_one y
      have hd := hl_diff x y
      linarith
    · rintro ⟨hxP, hmax⟩
      have hxP' := (mem_faceSet_iff b Finset.univ x).mp hxP
      refine ⟨hxP'.1, fun j hjI => ?_⟩
      have hge := hmax (b i₀) hbi₀_P
      have hd := hl_diff x (b i₀)
      have hsum_x_ge : 1 ≤ ∑ i ∈ I, b.coord i x := by linarith
      have hsplit : (∑ i ∈ I, b.coord i x) + (∑ i ∈ Iᶜ, b.coord i x) = 1 := by
        rw [Finset.sum_add_sum_compl, b.sum_coord_apply_eq_one]
      have hcompl_nonneg : ∀ i ∈ Iᶜ, 0 ≤ b.coord i x := fun i _ => hxP'.1 i
      have hcompl_sum_nonneg : 0 ≤ ∑ i ∈ Iᶜ, b.coord i x := Finset.sum_nonneg hcompl_nonneg
      have hcompl_zero : ∑ i ∈ Iᶜ, b.coord i x = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg hcompl_nonneg).mp hcompl_zero j
        (Finset.mem_compl.mpr hjI)

private lemma mem_faces_iff (b : AffineBasis (Fin 4) ℝ E3) (k : ℕ) (hk : k ≤ 3) (F : Set E3) :
    F ∈ faces (faceSet b Finset.univ) k ↔
      ∃ I : Finset (Fin 4), I.card = k + 1 ∧ F = faceSet b I := by
  dsimp only [faces]
  constructor
  · rintro ⟨hexp, hne, hdim⟩
    obtain ⟨I, hI_ne, rfl⟩ := (isExposed_iff_exists_faceSet b hne).mp hexp
    rw [finrank_vectorSpan_faceSet b hI_ne] at hdim
    have hpos : 1 ≤ I.card := Finset.Nonempty.card_pos hI_ne
    exact ⟨I, by omega, rfl⟩
  · rintro ⟨I, hcard, rfl⟩
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hF_ne : (faceSet b I).Nonempty := (faceSet_nonempty_iff b I).mpr hI_ne
    refine ⟨(isExposed_iff_exists_faceSet b hF_ne).mpr ⟨I, hI_ne, rfl⟩, hF_ne, ?_⟩
    rw [finrank_vectorSpan_faceSet b hI_ne]
    omega

private def facet (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) : Set E3 :=
  faceSet b (Finset.univ.erase i)

private lemma facet_inj (b : AffineBasis (Fin 4) ℝ E3) {i j : Fin 4}
    (h : facet b i = facet b j) : i = j := by
  have hset : Finset.univ.erase i = Finset.univ.erase j := faceSet_inj b h
  by_contra hij
  have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← hset] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

private lemma mem_faces_two_iff (b : AffineBasis (Fin 4) ℝ E3) (F : Set E3) :
    F ∈ faces (faceSet b Finset.univ) 2 ↔ ∃ i : Fin 4, F = facet b i := by
  rw [mem_faces_iff b 2 (by omega)]
  constructor
  · rintro ⟨I, hcard, rfl⟩
    have hc_card : Iᶜ.card = 1 := by
      have htot : I.card + Iᶜ.card = Fintype.card (Fin 4) := Finset.card_add_card_compl I
      have hf : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc_card
    refine ⟨i, congrArg (faceSet b) ?_⟩
    ext j
    have hjc : j ∈ Iᶜ ↔ j = i := by rw [hi, Finset.mem_singleton]
    rw [Finset.mem_compl] at hjc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  · rintro ⟨i, rfl⟩
    refine ⟨Finset.univ.erase i, ?_, rfl⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma intrinsicInterior_facet_subset (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) :
    intrinsicInterior ℝ (facet b i) ⊆
      {x : E3 | b.coord i x = 0 ∧ ∀ j : Fin 4, j ≠ i → 0 < b.coord j x} := by
  intro x hx
  have hx_mem : x ∈ facet b i := intrinsicInterior_subset hx
  have hx_bary := (mem_faceSet_iff b (Finset.univ.erase i) x).mp hx_mem
  have hci : b.coord i x = 0 := hx_bary.2 i (Finset.notMem_erase i Finset.univ)
  refine ⟨hci, fun j hji => ?_⟩
  apply lt_of_le_of_ne (hx_bary.1 j)
  intro hcj0
  have hcj : b.coord j x = 0 := hcj0.symm
  obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp hx
  have hex_k : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨k, hki, hkj⟩ := hex_k
  have hbk_mem : b k ∈ facet b i :=
    (vertex_mem_faceSet_iff b (Finset.univ.erase i) k).mpr
      (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
  have hbj_mem : b j ∈ facet b i :=
    (vertex_mem_faceSet_iff b (Finset.univ.erase i) j).mpr
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  let v : E3 := b k -ᵥ b j
  have hv_dir : v ∈ (affineSpan ℝ (facet b i)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hbk_mem hbj_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  have ht_pos : 0 < t := div_pos hr hden
  let y' : affineSpan ℝ (facet b i) :=
    ⟨(t • v) +ᵥ (y : E3),
      AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ (facet b i)).direction.smul_mem t hv_dir) y.2⟩
  have hdist : dist y' y < r := by
    change dist ((t • v) + (y : E3)) (y : E3) < r
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith
  have hy'_mem : (y' : E3) ∈ facet b i := hball (Metric.mem_ball.mpr hdist)
  have hnonneg := ((mem_faceSet_iff b (Finset.univ.erase i) (y' : E3)).mp hy'_mem).1 j
  have hval : b.coord j (y' : E3) = -t := by
    change b.coord j ((t • (b k -ᵥ b j)) +ᵥ (y : E3)) = -t
    rw [(b.coord j).map_vadd, LinearMap.map_smul]
    change t * (b.coord j).linear (b k - b j) + b.coord j (y : E3) = -t
    rw [affineMap_apply_sub, b.coord_apply_ne hkj.symm, b.coord_apply_eq, hcj]
    ring
  linarith

/-! ### Part 2: Dual star-tree structure -/

private def starGraph4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun a b : Fin 4 => a = 3 ∨ b = 3)

private lemma starGraph4_adj (a b : Fin 4) :
    starGraph4.Adj a b ↔ a ≠ b ∧ (a = 3 ∨ b = 3) := by
  rw [starGraph4, SimpleGraph.fromRel_adj]
  tauto

private lemma starGraph4_isTree : starGraph4.IsTree := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨3, fun w => ?_⟩
    by_cases hw : w = 3
    · subst hw
      exact SimpleGraph.Reachable.refl 3
    · exact ((starGraph4_adj 3 w).mpr ⟨Ne.symm hw, Or.inl rfl⟩).reachable
  · intro v c hc
    have hlen := hc.three_le_length
    have hnodup := hc.support_nodup
    cases c with
    | nil => simp at hlen
    | @cons _ x _ h1 c1 =>
      cases c1 with
      | nil =>
        have := (starGraph4_adj v v).mp h1
        exact this.1 rfl
      | @cons _ y _ h2 c2 =>
        cases c2 with
        | nil => simp at hlen
        | @cons _ z _ h3 c3 =>
          have ha1 := (starGraph4_adj v x).mp h1
          have ha2 := (starGraph4_adj x y).mp h2
          have ha3 := (starGraph4_adj y z).mp h3
          cases c3 with
          | nil =>
            rcases ha1 with ⟨hvx, hv3 | hx3⟩
            · have hx_ne : x ≠ 3 := fun h => hvx (hv3.trans h.symm)
              rcases ha2 with ⟨_, hx3' | hy3⟩
              · exact hx_ne hx3'
              · exact ha3.1 (hy3.trans hv3.symm)
            · have hv_ne : v ≠ 3 := fun h => hvx (h.trans hx3.symm)
              have hy_ne : y ≠ 3 := fun h => ha2.1 (hx3.trans h.symm)
              rcases ha3 with ⟨_, hy3 | hv3⟩
              · exact hy_ne hy3
              · exact hv_ne hv3
          | @cons _ w _ h4 c4 =>
            cases c4 with
            | nil =>
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or] at hnodup
              rcases ha1 with ⟨_, hv3 | hx3⟩ <;> rcases ha3 with ⟨_, hy3 | hz3⟩
              · exact hnodup.2.1.2 (hy3.trans hv3.symm)
              · exact hnodup.2.2.1 (hz3.trans hv3.symm)
              · exact hnodup.1.1 (hx3.trans hy3.symm)
              · exact hnodup.1.2.1 (hx3.trans hz3.symm)
            | @cons _ u _ _ c5 =>
              have hcard := hnodup.length_le_card
              have hpos : 0 < c5.support.length := List.length_pos_of_mem c5.end_mem_support
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.length_cons,
                Fintype.card_fin] at hcard
              omega

/-! ### Part 3: 2D planar geometry, Gram determinant, and cone separation -/

private def det2 (a b : E2) : ℝ := a 0 * b 1 - a 1 * b 0

private lemma det2_cyclic_one (A₀ A₁ A₂ : E2) :
    det2 (A₂ - A₁) (A₀ - A₁) = det2 (A₁ - A₀) (A₂ - A₀) := by
  simp only [det2, PiLp.sub_apply]
  ring

private lemma det2_cyclic_two (A₀ A₁ A₂ : E2) :
    det2 (A₀ - A₂) (A₁ - A₂) = det2 (A₁ - A₀) (A₂ - A₀) := by
  simp only [det2, PiLp.sub_apply]
  ring

private lemma det2_swap_base (P₁ P₂ X : E2) :
    det2 (P₁ - P₂) (X - P₁) = -det2 (P₂ - P₁) (X - P₂) := by
  simp only [det2, PiLp.sub_apply]
  ring

private lemma det2_antisymm (a b : E2) : det2 b a = -det2 a b := by
  simp only [det2]
  ring

private lemma det2_lin_right (e : E2) (α β : ℝ) (a b : E2) :
    det2 e (α • a + β • b) = α * det2 e a + β * det2 e b := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma e2_norm_sq (z : E2) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma e2_inner (a b : E2) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private noncomputable def placePt (q₁ q₂ q₃ : E3) (P₁ P₂ : E2) (σ : ℝ) : E2 :=
  let L : ℝ := ‖q₂ - q₁‖
  let e₁ : E2 := L⁻¹ • (P₂ - P₁)
  let n : E2 := !₂[-(e₁ 1), e₁ 0]
  let a : ℝ := L⁻¹ * ⟪q₃ - q₁, q₂ - q₁⟫
  let h : ℝ := √(‖q₃ - q₁‖ ^ 2 - a ^ 2)
  P₁ + a • e₁ + (σ * h) • n

private lemma cauchy_strict_of_linIndep {u v : E3}
    (hlin : LinearIndependent ℝ ![u, v]) :
    0 < ‖u‖ ∧ 0 < ‖v‖ ∧ ⟪v, u⟫ ^ 2 < ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  have hu_ne : u ≠ 0 := by
    intro h0
    exact hlin.ne_zero (0 : Fin 2) (by simpa using h0)
  have hv_ne : v ≠ 0 := by
    intro h0
    exact hlin.ne_zero (1 : Fin 2) (by simpa using h0)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let z : E3 := (‖u‖ ^ 2) • v - ⟪v, u⟫ • u
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hcomb : (-⟪v, u⟫) • (![u, v] 0) + (‖u‖ ^ 2) • (![u, v] 1) = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [z] at hz0
      rw [neg_smul, add_comm, ← sub_eq_add_neg]
      exact hz0
    have hf := (Fintype.linearIndependent_iff.mp hlin) ![-⟪v, u⟫, ‖u‖ ^ 2]
      (by simpa [Fin.sum_univ_two] using hcomb) 1
    simp at hf
    exact hu_ne hf
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  have hz_expand : ‖z‖ ^ 2 = ‖u‖ ^ 2 * (‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪v, u⟫ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq z]
    dsimp only [z]
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm u v,
      real_inner_self_eq_norm_sq]
    ring
  rw [hz_expand] at hz_pos
  exact ⟨hu_pos, hv_pos, by nlinarith⟩

private lemma placePt_props {q₁ q₂ q₃ : E3} {P₁ P₂ : E2} (σ : ℝ)
    (hlin : LinearIndependent ℝ ![q₂ - q₁, q₃ - q₁])
    (hdist : dist P₂ P₁ = dist q₂ q₁)
    (hσ : σ ^ 2 = 1) :
    let B := placePt q₁ q₂ q₃ P₁ P₂ σ
    dist B P₁ = dist q₃ q₁ ∧
    dist B P₂ = dist q₃ q₂ ∧
    (0 < σ → 0 < det2 (P₂ - P₁) (B - P₁)) ∧
    (σ < 0 → det2 (P₂ - P₁) (B - P₁) < 0) := by
  obtain ⟨hL_pos, _, hcs⟩ := cauchy_strict_of_linIndep hlin
  set L : ℝ := ‖q₂ - q₁‖
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hP_norm : ‖P₂ - P₁‖ = L := by
    simpa only [dist_eq_norm, L] using hdist
  set e₁ : E2 := L⁻¹ • (P₂ - P₁)
  set n : E2 := !₂[-(e₁ 1), e₁ 0]
  set a : ℝ := L⁻¹ * ⟪q₃ - q₁, q₂ - q₁⟫
  set hsq : ℝ := ‖q₃ - q₁‖ ^ 2 - a ^ 2
  have hhsq_pos : 0 < hsq := by
    have h1 : L ^ 2 * hsq = ‖q₃ - q₁‖ ^ 2 * L ^ 2 - ⟪q₃ - q₁, q₂ - q₁⟫ ^ 2 := by
      dsimp only [hsq, a]
      field_simp [hL_ne]
    nlinarith [hcs, h1]
  set h : ℝ := √hsq
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hhsq_pos
  have hh_sq : h ^ 2 = hsq := Real.sq_sqrt (le_of_lt hhsq_pos)
  have he₁_norm : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL_pos)),
        hP_norm, inv_mul_cancel₀ hL_ne, one_pow]
  set B : E2 := placePt q₁ q₂ q₃ P₁ P₂ σ
  have hB_sub₁ : B - P₁ = a • e₁ + (σ * h) • n := by
    dsimp only [B, placePt, L, e₁, n, a, h, hsq]
    abel
  have hnorm₁_sq : ‖B - P₁‖ ^ 2 = ‖q₃ - q₁‖ ^ 2 := by
    rw [hB_sub₁, e2_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a * e₁ 0 + σ * h * -e₁ 1) ^ 2 + (a * e₁ 1 + σ * h * e₁ 0) ^ 2
        = (a ^ 2 + σ ^ 2 * h ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = a ^ 2 + hsq := by rw [he₁_norm, mul_one, hσ, one_mul, hh_sq]
      _ = ‖q₃ - q₁‖ ^ 2 := by dsimp only [hsq]; ring
  have hd₁ : dist B P₁ = dist q₃ q₁ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm₁_sq
  have hP₂_sub : P₂ - P₁ = L • e₁ := by
    dsimp only [e₁]
    rw [smul_smul, mul_inv_cancel₀ hL_ne, one_smul]
  have hB_sub₂ : B - P₂ = (a - L) • e₁ + (σ * h) • n := by
    have h1 : B - P₂ = (B - P₁) - (P₂ - P₁) := by abel
    rw [h1, hB_sub₁, hP₂_sub, sub_smul]
    abel
  have hnorm₂_sq : ‖B - P₂‖ ^ 2 = ‖q₃ - q₂‖ ^ 2 := by
    rw [hB_sub₂, e2_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3d : ‖q₃ - q₂‖ ^ 2 = ‖q₃ - q₁‖ ^ 2 - 2 * ⟪q₃ - q₁, q₂ - q₁⟫ + L ^ 2 := by
      have hsub : q₃ - q₂ = (q₃ - q₁) - (q₂ - q₁) := by abel
      rw [hsub, norm_sub_sq_real]
    have haL : a * L = ⟪q₃ - q₁, q₂ - q₁⟫ := by
      dsimp only [a]
      field_simp [hL_ne]
    calc ((a - L) * e₁ 0 + σ * h * -e₁ 1) ^ 2 + ((a - L) * e₁ 1 + σ * h * e₁ 0) ^ 2
        = ((a - L) ^ 2 + σ ^ 2 * h ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = (a - L) ^ 2 + hsq := by rw [he₁_norm, mul_one, hσ, one_mul, hh_sq]
      _ = ‖q₃ - q₁‖ ^ 2 - 2 * (a * L) + L ^ 2 := by dsimp only [hsq]; ring
      _ = ‖q₃ - q₂‖ ^ 2 := by rw [haL, h3d]
  have hd₂ : dist B P₂ = dist q₃ q₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm₂_sq
  have hdet : det2 (P₂ - P₁) (B - P₁) = L * (σ * h) := by
    rw [hP₂_sub, hB_sub₁]
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc L * e₁ 0 * (a * e₁ 1 + σ * h * e₁ 0) - L * e₁ 1 * (a * e₁ 0 + σ * h * -e₁ 1)
        = L * (σ * h) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = L * (σ * h) := by rw [he₁_norm, mul_one]
  refine ⟨hd₁, hd₂, fun hpos => ?_, fun hneg => ?_⟩
  · rw [hdet]
    exact mul_pos hL_pos (mul_pos hpos hh_pos)
  · rw [hdet]
    exact mul_neg_of_pos_of_neg hL_pos (mul_neg_of_neg_of_pos hneg hh_pos)

private lemma gram_three_pos {u v w : E3} (hlin : LinearIndependent ℝ ![u, v, w]) :
    let uh : E3 := ‖u‖⁻¹ • u
    let vh : E3 := ‖v‖⁻¹ • v
    let wh : E3 := ‖w‖⁻¹ • w
    let c₁₂ : ℝ := ⟪uh, vh⟫
    let c₁₃ : ℝ := ⟪uh, wh⟫
    let c₂₃ : ℝ := ⟪vh, wh⟫
    0 < ‖u‖ ∧ 0 < ‖v‖ ∧ 0 < ‖w‖ ∧
    c₁₂ ^ 2 < 1 ∧ c₁₃ ^ 2 < 1 ∧ c₂₃ ^ 2 < 1 ∧
    0 < 1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by
  have hu_ne : u ≠ 0 := fun h => hlin.ne_zero (0 : Fin 3) (by simpa using h)
  have hv_ne : v ≠ 0 := fun h => hlin.ne_zero (1 : Fin 3) (by simpa using h)
  have hw_ne : w ≠ 0 := fun h => hlin.ne_zero (2 : Fin 3) (by simpa using h)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set uh : E3 := ‖u‖⁻¹ • u
  set vh : E3 := ‖v‖⁻¹ • v
  set wh : E3 := ‖w‖⁻¹ • w
  have huh1 : ⟪uh, uh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
        inv_mul_cancel₀ (ne_of_gt hu_pos), one_pow]
  have hvh1 : ⟪vh, vh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        inv_mul_cancel₀ (ne_of_gt hv_pos), one_pow]
  have hwh1 : ⟪wh, wh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  set c₁₂ : ℝ := ⟪uh, vh⟫
  set c₁₃ : ℝ := ⟪uh, wh⟫
  set c₂₃ : ℝ := ⟪vh, wh⟫
  have hlin12 : LinearIndependent ℝ ![u, v] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 1], by
      intro a b h
      fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![u, v] = ![u, v, w] ∘ emb := by
      funext i; fin_cases i <;> rfl
    rw [heq]
    exact hlin.comp emb emb.injective
  have hlin13 : LinearIndependent ℝ ![u, w] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro a b h
      fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![u, w] = ![u, v, w] ∘ emb := by
      funext i; fin_cases i <;> rfl
    rw [heq]
    exact hlin.comp emb emb.injective
  have hlin23 : LinearIndependent ℝ ![v, w] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![1, 2], by
      intro a b h
      fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![v, w] = ![u, v, w] ∘ emb := by
      funext i; fin_cases i <;> rfl
    rw [heq]
    exact hlin.comp emb emb.injective
  have hc12_lt : c₁₂ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin12
    have h1 : c₁₂ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) = ⟪v, u⟫ ^ 2 := by
      dsimp only [c₁₂, uh, vh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm u v]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    have huv_pos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by positivity
    nlinarith
  have hc13_lt : c₁₃ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin13
    have h1 : c₁₃ ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) = ⟪w, u⟫ ^ 2 := by
      dsimp only [c₁₃, uh, wh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm u w]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    have huw_pos : 0 < ‖u‖ ^ 2 * ‖w‖ ^ 2 := by positivity
    nlinarith
  have hc23_lt : c₂₃ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin23
    have h1 : c₂₃ ^ 2 * (‖v‖ ^ 2 * ‖w‖ ^ 2) = ⟪w, v⟫ ^ 2 := by
      dsimp only [c₂₃, vh, wh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm v w]
      simp only [conj_trivial]
      field_simp [ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hvw_pos : 0 < ‖v‖ ^ 2 * ‖w‖ ^ 2 := by positivity
    nlinarith
  let r : E3 := (1 - c₁₂ ^ 2) • wh - (c₁₃ - c₁₂ * c₂₃) • uh - (c₂₃ - c₁₂ * c₁₃) • vh
  have hr_ne : r ≠ 0 := by
    intro hr0
    let a₀ : ℝ := -(c₁₃ - c₁₂ * c₂₃) * ‖u‖⁻¹
    let a₁ : ℝ := -(c₂₃ - c₁₂ * c₁₃) * ‖v‖⁻¹
    let a₂ : ℝ := (1 - c₁₂ ^ 2) * ‖w‖⁻¹
    have hcomb : ∑ i : Fin 3, (![a₀, a₁, a₂] i) • (![u, v, w] i) = 0 := by
      rw [Fin.sum_univ_three]
      change a₀ • u + a₁ • v + a₂ • w = 0
      dsimp only [a₀, a₁, a₂]
      rw [mul_smul, mul_smul, mul_smul, neg_smul, neg_smul]
      have : -((c₁₃ - c₁₂ * c₂₃) • uh) + -((c₂₃ - c₁₂ * c₁₃) • vh) + (1 - c₁₂ ^ 2) • wh = r := by
        dsimp only [r, uh, vh, wh]
        abel
      rw [this, hr0]
    have ha₂0 : a₂ = 0 := by
      simpa using (Fintype.linearIndependent_iff.mp hlin) ![a₀, a₁, a₂] hcomb 2
    have ha₂_pos : 0 < a₂ := mul_pos (by linarith) (inv_pos.mpr hw_pos)
    linarith
  have hr_pos : 0 < ⟪r, r⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hr_ne)
  have hr_expand : ⟪r, r⟫ =
      (1 - c₁₂ ^ 2) * (1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃) := by
    dsimp only [r]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, huh1, hvh1, hwh1]
    have h21 : ⟪vh, uh⟫ = c₁₂ := real_inner_comm uh vh
    have h31 : ⟪wh, uh⟫ = c₁₃ := real_inner_comm uh wh
    have h32 : ⟪wh, vh⟫ = c₂₃ := real_inner_comm vh wh
    rw [h21, h31, h32]
    dsimp only [c₁₂, c₁₃, c₂₃]
    ring
  rw [hr_expand] at hr_pos
  exact ⟨hu_pos, hv_pos, hw_pos, hc12_lt, hc13_lt, hc23_lt, by nlinarith⟩

private lemma pair_inner_from_dists {a b : E2} {u v : E3}
    (ha : ‖a‖ = ‖u‖) (hb : ‖b‖ = ‖v‖) (hab : ‖b - a‖ = ‖v - u‖) :
    ⟪a, b⟫ = ⟪u, v⟫ := by
  have h1 : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, a⟫ + ‖a‖ ^ 2 := norm_sub_sq_real b a
  have h2 : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real v u
  have h3 : ‖b - a‖ ^ 2 = ‖v - u‖ ^ 2 := by rw [hab]
  rw [ha, hb, real_inner_comm a b] at h1
  rw [real_inner_comm u v] at h2
  linarith

private lemma lower_semicircle_cross_pos {x₁ y₁ c₁₃ s₁₃ : ℝ}
    (hu1 : x₁ ^ 2 + y₁ ^ 2 = 1) (hu2 : c₁₃ ^ 2 + s₁₃ ^ 2 = 1)
    (hy₁ : y₁ < 0) (hs₁₃ : 0 < s₁₃) (hxlt : x₁ < c₁₃) :
    0 < -s₁₃ * x₁ - c₁₃ * y₁ := by
  by_cases hc : 0 ≤ c₁₃
  · by_cases hx : x₁ ≤ 0
    · by_cases hc0 : c₁₃ = 0
      · have hxneg : x₁ < 0 := by linarith
        nlinarith
      · have hcpos : 0 < c₁₃ := lt_of_le_of_ne hc (Ne.symm hc0)
        nlinarith
    · push Not at hx
      have hsq : x₁ ^ 2 < c₁₃ ^ 2 := by nlinarith
      have hysq : s₁₃ ^ 2 < (-y₁) ^ 2 := by linarith
      have hyle : s₁₃ < -y₁ := by nlinarith
      nlinarith
  · push Not at hc
    have hxneg : x₁ < 0 := by linarith
    have hsq : c₁₃ ^ 2 < x₁ ^ 2 := by nlinarith
    have hysq : (-y₁) ^ 2 < s₁₃ ^ 2 := by linarith
    have hyle : -y₁ < s₁₃ := by nlinarith
    nlinarith

private lemma unfolded_cones_disjoint
    {q₀ q₁ q₂ q₃ : E3} {Q₀ Q₁ Q₂ R₁ R₂ : E2}
    (hlin : LinearIndependent ℝ ![q₁ - q₀, q₂ - q₀, q₃ - q₀])
    (hd10 : dist Q₁ Q₀ = dist q₁ q₀)
    (hd20 : dist Q₂ Q₀ = dist q₂ q₀)
    (hd21 : dist Q₂ Q₁ = dist q₂ q₁)
    (hdR20 : dist R₂ Q₀ = dist q₃ q₀)
    (hdR21 : dist R₂ Q₁ = dist q₃ q₁)
    (hdR10 : dist R₁ Q₀ = dist q₃ q₀)
    (hdR12 : dist R₁ Q₂ = dist q₃ q₂)
    (hopp2 : det2 (Q₁ - Q₀) (Q₂ - Q₀) * det2 (Q₁ - Q₀) (R₂ - Q₀) < 0)
    (hopp1 : det2 (Q₂ - Q₀) (Q₁ - Q₀) * det2 (Q₂ - Q₀) (R₁ - Q₀) < 0)
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    Q₀ + α • (Q₁ - Q₀) + β • (R₂ - Q₀) ≠ Q₀ + γ • (Q₂ - Q₀) + δ • (R₁ - Q₀) := by
  set u : E3 := q₁ - q₀
  set v : E3 := q₂ - q₀
  set w : E3 := q₃ - q₀
  obtain ⟨hu_pos, hv_pos, hw_pos, hc12_lt, hc13_lt, hc23_lt, hgram⟩ := gram_three_pos hlin
  set uh : E3 := ‖u‖⁻¹ • u
  set vh : E3 := ‖v‖⁻¹ • v
  set wh : E3 := ‖w‖⁻¹ • w
  set c₁₂ : ℝ := ⟪uh, vh⟫
  set c₁₃ : ℝ := ⟪uh, wh⟫
  set c₂₃ : ℝ := ⟪vh, wh⟫
  set s₁₂ : ℝ := √(1 - c₁₂ ^ 2)
  set s₁₃ : ℝ := √(1 - c₁₃ ^ 2)
  set s₂₃ : ℝ := √(1 - c₂₃ ^ 2)
  have hs12_pos : 0 < s₁₂ := Real.sqrt_pos.mpr (by linarith)
  have hs13_pos : 0 < s₁₃ := Real.sqrt_pos.mpr (by linarith)
  have hs23_pos : 0 < s₂₃ := Real.sqrt_pos.mpr (by linarith)
  have hs12_sq : s₁₂ ^ 2 = 1 - c₁₂ ^ 2 := Real.sq_sqrt (by linarith)
  have hs13_sq : s₁₃ ^ 2 = 1 - c₁₃ ^ 2 := Real.sq_sqrt (by linarith)
  have hs23_sq : s₂₃ ^ 2 = 1 - c₂₃ ^ 2 := Real.sq_sqrt (by linarith)
  set A₁ : E2 := Q₁ - Q₀
  set A₂ : E2 := Q₂ - Q₀
  set B₁ : E2 := R₁ - Q₀
  set B₂ : E2 := R₂ - Q₀
  have hA₁_norm : ‖A₁‖ = ‖u‖ := by simpa only [dist_eq_norm, A₁, u] using hd10
  have hA₂_norm : ‖A₂‖ = ‖v‖ := by simpa only [dist_eq_norm, A₂, v] using hd20
  have hB₂_norm : ‖B₂‖ = ‖w‖ := by simpa only [dist_eq_norm, B₂, w] using hdR20
  have hB₁_norm : ‖B₁‖ = ‖w‖ := by simpa only [dist_eq_norm, B₁, w] using hdR10
  have hA₂₁_norm : ‖A₂ - A₁‖ = ‖v - u‖ := by
    have h1 : A₂ - A₁ = Q₂ - Q₁ := by dsimp only [A₁, A₂]; abel
    have h2 : v - u = q₂ - q₁ := by dsimp only [u, v]; abel
    rw [h1, h2]
    simpa only [dist_eq_norm] using hd21
  have hB₂₁_norm : ‖B₂ - A₁‖ = ‖w - u‖ := by
    have h1 : B₂ - A₁ = R₂ - Q₁ := by dsimp only [A₁, B₂]; abel
    have h2 : w - u = q₃ - q₁ := by dsimp only [u, w]; abel
    rw [h1, h2]
    simpa only [dist_eq_norm] using hdR21
  have hB₁₂_norm : ‖B₁ - A₂‖ = ‖w - v‖ := by
    have h1 : B₁ - A₂ = R₁ - Q₂ := by dsimp only [A₂, B₁]; abel
    have h2 : w - v = q₃ - q₂ := by dsimp only [v, w]; abel
    rw [h1, h2]
    simpa only [dist_eq_norm] using hdR12
  have hinn12 : ⟪A₁, A₂⟫ = ⟪u, v⟫ := pair_inner_from_dists hA₁_norm hA₂_norm hA₂₁_norm
  have hinn13 : ⟪A₁, B₂⟫ = ⟪u, w⟫ := pair_inner_from_dists hA₁_norm hB₂_norm hB₂₁_norm
  have hinn23 : ⟪A₂, B₁⟫ = ⟪v, w⟫ := pair_inner_from_dists hA₂_norm hB₁_norm hB₁₂_norm
  let U₁ : E2 := ‖u‖⁻¹ • A₁
  let U₂ : E2 := ‖v‖⁻¹ • A₂
  let W₂ : E2 := ‖w‖⁻¹ • B₂
  let W₁ : E2 := ‖w‖⁻¹ • B₁
  have hU₁_unit : (U₁ 0) ^ 2 + (U₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
        hA₁_norm, inv_mul_cancel₀ (ne_of_gt hu_pos), one_pow]
  have hU₂_unit : (U₂ 0) ^ 2 + (U₂ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        hA₂_norm, inv_mul_cancel₀ (ne_of_gt hv_pos), one_pow]
  have hW₂_unit : (W₂ 0) ^ 2 + (W₂ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        hB₂_norm, inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  have hW₁_unit : (W₁ 0) ^ 2 + (W₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        hB₁_norm, inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  have hU12_dot : ⟪U₁, U₂⟫ = c₁₂ := by
    dsimp only [U₁, U₂, c₁₂, uh, vh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn12]
  have hU1W2_dot : ⟪U₁, W₂⟫ = c₁₃ := by
    dsimp only [U₁, W₂, c₁₃, uh, wh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn13]
  have hU2W1_dot : ⟪U₂, W₁⟫ = c₂₃ := by
    dsimp only [U₂, W₁, c₂₃, vh, wh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn23]
  have hdet_U12_ne : det2 U₁ U₂ ≠ 0 := by
    intro h0
    have hmul : det2 A₁ A₂ = ‖u‖ * ‖v‖ * det2 U₁ U₂ := by
      dsimp only [U₁, U₂, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    rw [h0, mul_zero] at hmul
    rw [hmul, zero_mul] at hopp2
    exact lt_irrefl 0 hopp2
  let τ : ℝ := if 0 < det2 U₁ U₂ then 1 else -1
  have hτ_sq : τ ^ 2 = 1 := by
    dsimp only [τ]
    split_ifs <;> norm_num
  have hτ_det12_pos : 0 < τ * det2 U₁ U₂ := by
    dsimp only [τ]
    by_cases h : 0 < det2 U₁ U₂
    · rw [if_pos h, one_mul]; exact h
    · rw [if_neg h]
      have hneg : det2 U₁ U₂ < 0 := lt_of_le_of_ne (le_of_not_gt h) hdet_U12_ne
      linarith
  let e₁ : E2 := U₁
  let e₂ : E2 := !₂[-τ * (U₁ 1), τ * (U₁ 0)]
  let tx : E2 → ℝ := fun z => ⟪z, e₁⟫
  let ty : E2 → ℝ := fun z => ⟪z, e₂⟫
  have hU₁_unit_swap : (U₁ 1) ^ 2 + (U₁ 0) ^ 2 = 1 := by
    rw [add_comm]
    exact hU₁_unit
  have hnorm_t : ∀ z : E2, (tx z) ^ 2 + (ty z) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    intro z
    dsimp only [tx, ty, e₁, e₂]
    rw [e2_inner z U₁, e2_inner z !₂[-τ * (U₁ 1), τ * (U₁ 0)]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (z 0 * U₁ 0 + z 1 * U₁ 1) ^ 2 + (z 0 * (-τ * U₁ 1) + z 1 * (τ * U₁ 0)) ^ 2
        = (z 0) ^ 2 * ((U₁ 0) ^ 2 + τ ^ 2 * (U₁ 1) ^ 2) +
          (z 1) ^ 2 * ((U₁ 1) ^ 2 + τ ^ 2 * (U₁ 0) ^ 2) +
          2 * z 0 * z 1 * U₁ 0 * U₁ 1 * (1 - τ ^ 2) := by ring
      _ = (z 0) ^ 2 + (z 1) ^ 2 := by
          rw [hτ_sq, one_mul, one_mul, hU₁_unit, hU₁_unit_swap]
          ring
  have hinner_t : ∀ a b : E2, tx a * tx b + ty a * ty b = ⟪a, b⟫ := by
    intro a b
    dsimp only [tx, ty, e₁, e₂]
    rw [e2_inner a U₁, e2_inner b U₁, e2_inner a !₂[-τ * (U₁ 1), τ * (U₁ 0)],
        e2_inner b !₂[-τ * (U₁ 1), τ * (U₁ 0)], e2_inner a b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a 0 * U₁ 0 + a 1 * U₁ 1) * (b 0 * U₁ 0 + b 1 * U₁ 1) +
         (a 0 * (-τ * U₁ 1) + a 1 * (τ * U₁ 0)) * (b 0 * (-τ * U₁ 1) + b 1 * (τ * U₁ 0))
        = a 0 * b 0 * ((U₁ 0) ^ 2 + τ ^ 2 * (U₁ 1) ^ 2) +
          a 1 * b 1 * ((U₁ 1) ^ 2 + τ ^ 2 * (U₁ 0) ^ 2) +
          (a 0 * b 1 + a 1 * b 0) * U₁ 0 * U₁ 1 * (1 - τ ^ 2) := by ring
      _ = a 0 * b 0 + a 1 * b 1 := by
          rw [hτ_sq, one_mul, one_mul, hU₁_unit, hU₁_unit_swap]
          ring
  have hdet_t : ∀ a b : E2, tx a * ty b - ty a * tx b = τ * det2 a b := by
    intro a b
    dsimp only [tx, ty, e₁, e₂, det2]
    rw [e2_inner a U₁, e2_inner b !₂[-τ * (U₁ 1), τ * (U₁ 0)],
        e2_inner a !₂[-τ * (U₁ 1), τ * (U₁ 0)], e2_inner b U₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a 0 * U₁ 0 + a 1 * U₁ 1) * (b 0 * (-τ * U₁ 1) + b 1 * (τ * U₁ 0)) -
         (a 0 * (-τ * U₁ 1) + a 1 * (τ * U₁ 0)) * (b 0 * U₁ 0 + b 1 * U₁ 1)
        = τ * (a 0 * b 1 - a 1 * b 0) * ((U₁ 0) ^ 2 + (U₁ 1) ^ 2) := by ring
      _ = τ * (a 0 * b 1 - a 1 * b 0) := by rw [hU₁_unit, mul_one]
  -- Exact coordinates of U₁, U₂, W₂, W₁ under (tx, ty):
  have htx_U₁ : tx U₁ = 1 := by
    dsimp only [tx, e₁]
    rw [e2_inner]
    linarith [hU₁_unit]
  have hty_U₁ : ty U₁ = 0 := by
    dsimp only [ty, e₂]
    rw [e2_inner]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have htx_U₂ : tx U₂ = c₁₂ := by
    dsimp only [tx, e₁]
    rw [real_inner_comm, hU12_dot]
  have hty_U₂_pos : 0 < ty U₂ := by
    have hd := hdet_t U₁ U₂
    rw [htx_U₁, hty_U₁] at hd
    linarith [hτ_det12_pos]
  have hty_U₂ : ty U₂ = s₁₂ := by
    have hn := hnorm_t U₂
    rw [hU₂_unit, htx_U₂] at hn
    have hsq : (ty U₂) ^ 2 = s₁₂ ^ 2 := by linarith [hs12_sq]
    exact (sq_eq_sq₀ (le_of_lt hty_U₂_pos) (le_of_lt hs12_pos)).mp hsq
  have htx_W₂ : tx W₂ = c₁₃ := by
    dsimp only [tx, e₁]
    rw [real_inner_comm, hU1W2_dot]
  have hty_W₂_neg : ty W₂ < 0 := by
    have hscale : det2 A₁ A₂ * det2 A₁ B₂ =
        (‖u‖ ^ 2 * ‖v‖ * ‖w‖) * (det2 U₁ U₂ * det2 U₁ W₂) := by
      dsimp only [U₁, U₂, W₂, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hprod_neg : det2 U₁ U₂ * det2 U₁ W₂ < 0 := by
      have hpos : 0 < ‖u‖ ^ 2 * ‖v‖ * ‖w‖ := by positivity
      have hmul_neg : (‖u‖ ^ 2 * ‖v‖ * ‖w‖) * (det2 U₁ U₂ * det2 U₁ W₂) < 0 := by
        rw [← hscale]; exact hopp2
      exact neg_of_mul_neg_right hmul_neg (le_of_lt hpos)
    have hτ_prod : (τ * det2 U₁ U₂) * (τ * det2 U₁ W₂) = det2 U₁ U₂ * det2 U₁ W₂ := by
      calc (τ * det2 U₁ U₂) * (τ * det2 U₁ W₂) = τ ^ 2 * (det2 U₁ U₂ * det2 U₁ W₂) := by ring
        _ = det2 U₁ U₂ * det2 U₁ W₂ := by rw [hτ_sq, one_mul]
    have hτ_detW2_neg : τ * det2 U₁ W₂ < 0 := by
      have h1 : (τ * det2 U₁ U₂) * (τ * det2 U₁ W₂) < 0 := by rw [hτ_prod]; exact hprod_neg
      exact neg_of_mul_neg_right h1 (le_of_lt hτ_det12_pos)
    have hd := hdet_t U₁ W₂
    rw [htx_U₁, hty_U₁] at hd
    linarith
  have hty_W₂ : ty W₂ = -s₁₃ := by
    have hn := hnorm_t W₂
    rw [hW₂_unit, htx_W₂] at hn
    have hsq : (-ty W₂) ^ 2 = s₁₃ ^ 2 := by linarith [hs13_sq]
    have h1 := (sq_eq_sq₀ (by linarith) (le_of_lt hs13_pos)).mp hsq
    linarith
  -- Coordinates of W₁:
  have hdot_U2W1 : c₁₂ * tx W₁ + s₁₂ * ty W₁ = c₂₃ := by
    have hi := hinner_t U₂ W₁
    rw [hU2W1_dot, htx_U₂, hty_U₂] at hi
    exact hi
  have hdet_U2W1_pos : 0 < c₁₂ * ty W₁ - s₁₂ * tx W₁ := by
    have hscale : det2 A₂ A₁ * det2 A₂ B₁ =
        (‖v‖ ^ 2 * ‖u‖ * ‖w‖) * (det2 U₂ U₁ * det2 U₂ W₁) := by
      dsimp only [U₁, U₂, W₁, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hprod_neg : det2 U₂ U₁ * det2 U₂ W₁ < 0 := by
      have hpos : 0 < ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by positivity
      have hmul_neg : (‖v‖ ^ 2 * ‖u‖ * ‖w‖) * (det2 U₂ U₁ * det2 U₂ W₁) < 0 := by
        rw [← hscale]; exact hopp1
      exact neg_of_mul_neg_right hmul_neg (le_of_lt hpos)
    have hanti : det2 U₂ U₁ = -det2 U₁ U₂ := det2_antisymm U₁ U₂
    have hτ_det21_neg : τ * det2 U₂ U₁ < 0 := by rw [hanti]; linarith [hτ_det12_pos]
    have hτ_prod : (τ * det2 U₂ U₁) * (τ * det2 U₂ W₁) = det2 U₂ U₁ * det2 U₂ W₁ := by
      calc (τ * det2 U₂ U₁) * (τ * det2 U₂ W₁) = τ ^ 2 * (det2 U₂ U₁ * det2 U₂ W₁) := by ring
        _ = det2 U₂ U₁ * det2 U₂ W₁ := by rw [hτ_sq, one_mul]
    have hτ_det2W1_pos : 0 < τ * det2 U₂ W₁ := by
      have h1 : (τ * det2 U₂ U₁) * (τ * det2 U₂ W₁) < 0 := by rw [hτ_prod]; exact hprod_neg
      exact pos_of_mul_neg_right h1 (le_of_lt hτ_det21_neg)
    have hd := hdet_t U₂ W₁
    rw [htx_U₂, hty_U₂] at hd
    linarith
  have hdet_U2W1_eq : c₁₂ * ty W₁ - s₁₂ * tx W₁ = s₂₃ := by
    have hn := hnorm_t W₁
    rw [hW₁_unit] at hn
    have hid : (c₁₂ * tx W₁ + s₁₂ * ty W₁) ^ 2 + (c₁₂ * ty W₁ - s₁₂ * tx W₁) ^ 2 =
        (c₁₂ ^ 2 + s₁₂ ^ 2) * ((tx W₁) ^ 2 + (ty W₁) ^ 2) := by ring
    rw [hdot_U2W1, hn, mul_one] at hid
    have hcs1 : c₁₂ ^ 2 + s₁₂ ^ 2 = 1 := by linarith [hs12_sq]
    rw [hcs1] at hid
    have hsq : (c₁₂ * ty W₁ - s₁₂ * tx W₁) ^ 2 = s₂₃ ^ 2 := by linarith [hs23_sq]
    exact (sq_eq_sq₀ (le_of_lt hdet_U2W1_pos) (le_of_lt hs23_pos)).mp hsq
  have htx_W₁ : tx W₁ = c₁₂ * c₂₃ - s₁₂ * s₂₃ := by
    have hcs1 : c₁₂ ^ 2 + s₁₂ ^ 2 = 1 := by linarith [hs12_sq]
    calc tx W₁ = (c₁₂ ^ 2 + s₁₂ ^ 2) * tx W₁ := by rw [hcs1, one_mul]
      _ = c₁₂ * (c₁₂ * tx W₁ + s₁₂ * ty W₁) - s₁₂ * (c₁₂ * ty W₁ - s₁₂ * tx W₁) := by ring
      _ = c₁₂ * c₂₃ - s₁₂ * s₂₃ := by rw [hdot_U2W1, hdet_U2W1_eq]
  have hty_W₁ : ty W₁ = s₁₂ * c₂₃ + c₁₂ * s₂₃ := by
    have hcs1 : c₁₂ ^ 2 + s₁₂ ^ 2 = 1 := by linarith [hs12_sq]
    calc ty W₁ = (c₁₂ ^ 2 + s₁₂ ^ 2) * ty W₁ := by rw [hcs1, one_mul]
      _ = s₁₂ * (c₁₂ * tx W₁ + s₁₂ * ty W₁) + c₁₂ * (c₁₂ * ty W₁ - s₁₂ * tx W₁) := by ring
      _ = s₁₂ * c₂₃ + c₁₂ * s₂₃ := by rw [hdot_U2W1, hdet_U2W1_eq]
  -- Now prove the two positive combinations cannot be equal!
  intro heq
  have hdiff_eq : α • A₁ + β • B₂ = γ • A₂ + δ • B₁ := by
    have h1 : (Q₀ + α • A₁ + β • B₂) - Q₀ = α • A₁ + β • B₂ := by abel
    have h2 : (Q₀ + γ • A₂ + δ • B₁) - Q₀ = γ • A₂ + δ • B₁ := by abel
    rw [← h1, heq, h2]
  let α' : ℝ := α * ‖u‖
  let β' : ℝ := β * ‖w‖
  let γ' : ℝ := γ * ‖v‖
  let δ' : ℝ := δ * ‖w‖
  have hα'_pos : 0 < α' := mul_pos hα hu_pos
  have hβ'_pos : 0 < β' := mul_pos hβ hw_pos
  have hγ'_pos : 0 < γ' := mul_pos hγ hv_pos
  have hδ'_pos : 0 < δ' := mul_pos hδ hw_pos
  have hunit_eq : α' • U₁ + β' • W₂ = γ' • U₂ + δ' • W₁ := by
    have h1 : α' • U₁ = α • A₁ := by
      dsimp only [α', U₁]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hu_pos), mul_one]
    have h2 : β' • W₂ = β • B₂ := by
      dsimp only [β', W₂]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hw_pos), mul_one]
    have h3 : γ' • U₂ = γ • A₂ := by
      dsimp only [γ', U₂]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos), mul_one]
    have h4 : δ' • W₁ = δ • B₁ := by
      dsimp only [δ', W₁]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hw_pos), mul_one]
    rw [h1, h2, h3, h4, hdiff_eq]
  have htx_lin : ∀ (r₁ r₂ : ℝ) (z₁ z₂ : E2), tx (r₁ • z₁ + r₂ • z₂) = r₁ * tx z₁ + r₂ * tx z₂ := by
    intro r₁ r₂ z₁ z₂
    dsimp only [tx]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp
  have hty_lin : ∀ (r₁ r₂ : ℝ) (z₁ z₂ : E2), ty (r₁ • z₁ + r₂ • z₂) = r₁ * ty z₁ + r₂ * ty z₂ := by
    intro r₁ r₂ z₁ z₂
    dsimp only [ty]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp
  have hxeq : α' * tx U₁ + β' * tx W₂ = γ' * tx U₂ + δ' * tx W₁ := by
    rw [← htx_lin, ← htx_lin, hunit_eq]
  have hyeq : α' * ty U₁ + β' * ty W₂ = γ' * ty U₂ + δ' * ty W₁ := by
    rw [← hty_lin, ← hty_lin, hunit_eq]
  by_cases hy1 : 0 ≤ ty W₁
  · -- Subcase 1: separated by ty = 0!
    rw [hty_U₁, hty_W₂, hty_U₂] at hyeq
    have hlhs_neg : α' * 0 + β' * (-s₁₃) < 0 := by
      rw [mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hβ'_pos (neg_lt_zero.mpr hs13_pos)
    have hrhs_pos : 0 < γ' * s₁₂ + δ' * ty W₁ :=
      add_pos_of_pos_of_nonneg (mul_pos hγ'_pos hs12_pos) (mul_nonneg (le_of_lt hδ'_pos) hy1)
    linarith
  · -- Subcase 2: ty W₁ < 0; separated by L(z) = tx W₁ * ty z - ty W₁ * tx z!
    push Not at hy1
    have hxlt : tx W₁ < c₁₃ := by
      have hsq_ineq : (c₁₃ - c₁₂ * c₂₃) ^ 2 < (s₁₂ * s₂₃) ^ 2 := by
        have hid : (s₁₂ * s₂₃) ^ 2 - (c₁₃ - c₁₂ * c₂₃) ^ 2 =
            1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by
          calc (s₁₂ * s₂₃) ^ 2 - (c₁₃ - c₁₂ * c₂₃) ^ 2
              = s₁₂ ^ 2 * s₂₃ ^ 2 - (c₁₃ - c₁₂ * c₂₃) ^ 2 := by ring
            _ = (1 - c₁₂ ^ 2) * (1 - c₂₃ ^ 2) - (c₁₃ - c₁₂ * c₂₃) ^ 2 := by rw [hs12_sq, hs23_sq]
            _ = 1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by ring
        linarith
      have hpos1223 : 0 < s₁₂ * s₂₃ := mul_pos hs12_pos hs23_pos
      have habs := abs_lt_of_sq_lt_sq' hsq_ineq (le_of_lt hpos1223)
      linarith [htx_W₁, habs.1]
    have hW1_norm1 : (tx W₁) ^ 2 + (ty W₁) ^ 2 = 1 := by
      rw [hnorm_t W₁, hW₁_unit]
    have hcs13_1 : c₁₃ ^ 2 + s₁₃ ^ 2 = 1 := by linarith [hs13_sq]
    have hcross_W2 : 0 < tx W₁ * ty W₂ - ty W₁ * tx W₂ := by
      rw [htx_W₂, hty_W₂]
      have h := lower_semicircle_cross_pos hW1_norm1 hcs13_1 hy1 hs13_pos hxlt
      linarith
    have hcross_U1 : 0 < tx W₁ * ty U₁ - ty W₁ * tx U₁ := by
      rw [htx_U₁, hty_U₁]
      linarith
    have hcross_U2 : tx W₁ * ty U₂ - ty W₁ * tx U₂ < 0 := by
      rw [htx_U₂, hty_U₂]
      linarith [hdet_U2W1_eq, hs23_pos]
    have hlhs_pos : 0 <
        tx W₁ * (α' * ty U₁ + β' * ty W₂) - ty W₁ * (α' * tx U₁ + β' * tx W₂) := by
      have hid : tx W₁ * (α' * ty U₁ + β' * ty W₂) - ty W₁ * (α' * tx U₁ + β' * tx W₂) =
          α' * (tx W₁ * ty U₁ - ty W₁ * tx U₁) + β' * (tx W₁ * ty W₂ - ty W₁ * tx W₂) := by ring
      rw [hid]
      exact add_pos (mul_pos hα'_pos hcross_U1) (mul_pos hβ'_pos hcross_W2)
    have hrhs_neg :
        tx W₁ * (γ' * ty U₂ + δ' * ty W₁) - ty W₁ * (γ' * tx U₂ + δ' * tx W₁) < 0 := by
      have hid : tx W₁ * (γ' * ty U₂ + δ' * ty W₁) - ty W₁ * (γ' * tx U₂ + δ' * tx W₁) =
          γ' * (tx W₁ * ty U₂ - ty W₁ * tx U₂) := by ring
      rw [hid]
      exact mul_neg_of_pos_of_neg hγ'_pos hcross_U2
    rw [hxeq, hyeq] at hlhs_pos
    linarith

/-! ### Part 4: Barycentric triangle isometries and assembling the star unfolding -/

private lemma barycentric_triangle_isometry (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ i₃ : Fin 4)
    (huniv : ∀ i : Fin 4, i = i₀ ∨ i = i₁ ∨ i = i₂ ∨ i = i₃)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (Q : Fin 4 → E2)
    (hd10 : dist (Q i₁) (Q i₀) = dist (b i₁) (b i₀))
    (hd20 : dist (Q i₂) (Q i₀) = dist (b i₂) (b i₀))
    (hd21 : dist (Q i₂) (Q i₁) = dist (b i₂) (b i₁))
    {x y : E3} (hx : b.coord i₃ x = 0) (hy : b.coord i₃ y = 0) :
    dist (∑ i : Fin 4, b.coord i x • Q i) (∑ i : Fin 4, b.coord i y • Q i) = dist x y := by
  have huniv_set : (Finset.univ : Finset (Fin 4)) = {i₀, i₁, i₂, i₃} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact huniv i
  have hsum_R : ∀ (f : Fin 4 → ℝ), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f
    rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03])]
    rw [Finset.sum_insert (by simp [h12, h13])]
    rw [Finset.sum_insert (by simp [h23])]
    rw [Finset.sum_singleton]
    abel
  have hsum_E3 : ∀ (f : Fin 4 → E3), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f
    rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03])]
    rw [Finset.sum_insert (by simp [h12, h13])]
    rw [Finset.sum_insert (by simp [h23])]
    rw [Finset.sum_singleton]
    abel
  have hsum_E2 : ∀ (f : Fin 4 → E2), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f
    rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03])]
    rw [Finset.sum_insert (by simp [h12, h13])]
    rw [Finset.sum_insert (by simp [h23])]
    rw [Finset.sum_singleton]
    abel
  have hcx : b.coord i₀ x + b.coord i₁ x + b.coord i₂ x = 1 := by
    have h := b.sum_coord_apply_eq_one x
    rw [hsum_R (fun i => b.coord i x), hx, add_zero] at h
    exact h
  have hcy : b.coord i₀ y + b.coord i₁ y + b.coord i₂ y = 1 := by
    have h := b.sum_coord_apply_eq_one y
    rw [hsum_R (fun i => b.coord i y), hy, add_zero] at h
    exact h
  let α : ℝ := b.coord i₁ x - b.coord i₁ y
  let β : ℝ := b.coord i₂ x - b.coord i₂ y
  have hc0 : b.coord i₀ x - b.coord i₀ y = -α - β := by
    dsimp only [α, β]
    linarith
  have hxy_3d : x - y = α • (b i₁ - b i₀) + β • (b i₂ - b i₀) := by
    conv_lhs => rw [← b.linear_combination_coord_eq_self x, ← b.linear_combination_coord_eq_self y]
    rw [hsum_E3 (fun i => b.coord i x • b i), hsum_E3 (fun i => b.coord i y • b i)]
    simp only [hx, hy, zero_smul, add_zero]
    calc (b.coord i₀ x • b i₀ + b.coord i₁ x • b i₁ + b.coord i₂ x • b i₂) -
         (b.coord i₀ y • b i₀ + b.coord i₁ y • b i₁ + b.coord i₂ y • b i₂)
        = (b.coord i₀ x - b.coord i₀ y) • b i₀ + α • b i₁ + β • b i₂ := by
            dsimp only [α, β]
            simp only [sub_smul]
            abel
      _ = (-α - β) • b i₀ + α • b i₁ + β • b i₂ := by rw [hc0]
      _ = α • (b i₁ - b i₀) + β • (b i₂ - b i₀) := by
            simp only [sub_smul, smul_sub, neg_smul]
            abel
  have hxy_2d :
      (∑ i : Fin 4, b.coord i x • Q i) - (∑ i : Fin 4, b.coord i y • Q i) =
        α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀) := by
    rw [hsum_E2 (fun i => b.coord i x • Q i), hsum_E2 (fun i => b.coord i y • Q i)]
    simp only [hx, hy, zero_smul, add_zero]
    calc (b.coord i₀ x • Q i₀ + b.coord i₁ x • Q i₁ + b.coord i₂ x • Q i₂) -
         (b.coord i₀ y • Q i₀ + b.coord i₁ y • Q i₁ + b.coord i₂ y • Q i₂)
        = (b.coord i₀ x - b.coord i₀ y) • Q i₀ + α • Q i₁ + β • Q i₂ := by
            dsimp only [α, β]
            simp only [sub_smul]
            abel
      _ = (-α - β) • Q i₀ + α • Q i₁ + β • Q i₂ := by rw [hc0]
      _ = α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀) := by
            simp only [sub_smul, smul_sub, neg_smul]
            abel
  have hn10 : ‖Q i₁ - Q i₀‖ = ‖b i₁ - b i₀‖ := by simpa only [dist_eq_norm] using hd10
  have hn20 : ‖Q i₂ - Q i₀‖ = ‖b i₂ - b i₀‖ := by simpa only [dist_eq_norm] using hd20
  have hn21 : ‖(Q i₂ - Q i₀) - (Q i₁ - Q i₀)‖ = ‖(b i₂ - b i₀) - (b i₁ - b i₀)‖ := by
    have h1 : (Q i₂ - Q i₀) - (Q i₁ - Q i₀) = Q i₂ - Q i₁ := by abel
    have h2 : (b i₂ - b i₀) - (b i₁ - b i₀) = b i₂ - b i₁ := by abel
    rw [h1, h2]
    simpa only [dist_eq_norm] using hd21
  have hinn : ⟪Q i₁ - Q i₀, Q i₂ - Q i₀⟫ = ⟪b i₁ - b i₀, b i₂ - b i₀⟫ :=
    pair_inner_from_dists hn10 hn20 hn21
  have hsq_eq :
      ‖α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀)‖ ^ 2 =
        ‖α • (b i₁ - b i₀) + β • (b i₂ - b i₀)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left, inner_smul_right,
      conj_trivial, hn10, hn20, hinn]
  rw [dist_eq_norm, dist_eq_norm, hxy_2d, hxy_3d]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

private lemma base_lateral_disjoint
    {A_j A_k A_r B_r : E2}
    (hopp : det2 (A_k - A_j) (A_r - A_j) * det2 (A_k - A_j) (B_r - A_j) < 0)
    {c_k1 c_r1 c_k2 c_32 : ℝ} (hr1 : 0 < c_r1) (h32 : 0 < c_32) :
    A_j + c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) ≠
      A_j + c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by
  intro heq
  have hsub : c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) =
      c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by
    have h1 : (A_j + c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j)) - A_j =
        c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) := by abel
    have h2 : (A_j + c_k2 • (A_k - A_j) + c_32 • (B_r - A_j)) - A_j =
        c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by abel
    rw [← h1, heq, h2]
  have hself : det2 (A_k - A_j) (A_k - A_j) = 0 := by
    simp only [det2]; ring
  have hd := congrArg (det2 (A_k - A_j)) hsub
  simp only [det2_lin_right, hself, mul_zero, zero_add] at hd
  have hprod : (c_r1 * det2 (A_k - A_j) (A_r - A_j)) * (c_32 * det2 (A_k - A_j) (B_r - A_j)) =
      (c_r1 * c_32) * (det2 (A_k - A_j) (A_r - A_j) * det2 (A_k - A_j) (B_r - A_j)) := by ring
  have hpos : 0 < c_r1 * c_32 := mul_pos hr1 h32
  have hneg : (c_r1 * det2 (A_k - A_j) (A_r - A_j)) * (c_32 * det2 (A_k - A_j) (B_r - A_j)) < 0 := by
    rw [hprod]
    exact mul_neg_of_pos_of_neg hpos hopp
  rw [hd] at hneg
  nlinarith

private lemma linIndep_three_of_basis (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ i₃ : Fin 4)
    (h10 : i₁ ≠ i₀) (h20 : i₂ ≠ i₀) (h30 : i₃ ≠ i₀)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    LinearIndependent ℝ ![b i₁ - b i₀, b i₂ - b i₀, b i₃ - b i₀] := by
  let idx : Fin 3 → {j : Fin 4 // j ≠ i₀} := ![⟨i₁, h10⟩, ⟨i₂, h20⟩, ⟨i₃, h30⟩]
  have hinj : Function.Injective idx := by
    intro a c h
    have hv : (idx a).1 = (idx c).1 := congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h
    fin_cases a <;> fin_cases c
    · rfl
    · exact False.elim (h12 hv)
    · exact False.elim (h13 hv)
    · exact False.elim (h12 hv.symm)
    · rfl
    · exact False.elim (h23 hv)
    · exact False.elim (h13 hv.symm)
    · exact False.elim (h23 hv.symm)
    · rfl
  have heq : ![b i₁ - b i₀, b i₂ - b i₀, b i₃ - b i₀] = (b.basisOf i₀) ∘ idx := by
    funext k
    fin_cases k <;> simp [idx, vsub_eq_sub]
  rw [heq]
  exact (b.basisOf i₀).linearIndependent.comp idx hinj

private lemma linIndep_two_of_basis (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ : Fin 4) (h10 : i₁ ≠ i₀) (h20 : i₂ ≠ i₀) (h12 : i₁ ≠ i₂) :
    LinearIndependent ℝ ![b i₁ - b i₀, b i₂ - b i₀] := by
  let idx : Fin 2 → {j : Fin 4 // j ≠ i₀} := ![⟨i₁, h10⟩, ⟨i₂, h20⟩]
  have hinj : Function.Injective idx := by
    intro a c h
    have hv : (idx a).1 = (idx c).1 := congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h
    fin_cases a <;> fin_cases c
    · rfl
    · exact False.elim (h12 hv)
    · exact False.elim (h12 hv.symm)
    · rfl
  have heq : ![b i₁ - b i₀, b i₂ - b i₀] = (b.basisOf i₀) ∘ idx := by
    funext k
    fin_cases k <;> simp [idx, vsub_eq_sub]
  rw [heq]
  exact (b.basisOf i₀).linearIndependent.comp idx hinj

private noncomputable def facetEquiv (b : AffineBasis (Fin 4) ℝ E3) :
    Fin 4 ≃ faces (faceSet b Finset.univ) 2 where
  toFun i := ⟨facet b i, (mem_faces_two_iff b _).mpr ⟨i, rfl⟩⟩
  invFun F := Classical.choose ((mem_faces_two_iff b F.1).mp F.2)
  left_inv i := by
    have h := Classical.choose_spec ((mem_faces_two_iff b (facet b i)).mp
      ((mem_faces_two_iff b (facet b i)).mpr ⟨i, rfl⟩))
    exact (facet_inj b h).symm
  right_inv F := by
    apply Subtype.ext
    exact (Classical.choose_spec ((mem_faces_two_iff b F.1).mp F.2)).symm

private lemma facetEquiv_coe (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) :
    ((facetEquiv b i) : Set E3) = facet b i := rfl

private lemma dual_star_isTree (b : AffineBasis (Fin 4) ℝ E3) (U : Set (Set E3))
    (hU : ∀ i j : Fin 4, facet b i ∩ facet b j ∈ U ↔ i ≠ j ∧ (i = 3 ∨ j = 3)) :
    (SimpleGraph.fromRel (fun F G : faces (faceSet b Finset.univ) 2 =>
      (F : Set E3) ∩ G ∈ U)).IsTree := by
  let iso : starGraph4 ≃g
      SimpleGraph.fromRel (fun F G : faces (faceSet b Finset.univ) 2 =>
        (F : Set E3) ∩ G ∈ U) :=
    { toEquiv := facetEquiv b
      map_rel_iff' := by
        intro i j
        rw [SimpleGraph.fromRel_adj, starGraph4_adj]
        have hne : facetEquiv b i ≠ facetEquiv b j ↔ i ≠ j := (facetEquiv b).injective.ne_iff
        rw [hne, facetEquiv_coe, facetEquiv_coe, hU i j, hU j i]
        tauto }
  exact iso.isTree_iff.mp starGraph4_isTree

private lemma faceSet_eq_iff (b : AffineBasis (Fin 4) ℝ E3) (I J : Finset (Fin 4)) :
    faceSet b I = faceSet b J ↔ I = J :=
  ⟨faceSet_inj b, fun h => h ▸ rfl⟩
private lemma unfold_tetrahedron (S : Finset E3) (hcard : S.card = 4)
    (hzero : (0 : E3) ∈ interior (convexHull ℝ (S : Set E3))) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3)) := by
  obtain ⟨b, hrange⟩ := exists_tetraBasis S hcard hzero
  have hP_eq : convexHull ℝ (S : Set E3) = faceSet b Finset.univ := by
    rw [← hrange, faceSet_univ_eq]
  rw [hP_eq]
  let P : Set E3 := faceSet b Finset.univ
  -- Uncut edges: the 3 edges of the base triangle facet b 3
  let E₀ : Set E3 := faceSet b {1, 2}
  let E₁ : Set E3 := faceSet b {0, 2}
  let E₂ : Set E3 := faceSet b {0, 1}
  let U : Set (Set E3) := {E₀, E₁, E₂}
  -- 2D placement of base vertices A₀, A₁, A₂ and unfolded apexes B₀, B₁, B₂
  let A₀ : E2 := !₂[0, 0]
  let A₁ : E2 := !₂[‖b 1 - b 0‖, 0]
  have hdA10 : dist A₁ A₀ = dist (b 1) (b 0) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖A₁ - A₀‖ ^ 2 = ‖b 1 - b 0‖ ^ 2 := by
      rw [e2_norm_sq]
      simp [A₀, A₁]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let A₂ : E2 := placePt (b 0) (b 1) (b 2) A₀ A₁ 1
  have hA₂_props := placePt_props 1
    (linIndep_two_of_basis b 0 1 2 (by decide) (by decide) (by decide)) hdA10 (by norm_num)
  have hdA20 : dist A₂ A₀ = dist (b 2) (b 0) := hA₂_props.1
  have hdA21 : dist A₂ A₁ = dist (b 2) (b 1) := hA₂_props.2.1
  have hdetA_pos : 0 < det2 (A₁ - A₀) (A₂ - A₀) := hA₂_props.2.2.1 (by norm_num)
  let B₂ : E2 := placePt (b 0) (b 1) (b 3) A₀ A₁ (-1)
  have hB₂_props := placePt_props (-1)
    (linIndep_two_of_basis b 0 1 3 (by decide) (by decide) (by decide)) hdA10 (by norm_num)
  have hdB20 : dist B₂ A₀ = dist (b 3) (b 0) := hB₂_props.1
  have hdB21 : dist B₂ A₁ = dist (b 3) (b 1) := hB₂_props.2.1
  have hdetB₂_neg : det2 (A₁ - A₀) (B₂ - A₀) < 0 := hB₂_props.2.2.2 (by norm_num)
  let B₀ : E2 := placePt (b 1) (b 2) (b 3) A₁ A₂ (-1)
  have hB₀_props := placePt_props (-1)
    (linIndep_two_of_basis b 1 2 3 (by decide) (by decide) (by decide)) hdA21 (by norm_num)
  have hdB01 : dist B₀ A₁ = dist (b 3) (b 1) := hB₀_props.1
  have hdB02 : dist B₀ A₂ = dist (b 3) (b 2) := hB₀_props.2.1
  have hdetB₀_neg : det2 (A₂ - A₁) (B₀ - A₁) < 0 := hB₀_props.2.2.2 (by norm_num)
  have hdA02 : dist A₀ A₂ = dist (b 0) (b 2) := by rw [dist_comm A₀ A₂, dist_comm (b 0) (b 2)]; exact hdA20
  let B₁ : E2 := placePt (b 2) (b 0) (b 3) A₂ A₀ (-1)
  have hB₁_props := placePt_props (-1)
    (linIndep_two_of_basis b 2 0 3 (by decide) (by decide) (by decide)) hdA02 (by norm_num)
  have hdB12 : dist B₁ A₂ = dist (b 3) (b 2) := hB₁_props.1
  have hdB10 : dist B₁ A₀ = dist (b 3) (b 0) := hB₁_props.2.1
  have hdetB₁_neg : det2 (A₀ - A₂) (B₁ - A₂) < 0 := hB₁_props.2.2.2 (by norm_num)
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k => by
    fin_cases k <;> decide
  -- Vertex tables and barycentric affine maps for each of the 4 facets
  let Qtab : Fin 4 → Fin 4 → E2 := fun r k =>
    match r, k with
    | 0, 0 => 0
    | 0, 1 => A₁
    | 0, 2 => A₂
    | 0, 3 => B₀
    | 1, 0 => A₀
    | 1, 1 => 0
    | 1, 2 => A₂
    | 1, 3 => B₁
    | 2, 0 => A₀
    | 2, 1 => A₁
    | 2, 2 => 0
    | 2, 3 => B₂
    | 3, 0 => A₀
    | 3, 1 => A₁
    | 3, 2 => A₂
    | 3, 3 => 0
  let φ_idx : Fin 4 → E3 → E2 := fun r x => ∑ i : Fin 4, b.coord i x • Qtab r i
  let φ : Set E3 → E3 → E2 := fun F x =>
    if F = facet b 0 then φ_idx 0 x
    else if F = facet b 1 then φ_idx 1 x
    else if F = facet b 2 then φ_idx 2 x
    else φ_idx 3 x
  have hφ_facet : ∀ (r : Fin 4) (x : E3), φ (facet b r) x = φ_idx r x := by
    intro r x
    have h01 : facet b 1 ≠ facet b 0 := fun h => absurd (facet_inj b h) (by decide)
    have h02 : facet b 2 ≠ facet b 0 := fun h => absurd (facet_inj b h) (by decide)
    have h12 : facet b 2 ≠ facet b 1 := fun h => absurd (facet_inj b h) (by decide)
    have h03 : facet b 3 ≠ facet b 0 := fun h => absurd (facet_inj b h) (by decide)
    have h13 : facet b 3 ≠ facet b 1 := fun h => absurd (facet_inj b h) (by decide)
    have h23 : facet b 3 ≠ facet b 2 := fun h => absurd (facet_inj b h) (by decide)
    fin_cases r <;> simp [φ, h01, h02, h12, h03, h13, h23]
  have hfacet_inter_mem_U : ∀ i j : Fin 4,
      facet b i ∩ facet b j ∈ U ↔ i ≠ j ∧ (i = 3 ∨ j = 3) := by
    intro i j
    dsimp only [facet, U, E₀, E₁, E₂]
    rw [faceSet_inter]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [faceSet_eq_iff b, faceSet_eq_iff b, faceSet_eq_iff b]
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨U, φ, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. U ⊆ faces P 1
    intro E hE
    rw [mem_faces_iff b 1 (by omega)]
    rcases hE with rfl | rfl | rfl
    · exact ⟨{1, 2}, by decide, rfl⟩
    · exact ⟨{0, 2}, by decide, rfl⟩
    · exact ⟨{0, 1}, by decide, rfl⟩
  · -- 2. Dual uncut-edge graph is a tree
    exact dual_star_isTree b U hfacet_inter_mem_U
  · -- 3. Each facet is unfolded isometrically
    intro F hF x hx y hy
    obtain ⟨r, rfl⟩ := (mem_faces_two_iff b F).mp hF
    rw [hφ_facet r x, hφ_facet r y]
    have hcr_x : b.coord r x = 0 :=
      ((mem_faceSet_iff b (Finset.univ.erase r) x).mp hx).2 r (Finset.notMem_erase r _)
    have hcr_y : b.coord r y = 0 :=
      ((mem_faceSet_iff b (Finset.univ.erase r) y).mp hy).2 r (Finset.notMem_erase r _)
    rcases hfin4 r with rfl | rfl | rfl | rfl
    · exact barycentric_triangle_isometry b 1 2 3 0
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Qtab 0) hdA21 hdB01 hdB02 hcr_x hcr_y
    · exact barycentric_triangle_isometry b 0 2 3 1
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Qtab 1) hdA20 hdB10 hdB12 hcr_x hcr_y
    · exact barycentric_triangle_isometry b 0 1 3 2
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Qtab 2) hdA10 hdB20 hdB21 hcr_x hcr_y
    · exact barycentric_triangle_isometry b 0 1 2 3
        hfin4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Qtab 3) hdA10 hdA20 hdA21 hcr_x hcr_y
  · -- 4. Facets sharing an uncut edge agree along it
    intro F hF G hG hFG x hx
    obtain ⟨i, rfl⟩ := (mem_faces_two_iff b F).mp hF
    obtain ⟨j, rfl⟩ := (mem_faces_two_iff b G).mp hG
    rw [hφ_facet i x, hφ_facet j x]
    have hci : b.coord i x = 0 :=
      ((mem_faceSet_iff b (Finset.univ.erase i) x).mp hx.1).2 i (Finset.notMem_erase i _)
    have hcj : b.coord j x = 0 :=
      ((mem_faceSet_iff b (Finset.univ.erase j) x).mp hx.2).2 j (Finset.notMem_erase j _)
    have hijU := (hfacet_inter_mem_U i j).mp hFG
    dsimp only [φ_idx]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; revert hijU; decide)
      | (dsimp only [Qtab]; rw [hci, hcj]; simp only [zero_smul, zero_add, add_zero])
  · -- 5. Pairwise disjointness of unfolded relative interiors
    intro F hF G hG hFG
    obtain ⟨i, rfl⟩ := (mem_faces_two_iff b F).mp hF
    obtain ⟨j, rfl⟩ := (mem_faces_two_iff b G).mp hG
    have hij : i ≠ j := fun h => hFG (congrArg (facet b) h)
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq_img_rev⟩
    have heq_img : φ_idx i x = φ_idx j y := by
      have h := heq_img_rev.symm
      rwa [hφ_facet i x, hφ_facet j y] at h
    have hx_int := intrinsicInterior_facet_subset b i hx
    have hy_int := intrinsicInterior_facet_subset b j hy
    -- Helper formulas expanding φ_idx r z around a chosen base vertex
    have hsum1_x := b.sum_coord_apply_eq_one x
    have hsum1_y := b.sum_coord_apply_eq_one y
    rw [Fin.sum_univ_four] at hsum1_x hsum1_y
    have hexp : ∀ r z, φ_idx r z =
        b.coord 0 z • Qtab r 0 + b.coord 1 z • Qtab r 1 +
        b.coord 2 z • Qtab r 2 + b.coord 3 z • Qtab r 3 := by
      intro r z
      dsimp only [φ_idx]
      rw [Fin.sum_univ_four]
    -- Opposite-side inequalities for all cyclic base edges
    have hdetA_12 : 0 < det2 (A₂ - A₁) (A₀ - A₁) := by
      rw [det2_cyclic_one]; exact hdetA_pos
    have hdetA_20 : 0 < det2 (A₀ - A₂) (A₁ - A₂) := by
      rw [det2_cyclic_two]; exact hdetA_pos
    have hopp_base2 : det2 (A₁ - A₀) (A₂ - A₀) * det2 (A₁ - A₀) (B₂ - A₀) < 0 :=
      mul_neg_of_pos_of_neg hdetA_pos hdetB₂_neg
    have hopp_base0 : det2 (A₂ - A₁) (A₀ - A₁) * det2 (A₂ - A₁) (B₀ - A₁) < 0 :=
      mul_neg_of_pos_of_neg hdetA_12 hdetB₀_neg
    have hopp_base1 : det2 (A₀ - A₂) (A₁ - A₂) * det2 (A₀ - A₂) (B₁ - A₂) < 0 :=
      mul_neg_of_pos_of_neg hdetA_20 hdetB₁_neg
    have hopp_rev02 : det2 (A₂ - A₀) (A₁ - A₀) * det2 (A₂ - A₀) (B₁ - A₀) < 0 := by
      have h1 : det2 (A₂ - A₀) (A₁ - A₀) = -det2 (A₁ - A₀) (A₂ - A₀) := det2_antisymm _ _
      have h2 : det2 (A₂ - A₀) (B₁ - A₀) = -det2 (A₀ - A₂) (B₁ - A₂) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [h1, h2]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdetA_pos) (neg_pos.mpr hdetB₁_neg)
    have hopp_rev10 : det2 (A₀ - A₁) (A₂ - A₁) * det2 (A₀ - A₁) (B₂ - A₁) < 0 := by
      have h1 : det2 (A₀ - A₁) (A₂ - A₁) = -det2 (A₂ - A₁) (A₀ - A₁) := det2_antisymm _ _
      have h2 : det2 (A₀ - A₁) (B₂ - A₁) = -det2 (A₁ - A₀) (B₂ - A₀) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [h1, h2]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdetA_12) (neg_pos.mpr hdetB₂_neg)
    have hopp_rev21 : det2 (A₁ - A₂) (A₀ - A₂) * det2 (A₁ - A₂) (B₀ - A₂) < 0 := by
      have h1 : det2 (A₁ - A₂) (A₀ - A₂) = -det2 (A₀ - A₂) (A₁ - A₂) := det2_antisymm _ _
      have h2 : det2 (A₁ - A₂) (B₀ - A₂) = -det2 (A₂ - A₁) (B₀ - A₁) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [h1, h2]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdetA_20) (neg_pos.mpr hdetB₀_neg)
    -- Helper rewriting a 3-point barycentric combination a₀•P₀ + a₁•P₁ + a₂•P₂ (with a₀+a₁+a₂=1)
    have haff3 : ∀ {a₀ a₁ a₂ : ℝ} (h1 : a₀ + a₁ + a₂ = 1) (P₀ P₁ P₂ : E2),
        a₀ • P₀ + a₁ • P₁ + a₂ • P₂ = P₀ + a₁ • (P₁ - P₀) + a₂ • (P₂ - P₀) := by
      intro a₀ a₁ a₂ h1 P₀ P₁ P₂
      have ha₀ : a₀ = 1 - a₁ - a₂ := by linarith
      rw [ha₀, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
      abel
    -- Check all 12 off-diagonal pairs (i, j) ∈ Fin 4 × Fin 4
    rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl
    · exact hij rfl
    · -- (0, 1): apex A₂ (q₀ = b 2, q₁ = b 0, q₂ = b 1, q₃ = b 3; R₂ = B₁, R₁ = B₀)
      have h1 : φ_idx 0 x = A₂ + b.coord 1 x • (A₁ - A₂) + b.coord 3 x • (B₀ - A₂) := by
        rw [hexp 0 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        have hs : b.coord 2 x + b.coord 1 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        rw [← haff3 hs A₂ A₁ B₀]; abel
      have h2 : φ_idx 1 y = A₂ + b.coord 0 y • (A₀ - A₂) + b.coord 3 y • (B₁ - A₂) := by
        rw [hexp 1 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 2 y + b.coord 0 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        rw [← haff3 hs A₂ A₀ B₁]; abel
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA02 (by rw [dist_comm A₁ A₂, dist_comm (b 1) (b 2)]; exact hdA21) hdA10
        hdB12 hdB10 hdB02 hdB01 hopp_base1 hopp_rev21
        (hy_int.2 0 (by decide)) (hy_int.2 3 (by decide))
        (hx_int.2 1 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · -- (0, 2): apex A₁ (q₀ = b 1, q₁ = b 2, q₂ = b 0, q₃ = b 3; R₂ = B₀, R₁ = B₂)
      have h1 : φ_idx 0 x = A₁ + b.coord 2 x • (A₂ - A₁) + b.coord 3 x • (B₀ - A₁) := by
        rw [hexp 0 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        have hs : b.coord 1 x + b.coord 2 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        exact haff3 hs A₁ A₂ B₀
      have h2 : φ_idx 2 y = A₁ + b.coord 0 y • (A₀ - A₁) + b.coord 3 y • (B₂ - A₁) := by
        rw [hexp 2 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 1 y + b.coord 0 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        rw [← haff3 hs A₁ A₀ B₂]; abel
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA21 (by rw [dist_comm A₀ A₁, dist_comm (b 0) (b 1)]; exact hdA10) hdA02
        hdB01 hdB02 hdB21 hdB20 hopp_base0 hopp_rev10
        (hx_int.2 2 (by decide)) (hx_int.2 3 (by decide))
        (hy_int.2 0 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · -- (0, 3): base-lateral across A₁ A₂
      have h1 : φ_idx 0 x = A₁ + b.coord 2 x • (A₂ - A₁) + b.coord 3 x • (B₀ - A₁) := by
        rw [hexp 0 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        have hs : b.coord 1 x + b.coord 2 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        exact haff3 hs A₁ A₂ B₀
      have h2 : φ_idx 3 y = A₁ + b.coord 2 y • (A₂ - A₁) + b.coord 0 y • (A₀ - A₁) := by
        rw [hexp 3 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 1 y + b.coord 2 y + b.coord 0 y = 1 := by linarith [hy_int.1]
        rw [← haff3 hs A₁ A₂ A₀]; abel
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base0 (hy_int.2 0 (by decide)) (hx_int.2 3 (by decide))
        heq_img.symm
    · -- (1, 0): symmetric to (0, 1) at apex A₂
      have h1 : φ_idx 1 x = A₂ + b.coord 0 x • (A₀ - A₂) + b.coord 3 x • (B₁ - A₂) := by
        rw [hexp 1 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 2 x + b.coord 0 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        rw [← haff3 hs A₂ A₀ B₁]; abel
      have h2 : φ_idx 0 y = A₂ + b.coord 1 y • (A₁ - A₂) + b.coord 3 y • (B₀ - A₂) := by
        rw [hexp 0 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        have hs : b.coord 2 y + b.coord 1 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        rw [← haff3 hs A₂ A₁ B₀]; abel
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA02 (by rw [dist_comm A₁ A₂, dist_comm (b 1) (b 2)]; exact hdA21) hdA10
        hdB12 hdB10 hdB02 hdB01 hopp_base1 hopp_rev21
        (hx_int.2 0 (by decide)) (hx_int.2 3 (by decide))
        (hy_int.2 1 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · exact hij rfl
    · -- (1, 2): apex A₀ (q₀ = b 0, q₁ = b 1, q₂ = b 2, q₃ = b 3; R₂ = B₂, R₁ = B₁)
      have h1 : φ_idx 1 x = A₀ + b.coord 2 x • (A₂ - A₀) + b.coord 3 x • (B₁ - A₀) := by
        rw [hexp 1 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 0 x + b.coord 2 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        exact haff3 hs A₀ A₂ B₁
      have h2 : φ_idx 2 y = A₀ + b.coord 1 y • (A₁ - A₀) + b.coord 3 y • (B₂ - A₀) := by
        rw [hexp 2 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 0 y + b.coord 1 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        exact haff3 hs A₀ A₁ B₂
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA10 hdA20 hdA21 hdB20 hdB21 hdB10 hdB12 hopp_base2 hopp_rev02
        (hy_int.2 1 (by decide)) (hy_int.2 3 (by decide))
        (hx_int.2 2 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · -- (1, 3): base-lateral across A₂ A₀
      have h1 : φ_idx 1 x = A₂ + b.coord 0 x • (A₀ - A₂) + b.coord 3 x • (B₁ - A₂) := by
        rw [hexp 1 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 2 x + b.coord 0 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        rw [← haff3 hs A₂ A₀ B₁]; abel
      have h2 : φ_idx 3 y = A₂ + b.coord 0 y • (A₀ - A₂) + b.coord 1 y • (A₁ - A₂) := by
        rw [hexp 3 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 2 y + b.coord 0 y + b.coord 1 y = 1 := by linarith [hy_int.1]
        rw [← haff3 hs A₂ A₀ A₁]; abel
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base1 (hy_int.2 1 (by decide)) (hx_int.2 3 (by decide))
        heq_img.symm
    · -- (2, 0): symmetric to (0, 2) at apex A₁
      have h1 : φ_idx 2 x = A₁ + b.coord 0 x • (A₀ - A₁) + b.coord 3 x • (B₂ - A₁) := by
        rw [hexp 2 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 1 x + b.coord 0 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        rw [← haff3 hs A₁ A₀ B₂]; abel
      have h2 : φ_idx 0 y = A₁ + b.coord 2 y • (A₂ - A₁) + b.coord 3 y • (B₀ - A₁) := by
        rw [hexp 0 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        have hs : b.coord 1 y + b.coord 2 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        exact haff3 hs A₁ A₂ B₀
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA21 (by rw [dist_comm A₀ A₁, dist_comm (b 0) (b 1)]; exact hdA10) hdA02
        hdB01 hdB02 hdB21 hdB20 hopp_base0 hopp_rev10
        (hy_int.2 2 (by decide)) (hy_int.2 3 (by decide))
        (hx_int.2 0 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · -- (2, 1): symmetric to (1, 2) at apex A₀
      have h1 : φ_idx 2 x = A₀ + b.coord 1 x • (A₁ - A₀) + b.coord 3 x • (B₂ - A₀) := by
        rw [hexp 2 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 0 x + b.coord 1 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        exact haff3 hs A₀ A₁ B₂
      have h2 : φ_idx 1 y = A₀ + b.coord 2 y • (A₂ - A₀) + b.coord 3 y • (B₁ - A₀) := by
        rw [hexp 1 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 0 y + b.coord 2 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        exact haff3 hs A₀ A₂ B₁
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA10 hdA20 hdA21 hdB20 hdB21 hdB10 hdB12 hopp_base2 hopp_rev02
        (hx_int.2 1 (by decide)) (hx_int.2 3 (by decide))
        (hy_int.2 2 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · exact hij rfl
    · -- (2, 3): base-lateral across A₀ A₁
      have h1 : φ_idx 2 x = A₀ + b.coord 1 x • (A₁ - A₀) + b.coord 3 x • (B₂ - A₀) := by
        rw [hexp 2 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 0 x + b.coord 1 x + b.coord 3 x = 1 := by linarith [hx_int.1]
        exact haff3 hs A₀ A₁ B₂
      have h2 : φ_idx 3 y = A₀ + b.coord 1 y • (A₁ - A₀) + b.coord 2 y • (A₂ - A₀) := by
        rw [hexp 3 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 0 y + b.coord 1 y + b.coord 2 y = 1 := by linarith [hy_int.1]
        exact haff3 hs A₀ A₁ A₂
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base2 (hy_int.2 2 (by decide)) (hx_int.2 3 (by decide))
        heq_img.symm
    · -- (3, 0): base-lateral across A₁ A₂
      have h1 : φ_idx 3 x = A₁ + b.coord 2 x • (A₂ - A₁) + b.coord 0 x • (A₀ - A₁) := by
        rw [hexp 3 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 1 x + b.coord 2 x + b.coord 0 x = 1 := by linarith [hx_int.1]
        rw [← haff3 hs A₁ A₂ A₀]; abel
      have h2 : φ_idx 0 y = A₁ + b.coord 2 y • (A₂ - A₁) + b.coord 3 y • (B₀ - A₁) := by
        rw [hexp 0 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        have hs : b.coord 1 y + b.coord 2 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        exact haff3 hs A₁ A₂ B₀
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base0 (hx_int.2 0 (by decide)) (hy_int.2 3 (by decide))
        heq_img
    · -- (3, 1): base-lateral across A₂ A₀
      have h1 : φ_idx 3 x = A₂ + b.coord 0 x • (A₀ - A₂) + b.coord 1 x • (A₁ - A₂) := by
        rw [hexp 3 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 2 x + b.coord 0 x + b.coord 1 x = 1 := by linarith [hx_int.1]
        rw [← haff3 hs A₂ A₀ A₁]; abel
      have h2 : φ_idx 1 y = A₂ + b.coord 0 y • (A₀ - A₂) + b.coord 3 y • (B₁ - A₂) := by
        rw [hexp 1 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 2 y + b.coord 0 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        rw [← haff3 hs A₂ A₀ B₁]; abel
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base1 (hx_int.2 1 (by decide)) (hy_int.2 3 (by decide))
        heq_img
    · -- (3, 2): base-lateral across A₀ A₁
      have h1 : φ_idx 3 x = A₀ + b.coord 1 x • (A₁ - A₀) + b.coord 2 x • (A₂ - A₀) := by
        rw [hexp 3 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by linarith [hx_int.1]
        exact haff3 hs A₀ A₁ A₂
      have h2 : φ_idx 2 y = A₀ + b.coord 1 y • (A₁ - A₀) + b.coord 3 y • (B₂ - A₀) := by
        rw [hexp 2 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        have hs : b.coord 0 y + b.coord 1 y + b.coord 3 y = 1 := by linarith [hy_int.1]
        exact haff3 hs A₀ A₁ B₂
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base2 (hx_int.2 2 (by decide)) (hy_int.2 3 (by decide))
        heq_img
    · exact hij rfl

end Proof

theorem OMA.solution :
    OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1.H1 := by
  intro S hcard hzero _
  exact unfold_tetrahedron S hcard hzero
