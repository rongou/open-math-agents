import OMAReductions.R_Erdos101_erdos_101_R39

/-!
# Proof of Erdos101.erdos_101.R39.H1

Chasles's projective invariance of the four-point cross-ratio under central
perspectivity and canonical ordered cross-ratio invariant `1 < χ L` governing
all external ray-area products.
-/

open EuclideanGeometry
open scoped Classical Finset BigOperators

private noncomputable def det2 (a b : ℝ²) : ℝ :=
  a 0 * b 1 - a 1 * b 0

private lemma det2_lineMap (o u v : ℝ²) (r s : ℝ) :
    ((AffineMap.lineMap u v r) 0 - o 0) * ((AffineMap.lineMap u v s) 1 - o 1) -
    ((AffineMap.lineMap u v r) 1 - o 1) * ((AffineMap.lineMap u v s) 0 - o 0) =
    (s - r) * ((u 0 - o 0) * (v 1 - u 1) - (u 1 - o 1) * (v 0 - u 0)) := by
  have hr0 : (AffineMap.lineMap u v r) 0 = u 0 + r * (v 0 - u 0) := by
    simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring
  have hr1 : (AffineMap.lineMap u v r) 1 = u 1 + r * (v 1 - u 1) := by
    simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring
  have hs0 : (AffineMap.lineMap u v s) 0 = u 0 + s * (v 0 - u 0) := by
    simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring
  have hs1 : (AffineMap.lineMap u v s) 1 = u 1 + s * (v 1 - u 1) := by
    simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; ring
  rw [hr0, hr1, hs0, hs1]
  ring

private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma det2_base_ne_zero {o u v : ℝ²} (huv : u ≠ v) (ho : o ∉ line[ℝ, u, v]) :
    (u 0 - o 0) * (v 1 - u 1) - (u 1 - o 1) * (v 0 - u 0) ≠ 0 := by
  intro hdet
  apply ho
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  by_cases h0 : v 0 - u 0 ≠ 0
  · refine ⟨(o 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h0]; ring
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h0]; linarith
  · push Not at h0
    have h1 : v 1 - u 1 ≠ 0 := by
      intro h10
      exact huv (r2_ext (by linarith) (by linarith))
    refine ⟨(o 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have h0eq : v 0 = u 0 := by linarith
      rw [h0eq] at hdet ⊢
      have : u 0 - o 0 = 0 := by
        have hmul : (u 0 - o 0) * (v 1 - u 1) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_right h1
      linarith
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h1]; ring

private lemma ray_scale {o p q : ℝ²} (hqo : q ≠ o) (hq : q ∈ line[ℝ, o, p]) :
    ∃ t : ℝ, t ≠ 0 ∧ q 0 - o 0 = t * (p 0 - o 0) ∧ q 1 - o 1 = t * (p 1 - o 1) := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have ht : t ≠ 0 := by
    intro ht0
    apply hqo
    rw [ht0, AffineMap.lineMap_apply_zero]
  refine ⟨t, ht, ?_, ?_⟩
  · simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  · simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R39.H1 := by
  constructor
  · -- Part 1: Chasles projective cross-ratio invariance.
    intro o u v u' v' p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃
      huv huv' ho ho' hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 hq0o hq1o hq2o hq3o
      hm0 hm1 hm2 hm3
    obtain ⟨t0, ht0, h0x, h0y⟩ := ray_scale hq0o hm0
    obtain ⟨t1, ht1, h1x, h1y⟩ := ray_scale hq1o hm1
    obtain ⟨t2, ht2, h2x, h2y⟩ := ray_scale hq2o hm2
    obtain ⟨t3, ht3, h3x, h3y⟩ := ray_scale hq3o hm3
    obtain ⟨D, hDeq⟩ : ∃ D : ℝ, D = (u 0 - o 0) * (v 1 - u 1) - (u 1 - o 1) * (v 0 - u 0) := ⟨_, rfl⟩
    obtain ⟨D', hD'eq⟩ : ∃ D' : ℝ, D' = (u' 0 - o 0) * (v' 1 - u' 1) - (u' 1 - o 1) * (v' 0 - u' 0) := ⟨_, rfl⟩
    have hD : D ≠ 0 := hDeq ▸ det2_base_ne_zero huv ho
    have hD' : D' ≠ 0 := hD'eq ▸ det2_base_ne_zero huv' ho'
    have h20 : (s₀ - s₂) * D' = t2 * t0 * ((r₀ - r₂) * D) := by
      have hL : (q₂ 0 - o 0) * (q₀ 1 - o 1) - (q₂ 1 - o 1) * (q₀ 0 - o 0) = (s₀ - s₂) * D' := by
        rw [hq2, hq0, hD'eq]; exact det2_lineMap o u' v' s₂ s₀
      have hR : (p₂ 0 - o 0) * (p₀ 1 - o 1) - (p₂ 1 - o 1) * (p₀ 0 - o 0) = (r₀ - r₂) * D := by
        rw [hp2, hp0, hDeq]; exact det2_lineMap o u v r₂ r₀
      rw [← hL, ← hR, h2x, h2y, h0x, h0y]; ring
    have h31 : (s₁ - s₃) * D' = t3 * t1 * ((r₁ - r₃) * D) := by
      have hL : (q₃ 0 - o 0) * (q₁ 1 - o 1) - (q₃ 1 - o 1) * (q₁ 0 - o 0) = (s₁ - s₃) * D' := by
        rw [hq3, hq1, hD'eq]; exact det2_lineMap o u' v' s₃ s₁
      have hR : (p₃ 0 - o 0) * (p₁ 1 - o 1) - (p₃ 1 - o 1) * (p₁ 0 - o 0) = (r₁ - r₃) * D := by
        rw [hp3, hp1, hDeq]; exact det2_lineMap o u v r₃ r₁
      rw [← hL, ← hR, h3x, h3y, h1x, h1y]; ring
    have h21 : (s₁ - s₂) * D' = t2 * t1 * ((r₁ - r₂) * D) := by
      have hL : (q₂ 0 - o 0) * (q₁ 1 - o 1) - (q₂ 1 - o 1) * (q₁ 0 - o 0) = (s₁ - s₂) * D' := by
        rw [hq2, hq1, hD'eq]; exact det2_lineMap o u' v' s₂ s₁
      have hR : (p₂ 0 - o 0) * (p₁ 1 - o 1) - (p₂ 1 - o 1) * (p₁ 0 - o 0) = (r₁ - r₂) * D := by
        rw [hp2, hp1, hDeq]; exact det2_lineMap o u v r₂ r₁
      rw [← hL, ← hR, h2x, h2y, h1x, h1y]; ring
    have h30 : (s₀ - s₃) * D' = t3 * t0 * ((r₀ - r₃) * D) := by
      have hL : (q₃ 0 - o 0) * (q₀ 1 - o 1) - (q₃ 1 - o 1) * (q₀ 0 - o 0) = (s₀ - s₃) * D' := by
        rw [hq3, hq0, hD'eq]; exact det2_lineMap o u' v' s₃ s₀
      have hR : (p₃ 0 - o 0) * (p₀ 1 - o 1) - (p₃ 1 - o 1) * (p₀ 0 - o 0) = (r₀ - r₃) * D := by
        rw [hp3, hp0, hDeq]; exact det2_lineMap o u v r₃ r₀
      rw [← hL, ← hR, h3x, h3y, h0x, h0y]; ring
    have hA : ((s₀ - s₂) * (s₁ - s₃)) * D' ^ 2 =
        (t0 * t1 * t2 * t3) * ((r₀ - r₂) * (r₁ - r₃)) * D ^ 2 := by
      have := congrArg₂ (· * ·) h20 h31
      linear_combination this
    have hB : ((s₁ - s₂) * (s₀ - s₃)) * D' ^ 2 =
        (t0 * t1 * t2 * t3) * ((r₁ - r₂) * (r₀ - r₃)) * D ^ 2 := by
      have := congrArg₂ (· * ·) h21 h30
      linear_combination this
    have hprod_ne : t0 * t1 * t2 * t3 * D ^ 2 * D' ^ 2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht0 ht1) ht2) ht3)
        (pow_ne_zero 2 hD)) (pow_ne_zero 2 hD')
    apply mul_left_cancel₀ hprod_ne
    linear_combination
      ((r₂ - r₀) * (r₃ - r₁)) * D ^ 2 * (t0 * t1 * t2 * t3) * hB -
      ((r₂ - r₁) * (r₃ - r₀)) * D ^ 2 * (t0 * t1 * t2 * t3) * hA
  · -- Part 2: Canonical ordered 4-point decomposition and ray-area cross-ratio χ L > 1.
    intro S B hB
    have hex_line : ∀ L ∈ B, ∃ t : ℝ² × ℝ² × ℝ² × ℝ² × ℝ,
        let a0 := t.1; let a1 := t.2.1; let a2 := t.2.2.1; let a3 := t.2.2.2.1; let χL := t.2.2.2.2
        S.filter (fun p => p ∈ L) = {a0, a1, a2, a3} ∧ 1 < χL ∧
        ∀ o : ℝ², o ∉ L →
          ((a2 0 - o 0) * (a1 1 - o 1) - (a2 1 - o 1) * (a1 0 - o 0)) *
            ((a3 0 - o 0) * (a0 1 - o 1) - (a3 1 - o 1) * (a0 0 - o 0)) ≠ 0 ∧
          ((a2 0 - o 0) * (a0 1 - o 1) - (a2 1 - o 1) * (a0 0 - o 0)) *
            ((a3 0 - o 0) * (a1 1 - o 1) - (a3 1 - o 1) * (a1 0 - o 0)) =
          χL * (((a2 0 - o 0) * (a1 1 - o 1) - (a2 1 - o 1) * (a1 0 - o 0)) *
            ((a3 0 - o 0) * (a0 1 - o 1) - (a3 1 - o 1) * (a0 0 - o 0))) := by
      intro L hL
      have hL4 := hB L hL
      rcases hL4 with ⟨⟨u, _, v, _, huv, rfl⟩, hnc⟩
      let FL := S.filter (fun p => p ∈ line[ℝ, u, v])
      have hFL_card : FL.card = 4 := by
        have hset : ((line[ℝ, u, v] : Set ℝ²) ∩ (S : Set ℝ²)) = (FL : Set ℝ²) := by
          ext p; simp [FL, Set.mem_inter_iff, and_comm]
        rw [hset, Set.ncard_coe_finset] at hnc
        exact hnc
      have hparam : ∀ p ∈ FL, ∃ r : ℝ, AffineMap.lineMap u v r = p := fun p hp =>
        mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hp).2
      let param : ℝ² → ℝ := fun p =>
        if h : p ∈ FL then Classical.choose (hparam p h) else 0
      have hparam_eq : ∀ p ∈ FL, AffineMap.lineMap u v (param p) = p := fun p hp => by
        dsimp only [param]; rw [dif_pos hp]; exact Classical.choose_spec (hparam p hp)
      have hparam_inj : Set.InjOn param (FL : Set ℝ²) := by
        intro p hp q hq heq
        rw [← hparam_eq p hp, ← hparam_eq q hq, heq]
      let R : Finset ℝ := FL.image param
      have hR_card : R.card = 4 := by
        rw [Finset.card_image_of_injOn hparam_inj, hFL_card]
      let emb : Fin 4 ↪o ℝ := R.orderEmbOfFin hR_card
      let r0 := emb 0; let r1 := emb 1; let r2 := emb 2; let r3 := emb 3
      have hr01 : r0 < r1 := emb.strictMono (by decide)
      have hr12 : r1 < r2 := emb.strictMono (by decide)
      have hr23 : r2 < r3 := emb.strictMono (by decide)
      let a0 := AffineMap.lineMap u v r0
      let a1 := AffineMap.lineMap u v r1
      let a2 := AffineMap.lineMap u v r2
      let a3 := AffineMap.lineMap u v r3
      have hFL_eq : FL = {a0, a1, a2, a3} := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hp
          have hmemR : param p ∈ R := Finset.mem_image.mpr ⟨p, hp, rfl⟩
          have hrange : Set.range emb = (R : Set ℝ) := Finset.range_orderEmbOfFin R hR_card
          obtain ⟨i, hi⟩ : ∃ i : Fin 4, emb i = param p := by
            rw [← Set.mem_range, hrange]; exact hmemR
          have hpeq : p = AffineMap.lineMap u v (emb i) := by rw [hi, hparam_eq p hp]
          fin_cases i
          · left; exact hpeq
          · right; left; exact hpeq
          · right; right; left; exact hpeq
          · right; right; right; exact hpeq
        · have hmem_of_k : ∀ k : Fin 4, AffineMap.lineMap u v (emb k) ∈ FL := by
            intro k
            have hk : emb k ∈ R := Finset.orderEmbOfFin_mem R hR_card k
            rcases Finset.mem_image.mp hk with ⟨q, hq, hqeq⟩
            rw [← hqeq, hparam_eq q hq]
            exact hq
          rintro (rfl | rfl | rfl | rfl)
          · exact hmem_of_k 0
          · exact hmem_of_k 1
          · exact hmem_of_k 2
          · exact hmem_of_k 3
      let χL : ℝ := ((r2 - r0) * (r3 - r1)) / ((r2 - r1) * (r3 - r0))
      have hden_pos : 0 < (r2 - r1) * (r3 - r0) := mul_pos (by linarith) (by linarith)
      have hχ_gt1 : 1 < χL := by
        dsimp only [χL]
        rw [one_lt_div hden_pos]
        have hdiff : (r2 - r0) * (r3 - r1) - (r2 - r1) * (r3 - r0) = (r1 - r0) * (r3 - r2) := by ring
        have hpos : 0 < (r1 - r0) * (r3 - r2) := mul_pos (by linarith) (by linarith)
        linarith
      refine ⟨(a0, a1, a2, a3, χL), hFL_eq, hχ_gt1, fun o ho => ?_⟩
      obtain ⟨D, hDeq⟩ : ∃ D : ℝ, D = (u 0 - o 0) * (v 1 - u 1) - (u 1 - o 1) * (v 0 - u 0) := ⟨_, rfl⟩
      have hD : D ≠ 0 := hDeq ▸ det2_base_ne_zero huv ho
      have h21 : (a2 0 - o 0) * (a1 1 - o 1) - (a2 1 - o 1) * (a1 0 - o 0) = (r1 - r2) * D := by
        rw [hDeq]; exact det2_lineMap o u v r2 r1
      have h30 : (a3 0 - o 0) * (a0 1 - o 1) - (a3 1 - o 1) * (a0 0 - o 0) = (r0 - r3) * D := by
        rw [hDeq]; exact det2_lineMap o u v r3 r0
      have h20 : (a2 0 - o 0) * (a0 1 - o 1) - (a2 1 - o 1) * (a0 0 - o 0) = (r0 - r2) * D := by
        rw [hDeq]; exact det2_lineMap o u v r2 r0
      have h31 : (a3 0 - o 0) * (a1 1 - o 1) - (a3 1 - o 1) * (a1 0 - o 0) = (r1 - r3) * D := by
        rw [hDeq]; exact det2_lineMap o u v r3 r1
      rw [h21, h30, h20, h31]
      refine ⟨mul_ne_zero (mul_ne_zero (by linarith) hD) (mul_ne_zero (by linarith) hD), ?_⟩
      have hden_ne : (r2 - r1) * (r3 - r0) ≠ 0 := ne_of_gt hden_pos
      have hL_eq : (r0 - r2) * D * ((r1 - r3) * D) = ((r2 - r0) * (r3 - r1)) * D ^ 2 := by ring
      have hR_eq : (r1 - r2) * D * ((r0 - r3) * D) = ((r2 - r1) * (r3 - r0)) * D ^ 2 := by ring
      rw [hL_eq, hR_eq]
      dsimp only [χL]
      rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]
    let pick : AffineSubspace ℝ ℝ² → ℝ² × ℝ² × ℝ² × ℝ² × ℝ := fun L =>
      if h : L ∈ B then Classical.choose (hex_line L h) else (0, 0, 0, 0, 2)
    refine ⟨fun L => (pick L).1, fun L => (pick L).2.1, fun L => (pick L).2.2.1,
      fun L => (pick L).2.2.2.1, fun L => (pick L).2.2.2.2, fun L hL => ?_⟩
    dsimp only [pick]
    rw [dif_pos hL]
    exact Classical.choose_spec (hex_line L hL)
