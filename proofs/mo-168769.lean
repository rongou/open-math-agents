import OMAStatements.S_mo_168769

open OMA.S_mo_168769
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_168769

/-! ### Part 1: Grid gluing on the unit square -/

def gridCell (N : ℕ) (a b : Fin N) : Set (ℝ × ℝ) :=
  Set.Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N) ×ˢ Set.Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N)

noncomputable def gridVertex (N : ℕ) (i j : ℕ) : ℝ × ℝ :=
  ((i : ℝ) / N, (j : ℝ) / N)

lemma isClosed_gridCell (N : ℕ) (a b : Fin N) : IsClosed (gridCell N a b) :=
  isClosed_Icc.prod isClosed_Icc

lemma convex_gridCell (N : ℕ) (a b : Fin N) : Convex ℝ (gridCell N a b) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

lemma isPreconnected_gridCell_inter (N : ℕ) (a b a' b' : Fin N) :
    IsPreconnected (gridCell N a b ∩ gridCell N a' b') :=
  ((convex_gridCell N a b).inter (convex_gridCell N a' b')).isPreconnected

lemma gridVertex_mem_gridCell_self {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    gridVertex N a b ∈ gridCell N a b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩
  · exact div_le_div_of_nonneg_right (by linarith) hN'.le
  · exact div_le_div_of_nonneg_right (by linarith) hN'.le

lemma gridVertex_mem_gridCell_right {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    gridVertex N (a.1 + 1) b ∈ gridCell N a b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [gridVertex, gridCell, Set.mem_prod, Set.mem_Icc]
  push_cast
  exact ⟨⟨div_le_div_of_nonneg_right (by linarith) hN'.le, le_rfl⟩,
    ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hN'.le⟩⟩

lemma gridVertex_mem_gridCell_top {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    gridVertex N a (b.1 + 1) ∈ gridCell N a b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [gridVertex, gridCell, Set.mem_prod, Set.mem_Icc]
  push_cast
  exact ⟨⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hN'.le⟩,
    ⟨div_le_div_of_nonneg_right (by linarith) hN'.le, le_rfl⟩⟩

lemma gridVertex_mem_gridCell_top_right {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    gridVertex N (a.1 + 1) (b.1 + 1) ∈ gridCell N a b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [gridVertex, gridCell, Set.mem_prod, Set.mem_Icc]
  push_cast
  exact ⟨⟨div_le_div_of_nonneg_right (by linarith) hN'.le, le_rfl⟩,
    ⟨div_le_div_of_nonneg_right (by linarith) hN'.le, le_rfl⟩⟩

lemma unitSquare_subset_iUnion_gridCell {N : ℕ} (hN : 0 < N) :
    Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆ ⋃ ab : Fin N × Fin N, gridCell N ab.1 ab.2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1d : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∃ a : Fin N, x ∈ Set.Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N) := by
    intro x ⟨hx0, hx1⟩
    by_cases hxeq : x = 1
    · refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ?_, ?_⟩
      · rw [hxeq, div_le_one hN']
        have : (N - 1 : ℕ) ≤ N := Nat.sub_le N 1
        exact_mod_cast this
      · rw [hxeq]
        have hsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub hN, Nat.cast_one]; ring
        rw [hsub, div_self hN'.ne']
    · have hxlt : x < 1 := lt_of_le_of_ne hx1 hxeq
      set k := Nat.floor (x * N)
      have hk_lt : k < N := by
        rw [Nat.floor_lt (mul_nonneg hx0 hN'.le)]
        nlinarith
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hN']
        exact Nat.floor_le (mul_nonneg hx0 hN'.le)
      · rw [le_div_iff₀ hN']
        exact (Nat.lt_floor_add_one (x * N)).le
  intro p ⟨hp1, hp2⟩
  obtain ⟨a, ha⟩ := h1d p.1 hp1
  obtain ⟨b, hb⟩ := h1d p.2 hp2
  exact Set.mem_iUnion.mpr ⟨(a, b), ⟨ha, hb⟩⟩

lemma gridCell_subset_ball {N : ℕ} (hN : 0 < N) (a b : Fin N) {r : ℝ} (hr : 1 / (N : ℝ) < r) :
    gridCell N a b ⊆ Metric.ball (gridVertex N a b) r := by
  intro p ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : |p.1 - (a : ℝ) / N| ≤ 1 / (N : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [add_div (a : ℝ) 1 (N : ℝ)]
  have h2 : |p.2 - (b : ℝ) / N| ≤ 1 / (N : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [add_div (b : ℝ) 1 (N : ℝ)]
  exact ⟨lt_of_le_of_lt h1 hr, lt_of_le_of_lt h2 hr⟩

lemma gridCell_inter_nat_dist {N : ℕ} (hN : 0 < N) {a b a' b' : Fin N} {p : ℝ × ℝ}
    (hp1 : p ∈ gridCell N a b) (hp2 : p ∈ gridCell N a' b') :
    (a.1 ≤ a'.1 + 1 ∧ a'.1 ≤ a.1 + 1) ∧ (b.1 ≤ b'.1 + 1 ∧ b'.1 ≤ b.1 + 1) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : ∀ {x : ℝ} {i j : Fin N},
      x ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) →
      x ∈ Set.Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) → i.1 ≤ j.1 + 1 := by
    intro x i j hi hj
    have hle : (i : ℝ) / N ≤ ((j : ℝ) + 1) / N := le_trans hi.1 hj.2
    have hle' : (i : ℝ) ≤ (j : ℝ) + 1 := (div_le_div_iff_of_pos_right hN').mp hle
    exact_mod_cast hle'
  exact ⟨⟨h1 hp1.1 hp2.1, h1 hp2.1 hp1.1⟩, ⟨h1 hp1.2 hp2.2, h1 hp2.2 hp1.2⟩⟩

lemma grid_glue_group {G : Type*} [Group G] {N : ℕ} (hN : 0 < N)
    (f : Fin N → Fin N → ℝ × ℝ → G)
    (hcompat : ∀ a b a' b' : Fin N,
      ∀ p ∈ gridCell N a b ∩ gridCell N a' b',
      ∀ q ∈ gridCell N a b ∩ gridCell N a' b',
      f a' b' p * (f a b p)⁻¹ = f a' b' q * (f a b q)⁻¹) :
    ∃ c : Fin N → Fin N → G,
      ∀ a b a' b' : Fin N, ∀ p ∈ gridCell N a b ∩ gridCell N a' b',
        c a b * f a b p = c a' b' * f a' b' p := by
  -- Define row-0 multipliers by recursion on a
  let c0 : (a : ℕ) → a < N → G := Nat.rec
    (fun _ => 1)
    (fun a ih ha =>
      let a0 : Fin N := ⟨a, Nat.lt_of_succ_lt ha⟩
      let a1 : Fin N := ⟨a + 1, ha⟩
      let b0 : Fin N := ⟨0, hN⟩
      let v := gridVertex N (a + 1) 0
      ih (Nat.lt_of_succ_lt ha) * f a0 b0 v * (f a1 b0 v)⁻¹)
  -- Define general multipliers by recursion on b
  let c : (a : Fin N) → (b : ℕ) → b < N → G := fun a => Nat.rec
    (fun _ => c0 a.1 a.2)
    (fun b ih hb =>
      let b0 : Fin N := ⟨b, Nat.lt_of_succ_lt hb⟩
      let b1 : Fin N := ⟨b + 1, hb⟩
      let v := gridVertex N a.1 (b + 1)
      ih (Nat.lt_of_succ_lt hb) * f a b0 v * (f a b1 v)⁻¹)
  refine ⟨fun a b => c a b.1 b.2, ?_⟩
  have hconst : ∀ (a b a' b' : Fin N) (p q : ℝ × ℝ),
      p ∈ gridCell N a b ∩ gridCell N a' b' →
      q ∈ gridCell N a b ∩ gridCell N a' b' →
      c a b.1 b.2 * f a b q = c a' b'.1 b'.2 * f a' b' q →
      c a b.1 b.2 * f a b p = c a' b'.1 b'.2 * f a' b' p := by
    intro a b a' b' p q hp hq hEq
    have hr := hcompat a b a' b' p hp q hq
    have h1 : (c a' b'.1 b'.2)⁻¹ * c a b.1 b.2 = f a' b' q * (f a b q)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hEq, mul_assoc, mul_inv_cancel, mul_one]
    rw [← hr] at h1
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_assoc, inv_mul_cancel, mul_one]
  -- Vertical adjacency
  have hvert : ∀ (a : Fin N) (b : ℕ) (hb : b + 1 < N) (p : ℝ × ℝ),
      p ∈ gridCell N a ⟨b, Nat.lt_of_succ_lt hb⟩ ∩ gridCell N a ⟨b + 1, hb⟩ →
      c a b (Nat.lt_of_succ_lt hb) * f a ⟨b, Nat.lt_of_succ_lt hb⟩ p =
        c a (b + 1) hb * f a ⟨b + 1, hb⟩ p := by
    intro a b hb p hp
    let b0 : Fin N := ⟨b, Nat.lt_of_succ_lt hb⟩
    let b1 : Fin N := ⟨b + 1, hb⟩
    let v := gridVertex N a.1 (b + 1)
    have hv : v ∈ gridCell N a b0 ∩ gridCell N a b1 :=
      ⟨gridVertex_mem_gridCell_top hN a b0, gridVertex_mem_gridCell_self hN a b1⟩
    apply hconst a b0 a b1 p v hp hv
    change c a b (Nat.lt_of_succ_lt hb) * f a b0 v =
      (c a b (Nat.lt_of_succ_lt hb) * f a b0 v * (f a b1 v)⁻¹) * f a b1 v
    rw [mul_assoc, inv_mul_cancel, mul_one]
  -- Horizontal adjacency by induction on b
  have hhoriz : ∀ (b : ℕ) (hb : b < N) (a : ℕ) (ha : a + 1 < N) (p : ℝ × ℝ),
      p ∈ gridCell N ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨b, hb⟩ ∩ gridCell N ⟨a + 1, ha⟩ ⟨b, hb⟩ →
      c ⟨a, Nat.lt_of_succ_lt ha⟩ b hb * f ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨b, hb⟩ p =
        c ⟨a + 1, ha⟩ b hb * f ⟨a + 1, ha⟩ ⟨b, hb⟩ p := by
    intro b
    induction b with
    | zero =>
      intro hb a ha p hp
      let a0 : Fin N := ⟨a, Nat.lt_of_succ_lt ha⟩
      let a1 : Fin N := ⟨a + 1, ha⟩
      let b0 : Fin N := ⟨0, hb⟩
      let v := gridVertex N (a + 1) 0
      have hv : v ∈ gridCell N a0 b0 ∩ gridCell N a1 b0 :=
        ⟨gridVertex_mem_gridCell_right hN a0 b0, gridVertex_mem_gridCell_self hN a1 b0⟩
      apply hconst a0 b0 a1 b0 p v hp hv
      change c0 a (Nat.lt_of_succ_lt ha) * f a0 b0 v =
        (c0 a (Nat.lt_of_succ_lt ha) * f a0 b0 v * (f a1 b0 v)⁻¹) * f a1 b0 v
      rw [mul_assoc, inv_mul_cancel, mul_one]
    | succ b ih =>
      intro hb a ha p hp
      let a0 : Fin N := ⟨a, Nat.lt_of_succ_lt ha⟩
      let a1 : Fin N := ⟨a + 1, ha⟩
      let b0 : Fin N := ⟨b, Nat.lt_of_succ_lt hb⟩
      let b1 : Fin N := ⟨b + 1, hb⟩
      let v := gridVertex N (a + 1) (b + 1)
      have hv00 : v ∈ gridCell N a0 b0 := gridVertex_mem_gridCell_top_right hN a0 b0
      have hv10 : v ∈ gridCell N a1 b0 := gridVertex_mem_gridCell_top hN a1 b0
      have hv01 : v ∈ gridCell N a0 b1 := gridVertex_mem_gridCell_right hN a0 b1
      have hv11 : v ∈ gridCell N a1 b1 := gridVertex_mem_gridCell_self hN a1 b1
      apply hconst a0 b1 a1 b1 p v hp ⟨hv01, hv11⟩
      calc
        c a0 (b + 1) hb * f a0 b1 v
            = c a0 b (Nat.lt_of_succ_lt hb) * f a0 b0 v := (hvert a0 b hb v ⟨hv00, hv01⟩).symm
        _ = c a1 b (Nat.lt_of_succ_lt hb) * f a1 b0 v := ih (Nat.lt_of_succ_lt hb) a ha v ⟨hv00, hv10⟩
        _ = c a1 (b + 1) hb * f a1 b1 v := hvert a1 b hb v ⟨hv10, hv11⟩
  -- General overlap
  intro a b a' b' p ⟨hp1, hp2⟩
  have ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := gridCell_inter_nat_dist hN hp1 hp2
  have hmid : p ∈ gridCell N a' b := ⟨hp2.1, hp1.2⟩
  have hstep1 : c a b.1 b.2 * f a b p = c a' b.1 b.2 * f a' b p := by
    by_cases hEq : a.1 = a'.1
    · have : a = a' := Fin.ext hEq
      subst this; rfl
    · rcases Nat.lt_or_gt_of_ne hEq with hlt | hgt
      · have ha' : a'.1 = a.1 + 1 := by omega
        have hEq' : a' = ⟨a.1 + 1, ha' ▸ a'.2⟩ := Fin.ext ha'
        rw [hEq']
        exact hhoriz b.1 b.2 a.1 (ha' ▸ a'.2) p ⟨hp1, hEq' ▸ hmid⟩
      · have ha : a.1 = a'.1 + 1 := by omega
        have hEq' : a = ⟨a'.1 + 1, ha ▸ a.2⟩ := Fin.ext ha
        rw [hEq']
        exact (hhoriz b.1 b.2 a'.1 (ha ▸ a.2) p ⟨hmid, hEq' ▸ hp1⟩).symm
  have hstep2 : c a' b.1 b.2 * f a' b p = c a' b'.1 b'.2 * f a' b' p := by
    by_cases hEq : b.1 = b'.1
    · have : b = b' := Fin.ext hEq
      subst this; rfl
    · rcases Nat.lt_or_gt_of_ne hEq with hlt | hgt
      · have hb' : b'.1 = b.1 + 1 := by omega
        have hEq' : b' = ⟨b.1 + 1, hb' ▸ b'.2⟩ := Fin.ext hb'
        rw [hEq']
        exact hvert a' b.1 (hb' ▸ b'.2) p ⟨hmid, hEq' ▸ hp2⟩
      · have hb : b.1 = b'.1 + 1 := by omega
        have hEq' : b = ⟨b'.1 + 1, hb ▸ b.2⟩ := Fin.ext hb
        rw [hEq']
        exact (hvert a' b'.1 (hb ▸ b.2) p ⟨hp2, hEq' ▸ hmid⟩).symm
  exact hstep1.trans hstep2

lemma continuousOn_finset_biUnion_of_isClosed {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s : Finset ι} {t : ι → Set α} {f : α → β}
    (ht : ∀ i ∈ s, IsClosed (t i)) (hf : ∀ i ∈ s, ContinuousOn f (t i)) :
    ContinuousOn f (⋃ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.set_biUnion_insert]
    apply ContinuousOn.union_of_isClosed
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · exact ht a (Finset.mem_insert_self a s)
    · exact isClosed_biUnion_finset (fun i hi => ht i (Finset.mem_insert_of_mem hi))

lemma isLocallyConstant_const_of_isPreconnected {α β : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsPreconnected s) {f : α → β}
    (hloc : ∀ x ∈ s, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ∩ s, f y = f x) :
    ∀ x ∈ s, ∀ y ∈ s, f y = f x := by
  intro x hx y hy
  by_contra hne
  let A := {z : α | ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U ∩ s, f w = f x}
  let B := {z : α | ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U ∩ s, f w ≠ f x}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨U, hU, hzU, hUeq⟩
    exact Filter.mem_of_superset (hU.mem_nhds hzU) (fun w hw => ⟨U, hU, hw, hUeq⟩)
  have hB : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨U, hU, hzU, hUne⟩
    exact Filter.mem_of_superset (hU.mem_nhds hzU) (fun w hw => ⟨U, hU, hw, hUne⟩)
  have hcov : s ⊆ A ∪ B := by
    intro z hz
    obtain ⟨U, hU, hzU, hUeq⟩ := hloc z hz
    by_cases hzx : f z = f x
    · left; exact ⟨U, hU, hzU, fun w hw => (hUeq w hw).trans hzx⟩
    · right; exact ⟨U, hU, hzU, fun w hw => by rw [hUeq w hw]; exact hzx⟩
  have hxA : (s ∩ A).Nonempty := by
    obtain ⟨U, hU, hxU, hUeq⟩ := hloc x hx
    exact ⟨x, hx, U, hU, hxU, hUeq⟩
  have hyB : (s ∩ B).Nonempty := by
    obtain ⟨U, hU, hyU, hUeq⟩ := hloc y hy
    exact ⟨y, hy, U, hU, hyU, fun w hw => by rw [hUeq w hw]; exact hne⟩
  obtain ⟨z, hzs, ⟨U, _, hzU, hUeq⟩, ⟨V, _, hzV, hVne⟩⟩ := hs A B hA hB hcov hxA hyB
  exact hVne z ⟨hzV, hzs⟩ (hUeq z ⟨hzU, hzs⟩)

/-! ### Part 2: Winding number contradiction on the unit square -/

lemma exp_eq_one_const_on_preconnected {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsPreconnected s) {f : α → ℂ} (hf : ContinuousOn f s)
    (hexp : ∀ x ∈ s, Complex.exp (f x) = 1) :
    ∀ x ∈ s, ∀ y ∈ s, f y = f x := by
  apply isLocallyConstant_const_of_isPreconnected hs
  intro x hx
  have hcont : ContinuousWithinAt f s x := hf x hx
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem : f ⁻¹' Metric.ball (f x) (2 * Real.pi) ∈ 𝓝[s] x :=
    hcont.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hpi))
  rw [mem_nhdsWithin] at hmem
  obtain ⟨V, hV, hxV, hVsub⟩ := hmem
  refine ⟨V, hV, hxV, fun y ⟨hyV, hys⟩ => ?_⟩
  have hnorm : ‖f y - f x‖ < 2 * Real.pi := by
    have hball : f y ∈ Metric.ball (f x) (2 * Real.pi) := hVsub ⟨hyV, hys⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  have hexp_sub : Complex.exp (f y - f x) = 1 := by
    rw [Complex.exp_sub, hexp y hys, hexp x hx, div_one]
  rw [Complex.exp_eq_one_iff] at hexp_sub
  obtain ⟨k, hk⟩ := hexp_sub
  have hk_norm : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ < 2 * Real.pi := by
    rwa [← hk]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hk_norm
  have habs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hlt : |(k : ℤ)| < 1 := by exact_mod_cast habs
    have ⟨h1, h2⟩ := abs_lt.mp hlt
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.mp hk

lemma no_nullhomotopic_sq_loop {uN uS : ℂ → ℂ}
    (huN_cont : ContinuousOn uN (Metric.closedBall 0 1))
    (huS_cont : ContinuousOn uS (Metric.closedBall 0 1))
    (huN_ne : ∀ z ∈ Metric.closedBall 0 1, uN z ≠ 0)
    (huS_ne : ∀ z ∈ Metric.closedBall 0 1, uS z ≠ 0)
    (hrel : ∀ z : ℂ, ‖z‖ = 1 → -z⁻¹ ^ 2 * uN z = uS z⁻¹) : False := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let H : ℝ × ℝ → ℂ := fun p =>
    -uN ((p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ))) /
      uS ((p.1 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ))))
  have hnorm_in_ball : ∀ p ∈ S, ∀ sgn : ℝ, |sgn| = 1 →
      (p.1 : ℂ) * Complex.exp ((sgn : ℂ) * (2 * Real.pi * Complex.I * (p.2 : ℂ))) ∈
        Metric.closedBall (0 : ℂ) 1 := by
    intro p ⟨⟨hp10, hp11⟩, _⟩ sgn hsgn
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hp10]
    have hre : ((sgn : ℂ) * (2 * Real.pi * Complex.I * (p.2 : ℂ))).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
    exact hp11
  have hH_cont : ContinuousOn H S := by
    have hf1 : Continuous (fun p : ℝ × ℝ =>
        (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
    have hf2 : Continuous (fun p : ℝ × ℝ =>
        (p.1 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ)))) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg)
    have hnum : ContinuousOn (fun p => -uN ((p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ)))) S :=
      (huN_cont.comp hf1.continuousOn (fun p hp => by
        simpa using hnorm_in_ball p hp 1 (by simp))).neg
    have hden : ContinuousOn (fun p => uS ((p.1 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ))))) S :=
      huS_cont.comp hf2.continuousOn (fun p hp => by
        have := hnorm_in_ball p hp (-1) (by simp)
        simpa using this)
    exact hnum.div hden (fun p hp => huS_ne _ (by
      have := hnorm_in_ball p hp (-1) (by simp)
      simpa using this))
  have hH_ne : ∀ p ∈ S, H p ≠ 0 := by
    intro p hp
    apply div_ne_zero
    · exact neg_ne_zero.mpr (huN_ne _ (by simpa using hnorm_in_ball p hp 1 (by simp)))
    · exact huS_ne _ (by have := hnorm_in_ball p hp (-1) (by simp); simpa using this)
  -- Cover S by open balls on which ‖H q - H p‖ < ‖H p‖
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcov : ∀ p ∈ S, ∃ r > 0, ∀ q ∈ S, dist q p < r → ‖H q - H p‖ < ‖H p‖ := by
    intro p hp
    have hpos : 0 < ‖H p‖ := norm_pos_iff.mpr (hH_ne p hp)
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hH_cont p hp) ‖H p‖ hpos
    exact ⟨r, hr, fun q hq hd => by simpa [dist_eq_norm] using hball hq hd⟩
  choose rad hrad_pos hrad_spec using hcov
  have hopen : ∀ p : S, IsOpen (Metric.ball p.1 (rad p.1 p.2)) := fun _ => Metric.isOpen_ball
  have hsub : S ⊆ ⋃ p : S, Metric.ball p.1 (rad p.1 p.2) := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrad_pos p hp)⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hS_compact hopen hsub
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h
    have h0 : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0, Nat.cast_zero] at hN_gt
    linarith [div_pos one_pos hδ_pos]
  have hinv_lt : 1 / (N : ℝ) < δ := by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN']
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  -- For each cell (a, b), gridCell N a b ⊆ S and ⊆ Metric.ball c_p (rad c_p)
  have hcell_sub_S : ∀ a b : Fin N, gridCell N a b ⊆ S := by
    intro a b p ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have ha : ((a : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN']
      have : a.1 + 1 ≤ N := a.2
      exact_mod_cast this
    have hb : ((b : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN']
      have : b.1 + 1 ≤ N := b.2
      exact_mod_cast this
    exact ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN'.le) h1l, le_trans h1u ha⟩,
      ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN'.le) h2l, le_trans h2u hb⟩⟩
  have hcell_center : ∀ a b : Fin N, ∃ p₀ : S, gridCell N a b ⊆ Metric.ball p₀.1 (rad p₀.1 p₀.2) := by
    intro a b
    have hvS : gridVertex N a b ∈ S := hcell_sub_S a b (gridVertex_mem_gridCell_self hN_pos a b)
    obtain ⟨p₀, hp₀⟩ := hleb (gridVertex N a b) hvS
    exact ⟨p₀, (gridCell_subset_ball hN_pos a b hinv_lt).trans hp₀⟩
  choose center hcenter using hcell_center
  -- Local log lifts on each cell
  let f : Fin N → Fin N → ℝ × ℝ → ℂ := fun a b p =>
    Complex.log (H p / H (center a b).1) + Complex.log (H (center a b).1)
  have hf_exp : ∀ a b : Fin N, ∀ p ∈ gridCell N a b, Complex.exp (f a b p) = H p := by
    intro a b p hp
    have h0 : H (center a b).1 ≠ 0 := hH_ne _ (center a b).2
    have hpS : p ∈ S := hcell_sub_S a b hp
    have hp0 : H p ≠ 0 := hH_ne p hpS
    simp only [f, Complex.exp_add]
    rw [Complex.exp_log (div_ne_zero hp0 h0), Complex.exp_log h0, div_mul_cancel₀ _ h0]
  have hf_cont : ∀ a b : Fin N, ContinuousOn (f a b) (gridCell N a b) := by
    intro a b
    apply ContinuousOn.add _ continuousOn_const
    intro p hp
    have hdist : dist p (center a b).1 < rad (center a b).1 (center a b).2 := hcenter a b hp
    have hnorm : ‖H p - H (center a b).1‖ < ‖H (center a b).1‖ :=
      hrad_spec (center a b).1 (center a b).2 p (hcell_sub_S a b hp) hdist
    have h0 : H (center a b).1 ≠ 0 := hH_ne _ (center a b).2
    have hratio : ‖H p / H (center a b).1 - 1‖ < 1 := by
      rw [div_sub_one h0, norm_div, div_lt_one (norm_pos_iff.mpr h0)]
      exact hnorm
    have hslit : H p / H (center a b).1 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : |(H p / H (center a b).1 - 1).re| ≤ ‖H p / H (center a b).1 - 1‖ :=
        Complex.abs_re_le_norm _
      have hre2 : (H p / H (center a b).1 - 1).re = (H p / H (center a b).1).re - 1 := by simp
      rw [hre2, abs_le] at hre
      linarith
    have hdiv_cont : ContinuousWithinAt (fun q => H q / H (center a b).1) (gridCell N a b) p :=
      ((hH_cont.mono (hcell_sub_S a b)) p hp).div continuousWithinAt_const h0
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.log) (continuousAt_clog hslit) hdiv_cont
  -- Compatibility on overlaps using Multiplicative ℂ
  have hcompat : ∀ a b a' b' : Fin N,
      ∀ p ∈ gridCell N a b ∩ gridCell N a' b',
      ∀ q ∈ gridCell N a b ∩ gridCell N a' b',
      Multiplicative.ofAdd (f a' b' p) * (Multiplicative.ofAdd (f a b p))⁻¹ =
        Multiplicative.ofAdd (f a' b' q) * (Multiplicative.ofAdd (f a b q))⁻¹ := by
    intro a b a' b' p hp q hq
    have hdiff_cont : ContinuousOn (fun x => f a' b' x - f a b x)
        (gridCell N a b ∩ gridCell N a' b') :=
      (hf_cont a' b').mono Set.inter_subset_right |>.sub ((hf_cont a b).mono Set.inter_subset_left)
    have hdiff_exp : ∀ x ∈ gridCell N a b ∩ gridCell N a' b',
        Complex.exp (f a' b' x - f a b x) = 1 := by
      intro x hx
      rw [Complex.exp_sub, hf_exp a' b' x hx.2, hf_exp a b x hx.1,
        div_self (hH_ne x (hcell_sub_S a b hx.1))]
    have hEq := exp_eq_one_const_on_preconnected (isPreconnected_gridCell_inter N a b a' b')
      hdiff_cont hdiff_exp q hq p hp
    change Multiplicative.ofAdd (f a' b' p - f a b p) = Multiplicative.ofAdd (f a' b' q - f a b q)
    rw [hEq]
  obtain ⟨c_mul, hc_mul⟩ := grid_glue_group hN_pos (fun a b p => Multiplicative.ofAdd (f a b p)) hcompat
  let c : Fin N → Fin N → ℂ := fun a b => Multiplicative.toAdd (c_mul a b)
  have hc_agree : ∀ a b a' b' : Fin N, ∀ p ∈ gridCell N a b ∩ gridCell N a' b',
      c a b + f a b p = c a' b' + f a' b' p := by
    intro a b a' b' p hp
    have := congrArg Multiplicative.toAdd (hc_mul a b a' b' p hp)
    simpa [c] using this
  -- Glue into a single continuous function L on S
  classical
  let L : ℝ × ℝ → ℂ := fun p =>
    if h : ∃ ab : Fin N × Fin N, p ∈ gridCell N ab.1 ab.2 then
      c (Classical.choose h).1 (Classical.choose h).2 +
        f (Classical.choose h).1 (Classical.choose h).2 p
    else 0
  have hL_eq : ∀ a b : Fin N, ∀ p ∈ gridCell N a b, L p = c a b + f a b p := by
    intro a b p hp
    have hex : ∃ ab : Fin N × Fin N, p ∈ gridCell N ab.1 ab.2 := ⟨(a, b), hp⟩
    simp only [L, dif_pos hex]
    exact hc_agree (Classical.choose hex).1 (Classical.choose hex).2 a b p
      ⟨Classical.choose_spec hex, hp⟩
  have hL_cont : ContinuousOn L S := by
    have hunion : ContinuousOn L (⋃ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), gridCell N ab.1 ab.2) := by
      apply continuousOn_finset_biUnion_of_isClosed
      · intro ab _; exact isClosed_gridCell N ab.1 ab.2
      · intro ab _
        exact (continuousOn_const.add (hf_cont ab.1 ab.2)).congr (fun p hp => hL_eq ab.1 ab.2 p hp)
    refine hunion.mono ?_
    intro p hp
    obtain ⟨ab, hab⟩ := Set.mem_iUnion.mp (unitSquare_subset_iUnion_gridCell hN_pos hp)
    exact Set.mem_biUnion (Finset.mem_univ ab) hab
  -- Note: exp (c a b) is constant across all cells, in fact let's just use exp (L p) = C * H p!
  -- Even simpler: exp (L p - L q) = H p / H q whenever p, q are in S?
  -- Wait: c(0,0) = 0 so exp (c a b) = 1 for all a, b! Let's check:
  have hL_exp_ratio : ∀ p ∈ S, ∀ q ∈ S,
      Complex.exp (L p - L q) = H p / H q := by
    -- Wait: exp (L p) / H p is locally constant on S, hence constant on connected S!
    have hconst_ratio : ∀ p ∈ S, ∀ q ∈ S,
        Complex.exp (L p) / H p = Complex.exp (L q) / H q := by
      intro p hp q hq
      have hS_conn : IsPreconnected S := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected
      apply isLocallyConstant_const_of_isPreconnected hS_conn _ q hq p hp
      intro x hx
      -- For every x ∈ S, on the finite union of cells containing x (which is a nhd of x in S),
      -- exp (L y) / H y = exp (c a b) which is constant!
      let F_x : Finset (Fin N × Fin N) := Finset.univ.filter (fun ab => x ∈ gridCell N ab.1 ab.2)
      let U : Set (ℝ × ℝ) := (⋃ ab ∈ (Finset.univ \ F_x), gridCell N ab.1 ab.2)ᶜ
      have hU_open : IsOpen U :=
        (isClosed_biUnion_finset (fun ab _ => isClosed_gridCell N ab.1 ab.2)).isOpen_compl
      have hxU : x ∈ U := by
        simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro ab hab hmem
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, F_x, Finset.mem_filter] at hab
        exact hab hmem
      refine ⟨U, hU_open, hxU, fun y ⟨hyU, hyS⟩ => ?_⟩
      obtain ⟨ab, hab⟩ := Set.mem_iUnion.mp (unitSquare_subset_iUnion_gridCell hN_pos hyS)
      have habFx : ab ∈ F_x := by
        by_contra hnot
        have : ab ∈ Finset.univ \ F_x := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        exact hyU (Set.mem_biUnion this hab)
      have hxab : x ∈ gridCell N ab.1 ab.2 := (Finset.mem_filter.mp habFx).2
      rw [hL_eq ab.1 ab.2 y hab, hL_eq ab.1 ab.2 x hxab,
        Complex.exp_add (c ab.1 ab.2) (f ab.1 ab.2 y),
        Complex.exp_add (c ab.1 ab.2) (f ab.1 ab.2 x),
        hf_exp ab.1 ab.2 y hab, hf_exp ab.1 ab.2 x hxab,
        mul_div_cancel_right₀ _ (hH_ne y hyS), mul_div_cancel_right₀ _ (hH_ne x hx)]
    intro p hp q hq
    rw [Complex.exp_sub]
    have hr := hconst_ratio p hp q hq
    have hp0 := hH_ne p hp
    have hq0 := hH_ne q hq
    have hEq0 : Complex.exp (L q) ≠ 0 := Complex.exp_ne_zero _
    field_simp at hr ⊢
    linear_combination hr
  -- Now compare r = 0 and r = 1!
  have hperiod : ∀ r ∈ Set.Icc (0 : ℝ) 1, H (r, 1) = H (r, 0) := by
    intro r _
    simp only [H, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, neg_zero,
      Complex.exp_zero, Complex.exp_two_pi_mul_I]
    have hneg : Complex.exp (-(2 * ↑Real.pi * Complex.I)) = 1 := by
      rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [hneg, mul_one]
  have hconst_r : L (1, 1) - L (1, 0) = L (0, 1) - L (0, 0) := by
    have hcont : ContinuousOn (fun r : ℝ => L (r, 1) - L (r, 0)) (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun r : ℝ => L (r, 1)) (Set.Icc 0 1) :=
        hL_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr => ⟨hr, Set.right_mem_Icc.mpr zero_le_one⟩)
      have h0 : ContinuousOn (fun r : ℝ => L (r, 0)) (Set.Icc 0 1) :=
        hL_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr => ⟨hr, Set.left_mem_Icc.mpr zero_le_one⟩)
      exact h1.sub h0
    have hexp1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L (r, 1) - L (r, 0)) = 1 := by
      intro r hr
      rw [hL_exp_ratio (r, 1) ⟨hr, Set.right_mem_Icc.mpr zero_le_one⟩
        (r, 0) ⟨hr, Set.left_mem_Icc.mpr zero_le_one⟩, hperiod r hr,
        div_self (hH_ne (r, 0) ⟨hr, Set.left_mem_Icc.mpr zero_le_one⟩)]
    exact exp_eq_one_const_on_preconnected isPreconnected_Icc hcont hexp1
      0 (Set.left_mem_Icc.mpr zero_le_one) 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hzero : L (0, 1) - L (0, 0) = 0 := by
    have hcont : ContinuousOn (fun t : ℝ => L (0, t) - L (0, 0)) (Set.Icc 0 1) :=
      (hL_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨Set.left_mem_Icc.mpr zero_le_one, ht⟩)).sub continuousOn_const
    have hexp1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L (0, t) - L (0, 0)) = 1 := by
      intro t ht
      rw [hL_exp_ratio (0, t) ⟨Set.left_mem_Icc.mpr zero_le_one, ht⟩
        (0, 0) ⟨Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩]
      have hH0 : H (0, t) = H (0, 0) := by simp [H]
      rw [hH0, div_self (hH_ne (0, 0) ⟨Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩)]
    have := exp_eq_one_const_on_preconnected isPreconnected_Icc hcont hexp1
      0 (Set.left_mem_Icc.mpr zero_le_one) 1 (Set.right_mem_Icc.mpr zero_le_one)
    simpa using this
  have hone : L (1, 1) - L (1, 0) = 4 * Real.pi * Complex.I := by
    have hH1 : ∀ t : ℝ, H (1, t) = Complex.exp (4 * Real.pi * Complex.I * (t : ℂ)) := by
      intro t
      set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
      have hz_norm : ‖z‖ = 1 := by
        rw [Complex.norm_exp]
        have : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [this, Real.exp_zero]
      have hz_inv : z⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ))) :=
        (Complex.exp_neg _).symm
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hrel_t := hrel z hz_norm
      have huS_ne_t : uS z⁻¹ ≠ 0 := huS_ne z⁻¹ (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_inv, hz_norm, inv_one])
      have hH1t : H (1, t) = -uN z / uS z⁻¹ := by
        simp only [H, Complex.ofReal_one, one_mul, z, hz_inv]
      rw [hH1t, ← hrel_t]
      have : -uN z / (-z⁻¹ ^ 2 * uN z) = z ^ 2 := by
        have huN_ne_t : uN z ≠ 0 := huN_ne z (by
          rw [Metric.mem_closedBall, dist_zero_right, hz_norm])
        field_simp [huN_ne_t, hz_ne]
      rw [this]
      simp only [z, sq, ← Complex.exp_add]
      congr 1; ring
    have hcont : ContinuousOn (fun t : ℝ => L (1, t) - L (1, 0) - 4 * Real.pi * Complex.I * (t : ℂ))
        (Set.Icc 0 1) :=
      ((hL_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨Set.right_mem_Icc.mpr zero_le_one, ht⟩)).sub continuousOn_const).sub
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
    have hexp1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Complex.exp (L (1, t) - L (1, 0) - 4 * Real.pi * Complex.I * (t : ℂ)) = 1 := by
      intro t ht
      rw [Complex.exp_sub, hL_exp_ratio (1, t) ⟨Set.right_mem_Icc.mpr zero_le_one, ht⟩
        (1, 0) ⟨Set.right_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩,
        hH1 t, hH1 0]
      simp [Complex.exp_zero, div_self (Complex.exp_ne_zero _)]
    have := exp_eq_one_const_on_preconnected isPreconnected_Icc hcont hexp1
      0 (Set.left_mem_Icc.mpr zero_le_one) 1 (Set.right_mem_Icc.mpr zero_le_one)
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, sub_zero, sub_self] at this
    exact sub_eq_zero.mp this
  rw [hone, hzero] at hconst_r
  have h4pi : (4 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact h4pi hconst_r

/-! ### Part 3: Explicit stereographic parametrizations of UnitSphere 2 -/

noncomputable def coord2ToComplex : Coordinates 2 ≃L[ℝ] ℂ :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.trans
    ((LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv.trans
      Complex.equivRealProdCLM.symm)

lemma coord2ToComplex_apply (v : Coordinates 2) :
    coord2ToComplex v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> rfl

noncomputable def vec3 (a b c : ℝ) : Coordinates 3 :=
  WithLp.toLp 2 ![a, b, c]

@[simp] lemma vec3_ofLp_0 (a b c : ℝ) : (vec3 a b c).ofLp 0 = a := rfl
@[simp] lemma vec3_ofLp_1 (a b c : ℝ) : (vec3 a b c).ofLp 1 = b := rfl
@[simp] lemma vec3_ofLp_2 (a b c : ℝ) : (vec3 a b c).ofLp 2 = c := rfl

lemma norm_sq_vec3 (a b c : ℝ) : ‖vec3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vec3, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma contDiff_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun x => vec3 (f x) (g x) (h x)) := by
  have hpi : ContDiff ℝ ∞ (fun x => ![f x, g x, h x]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
    · simpa using hh
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

noncomputable def phiN_aux (z : ℂ) : Coordinates 3 :=
  vec3 ((‖z‖ ^ 2 + 1)⁻¹ * (2 * z.re)) ((‖z‖ ^ 2 + 1)⁻¹ * (2 * z.im))
    ((‖z‖ ^ 2 + 1)⁻¹ * (‖z‖ ^ 2 - 1))

noncomputable def phiS_aux (z : ℂ) : Coordinates 3 :=
  vec3 ((‖z‖ ^ 2 + 1)⁻¹ * (2 * z.re)) ((‖z‖ ^ 2 + 1)⁻¹ * (-2 * z.im))
    ((‖z‖ ^ 2 + 1)⁻¹ * (1 - ‖z‖ ^ 2))

lemma norm_sq_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma phiN_aux_mem (z : ℂ) : phiN_aux z ∈ UnitSphere 2 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
  have hsq : ‖phiN_aux z‖ ^ 2 = 1 := by
    rw [phiN_aux, norm_sq_vec3]
    have hz := norm_sq_complex z
    field_simp [hpos.ne']
    nlinarith
  nlinarith [norm_nonneg (phiN_aux z)]

lemma phiS_aux_mem (z : ℂ) : phiS_aux z ∈ UnitSphere 2 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
  have hsq : ‖phiS_aux z‖ ^ 2 = 1 := by
    rw [phiS_aux, norm_sq_vec3]
    have hz := norm_sq_complex z
    field_simp [hpos.ne']
    nlinarith
  nlinarith [norm_nonneg (phiS_aux z)]

noncomputable def phiN (z : ℂ) : UnitSphere 2 := ⟨phiN_aux z, phiN_aux_mem z⟩
noncomputable def phiS (z : ℂ) : UnitSphere 2 := ⟨phiS_aux z, phiS_aux_mem z⟩

lemma contMDiff_phiN : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) ∞ phiN := by
  haveI : Fact (Module.finrank ℝ (Coordinates 3) = 2 + 1) :=
    ⟨by simpa using finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)⟩
  have hns : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hinv : ContDiff ℝ ∞ (fun z : ℂ => (‖z‖ ^ 2 + 1)⁻¹) :=
    (hns.add contDiff_const).inv (fun z => by positivity)
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have haux : ContDiff ℝ ∞ phiN_aux :=
    contDiff_vec3 (hinv.mul (contDiff_const.mul hre))
      (hinv.mul (contDiff_const.mul him))
      (hinv.mul (hns.sub contDiff_const))
  exact haux.contMDiff.codRestrict_sphere _

lemma contMDiff_phiS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) ∞ phiS := by
  haveI : Fact (Module.finrank ℝ (Coordinates 3) = 2 + 1) :=
    ⟨by simpa using finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)⟩
  have hns : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hinv : ContDiff ℝ ∞ (fun z : ℂ => (‖z‖ ^ 2 + 1)⁻¹) :=
    (hns.add contDiff_const).inv (fun z => by positivity)
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have haux : ContDiff ℝ ∞ phiS_aux :=
    contDiff_vec3 (hinv.mul (contDiff_const.mul hre))
      (hinv.mul (contDiff_const.mul him))
      (hinv.mul (contDiff_const.sub hns))
  exact haux.contMDiff.codRestrict_sphere _

lemma phiS_inv_eq_phiN {z : ℂ} (hz : z ≠ 0) : phiS z⁻¹ = phiN z := by
  apply Subtype.ext
  ext i
  have hns : ‖z‖ ^ 2 ≠ 0 := by positivity
  have hns1 : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  have hinv_ns : ‖z⁻¹‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by rw [norm_inv, inv_pow]
  have hinv_re : z⁻¹.re = z.re / ‖z‖ ^ 2 := by
    rw [Complex.inv_re, Complex.sq_norm]
  have hinv_im : z⁻¹.im = -z.im / ‖z‖ ^ 2 := by
    rw [Complex.inv_im, Complex.sq_norm]
  fin_cases i
  · change (‖z⁻¹‖ ^ 2 + 1)⁻¹ * (2 * z⁻¹.re) = (‖z‖ ^ 2 + 1)⁻¹ * (2 * z.re)
    rw [hinv_ns, hinv_re]; field_simp [hns, hns1]; ring
  · change (‖z⁻¹‖ ^ 2 + 1)⁻¹ * (-2 * z⁻¹.im) = (‖z‖ ^ 2 + 1)⁻¹ * (2 * z.im)
    rw [hinv_ns, hinv_im]; field_simp [hns, hns1]; ring
  · change (‖z⁻¹‖ ^ 2 + 1)⁻¹ * (1 - ‖z⁻¹‖ ^ 2) = (‖z‖ ^ 2 + 1)⁻¹ * (‖z‖ ^ 2 - 1)
    rw [hinv_ns]; field_simp [hns, hns1]; ring

noncomputable def psiN (x : UnitSphere 2) : ℂ :=
  ⟨x.1 0 / (1 - x.1 2), x.1 1 / (1 - x.1 2)⟩

noncomputable def psiS (x : UnitSphere 2) : ℂ :=
  ⟨x.1 0 / (1 + x.1 2), -x.1 1 / (1 + x.1 2)⟩

lemma psiN_phiN (z : ℂ) : psiN (phiN z) = z := by
  have hpos : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [psiN, phiN, phiN_aux, vec3_ofLp_0, vec3_ofLp_2]
    field_simp [hpos]; ring
  · simp only [psiN, phiN, phiN_aux, vec3_ofLp_1, vec3_ofLp_2]
    field_simp [hpos]; ring

lemma psiS_phiS (z : ℂ) : psiS (phiS z) = z := by
  have hpos : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [psiS, phiS, phiS_aux, vec3_ofLp_0, vec3_ofLp_2]
    field_simp [hpos]; ring
  · simp only [psiS, phiS, phiS_aux, vec3_ofLp_1, vec3_ofLp_2]
    field_simp [hpos]; ring

lemma phiN_psiN {x : UnitSphere 2} (hx : x.1 2 ≠ 1) : phiN (psiN x) = x := by
  have h1 : 1 - x.1 2 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hnorm : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere x
    have hsq : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    linarith
  have hpsi_ns : ‖psiN x‖ ^ 2 = (1 + x.1 2) / (1 - x.1 2) := by
    rw [norm_sq_complex]
    simp only [psiN]
    field_simp [h1]
    nlinarith
  apply Subtype.ext
  ext i
  fin_cases i
  · change (‖psiN x‖ ^ 2 + 1)⁻¹ * (2 * (psiN x).re) = x.1 0
    rw [hpsi_ns]; dsimp [psiN]; field_simp [h1]; ring
  · change (‖psiN x‖ ^ 2 + 1)⁻¹ * (2 * (psiN x).im) = x.1 1
    rw [hpsi_ns]; dsimp [psiN]; field_simp [h1]; ring
  · change (‖psiN x‖ ^ 2 + 1)⁻¹ * (‖psiN x‖ ^ 2 - 1) = x.1 2
    rw [hpsi_ns]; field_simp [h1]; ring

lemma phiS_psiS {x : UnitSphere 2} (hx : x.1 2 ≠ -1) : phiS (psiS x) = x := by
  have h1 : 1 + x.1 2 ≠ 0 := by intro h; exact hx (by linarith)
  have hnorm : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere x
    have hsq : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    linarith
  have hpsi_ns : ‖psiS x‖ ^ 2 = (1 - x.1 2) / (1 + x.1 2) := by
    rw [norm_sq_complex]
    simp only [psiS]
    field_simp [h1]
    nlinarith
  apply Subtype.ext
  ext i
  fin_cases i
  · change (‖psiS x‖ ^ 2 + 1)⁻¹ * (2 * (psiS x).re) = x.1 0
    rw [hpsi_ns]; dsimp [psiS]; field_simp [h1]; ring
  · change (‖psiS x‖ ^ 2 + 1)⁻¹ * (-2 * (psiS x).im) = x.1 1
    rw [hpsi_ns]; dsimp [psiS]; field_simp [h1]; ring
  · change (‖psiS x‖ ^ 2 + 1)⁻¹ * (1 - ‖psiS x‖ ^ 2) = x.1 2
    rw [hpsi_ns]; field_simp [h1]; ring

lemma phiN_val2_ne_one (z : ℂ) : (phiN z).1 2 ≠ 1 := by
  simp only [phiN, phiN_aux, vec3_ofLp_2]
  have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
  intro h
  have := (inv_mul_eq_iff_eq_mul₀ hpos.ne').mp h
  linarith

lemma phiS_val2_ne_neg_one (z : ℂ) : (phiS z).1 2 ≠ -1 := by
  simp only [phiS, phiS_aux, vec3_ofLp_2]
  have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
  intro h
  have := (inv_mul_eq_iff_eq_mul₀ hpos.ne').mp h
  linarith

lemma contMDiffOn_psiN :
    ContMDiffOn 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) ∞ psiN {x : UnitSphere 2 | x.1 2 ≠ 1} := by
  haveI : Fact (Module.finrank ℝ (Coordinates 3) = 2 + 1) :=
    ⟨by simpa using finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)⟩
  let g : Coordinates 3 → ℂ := fun v =>
    Complex.equivRealProdCLM.symm (v 0 / (1 - v 2), v 1 / (1 - v 2))
  have hg : ContDiffOn ℝ ∞ g {v : Coordinates 3 | v 2 ≠ 1} := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun v : Coordinates 3 => v i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hden : ∀ v ∈ {v : Coordinates 3 | v 2 ≠ 1}, 1 - v 2 ≠ 0 := fun v hv => sub_ne_zero.mpr hv.symm
    have h1 : ContDiffOn ℝ ∞ (fun v : Coordinates 3 => v 0 / (1 - v 2)) {v | v 2 ≠ 1} :=
      (hc 0).contDiffOn.div (contDiff_const.sub (hc 2)).contDiffOn hden
    have h2 : ContDiffOn ℝ ∞ (fun v : Coordinates 3 => v 1 / (1 - v 2)) {v | v 2 ≠ 1} :=
      (hc 1).contDiffOn.div (contDiff_const.sub (hc 2)).contDiffOn hden
    exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (h1.prodMk h2)
  have hpsi : psiN = g ∘ ((↑) : UnitSphere 2 → Coordinates 3) := by
    funext x; apply Complex.ext <;> rfl
  rw [hpsi]
  exact hg.contMDiffOn.comp (contMDiff_coe_sphere (n := 2)).contMDiffOn (fun x hx => hx)

lemma contMDiffOn_psiS :
    ContMDiffOn 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) ∞ psiS {x : UnitSphere 2 | x.1 2 ≠ -1} := by
  haveI : Fact (Module.finrank ℝ (Coordinates 3) = 2 + 1) :=
    ⟨by simpa using finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)⟩
  let g : Coordinates 3 → ℂ := fun v =>
    Complex.equivRealProdCLM.symm (v 0 / (1 + v 2), -v 1 / (1 + v 2))
  have hg : ContDiffOn ℝ ∞ g {v : Coordinates 3 | v 2 ≠ -1} := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun v : Coordinates 3 => v i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hden : ∀ v ∈ {v : Coordinates 3 | v 2 ≠ -1}, 1 + v 2 ≠ 0 := fun v hv h =>
      hv (by linarith)
    have h1 : ContDiffOn ℝ ∞ (fun v : Coordinates 3 => v 0 / (1 + v 2)) {v | v 2 ≠ -1} :=
      (hc 0).contDiffOn.div (contDiff_const.add (hc 2)).contDiffOn hden
    have h2 : ContDiffOn ℝ ∞ (fun v : Coordinates 3 => -v 1 / (1 + v 2)) {v | v 2 ≠ -1} :=
      (hc 1).neg.contDiffOn.div (contDiff_const.add (hc 2)).contDiffOn hden
    exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (h1.prodMk h2)
  have hpsi : psiS = g ∘ ((↑) : UnitSphere 2 → Coordinates 3) := by
    funext x; apply Complex.ext <;> rfl
  rw [hpsi]
  exact hg.contMDiffOn.comp (contMDiff_coe_sphere (n := 2)).contMDiffOn (fun x hx => hx)

/-! ### Part 4: Pulling back foliation charts along a stereographic parametrization -/

structure ParamData where
  phi : ℂ → UnitSphere 2
  psi : UnitSphere 2 → ℂ
  W : Set (UnitSphere 2)
  hW_open : IsOpen W
  hphi_mem : ∀ z, phi z ∈ W
  hphi_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) ∞ phi
  hpsi_smooth : ContMDiffOn 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) ∞ psi W
  hpsi_phi : ∀ z, psi (phi z) = z
  hphi_psi : ∀ x ∈ W, phi (psi x) = x

noncomputable def paramN : ParamData where
  phi := phiN
  psi := psiN
  W := {x : UnitSphere 2 | x.1 2 ≠ 1}
  hW_open := isOpen_ne.preimage ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)
  hphi_mem := phiN_val2_ne_one
  hphi_smooth := contMDiff_phiN
  hpsi_smooth := contMDiffOn_psiN
  hpsi_phi := psiN_phiN
  hphi_psi := fun _ hx => phiN_psiN hx

noncomputable def paramS : ParamData where
  phi := phiS
  psi := psiS
  W := {x : UnitSphere 2 | x.1 2 ≠ -1}
  hW_open := isOpen_ne.preimage ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)
  hphi_mem := phiS_val2_ne_neg_one
  hphi_smooth := contMDiff_phiS
  hpsi_smooth := contMDiffOn_psiS
  hpsi_phi := psiS_phiS
  hphi_psi := fun _ hx => phiS_psiS hx

noncomputable def tangentLift (P : ParamData) (p : ℂ × ℂ) : SphereTangentBundle 2 :=
  tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) P.phi
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm p)

lemma tangentLift_zero (P : ParamData) (z : ℂ) :
    tangentLift P (z, 0) = zeroSection 2 (P.phi z) := by
  change (⟨P.phi z, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) P.phi z) 0⟩ : SphereTangentBundle 2) =
    ⟨P.phi z, 0⟩
  rw [map_zero]

lemma contMDiff_tangentLift (P : ParamData) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) ((𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 2))) ∞ (tangentLift P) := by
  have h1 := P.hphi_smooth.contMDiff_tangentMap (m := ∞) (by simp)
  have h2 := contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)
  rw [modelWithCornersSelf_prod]
  exact h1.comp h2

lemma continuous_zeroSection_phi (P : ParamData) :
    Continuous (fun z : ℂ => zeroSection 2 (P.phi z)) := by
  have heq : (fun z : ℂ => zeroSection 2 (P.phi z)) = fun z => tangentLift P (z, 0) :=
    funext fun z => (tangentLift_zero P z).symm
  rw [heq]
  exact (contMDiff_tangentLift P).continuous.comp (continuous_id.prodMk continuous_const)

noncomputable def tangentUnlift (P : ParamData) (v : SphereTangentBundle 2) : ℂ × ℂ :=
  tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)
    (tangentMapWithin 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) P.psi P.W v)

lemma contMDiffOn_tangentUnlift (P : ParamData) :
    ContMDiffOn ((𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 2))) 𝓘(ℝ, ℂ × ℂ) ∞
      (tangentUnlift P) (Bundle.TotalSpace.proj ⁻¹' P.W) := by
  have h1 := P.hpsi_smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) P.hW_open.uniqueMDiffOn
  have h2 := contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℂ)) (n := ∞)
  rw [modelWithCornersSelf_prod]
  exact h2.comp_contMDiffOn h1

lemma tangentUnlift_tangentLift (P : ParamData) (p : ℂ × ℂ) :
    tangentUnlift P (tangentLift P p) = p := by
  have hpsi_mdiff : MDifferentiableAt 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) P.psi (P.phi p.1) :=
    (P.hpsi_smooth.contMDiffAt (P.hW_open.mem_nhds (P.hphi_mem p.1))).mdifferentiableAt (by simp)
  have hphi_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) P.phi p.1 :=
    P.hphi_smooth.mdifferentiable (by simp) p.1
  have hcomp : mfderiv 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) P.psi (P.phi p.1) ∘L
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) P.phi p.1 = ContinuousLinearMap.id ℝ ℂ := by
    rw [← mfderiv_comp p.1 hpsi_mdiff hphi_mdiff]
    have heq : P.psi ∘ P.phi = id := funext P.hpsi_phi
    rw [heq, mfderiv_id]
    rfl
  change (P.psi (P.phi p.1),
    (mfderivWithin 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) P.psi P.W (P.phi p.1))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) P.phi p.1) p.2)) = p
  rw [mfderivWithin_eq_mfderiv (P.hW_open.uniqueMDiffOn _ (P.hphi_mem p.1)) hpsi_mdiff]
  apply Prod.ext
  · exact P.hpsi_phi p.1
  · exact congrArg (fun L : ℂ →L[ℝ] ℂ => L p.2) hcomp

lemma tangentLift_tangentUnlift (P : ParamData) {v : SphereTangentBundle 2} (hv : v.proj ∈ P.W) :
    tangentLift P (tangentUnlift P v) = v := by
  have hpsi_mdiff : MDifferentiableAt 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) P.psi v.proj :=
    (P.hpsi_smooth.contMDiffAt (P.hW_open.mem_nhds hv)).mdifferentiableAt (by simp)
  have hphi_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) P.phi (P.psi v.proj) :=
    P.hphi_smooth.mdifferentiable (by simp) (P.psi v.proj)
  have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) P.phi (P.psi v.proj) ∘L
      mfderiv 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) P.psi v.proj =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coordinates 2) v.proj) := by
    have h1 := mfderiv_comp v.proj hphi_mdiff hpsi_mdiff
    have hev : (P.phi ∘ P.psi) =ᶠ[𝓝 v.proj] id := by
      filter_upwards [P.hW_open.mem_nhds hv] with x hx
      exact P.hphi_psi x hx
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm
  rcases v with ⟨x, w⟩
  simp only [tangentUnlift, tangentLift, tangentBundleModelSpaceHomeomorph_coe,
    tangentBundleModelSpaceHomeomorph_coe_symm, tangentMap, tangentMapWithin] at *
  rw [mfderivWithin_eq_mfderiv (P.hW_open.uniqueMDiffOn _ hv) hpsi_mdiff]
  have hx : P.phi (P.psi x) = x := P.hphi_psi x hv
  have hcomp_w := congrArg (fun L => L w) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp_w
  exact Bundle.TotalSpace.ext hx (heq_of_eq hcomp_w)

noncomputable def chartPullback (P : ParamData) (c : FoliationChart 2) (p : ℂ × ℂ) : ℂ × ℂ :=
  let q := c.chart (tangentLift P p)
  (coord2ToComplex q.1, coord2ToComplex q.2)

noncomputable def chartPullbackInv (P : ParamData) (c : FoliationChart 2) (q : ℂ × ℂ) : ℂ × ℂ :=
  tangentUnlift P (c.chart.symm (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2))

noncomputable def vertDeriv (P : ParamData) (c : FoliationChart 2) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun v : ℂ => (chartPullback P c (z, v)).2) 0

lemma contDiffAt_chartPullback (P : ParamData) (c : FoliationChart 2) {p : ℂ × ℂ}
    (hp : tangentLift P p ∈ c.chart.source) :
    ContDiffAt ℝ ∞ (chartPullback P c) p := by
  have he : ContMDiff 𝓘(ℝ, Coordinates 2 × Coordinates 2) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : Coordinates 2 × Coordinates 2 => (coord2ToComplex q.1, coord2ToComplex q.2)) :=
    ((coord2ToComplex.contDiff.comp contDiff_fst).prodMk
      (coord2ToComplex.contDiff.comp contDiff_snd)).contMDiff
  have hc : ContMDiffAt ((𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 2)))
      𝓘(ℝ, Coordinates 2 × Coordinates 2) ∞ c.chart (tangentLift P p) :=
    c.smooth_chart.contMDiffAt (c.chart.open_source.mem_nhds hp)
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (chartPullback P c) p :=
    (he.contMDiffAt.comp _ hc).comp p (contMDiff_tangentLift P).contMDiffAt
  exact hcomp.contDiffAt

lemma contDiffAt_chartPullbackInv (P : ParamData) (c : FoliationChart 2) {q : ℂ × ℂ}
    (hq : (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2) ∈ c.chart.target)
    (hW : (c.chart.symm (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2)).proj ∈ P.W) :
    ContDiffAt ℝ ∞ (chartPullbackInv P c) q := by
  have he : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Coordinates 2 × Coordinates 2) ∞
      (fun r : ℂ × ℂ => (coord2ToComplex.symm r.1, coord2ToComplex.symm r.2)) :=
    ((coord2ToComplex.symm.contDiff.comp contDiff_fst).prodMk
      (coord2ToComplex.symm.contDiff.comp contDiff_snd)).contMDiff
  have hc : ContMDiffAt 𝓘(ℝ, Coordinates 2 × Coordinates 2)
      ((𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 2))) ∞ c.chart.symm
      (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2) :=
    c.smooth_inverse.contMDiffAt (c.chart.open_target.mem_nhds hq)
  have hu : ContMDiffAt ((𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 2))) 𝓘(ℝ, ℂ × ℂ) ∞
      (tangentUnlift P) (c.chart.symm (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2)) :=
    (contMDiffOn_tangentUnlift P).contMDiffAt
      ((P.hW_open.preimage (FiberBundle.continuous_proj (Coordinates 2) (TangentSpace 𝓘(ℝ, Coordinates 2)))).mem_nhds hW)
  have huc : ContMDiffAt 𝓘(ℝ, Coordinates 2 × Coordinates 2) 𝓘(ℝ, ℂ × ℂ) ∞
      (tangentUnlift P ∘ c.chart.symm) (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2) :=
    hu.comp _ hc
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      ((tangentUnlift P ∘ c.chart.symm) ∘
        (fun r : ℂ × ℂ => (coord2ToComplex.symm r.1, coord2ToComplex.symm r.2))) q :=
    huc.comp q he.contMDiffAt
  exact hcomp.contDiffAt

lemma chartPullback_snd_locally_const_on_zero (P : ParamData) {F : SmoothFoliation 2} {x₀ : UnitSphere 2}
    (hleaf : F.Leaf (zeroSection 2 x₀) = Set.range (zeroSection 2))
    {c : FoliationChart 2} (hc : c ∈ F.atlas) {z₀ : ℂ}
    (hz₀ : zeroSection 2 (P.phi z₀) ∈ c.chart.source) :
    ∀ᶠ z in 𝓝 z₀, (chartPullback P c (z, 0)).2 = (chartPullback P c (z₀, 0)).2 := by
  set q₀ := chartPullback P c (z₀, 0)
  have hlift0 : tangentLift P (z₀, 0) = zeroSection 2 (P.phi z₀) := tangentLift_zero P z₀
  have hq0_target : (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2) ∈ c.chart.target := by
    have : (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2) = c.chart (zeroSection 2 (P.phi z₀)) := by
      ext <;> simp [q₀, chartPullback, hlift0]
    rw [this]
    exact c.chart.map_source hz₀
  have hsymm0 : c.chart.symm (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2) =
      zeroSection 2 (P.phi z₀) := by
    have : (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2) = c.chart (zeroSection 2 (P.phi z₀)) := by
      ext <;> simp [q₀, chartPullback, hlift0]
    rw [this]
    exact c.chart.left_inv hz₀
  have hW0 : (c.chart.symm (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2)).proj ∈ P.W := by
    rw [hsymm0]; exact P.hphi_mem z₀
  have hInv_smooth : ContDiffAt ℝ ∞ (chartPullbackInv P c) q₀ :=
    contDiffAt_chartPullbackInv P c hq0_target hW0
  have hFwd_smooth : ContDiffAt ℝ ∞ (chartPullback P c) (z₀, 0) :=
    contDiffAt_chartPullback P c (by rwa [hlift0])
  have hInv0 : chartPullbackInv P c q₀ = (z₀, 0) := by
    simp only [chartPullbackInv, hsymm0, ← hlift0, tangentUnlift_tangentLift]
  -- For u near q₀.1, (u, q₀.2) maps under chart.symm into the zero section!
  have hplaque_zero : ∀ᶠ u in 𝓝 q₀.1,
      (chartPullbackInv P c (u, q₀.2)).2 = 0 ∧
      chartPullback P c (chartPullbackInv P c (u, q₀.2)) = (u, q₀.2) := by
    have hcont_pair : Continuous (fun u : ℂ => (coord2ToComplex.symm u, coord2ToComplex.symm q₀.2)) :=
      coord2ToComplex.symm.continuous.prodMk continuous_const
    have hmem_t : ∀ᶠ u in 𝓝 q₀.1, (coord2ToComplex.symm u, coord2ToComplex.symm q₀.2) ∈ c.chart.target :=
      hcont_pair.continuousAt.preimage_mem_nhds (c.chart.open_target.mem_nhds hq0_target)
    have hmem_W : ∀ᶠ u in 𝓝 q₀.1,
        (c.chart.symm (coord2ToComplex.symm u, coord2ToComplex.symm q₀.2)).proj ∈ P.W := by
      have hcont_symm : ContinuousAt
          (fun u : ℂ => (c.chart.symm (coord2ToComplex.symm u, coord2ToComplex.symm q₀.2)).proj) q₀.1 :=
        (FiberBundle.continuous_proj (Coordinates 2) (TangentSpace 𝓘(ℝ, Coordinates 2))).continuousAt.comp
          (ContinuousAt.comp (g := c.chart.symm)
            (c.chart.continuousOn_invFun.continuousAt (c.chart.open_target.mem_nhds hq0_target))
            hcont_pair.continuousAt)
      exact hcont_symm.preimage_mem_nhds (P.hW_open.mem_nhds (by simpa using hW0))
    filter_upwards [hmem_t, hmem_W] with u hu_t hu_W
    set p := c.chart.symm (coord2ToComplex.symm u, coord2ToComplex.symm q₀.2)
    have hp_src : p ∈ c.chart.source := c.chart.map_target hu_t
    have hp_snd : (c.chart p).2 = (c.chart (zeroSection 2 (P.phi z₀))).2 := by
      rw [c.chart.right_inv hu_t]
      simp [q₀, chartPullback, hlift0]
    have hsame : F.SamePlaque (zeroSection 2 (P.phi z₀)) p :=
      ⟨c, hc, hz₀, hp_src, hp_snd.symm⟩
    have hmem_leaf_z0 : zeroSection 2 (P.phi z₀) ∈ F.Leaf (zeroSection 2 x₀) := by
      rw [hleaf]; exact ⟨P.phi z₀, rfl⟩
    have hp_leaf : p ∈ F.Leaf (zeroSection 2 x₀) :=
      Relation.EqvGen.trans _ _ _ hmem_leaf_z0 (Relation.EqvGen.rel _ _ hsame)
    rw [hleaf] at hp_leaf
    obtain ⟨x, hx⟩ := hp_leaf
    have hp_snd0 : (tangentUnlift P p).2 = 0 := by
      rw [← hx]
      change (mfderivWithin 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, ℂ) P.psi P.W x) 0 = 0
      exact map_zero _
    refine ⟨hp_snd0, ?_⟩
    change (coord2ToComplex (c.chart (tangentLift P (tangentUnlift P p))).1,
      coord2ToComplex (c.chart (tangentLift P (tangentUnlift P p))).2) = (u, q₀.2)
    rw [tangentLift_tangentUnlift P hu_W]
    simp only [p, c.chart.right_inv hu_t, ContinuousLinearEquiv.apply_symm_apply]
  -- Let g(u) = (chartPullbackInv P c (u, q₀.2)).1 and f(z) = (chartPullback P c (z, 0)).1
  let g : ℂ → ℂ := fun u => (chartPullbackInv P c (u, q₀.2)).1
  let f : ℂ → ℂ := fun z => (chartPullback P c (z, 0)).1
  have hInv_smooth' : ContDiffAt ℝ ∞ (chartPullbackInv P c) (q₀.1, q₀.2) := hInv_smooth
  have hg_smooth : ContDiffAt ℝ ∞ g q₀.1 :=
    (hInv_smooth'.comp q₀.1 (contDiffAt_id.prodMk contDiffAt_const)).fst
  have hf_smooth : ContDiffAt ℝ ∞ f z₀ :=
    (hFwd_smooth.comp z₀ (contDiffAt_id.prodMk contDiffAt_const)).fst
  have hg0 : g q₀.1 = z₀ := congrArg Prod.fst hInv0
  have hfg : ∀ᶠ u in 𝓝 q₀.1, f (g u) = u := by
    filter_upwards [hplaque_zero] with u ⟨h2, h1⟩
    have hpair : chartPullbackInv P c (u, q₀.2) = (g u, 0) := Prod.ext rfl h2
    rw [hpair] at h1
    exact congrArg Prod.fst h1
  have hdg_inj : Function.Injective (fderiv ℝ g q₀.1) := by
    have hcomp : (fderiv ℝ f z₀).comp (fderiv ℝ g q₀.1) = ContinuousLinearMap.id ℝ ℂ := by
      have hdf : HasFDerivAt f (fderiv ℝ f z₀) z₀ :=
        (hf_smooth.differentiableAt (by simp)).hasFDerivAt
      have hdg : HasFDerivAt g (fderiv ℝ g q₀.1) q₀.1 :=
        (hg_smooth.differentiableAt (by simp)).hasFDerivAt
      have hdf' : HasFDerivAt f (fderiv ℝ f z₀) (g q₀.1) := by
        rw [hg0]; exact hdf
      have h1 : HasFDerivAt (f ∘ g) ((fderiv ℝ f z₀).comp (fderiv ℝ g q₀.1)) q₀.1 :=
        hdf'.comp q₀.1 hdg
      have h2 : HasFDerivAt (f ∘ g) (ContinuousLinearMap.id ℝ ℂ) q₀.1 :=
        (hasFDerivAt_id q₀.1).congr_of_eventuallyEq hfg
      exact h1.unique h2
    intro v1 v2 hv
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v1) hcomp
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v2) hcomp
    have h1 : fderiv ℝ f z₀ (fderiv ℝ g q₀.1 v1) = v1 := by
      simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L v1) hcomp
    have h2 : fderiv ℝ f z₀ (fderiv ℝ g q₀.1 v2) = v2 := by
      simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L v2) hcomp
    rw [← h1, ← h2, hv]
  have hdg_bij : Function.Bijective (fderiv ℝ g q₀.1) :=
    ⟨hdg_inj, LinearMap.injective_iff_surjective.mp hdg_inj⟩
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ g q₀.1).toLinearMap hdg_bij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt g (e : ℂ →L[ℝ] ℂ) q₀.1 := by
    have h := hg_smooth.hasStrictFDerivAt (by simp)
    have heq : fderiv ℝ g q₀.1 = (e : ℂ →L[ℝ] ℂ) := by ext v; rfl
    rwa [heq] at h
  have hmap_nhds : Filter.map g (𝓝 q₀.1) = 𝓝 z₀ := by
    rw [← hg0]
    exact hstrict.map_nhds_eq_of_equiv
  have hmem_image : g '' {u | (chartPullbackInv P c (u, q₀.2)).2 = 0 ∧
      chartPullback P c (chartPullbackInv P c (u, q₀.2)) = (u, q₀.2)} ∈ 𝓝 z₀ := by
    rw [← hmap_nhds]
    exact Filter.image_mem_map hplaque_zero
  filter_upwards [hmem_image] with z hz
  obtain ⟨u, ⟨hu2, hu1⟩, rfl⟩ := hz
  have hpair : chartPullbackInv P c (u, q₀.2) = (g u, 0) := Prod.ext rfl hu2
  rw [hpair] at hu1
  simpa [q₀] using congrArg Prod.snd hu1

lemma vertDeriv_isUnit (P : ParamData) {F : SmoothFoliation 2} {x₀ : UnitSphere 2}
    (hleaf : F.Leaf (zeroSection 2 x₀) = Set.range (zeroSection 2))
    {c : FoliationChart 2} (hc : c ∈ F.atlas) {z₀ : ℂ}
    (hz₀ : zeroSection 2 (P.phi z₀) ∈ c.chart.source) :
    IsUnit (vertDeriv P c z₀) := by
  have hlift0 : tangentLift P (z₀, 0) = zeroSection 2 (P.phi z₀) := tangentLift_zero P z₀
  have hFwd_smooth : ContDiffAt ℝ ∞ (chartPullback P c) (z₀, 0) :=
    contDiffAt_chartPullback P c (by rwa [hlift0])
  set q₀ := chartPullback P c (z₀, 0)
  have hq0_target : (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2) ∈ c.chart.target := by
    have : (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2) = c.chart (zeroSection 2 (P.phi z₀)) := by
      ext <;> simp [q₀, chartPullback, hlift0]
    rw [this]; exact c.chart.map_source hz₀
  have hsymm0 : c.chart.symm (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2) =
      zeroSection 2 (P.phi z₀) := by
    have : (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2) = c.chart (zeroSection 2 (P.phi z₀)) := by
      ext <;> simp [q₀, chartPullback, hlift0]
    rw [this]; exact c.chart.left_inv hz₀
  have hW0 : (c.chart.symm (coord2ToComplex.symm q₀.1, coord2ToComplex.symm q₀.2)).proj ∈ P.W := by
    rw [hsymm0]; exact P.hphi_mem z₀
  have hInv_smooth : ContDiffAt ℝ ∞ (chartPullbackInv P c) q₀ :=
    contDiffAt_chartPullbackInv P c hq0_target hW0
  have hInv0 : chartPullbackInv P c q₀ = (z₀, 0) := by
    simp only [chartPullbackInv, hsymm0, ← hlift0, tangentUnlift_tangentLift]
  have hFwdInv : ∀ᶠ q in 𝓝 q₀, chartPullback P c (chartPullbackInv P c q) = q := by
    have hcont_pair : Continuous (fun q : ℂ × ℂ => (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2)) :=
      (coord2ToComplex.symm.continuous.comp continuous_fst).prodMk
        (coord2ToComplex.symm.continuous.comp continuous_snd)
    have hmem_t : ∀ᶠ q in 𝓝 q₀, (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2) ∈ c.chart.target :=
      hcont_pair.continuousAt.preimage_mem_nhds (c.chart.open_target.mem_nhds hq0_target)
    have hmem_W : ∀ᶠ q in 𝓝 q₀,
        (c.chart.symm (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2)).proj ∈ P.W := by
      have hcont_symm : ContinuousAt
          (fun q : ℂ × ℂ => (c.chart.symm (coord2ToComplex.symm q.1, coord2ToComplex.symm q.2)).proj) q₀ :=
        (FiberBundle.continuous_proj (Coordinates 2) (TangentSpace 𝓘(ℝ, Coordinates 2))).continuousAt.comp
          (ContinuousAt.comp (g := c.chart.symm)
            (c.chart.continuousOn_invFun.continuousAt (c.chart.open_target.mem_nhds hq0_target))
            hcont_pair.continuousAt)
      exact hcont_symm.preimage_mem_nhds (P.hW_open.mem_nhds (by simpa using hW0))
    filter_upwards [hmem_t, hmem_W] with q hqt hqW
    simp only [chartPullback, chartPullbackInv, tangentLift_tangentUnlift P hqW]
    rw [c.chart.right_inv hqt]
    simp
  -- Total derivative of chartPullback at (z₀, 0) is surjective
  set D := fderiv ℝ (chartPullback P c) (z₀, 0)
  have hD_surj : Function.Surjective D := by
    have hD_comp : D.comp (fderiv ℝ (chartPullbackInv P c) q₀) = ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
      have hFwd_at : HasFDerivAt (chartPullback P c) D (chartPullbackInv P c q₀) := by
        rw [hInv0]
        exact (hFwd_smooth.differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt (chartPullback P c ∘ chartPullbackInv P c)
          (D.comp (fderiv ℝ (chartPullbackInv P c) q₀)) q₀ :=
        hFwd_at.comp q₀ (hInv_smooth.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (chartPullback P c ∘ chartPullbackInv P c)
          (ContinuousLinearMap.id ℝ (ℂ × ℂ)) q₀ :=
        (hasFDerivAt_id q₀).congr_of_eventuallyEq hFwdInv
      exact h1.unique h2
    intro y
    refine ⟨fderiv ℝ (chartPullbackInv P c) q₀ y, ?_⟩
    simpa using congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L y) hD_comp
  -- Horizontal derivative of snd component is 0
  have hloc := chartPullback_snd_locally_const_on_zero P hleaf hc hz₀
  have hhoriz0 : ∀ dz : ℂ, (D (dz, 0)).2 = 0 := by
    have h1 : HasFDerivAt (fun z : ℂ => (chartPullback P c (z, 0)).2)
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))) z₀ := by
      have hfst : HasFDerivAt (fun z : ℂ => (z, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ) z₀ :=
        (hasFDerivAt_id z₀).prodMk (hasFDerivAt_const 0 z₀)
      exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp z₀
        ((hFwd_smooth.differentiableAt (by simp)).hasFDerivAt.comp z₀ hfst)
    have h2 : HasFDerivAt (fun z : ℂ => (chartPullback P c (z, 0)).2) (0 : ℂ →L[ℝ] ℂ) z₀ :=
      (hasFDerivAt_const q₀.2 z₀).congr_of_eventuallyEq hloc
    have hEq := h1.unique h2
    intro dz
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L dz) hEq
  -- Vertical derivative of snd component is vertDeriv P c z₀
  have hvert_eq : ∀ dv : ℂ, (D (0, dv)).2 = vertDeriv P c z₀ dv := by
    have h1 : HasFDerivAt (fun v : ℂ => (chartPullback P c (z₀, v)).2)
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) 0 := by
      have hsnd : HasFDerivAt (fun v : ℂ => (z₀, v)) (ContinuousLinearMap.inr ℝ ℂ ℂ) 0 :=
        (hasFDerivAt_const z₀ 0).prodMk (hasFDerivAt_id 0)
      exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp 0
        ((hFwd_smooth.differentiableAt (by simp)).hasFDerivAt.comp 0 hsnd)
    have hEq : vertDeriv P c z₀ =
        (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) :=
      h1.fderiv
    intro dv
    rw [hEq]; rfl
  -- Hence vertDeriv P c z₀ is surjective, hence bijective, hence IsUnit!
  have hsurj : Function.Surjective (vertDeriv P c z₀) := by
    intro w
    obtain ⟨⟨dz, dv⟩, hdv⟩ := hD_surj (0, w)
    refine ⟨dv, ?_⟩
    have hsplit : (dz, dv) = (dz, (0 : ℂ)) + ((0 : ℂ), dv) := by ext <;> simp
    have h2 : w = (D (dz, dv)).2 := by rw [hdv]
    rw [hsplit, map_add, Prod.snd_add, hhoriz0 dz, zero_add, hvert_eq dv] at h2
    exact h2.symm
  have hbij : Function.Bijective (vertDeriv P c z₀) :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (vertDeriv P c z₀).toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
    by ext x; simp, by ext x; simp⟩, rfl⟩

lemma continuousOn_vertDeriv (P : ParamData) (c : FoliationChart 2) :
    ContinuousOn (vertDeriv P c) {z : ℂ | zeroSection 2 (P.phi z) ∈ c.chart.source} := by
  intro z₀ hz₀
  have hopen : IsOpen {z : ℂ | zeroSection 2 (P.phi z) ∈ c.chart.source} :=
    c.chart.open_source.preimage (continuous_zeroSection_phi P)
  have hsmooth : ContDiffAt ℝ ∞ (chartPullback P c) (z₀, 0) :=
    contDiffAt_chartPullback P c (by rwa [tangentLift_zero])
  have hfderiv_cont : ContinuousAt (fderiv ℝ (fun p : ℂ × ℂ => (chartPullback P c p).2)) (z₀, 0) :=
    (contDiffAt_snd.comp (z₀, 0) hsmooth).continuousAt_fderiv (by simp)
  have hcomp_cont : ContinuousAt
      (fun z : ℂ => (fderiv ℝ (fun p : ℂ × ℂ => (chartPullback P c p).2) (z, 0)).comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ)) z₀ := by
    have hclm : Continuous (fun L : ℂ × ℂ →L[ℝ] ℂ => L.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) :=
      (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip (ContinuousLinearMap.inr ℝ ℂ ℂ) |>.continuous
    have hz0_cont : ContinuousAt (fun z : ℂ => (z, (0 : ℂ))) z₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact hclm.continuousAt.comp (ContinuousAt.comp (f := fun z : ℂ => (z, (0 : ℂ))) hfderiv_cont hz0_cont)
  refine hcomp_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz₀)] with z hz
    have hsm : ContDiffAt ℝ ∞ (chartPullback P c) (z, 0) :=
      contDiffAt_chartPullback P c (by rwa [tangentLift_zero])
    have hsnd : HasFDerivAt (fun v : ℂ => (z, v)) (ContinuousLinearMap.inr ℝ ℂ ℂ) 0 :=
      (hasFDerivAt_const z 0).prodMk (hasFDerivAt_id 0)
    have h1 : HasFDerivAt (fun v : ℂ => (chartPullback P c (z, v)).2)
        ((fderiv ℝ (fun p : ℂ × ℂ => (chartPullback P c p).2) (z, 0)).comp
          (ContinuousLinearMap.inr ℝ ℂ ℂ)) 0 :=
      ((contDiffAt_snd.comp (z, 0) hsm).differentiableAt (by simp)).hasFDerivAt.comp 0 hsnd
    exact h1.fderiv
  · have hsnd : HasFDerivAt (fun v : ℂ => (z₀, v)) (ContinuousLinearMap.inr ℝ ℂ ℂ) 0 :=
      (hasFDerivAt_const z₀ 0).prodMk (hasFDerivAt_id 0)
    have h1 : HasFDerivAt (fun v : ℂ => (chartPullback P c (z₀, v)).2)
        ((fderiv ℝ (fun p : ℂ × ℂ => (chartPullback P c p).2) (z₀, 0)).comp
          (ContinuousLinearMap.inr ℝ ℂ ℂ)) 0 :=
      ((contDiffAt_snd.comp (z₀, 0) hsmooth).differentiableAt (by simp)).hasFDerivAt.comp 0 hsnd
    exact h1.fderiv

lemma vertDeriv_compatible (P : ParamData) {F : SmoothFoliation 2} {x₀ : UnitSphere 2}
    (hleaf : F.Leaf (zeroSection 2 x₀) = Set.range (zeroSection 2))
    {a b : FoliationChart 2} (ha : a ∈ F.atlas) (hb : b ∈ F.atlas) {z₀ : ℂ}
    (hza : zeroSection 2 (P.phi z₀) ∈ a.chart.source)
    (hzb : zeroSection 2 (P.phi z₀) ∈ b.chart.source) :
    ∃ T : ℂ →L[ℝ] ℂ, ∀ᶠ z in 𝓝 z₀, vertDeriv P b z = T.comp (vertDeriv P a z) := by
  obtain ⟨U, hU_open, hpU, hU_sub, hU_compat⟩ := F.compatible a ha b hb
    (zeroSection 2 (P.phi z₀)) ⟨hza, hzb⟩
  set u₀ := (chartPullback P a (z₀, 0)).1
  set y₀ := (chartPullback P a (z₀, 0)).2
  let τ : ℂ → ℂ := fun y =>
    coord2ToComplex (b.chart (a.chart.symm (coord2ToComplex.symm u₀, coord2ToComplex.symm y))).2
  have ha0 : (coord2ToComplex.symm u₀, coord2ToComplex.symm y₀) = a.chart (zeroSection 2 (P.phi z₀)) := by
    ext <;> simp [u₀, y₀, chartPullback, tangentLift_zero]
  have ha0_target : (coord2ToComplex.symm u₀, coord2ToComplex.symm y₀) ∈ a.chart.target := by
    rw [ha0]; exact a.chart.map_source hza
  have hsymm0 : a.chart.symm (coord2ToComplex.symm u₀, coord2ToComplex.symm y₀) =
      zeroSection 2 (P.phi z₀) := by
    rw [ha0]; exact a.chart.left_inv hza
  have hτ_smooth : ContDiffAt ℝ ∞ τ y₀ := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2 × Coordinates 2) ∞
        (fun y : ℂ => (coord2ToComplex.symm u₀, coord2ToComplex.symm y)) :=
      (contDiff_const.prodMk coord2ToComplex.symm.contDiff).contMDiff
    have h2 : ContMDiffAt 𝓘(ℝ, Coordinates 2 × Coordinates 2)
        ((𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 2))) ∞ a.chart.symm
        (coord2ToComplex.symm u₀, coord2ToComplex.symm y₀) :=
      a.smooth_inverse.contMDiffAt (a.chart.open_target.mem_nhds ha0_target)
    have h3 : ContMDiffAt ((𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 2)))
        𝓘(ℝ, Coordinates 2 × Coordinates 2) ∞ b.chart (zeroSection 2 (P.phi z₀)) :=
      b.smooth_chart.contMDiffAt (b.chart.open_source.mem_nhds hzb)
    have h3' : ContMDiffAt ((𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 2)))
        𝓘(ℝ, Coordinates 2 × Coordinates 2) ∞ b.chart
        (a.chart.symm (coord2ToComplex.symm u₀, coord2ToComplex.symm y₀)) := by
      rw [hsymm0]; exact h3
    have h4 : ContMDiff 𝓘(ℝ, Coordinates 2 × Coordinates 2) 𝓘(ℝ, ℂ) ∞
        (fun q : Coordinates 2 × Coordinates 2 => coord2ToComplex q.2) :=
      (coord2ToComplex.contDiff.comp contDiff_snd).contMDiff
    have h32 : ContMDiffAt 𝓘(ℝ, Coordinates 2 × Coordinates 2) 𝓘(ℝ, Coordinates 2 × Coordinates 2) ∞
        (b.chart ∘ a.chart.symm) (coord2ToComplex.symm u₀, coord2ToComplex.symm y₀) :=
      h3'.comp _ h2
    have h432 : ContMDiffAt 𝓘(ℝ, Coordinates 2 × Coordinates 2) 𝓘(ℝ, ℂ) ∞
        (fun q : Coordinates 2 × Coordinates 2 => coord2ToComplex (b.chart (a.chart.symm q)).2)
        (coord2ToComplex.symm u₀, coord2ToComplex.symm y₀) :=
      h4.contMDiffAt.comp _ h32
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        ((fun q : Coordinates 2 × Coordinates 2 => coord2ToComplex (b.chart (a.chart.symm q)).2) ∘
          (fun y : ℂ => (coord2ToComplex.symm u₀, coord2ToComplex.symm y))) y₀ :=
      h432.comp y₀ h1.contMDiffAt
    exact hcomp.contDiffAt
  refine ⟨fderiv ℝ τ y₀, ?_⟩
  -- For (z, v) near (z₀, 0), (chartPullback P b (z, v)).2 = τ ((chartPullback P a (z, v)).2)
  have hpair_eq : ∀ᶠ p in 𝓝 (z₀, (0 : ℂ)),
      (chartPullback P b p).2 = τ ((chartPullback P a p).2) := by
    have hlift_cont : ContinuousAt (tangentLift P) (z₀, 0) := (contMDiff_tangentLift P).continuous.continuousAt
    have hmemU : ∀ᶠ p in 𝓝 (z₀, (0 : ℂ)), tangentLift P p ∈ U :=
      hlift_cont.preimage_mem_nhds (hU_open.mem_nhds (by rwa [tangentLift_zero]))
    have hpa_cont : ContinuousAt (fun p : ℂ × ℂ => (chartPullback P a p).2) (z₀, 0) :=
      (contDiffAt_snd.comp (z₀, 0) (contDiffAt_chartPullback P a (by rwa [tangentLift_zero]))).continuousAt
    have hpair_cont : ContinuousAt
        (fun y : ℂ => (coord2ToComplex.symm u₀, coord2ToComplex.symm y)) y₀ :=
      (continuous_const.prodMk coord2ToComplex.symm.continuous).continuousAt
    have hsymm_cont : ContinuousAt
        (fun y : ℂ => a.chart.symm (coord2ToComplex.symm u₀, coord2ToComplex.symm y)) y₀ :=
      ContinuousAt.comp (g := a.chart.symm)
        (a.chart.continuousOn_invFun.continuousAt (a.chart.open_target.mem_nhds ha0_target)) hpair_cont
    have hmemU2 : ∀ᶠ p in 𝓝 (z₀, (0 : ℂ)),
        a.chart.symm (coord2ToComplex.symm u₀, coord2ToComplex.symm (chartPullback P a p).2) ∈ U := by
      have hcomp : ContinuousAt
          (fun p : ℂ × ℂ => a.chart.symm (coord2ToComplex.symm u₀, coord2ToComplex.symm (chartPullback P a p).2))
          (z₀, 0) :=
        ContinuousAt.comp (g := fun y : ℂ => a.chart.symm (coord2ToComplex.symm u₀, coord2ToComplex.symm y))
          hsymm_cont hpa_cont
      exact hcomp.preimage_mem_nhds (hU_open.mem_nhds (by simpa [y₀, hsymm0] using hpU))
    have hmem_t : ∀ᶠ p in 𝓝 (z₀, (0 : ℂ)),
        (coord2ToComplex.symm u₀, coord2ToComplex.symm (chartPullback P a p).2) ∈ a.chart.target := by
      have hcomp : ContinuousAt
          (fun p : ℂ × ℂ => (coord2ToComplex.symm u₀, coord2ToComplex.symm (chartPullback P a p).2))
          (z₀, 0) :=
        ContinuousAt.comp (g := fun y : ℂ => (coord2ToComplex.symm u₀, coord2ToComplex.symm y))
          hpair_cont hpa_cont
      exact hcomp.preimage_mem_nhds (a.chart.open_target.mem_nhds ha0_target)
    filter_upwards [hmemU, hmemU2, hmem_t] with p hp1 hp2 hpt
    have hsame : (a.chart (tangentLift P p)).2 =
        (a.chart (a.chart.symm (coord2ToComplex.symm u₀, coord2ToComplex.symm (chartPullback P a p).2))).2 := by
      rw [a.chart.right_inv hpt]
      simp [chartPullback]
    have hbeq := hU_compat (tangentLift P p) hp1 _ hp2 hsame
    simp only [chartPullback, τ, hbeq]
  -- Convert nhds (z₀, 0) to eventually in z, eventually in v
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hpair_eq
  obtain ⟨P1, hP1, P2, hP2, hP12⟩ := hpair_eq
  have hloc := chartPullback_snd_locally_const_on_zero P hleaf ha hza
  have hza_nhd : ∀ᶠ z in 𝓝 z₀, zeroSection 2 (P.phi z) ∈ a.chart.source :=
    (continuous_zeroSection_phi P).continuousAt.preimage_mem_nhds (a.chart.open_source.mem_nhds hza)
  filter_upwards [hP1, hloc, hza_nhd] with z hzP1 hzloc hza'
  have hev_v : (fun v : ℂ => (chartPullback P b (z, v)).2) =ᶠ[𝓝 0]
      (τ ∘ fun v : ℂ => (chartPullback P a (z, v)).2) := by
    filter_upwards [hP2] with v hvP2
    exact hP12 hzP1 hvP2
  have hda : HasFDerivAt (fun v : ℂ => (chartPullback P a (z, v)).2) (vertDeriv P a z) 0 := by
    have hsm := contDiffAt_chartPullback P a (by rwa [tangentLift_zero])
    exact ((contDiffAt_snd.comp (z, 0) hsm).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasFDerivAt
  have hdτ : HasFDerivAt τ (fderiv ℝ τ y₀) ((chartPullback P a (z, 0)).2) := by
    rw [hzloc]
    exact (hτ_smooth.differentiableAt (by simp)).hasFDerivAt
  exact ((hdτ.comp 0 hda).congr_of_eventuallyEq hev_v).fderiv

/-! ### Part 5: Gluing vertDeriv on [-1, 1] × [-1, 1] and comparing N and S -/

def squareToComplex (p : ℝ × ℝ) : ℂ := ⟨2 * p.1 - 1, 2 * p.2 - 1⟩

noncomputable def complexToSquare (z : ℂ) : ℝ × ℝ := ((z.re + 1) / 2, (z.im + 1) / 2)

lemma squareToComplex_complexToSquare (z : ℂ) : squareToComplex (complexToSquare z) = z := by
  apply Complex.ext <;> simp [squareToComplex, complexToSquare] <;> ring

lemma complexToSquare_squareToComplex (p : ℝ × ℝ) : complexToSquare (squareToComplex p) = p := by
  ext <;> simp [squareToComplex, complexToSquare]

lemma closedBall_subset_square :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, complexToSquare z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hre : |z.re| ≤ 1 := le_trans (Complex.abs_re_le_norm z) hz
  have him : |z.im| ≤ 1 := le_trans (Complex.abs_im_le_norm z) hz
  rw [abs_le] at hre him
  simp only [complexToSquare, Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma exists_glued_frame (P : ParamData) {F : SmoothFoliation 2} {x₀ : UnitSphere 2}
    (hleaf : F.Leaf (zeroSection 2 x₀) = Set.range (zeroSection 2)) :
    ∃ G : ℂ → (ℂ →L[ℝ] ℂ),
      ContinuousOn G (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.closedBall 0 1, IsUnit (G z)) ∧
      (∀ z ∈ Metric.closedBall 0 1, ∀ c ∈ F.atlas,
        zeroSection 2 (P.phi z) ∈ c.chart.source →
        ∃ T : ℂ →L[ℝ] ℂ, ∀ᶠ w in 𝓝[Metric.closedBall 0 1] z,
          G w = T.comp (vertDeriv P c w)) := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hsq_cont : Continuous squareToComplex :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        ((continuous_const.mul continuous_snd).sub continuous_const))
  have hcsq_cont : Continuous complexToSquare :=
    ((Complex.reCLM.continuous.add continuous_const).div_const 2).prodMk
      ((Complex.imCLM.continuous.add continuous_const).div_const 2)
  -- Open cover of S by chart pullbacks
  have hcov : ∀ p ∈ S, ∃ c ∈ F.atlas, zeroSection 2 (P.phi (squareToComplex p)) ∈ c.chart.source :=
    fun p _ => F.covers (zeroSection 2 (P.phi (squareToComplex p)))
  let U : F.atlas → Set (ℝ × ℝ) := fun c =>
    {p | zeroSection 2 (P.phi (squareToComplex p)) ∈ c.1.chart.source}
  have hU_open : ∀ c : F.atlas, IsOpen (U c) := fun c =>
    c.1.chart.open_source.preimage ((continuous_zeroSection_phi P).comp hsq_cont)
  have hS_sub : S ⊆ ⋃ c : F.atlas, U c := by
    intro p hp
    obtain ⟨c, hc, hmem⟩ := hcov p hp
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hmem⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.prod isCompact_Icc) hU_open hS_sub
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h
    have h0 : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0, Nat.cast_zero] at hN_gt
    linarith [div_pos one_pos hδ_pos]
  have hinv_lt : 1 / (N : ℝ) < δ := by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN']
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  have hcell_sub_S : ∀ a b : Fin N, gridCell N a b ⊆ S := by
    intro a b p ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have ha : ((a : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN']; exact_mod_cast a.2
    have hb : ((b : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN']; exact_mod_cast b.2
    exact ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN'.le) h1l, le_trans h1u ha⟩,
      ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN'.le) h2l, le_trans h2u hb⟩⟩
  have hcell_chart : ∀ a b : Fin N, ∃ c : F.atlas, gridCell N a b ⊆ U c := by
    intro a b
    have hvS := hcell_sub_S a b (gridVertex_mem_gridCell_self hN_pos a b)
    obtain ⟨c, hc⟩ := hleb (gridVertex N a b) hvS
    exact ⟨c, (gridCell_subset_ball hN_pos a b hinv_lt).trans hc⟩
  choose ch hch using hcell_chart
  -- Define unit-valued vertDeriv on each cell
  classical
  let f : Fin N → Fin N → ℝ × ℝ → (ℂ →L[ℝ] ℂ)ˣ := fun a b p =>
    if hp : p ∈ gridCell N a b then
      (vertDeriv_isUnit P hleaf (ch a b).2 (hch a b hp)).unit
    else 1
  have hf_val : ∀ a b : Fin N, ∀ p ∈ gridCell N a b,
      (f a b p : ℂ →L[ℝ] ℂ) = vertDeriv P (ch a b).1 (squareToComplex p) := by
    intro a b p hp
    simp only [f, dif_pos hp, IsUnit.unit_spec]
  -- Compatibility on overlaps
  have hcompat : ∀ a b a' b' : Fin N,
      ∀ p ∈ gridCell N a b ∩ gridCell N a' b',
      ∀ q ∈ gridCell N a b ∩ gridCell N a' b',
      f a' b' p * (f a b p)⁻¹ = f a' b' q * (f a b q)⁻¹ := by
    intro a b a' b' p hp q hq
    apply Units.ext
    apply isLocallyConstant_const_of_isPreconnected (isPreconnected_gridCell_inter N a b a' b')
      (f := fun x => ((f a' b' x * (f a b x)⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) : ℂ →L[ℝ] ℂ)) _ q hq p hp
    intro x ⟨hx1, hx2⟩
    obtain ⟨T, hT⟩ := vertDeriv_compatible P hleaf (ch a b).2 (ch a' b').2
      (hch a b hx1) (hch a' b' hx2)
    have hT' : ∀ᶠ y in 𝓝 x, vertDeriv P (ch a' b').1 (squareToComplex y) =
        T.comp (vertDeriv P (ch a b).1 (squareToComplex y)) :=
      hsq_cont.continuousAt.eventually hT
    rw [eventually_nhds_iff] at hT'
    obtain ⟨V, hV, hV_open, hxV⟩ := hT'
    refine ⟨V, hV_open, hxV, fun y ⟨hyV, hy1, hy2⟩ => ?_⟩
    have hratio : ∀ r ∈ gridCell N a b ∩ gridCell N a' b', r ∈ V →
        ((f a' b' r * (f a b r)⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) : ℂ →L[ℝ] ℂ) = T := by
      intro r ⟨hr1, hr2⟩ hrV
      have h1 : (f a' b' r : ℂ →L[ℝ] ℂ) = T * (f a b r : ℂ →L[ℝ] ℂ) := by
        rw [hf_val a' b' r hr2, hf_val a b r hr1]
        exact hV r hrV
      calc
        ((f a' b' r * (f a b r)⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) : ℂ →L[ℝ] ℂ)
            = (f a' b' r : ℂ →L[ℝ] ℂ) * ((f a b r)⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) := rfl
        _ = (T * (f a b r : ℂ →L[ℝ] ℂ)) * ((f a b r)⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) := by rw [h1]
        _ = T * ((f a b r : ℂ →L[ℝ] ℂ) * ((f a b r)⁻¹ : (ℂ →L[ℝ] ℂ)ˣ)) := mul_assoc _ _ _
        _ = T := by rw [Units.mul_inv, mul_one]
    rw [hratio y ⟨hy1, hy2⟩ hyV, hratio x ⟨hx1, hx2⟩ hxV]
  obtain ⟨c_mul, hc_mul⟩ := grid_glue_group hN_pos f hcompat
  let G_sq : ℝ × ℝ → (ℂ →L[ℝ] ℂ)ˣ := fun p =>
    if h : ∃ ab : Fin N × Fin N, p ∈ gridCell N ab.1 ab.2 then
      c_mul (Classical.choose h).1 (Classical.choose h).2 *
        f (Classical.choose h).1 (Classical.choose h).2 p
    else 1
  have hG_sq_eq : ∀ a b : Fin N, ∀ p ∈ gridCell N a b,
      G_sq p = c_mul a b * f a b p := by
    intro a b p hp
    have hex : ∃ ab : Fin N × Fin N, p ∈ gridCell N ab.1 ab.2 := ⟨(a, b), hp⟩
    simp only [G_sq, dif_pos hex]
    exact hc_mul (Classical.choose hex).1 (Classical.choose hex).2 a b p
      ⟨Classical.choose_spec hex, hp⟩
  have hG_sq_cont : ContinuousOn (fun p => (G_sq p : ℂ →L[ℝ] ℂ)) S := by
    have hunion : ContinuousOn (fun p => (G_sq p : ℂ →L[ℝ] ℂ))
        (⋃ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), gridCell N ab.1 ab.2) := by
      apply continuousOn_finset_biUnion_of_isClosed
      · intro ab _; exact isClosed_gridCell N ab.1 ab.2
      · intro ab _
        have hfv : ContinuousOn (fun p => (c_mul ab.1 ab.2 : ℂ →L[ℝ] ℂ) *
            vertDeriv P (ch ab.1 ab.2).1 (squareToComplex p)) (gridCell N ab.1 ab.2) :=
          continuousOn_const.mul ((continuousOn_vertDeriv P (ch ab.1 ab.2).1).comp hsq_cont.continuousOn
            (fun p hp => hch ab.1 ab.2 hp))
        exact hfv.congr (fun p hp => by
          rw [hG_sq_eq ab.1 ab.2 p hp, Units.val_mul, hf_val ab.1 ab.2 p hp])
    refine hunion.mono ?_
    intro p hp
    obtain ⟨ab, hab⟩ := Set.mem_iUnion.mp (unitSquare_subset_iUnion_gridCell hN_pos hp)
    exact Set.mem_biUnion (Finset.mem_univ ab) hab
  refine ⟨fun z => (G_sq (complexToSquare z) : ℂ →L[ℝ] ℂ), ?_, ?_, ?_⟩
  · exact hG_sq_cont.comp hcsq_cont.continuousOn closedBall_subset_square
  · intro z _; exact (G_sq (complexToSquare z)).isUnit
  · intro z hz c hc hzc
    set p := complexToSquare z
    have hpS : p ∈ S := closedBall_subset_square z hz
    -- For each cell containing p, G_sq agrees with c_mul ab * vertDeriv (ch ab),
    -- and vertDeriv (ch ab) = T_ab * vertDeriv c near z.
    -- Since all cells containing p agree at p, all c_mul ab * T_ab equal G_sq p * (vertDeriv c z)⁻¹!
    let F_p : Finset (Fin N × Fin N) := Finset.univ.filter (fun ab => p ∈ gridCell N ab.1 ab.2)
    have hT_ab : ∀ ab ∈ F_p, ∃ T : ℂ →L[ℝ] ℂ, ∀ᶠ w in 𝓝 z,
        vertDeriv P (ch ab.1 ab.2).1 w = T.comp (vertDeriv P c w) := by
      intro ab hab
      have hpab : p ∈ gridCell N ab.1 ab.2 := (Finset.mem_filter.mp hab).2
      have hz_ch : zeroSection 2 (P.phi z) ∈ (ch ab.1 ab.2).1.chart.source := by
        have hmem : zeroSection 2 (P.phi (squareToComplex p)) ∈ (ch ab.1 ab.2).1.chart.source :=
          hch ab.1 ab.2 hpab
        rwa [squareToComplex_complexToSquare] at hmem
      exact vertDeriv_compatible P hleaf hc (ch ab.1 ab.2).2 hzc hz_ch
    choose T_ab hT_ab using fun ab : F_p => hT_ab ab.1 ab.2
    have hV_all : ∀ᶠ w in 𝓝 z, ∀ ab : F_p,
        vertDeriv P (ch ab.1.1 ab.1.2).1 w = (T_ab ab).comp (vertDeriv P c w) :=
      Filter.eventually_all.mpr hT_ab
    -- Complement of cells not containing p is an open nhd of p
    let U_p : Set (ℝ × ℝ) := (⋃ ab ∈ (Finset.univ \ F_p), gridCell N ab.1 ab.2)ᶜ
    have hUp_open : IsOpen U_p :=
      (isClosed_biUnion_finset (fun ab _ => isClosed_gridCell N ab.1 ab.2)).isOpen_compl
    have hpUp : p ∈ U_p := by
      simp only [U_p, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      intro ab hab hmem
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, F_p, Finset.mem_filter] at hab
      exact hab hmem
    have hUc_nhd : ∀ᶠ w in 𝓝 z, complexToSquare w ∈ U_p :=
      hcsq_cont.continuousAt.preimage_mem_nhds (hUp_open.mem_nhds hpUp)
    -- Let T0 = (G_sq p) * (vertDeriv c z)⁻¹
    let uc := (vertDeriv_isUnit P hleaf hc hzc).unit
    refine ⟨(G_sq p : ℂ →L[ℝ] ℂ) * (uc⁻¹ : (ℂ →L[ℝ] ℂ)ˣ), ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hV_all.and hUc_nhd), self_mem_nhdsWithin] with w ⟨hwT, hwUp⟩ hwBall
    have hwS : complexToSquare w ∈ S := closedBall_subset_square w hwBall
    obtain ⟨ab, hab⟩ := Set.mem_iUnion.mp (unitSquare_subset_iUnion_gridCell hN_pos hwS)
    have habFp : ab ∈ F_p := by
      by_contra hnot
      exact hwUp (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hab)
    have hpab : p ∈ gridCell N ab.1 ab.2 := (Finset.mem_filter.mp habFp).2
    have hTab_eq : (c_mul ab.1 ab.2 : ℂ →L[ℝ] ℂ) * T_ab ⟨ab, habFp⟩ =
        (G_sq p : ℂ →L[ℝ] ℂ) * (uc⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) := by
      have hz_eq := (hT_ab ⟨ab, habFp⟩).self_of_nhds
      have hGp : (G_sq p : ℂ →L[ℝ] ℂ) = (c_mul ab.1 ab.2 : ℂ →L[ℝ] ℂ) *
          vertDeriv P (ch ab.1 ab.2).1 z := by
        rw [hG_sq_eq ab.1 ab.2 p hpab, Units.val_mul, hf_val ab.1 ab.2 p hpab,
          squareToComplex_complexToSquare]
      rw [hGp, hz_eq]
      change (c_mul ab.1 ab.2 : ℂ →L[ℝ] ℂ) * T_ab ⟨ab, habFp⟩ =
        ((c_mul ab.1 ab.2 : ℂ →L[ℝ] ℂ) * (T_ab ⟨ab, habFp⟩ * (uc : ℂ →L[ℝ] ℂ))) *
          (uc⁻¹ : (ℂ →L[ℝ] ℂ)ˣ)
      rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    rw [hG_sq_eq ab.1 ab.2 (complexToSquare w) hab, Units.val_mul,
      hf_val ab.1 ab.2 (complexToSquare w) hab, squareToComplex_complexToSquare,
      hwT ⟨ab, habFp⟩]
    change (c_mul ab.1 ab.2 : ℂ →L[ℝ] ℂ) * (T_ab ⟨ab, habFp⟩ * vertDeriv P c w) =
      ((G_sq p : ℂ →L[ℝ] ℂ) * (uc⁻¹ : (ℂ →L[ℝ] ℂ)ˣ)) * vertDeriv P c w
    rw [← mul_assoc, hTab_eq]

noncomputable def mulCLM (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a

@[simp]
lemma mulCLM_apply (a v : ℂ) : mulCLM a v = a * v := rfl

lemma hasFDerivAt_inv_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => w⁻¹) (mulCLM (-z⁻¹ ^ 2)) z := by
  have h := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have heq : ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)) =
      mulCLM (-z⁻¹ ^ 2) := by
    ext v
    simp [mulCLM, mul_comm, inv_pow]
  rwa [heq] at h

lemma vertDeriv_N_eq_S (c : FoliationChart 2) {z : ℂ} (hz : z ≠ 0)
    (hzc : zeroSection 2 (phiN z) ∈ c.chart.source) :
    vertDeriv paramN c z = (vertDeriv paramS c z⁻¹).comp (mulCLM (-z⁻¹ ^ 2)) := by
  -- Show tangentLift paramN (z, v) = tangentLift paramS (z⁻¹, -z⁻¹^2 * v)
  have hlift : ∀ v : ℂ, tangentLift paramN (z, v) = tangentLift paramS (z⁻¹, -z⁻¹ ^ 2 * v) := by
    intro v
    have hphi_eq : phiN =ᶠ[𝓝 z] (phiS ∘ Inv.inv) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (phiS_inv_eq_phiN hw).symm
    have hmd_S : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) phiS z⁻¹ :=
      contMDiff_phiS.mdifferentiable (by simp) z⁻¹
    have hmd_inv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Inv.inv z :=
      (hasFDerivAt_inv_complex hz).differentiableAt.mdifferentiableAt
    have hmf_inv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Inv.inv z = mulCLM (-z⁻¹ ^ 2) := by
      rw [mfderiv_eq_fderiv]
      exact (hasFDerivAt_inv_complex hz).fderiv
    have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) phiN z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) phiS z⁻¹).comp (mulCLM (-z⁻¹ ^ 2)) := by
      rw [hphi_eq.mfderiv_eq, mfderiv_comp z hmd_S hmd_inv, hmf_inv]
      rfl
    have hbase : phiN z = phiS z⁻¹ := (phiS_inv_eq_phiN hz).symm
    change (⟨phiN z, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) phiN z v⟩ : SphereTangentBundle 2) =
      ⟨phiS z⁻¹, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Coordinates 2) phiS z⁻¹ (-z⁻¹ ^ 2 * v)⟩
    rw [hmf]
    exact Bundle.TotalSpace.ext hbase HEq.rfl
  have hfun : (fun v : ℂ => (chartPullback paramN c (z, v)).2) =
      (fun u : ℂ => (chartPullback paramS c (z⁻¹, u)).2) ∘ (mulCLM (-z⁻¹ ^ 2)) := by
    funext v
    simp [chartPullback, hlift v]
  rw [vertDeriv, hfun]
  have hsmS : ContDiffAt ℝ ∞ (chartPullback paramS c) (z⁻¹, 0) :=
    contDiffAt_chartPullback paramS c (by
      rw [tangentLift_zero]
      simpa [paramS, phiS_inv_eq_phiN hz] using hzc)
  have hdS : HasFDerivAt (fun u : ℂ => (chartPullback paramS c (z⁻¹, u)).2)
      (vertDeriv paramS c z⁻¹) 0 :=
    ((contDiffAt_snd.comp (z⁻¹, 0) hsmS).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasFDerivAt
  have hdS' : HasFDerivAt (fun u : ℂ => (chartPullback paramS c (z⁻¹, u)).2)
      (vertDeriv paramS c z⁻¹) (mulCLM (-z⁻¹ ^ 2) 0) := by
    simpa using hdS
  have hdM : HasFDerivAt (mulCLM (-z⁻¹ ^ 2)) (mulCLM (-z⁻¹ ^ 2)) 0 :=
    (mulCLM (-z⁻¹ ^ 2)).hasFDerivAt
  exact (hdS'.comp 0 hdM).fderiv

theorem no_foliation_dim2 (F : SmoothFoliation 2) (x₀ : UnitSphere 2)
    (hleaf : F.Leaf (zeroSection 2 x₀) = Set.range (zeroSection 2)) : False := by
  obtain ⟨GN, hGN_cont, hGN_unit, hGN_loc⟩ := exists_glued_frame paramN hleaf
  obtain ⟨GS, hGS_cont, hGS_unit, hGS_loc⟩ := exists_glued_frame paramS hleaf
  -- Compare GS(z⁻¹) ∘ mulCLM(-z⁻¹^2) ∘ (GN z)⁻¹ along the unit circle t ↦ exp(t * I)
  let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := by
    intro t
    rw [Complex.norm_exp]
    have : ((t : ℂ) * Complex.I).re = 0 := by simp
    rw [this, Real.exp_zero]
  have hγ_ball : ∀ t : ℝ, γ t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_closedBall, dist_zero_right, hγ_norm t]
  have hγ_inv_ball : ∀ t : ℝ, (γ t)⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv, hγ_norm t, inv_one]
  let clutch : ℝ → (ℂ →L[ℝ] ℂ) := fun t =>
    GS (γ t)⁻¹ * mulCLM (-(γ t)⁻¹ ^ 2) * Ring.inverse (GN (γ t))
  have hclutch_const : ∀ t : ℝ, clutch t = clutch 0 := by
    intro t
    apply isLocallyConstant_const_of_isPreconnected isPreconnected_univ _ 0 trivial t trivial
    intro t₀ _
    obtain ⟨c, hc, hzc⟩ := F.covers (zeroSection 2 (phiN (γ t₀)))
    have hzS : zeroSection 2 (phiS (γ t₀)⁻¹) ∈ c.chart.source := by
      rwa [phiS_inv_eq_phiN (Complex.exp_ne_zero _)]
    obtain ⟨TN, hTN⟩ := hGN_loc (γ t₀) (hγ_ball t₀) c hc hzc
    obtain ⟨TS, hTS⟩ := hGS_loc (γ t₀)⁻¹ (hγ_inv_ball t₀) c hc hzS
    have hγ_cont : Continuous γ :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hγ_inv_cont : Continuous (fun t => (γ t)⁻¹) :=
      hγ_cont.inv₀ (fun t => Complex.exp_ne_zero _)
    have h1 : ∀ᶠ s in 𝓝 t₀, GN (γ s) = TN * vertDeriv paramN c (γ s) := by
      have : Filter.Tendsto γ (𝓝 t₀) (𝓝[Metric.closedBall 0 1] (γ t₀)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_cont.continuousAt
          (Filter.Eventually.of_forall hγ_ball)
      exact this.eventually hTN
    have h2 : ∀ᶠ s in 𝓝 t₀, GS (γ s)⁻¹ = TS * vertDeriv paramS c (γ s)⁻¹ := by
      have : Filter.Tendsto (fun s => (γ s)⁻¹) (𝓝 t₀) (𝓝[Metric.closedBall 0 1] (γ t₀)⁻¹) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_inv_cont.continuousAt
          (Filter.Eventually.of_forall hγ_inv_ball)
      exact this.eventually hTS
    have h3 : ∀ᶠ s in 𝓝 t₀, zeroSection 2 (phiN (γ s)) ∈ c.chart.source := by
      have hcont : Continuous (fun s : ℝ => zeroSection 2 (phiN (γ s))) := by
        have heq : (fun s : ℝ => zeroSection 2 (phiN (γ s))) =
            fun s => tangentLift paramN (γ s, 0) := by
          funext s; exact (tangentLift_zero paramN (γ s)).symm
        rw [heq]
        exact (contMDiff_tangentLift paramN).continuous.comp (hγ_cont.prodMk continuous_const)
      exact hcont.continuousAt.preimage_mem_nhds (c.chart.open_source.mem_nhds hzc)
    have hall : ∀ᶠ s in 𝓝 t₀, clutch s = TS * Ring.inverse TN := by
      filter_upwards [h1, h2, h3] with s hsN hsS hsc
      have hvd := vertDeriv_N_eq_S c (Complex.exp_ne_zero _) hsc
      have hTN_unit : IsUnit TN := by
        have hGN_u := hGN_unit (γ s) (hγ_ball s)
        rw [hsN] at hGN_u
        have hvd_u := vertDeriv_isUnit paramN hleaf hc hsc
        obtain ⟨u1, hu1⟩ := hGN_u
        obtain ⟨u2, hu2⟩ := hvd_u
        have hEq : TN = (u1 * u2⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) := by
          change TN = (u1 : ℂ →L[ℝ] ℂ) * (u2⁻¹ : (ℂ →L[ℝ] ℂ)ˣ)
          rw [hu1, mul_assoc, ← hu2, Units.mul_inv, mul_one]
        exact hEq ▸ (u1 * u2⁻¹).isUnit
      have hvd_u := vertDeriv_isUnit paramN hleaf hc hsc
      have hinv_GN : Ring.inverse (GN (γ s)) =
          Ring.inverse (vertDeriv paramN c (γ s)) * Ring.inverse TN := by
        rw [hsN]
        obtain ⟨u1, hu1⟩ := hTN_unit
        obtain ⟨u2, hu2⟩ := hvd_u
        rw [← hu1, ← hu2, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
          mul_inv_rev, Units.val_mul]
      simp only [clutch, hsS, hinv_GN]
      change (TS * vertDeriv paramS c (γ s)⁻¹) * mulCLM (-(γ s)⁻¹ ^ 2) *
          (Ring.inverse (vertDeriv paramN c (γ s)) * Ring.inverse TN) = TS * Ring.inverse TN
      have hmul : vertDeriv paramS c (γ s)⁻¹ * mulCLM (-(γ s)⁻¹ ^ 2) = vertDeriv paramN c (γ s) :=
        hvd.symm
      rw [mul_assoc TS, hmul, ← mul_assoc, mul_assoc TS,
        Ring.mul_inverse_cancel _ hvd_u, mul_one]
    rw [eventually_nhds_iff] at hall
    obtain ⟨V, hV, hV_open, ht0V⟩ := hall
    exact ⟨V, hV_open, ht0V, fun s ⟨hsV, _⟩ => (hV s hsV).trans (hV t₀ ht0V).symm⟩
  -- Let A = clutch 0; A is a unit!
  set A : ℂ →L[ℝ] ℂ := clutch 0
  have hA_unit : IsUnit A := by
    have h1 : IsUnit (GS (γ 0)⁻¹) := hGS_unit _ (hγ_inv_ball 0)
    have h2 : IsUnit (mulCLM (-(γ 0)⁻¹ ^ 2)) := by
      exact ⟨⟨mulCLM (-(γ 0)⁻¹ ^ 2), mulCLM ((-(γ 0)⁻¹ ^ 2)⁻¹),
        by ext v; simp [γ],
        by ext v; simp [γ]⟩, rfl⟩
    have h3 : IsUnit (Ring.inverse (GN (γ 0))) := by
      obtain ⟨u, hu⟩ := hGN_unit (γ 0) (hγ_ball 0)
      rw [← hu, Ring.inverse_unit]
      exact u⁻¹.isUnit
    exact (h1.mul h2).mul h3
  -- Define uN and uS on closedBall 0 1
  let uN : ℂ → ℂ := fun z => Ring.inverse (GN z) 1
  let uS : ℂ → ℂ := fun z => Ring.inverse (GS z) (A 1)
  have huN_cont : ContinuousOn uN (Metric.closedBall 0 1) := by
    intro z hz
    obtain ⟨u, hu⟩ := hGN_unit z hz
    have hinv_at : ContinuousAt Ring.inverse (GN z) := hu ▸ NormedRing.inverse_continuousAt u
    have hinv_cont : ContinuousWithinAt (fun w => Ring.inverse (GN w)) (Metric.closedBall 0 1) z :=
      hinv_at.comp_continuousWithinAt (hGN_cont z hz)
    exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt).comp_continuousWithinAt hinv_cont
  have huS_cont : ContinuousOn uS (Metric.closedBall 0 1) := by
    intro z hz
    obtain ⟨u, hu⟩ := hGS_unit z hz
    have hinv_at : ContinuousAt Ring.inverse (GS z) := hu ▸ NormedRing.inverse_continuousAt u
    have hinv_cont : ContinuousWithinAt (fun w => Ring.inverse (GS w)) (Metric.closedBall 0 1) z :=
      hinv_at.comp_continuousWithinAt (hGS_cont z hz)
    exact ((ContinuousLinearMap.apply ℝ ℂ (A 1)).continuous.continuousAt).comp_continuousWithinAt hinv_cont
  have huN_ne : ∀ z ∈ Metric.closedBall 0 1, uN z ≠ 0 := by
    intro z hz h0
    have h1 := congrArg (GN z) h0
    simp only [uN, map_zero] at h1
    have h2 : GN z (Ring.inverse (GN z) 1) = (GN z * Ring.inverse (GN z)) 1 := rfl
    rw [h2, Ring.mul_inverse_cancel _ (hGN_unit z hz)] at h1
    exact one_ne_zero h1
  have huS_ne : ∀ z ∈ Metric.closedBall 0 1, uS z ≠ 0 := by
    intro z hz h0
    have h1 := congrArg (GS z) h0
    simp only [uS, map_zero] at h1
    have h2 : GS z (Ring.inverse (GS z) (A 1)) = (GS z * Ring.inverse (GS z)) (A 1) := rfl
    rw [h2, Ring.mul_inverse_cancel _ (hGS_unit z hz)] at h1
    have hA1 : A 1 ≠ 0 := by
      intro hA0
      have h3 : Ring.inverse A (A 1) = 0 := by rw [hA0, map_zero]
      have h4 : Ring.inverse A (A 1) = (Ring.inverse A * A) 1 := rfl
      rw [h4, Ring.inverse_mul_cancel _ hA_unit] at h3
      exact one_ne_zero h3
    exact hA1 h1
  have hrel : ∀ z : ℂ, ‖z‖ = 1 → -z⁻¹ ^ 2 * uN z = uS z⁻¹ := by
    intro z hz
    -- Write z = exp(t * I) using Complex.arg
    set t := Complex.arg z
    have hzt : γ t = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at h
      exact h
    have hc := hclutch_const t
    simp only [clutch] at hc
    rw [hzt] at hc
    have hc1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hc
    have hGS_eq : GS z⁻¹ (-z⁻¹ ^ 2 * uN z) = A 1 := by
      simpa [uN, mulCLM] using hc1
    have h4 := congrArg (fun x => (Ring.inverse (GS z⁻¹)) x) hGS_eq
    have h5 : (Ring.inverse (GS z⁻¹)) ((GS z⁻¹) (-z⁻¹ ^ 2 * uN z)) =
        (Ring.inverse (GS z⁻¹) * GS z⁻¹) (-z⁻¹ ^ 2 * uN z) := rfl
    rw [h5, Ring.inverse_mul_cancel _ (hGS_unit z⁻¹ (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv, hz, inv_one]))] at h4
    exact h4
  exact no_nullhomotopic_sq_loop huN_cont huS_cont huN_ne huS_ne hrel

end OMA.P_mo_168769

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168769.main) := by
  intro hmain
  obtain ⟨F, x₀, hleaf⟩ := hmain 2 (by omega) (by omega) (by omega) (by omega)
  exact OMA.P_mo_168769.no_foliation_dim2 F x₀ hleaf
