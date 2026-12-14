import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1

-- Reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1.H2.R1 of step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1.H2
-- Credit: @danwahl

/-!
# Double-Star and Small-Order Elimination for Tournamenton Anti-Sidorenko Trees (`R1.H2`)

Eliminates all double stars `S_{k₁, k₂}` (all non-star trees of diameter 3, including `P_4`, and
hence all non-star trees on at most 4 vertices) directly from
`SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1.H2`:
1. **Tournamenton core inequalities** (`core_bound_tournamenton`): for any tournamenton `W` with
   outdegree `d(x) = ∫ W(x, y) dy`, we have `0 ≤ d(x) ≤ 1`, `∫ W(y, x) dy = 1 - d(x)`,
   `(1 - d(x)) * d(x) ≤ 1 / 4`, and for every `(r₁, r₂) ∈ {0, 1}²`,
   `∬ (1 - d(x)) ^ r₁ * W(x, y) * d(y) ^ r₂ dx dy ≤ (1 / 2) ^ (1 + r₁ + r₂)`
   (with the `(1, 1)` case `P_4` proved via `2ab ≤ a^2 + b^2`).
2. **All double stars** (`double_star_anti_sidorenko_tournamenton`): given adjacent centers
   `c₁, c₂` with `k₁ = 2p₁ + r₁` leaves at `c₁` and `k₂ = 2p₂ + r₂` leaves at `c₂`, orient
   `c₁ → c₂`, split `c₁`'s leaves into `p₁ + r₁` in-leaves and `p₁` out-leaves, and `c₂`'s leaves
   into `p₂` in-leaves and `p₂ + r₂` out-leaves. Integrating out the leaves by Fubini and bounding
   `d(x)(1 - d(x)) ≤ 1 / 4` yields `tournamentonHomDensity D W ≤ (1 / 2) ^ |E(T)|`.
3. **Small order elimination** (`small_non_star_is_double_star`): every non-star tree on at most
   4 vertices is `P_4` (a double star), forcing `5 ≤ Fintype.card V`.

Splits the remaining non-star, non-double-star trees (`5 ≤ Fintype.card V`) into:
- `H1`: cherry-containing trees (`∃ a b c, a ≠ b ∧ N(a) = {c} ∧ N(b) = {c}`);
- `H2`: cherry-free trees (`∀ a b c, a ≠ b → N(a) = {c} → ¬ N(b) = {c}`).
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1

open SimpleGraph LimitObjects MeasureTheory Finset
open scoped Classical

private lemma integrable_W_right (W : Tournamenton) (x : unitInterval) :
    Integrable (fun y : unitInterval => (W (x, y) : ℝ)) volume := by
  refine Integrable.of_bound
    (continuous_subtype_val.measurable.comp
      (W.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (W (x, y)).2.1]
  exact (W (x, y)).2.2

private lemma integral_W_left (W : Tournamenton) (x : unitInterval) :
    (∫ y : unitInterval, (W (y, x) : ℝ)) = 1 - ∫ y : unitInterval, (W (x, y) : ℝ) := by
  have hsub : (fun y : unitInterval => (W (y, x) : ℝ)) = fun y => (1 : ℝ) - (W (x, y) : ℝ) := by
    funext y
    linarith [W.tournament x y]
  rw [hsub, MeasureTheory.integral_sub (integrable_const (1 : ℝ)) (integrable_W_right W x),
    MeasureTheory.integral_const, smul_eq_mul, mul_one]
  simp

private lemma outdeg_bounds (W : Tournamenton) (x : unitInterval) :
    0 ≤ (∫ y : unitInterval, (W (x, y) : ℝ)) ∧ (∫ y : unitInterval, (W (x, y) : ℝ)) ≤ 1 := by
  constructor
  · exact MeasureTheory.integral_nonneg fun y => (W (x, y)).2.1
  · calc (∫ y : unitInterval, (W (x, y) : ℝ))
        ≤ ∫ _y : unitInterval, (1 : ℝ) :=
          MeasureTheory.integral_mono (integrable_W_right W x) (integrable_const 1) fun y => (W (x, y)).2.2
      _ = 1 := by simp

private lemma outdeg_measurable (W : Tournamenton) :
    Measurable (fun x : unitInterval => ∫ y : unitInterval, (W (x, y) : ℝ)) := by
  have hW_sm : StronglyMeasurable (Function.uncurry fun x y : unitInterval => (W (x, y) : ℝ)) :=
    (continuous_subtype_val.measurable.comp W.measurable).stronglyMeasurable
  exact hW_sm.integral_prod_right.measurable

private lemma core_bound_tournamenton (W : Tournamenton) (r₁ r₂ : ℕ) (hr₁ : r₁ ≤ 1) (hr₂ : r₂ ≤ 1) :
    (∫ p : unitInterval × unitInterval,
      (1 - ∫ y : unitInterval, (W (p.1, y) : ℝ)) ^ r₁ * (W p : ℝ) *
      (∫ y : unitInterval, (W (p.2, y) : ℝ)) ^ r₂ ∂(volume.prod volume)) ≤
      (1 / 2 : ℝ) ^ (1 + r₁ + r₂) := by
  let d : unitInterval → ℝ := fun x => ∫ y : unitInterval, (W (x, y) : ℝ)
  have hd_meas : Measurable d := outdeg_measurable W
  have hd_bounds : ∀ x : unitInterval, 0 ≤ d x ∧ d x ≤ 1 := outdeg_bounds W
  have hW_meas : Measurable (fun p : unitInterval × unitInterval => (W p : ℝ)) :=
    continuous_subtype_val.measurable.comp W.measurable
  have hW_int : Integrable (fun p : unitInterval × unitInterval => (W p : ℝ)) (volume.prod volume) := by
    refine Integrable.of_bound hW_meas.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (W p).2.1]
    exact (W p).2.2
  have hamgm_pt : ∀ x : unitInterval, (1 - d x) * d x ≤ 1 / 4 := fun x => by
    nlinarith [sq_nonneg (d x - 1 / 2)]
  have hamgm_int : Integrable (fun x : unitInterval => (1 - d x) * d x) volume := by
    refine Integrable.of_bound ((measurable_const.sub hd_meas).mul hd_meas).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨h0, h1⟩ := hd_bounds x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) h0)]
    exact mul_le_one₀ (by linarith) h0 h1
  have hint_amgm : (∫ x : unitInterval, (1 - d x) * d x) ≤ 1 / 4 := by
    calc (∫ x : unitInterval, (1 - d x) * d x)
        ≤ ∫ _x : unitInterval, (1 / 4 : ℝ) :=
          MeasureTheory.integral_mono hamgm_int (integrable_const _) hamgm_pt
      _ = 1 / 4 := by simp
  have hr1_cases : r₁ = 0 ∨ r₁ = 1 := by omega
  have hr2_cases : r₂ = 0 ∨ r₂ = 1 := by omega
  rcases hr1_cases with rfl | rfl <;> rcases hr2_cases with rfl | rfl
  · -- (0, 0): ∬ W = 1/2
    simp only [Nat.add_zero, pow_one, pow_zero, one_mul, mul_one]
    have hswap : (∫ p : unitInterval × unitInterval, (W p.swap : ℝ) ∂(volume.prod volume)) =
        ∫ p : unitInterval × unitInterval, (W p : ℝ) ∂(volume.prod volume) :=
      MeasureTheory.integral_prod_swap (fun p => (W p : ℝ))
    have hW_swap_int : Integrable (fun p : unitInterval × unitInterval => (W p.swap : ℝ)) (volume.prod volume) :=
      hW_int.swap
    have hsum : (∫ p : unitInterval × unitInterval, (W p : ℝ) ∂(volume.prod volume)) +
        (∫ p : unitInterval × unitInterval, (W p.swap : ℝ) ∂(volume.prod volume)) = 1 := by
      rw [← MeasureTheory.integral_add hW_int hW_swap_int]
      have hconst : (fun p : unitInterval × unitInterval => (W p : ℝ) + (W p.swap : ℝ)) = fun _ => (1 : ℝ) := by
        funext p; exact W.tournament p.1 p.2
      rw [hconst, MeasureTheory.integral_const, smul_eq_mul, mul_one]; simp
    linarith
  · -- (0, 1): ∬ W(x, y) d(y) = ∫ (1 - d(y)) d(y) ≤ 1/4
    simp only [Nat.add_zero, pow_zero, pow_one, one_mul]
    have hF_int : Integrable (fun p : unitInterval × unitInterval => (W p : ℝ) * d p.2) (volume.prod volume) := by
      refine Integrable.of_bound (hW_meas.mul (hd_meas.comp measurable_snd)).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (W p).2.1 (hd_bounds p.2).1)]
      exact mul_le_one₀ (W p).2.2 (hd_bounds p.2).1 (hd_bounds p.2).2
    have h1 : (∫ p : unitInterval × unitInterval, (W p : ℝ) * d p.2 ∂(volume.prod volume)) =
        ∫ y : unitInterval, (1 - d y) * d y := by
      rw [MeasureTheory.integral_prod_symm _ hF_int]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [MeasureTheory.integral_mul_const, integral_W_left W y]
    rw [h1]
    calc (∫ y : unitInterval, (1 - d y) * d y) ≤ 1 / 4 := hint_amgm
      _ = (1 / 2 : ℝ) ^ 2 := by norm_num
  · -- (1, 0): ∬ (1 - d(x)) W(x, y) = ∫ (1 - d(x)) d(x) ≤ 1/4
    simp only [Nat.add_zero, pow_zero, pow_one, mul_one]
    have hF_int : Integrable (fun p : unitInterval × unitInterval => (1 - d p.1) * (W p : ℝ)) (volume.prod volume) := by
      refine Integrable.of_bound ((measurable_const.sub (hd_meas.comp measurable_fst)).mul hW_meas).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [(hd_bounds p.1).2]) (W p).2.1)]
      exact mul_le_one₀ (by linarith [(hd_bounds p.1).1]) (W p).2.1 (W p).2.2
    have h1 : (∫ p : unitInterval × unitInterval, (1 - d p.1) * (W p : ℝ) ∂(volume.prod volume)) =
        ∫ x : unitInterval, (1 - d x) * d x := by
      rw [MeasureTheory.integral_prod _ hF_int]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [MeasureTheory.integral_const_mul]
    rw [h1]
    calc (∫ x : unitInterval, (1 - d x) * d x) ≤ 1 / 4 := hint_amgm
      _ = (1 / 2 : ℝ) ^ 2 := by norm_num
  · -- (1, 1): 2 ∬ (1 - d(x)) W(x, y) d(y) ≤ ∬ ((1 - d(x))^2 + d(y)^2) W(x, y) = ∫ (1 - d(x)) d(x) ≤ 1/4
    simp only [pow_one]
    have hL_int : Integrable (fun p : unitInterval × unitInterval => (1 - d p.1) * (W p : ℝ) * d p.2) (volume.prod volume) := by
      refine Integrable.of_bound
        (((measurable_const.sub (hd_meas.comp measurable_fst)).mul hW_meas).mul (hd_meas.comp measurable_snd)).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith [(hd_bounds p.1).2]) (W p).2.1) (hd_bounds p.2).1)]
      exact mul_le_one₀ (mul_le_one₀ (by linarith [(hd_bounds p.1).1]) (W p).2.1 (W p).2.2)
        (hd_bounds p.2).1 (hd_bounds p.2).2
    have hA_int : Integrable (fun p : unitInterval × unitInterval => (1 - d p.1) ^ 2 * (W p : ℝ)) (volume.prod volume) := by
      refine Integrable.of_bound
        ((((measurable_const.sub (hd_meas.comp measurable_fst)).pow_const 2).mul hW_meas)).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun p => ?_
      have h1 : 0 ≤ 1 - d p.1 := by linarith [(hd_bounds p.1).2]
      have h2 : 1 - d p.1 ≤ 1 := by linarith [(hd_bounds p.1).1]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h1 2) (W p).2.1)]
      exact mul_le_one₀ (pow_le_one₀ h1 h2) (W p).2.1 (W p).2.2
    have hB_int : Integrable (fun p : unitInterval × unitInterval => (W p : ℝ) * d p.2 ^ 2) (volume.prod volume) := by
      refine Integrable.of_bound
        (hW_meas.mul ((hd_meas.comp measurable_snd).pow_const 2)).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (W p).2.1 (pow_nonneg (hd_bounds p.2).1 2))]
      exact mul_le_one₀ (W p).2.2 (pow_nonneg (hd_bounds p.2).1 2) (pow_le_one₀ (hd_bounds p.2).1 (hd_bounds p.2).2)
    have hpt : ∀ p : unitInterval × unitInterval,
        2 * ((1 - d p.1) * (W p : ℝ) * d p.2) ≤ (1 - d p.1) ^ 2 * (W p : ℝ) + (W p : ℝ) * d p.2 ^ 2 := fun p => by
      have hW0 : 0 ≤ (W p : ℝ) := (W p).2.1
      nlinarith [mul_nonneg hW0 (sq_nonneg ((1 - d p.1) - d p.2))]
    have hmono : 2 * (∫ p : unitInterval × unitInterval, (1 - d p.1) * (W p : ℝ) * d p.2 ∂(volume.prod volume)) ≤
        (∫ p : unitInterval × unitInterval, (1 - d p.1) ^ 2 * (W p : ℝ) ∂(volume.prod volume)) +
        (∫ p : unitInterval × unitInterval, (W p : ℝ) * d p.2 ^ 2 ∂(volume.prod volume)) := by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hA_int hB_int]
      exact MeasureTheory.integral_mono (hL_int.const_mul 2) (hA_int.add hB_int) hpt
    have hA_eq : (∫ p : unitInterval × unitInterval, (1 - d p.1) ^ 2 * (W p : ℝ) ∂(volume.prod volume)) =
        ∫ x : unitInterval, (1 - d x) ^ 2 * d x := by
      rw [MeasureTheory.integral_prod _ hA_int]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [MeasureTheory.integral_const_mul]
    have hB_eq : (∫ p : unitInterval × unitInterval, (W p : ℝ) * d p.2 ^ 2 ∂(volume.prod volume)) =
        ∫ y : unitInterval, (1 - d y) * d y ^ 2 := by
      rw [MeasureTheory.integral_prod_symm _ hB_int]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [MeasureTheory.integral_mul_const, integral_W_left W y]
    have hA1_int : Integrable (fun x : unitInterval => (1 - d x) ^ 2 * d x) volume := by
      refine Integrable.of_bound (((measurable_const.sub hd_meas).pow_const 2).mul hd_meas).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun x => ?_
      obtain ⟨h0, h1⟩ := hd_bounds x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) 2) h0)]
      exact mul_le_one₀ (pow_le_one₀ (by linarith) (by linarith)) h0 h1
    have hB1_int : Integrable (fun x : unitInterval => (1 - d x) * d x ^ 2) volume := by
      refine Integrable.of_bound ((measurable_const.sub hd_meas).mul (hd_meas.pow_const 2)).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun x => ?_
      obtain ⟨h0, h1⟩ := hd_bounds x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (pow_nonneg h0 2))]
      exact mul_le_one₀ (by linarith) (pow_nonneg h0 2) (pow_le_one₀ h0 h1)
    have hcomb : (∫ x : unitInterval, (1 - d x) ^ 2 * d x) + (∫ x : unitInterval, (1 - d x) * d x ^ 2) =
        ∫ x : unitInterval, (1 - d x) * d x := by
      rw [← MeasureTheory.integral_add hA1_int hB1_int]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [hA_eq, hB_eq, hcomb] at hmono
    have h18 : (1 / 2 : ℝ) ^ (1 + 1 + 1) = 1 / 8 := by norm_num
    rw [h18]
    linarith

private lemma double_star_anti_sidorenko_tournamenton {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (c₁ c₂ : V) (hc_adj : T.Adj c₁ c₂)
    (hds : ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) :
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  have hc_ne : c₁ ≠ c₂ := T.ne_of_adj hc_adj
  let L₁ : Finset V := Finset.univ.filter fun u => u ≠ c₂ ∧ T.Adj u c₁
  let L₂ : Finset V := Finset.univ.filter fun u => u ≠ c₁ ∧ T.Adj u c₂
  have hL_disj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have hu1 : T.Adj u c₁ := (Finset.mem_filter.mp h1).2.2
    have hu2 : T.Adj u c₂ := (Finset.mem_filter.mp h2).2.2
    have huc1 : u ≠ c₁ := T.ne_of_adj hu1
    have huc2 : u ≠ c₂ := T.ne_of_adj hu2
    let cyc : T.Walk c₁ c₁ := Walk.cons hc_adj (Walk.cons hu2.symm (Walk.cons hu1 Walk.nil))
    have hcyc : cyc.IsCycle := by
      refine Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨?_⟩ (by simp [cyc])) ?_
      · simp [cyc, hc_ne, huc1, hc_ne.symm, huc1.symm, huc2.symm]
      · simp [cyc, huc1, huc2.symm, hc_ne.symm]
    exact hT.isAcyclic cyc hcyc
  have hc1_notL1 : c₁ ∉ L₁ := fun h => T.loopless.irrefl c₁ (Finset.mem_filter.mp h).2.2
  have hc1_notL2 : c₁ ∉ L₂ := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hc2_notL1 : c₂ ∉ L₁ := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hc2_notL2 : c₂ ∉ L₂ := fun h => T.loopless.irrefl c₂ (Finset.mem_filter.mp h).2.2
  have hV_cov : ∀ u : V, u = c₁ ∨ u = c₂ ∨ u ∈ L₁ ∨ u ∈ L₂ := by
    intro u
    by_cases h1 : u = c₁
    · exact Or.inl h1
    · by_cases h2 : u = c₂
      · exact Or.inr (Or.inl h2)
      · obtain ⟨p⟩ := hT.connected u c₁
        cases p with
        | nil => exact (h1 rfl).elim
        | @cons _ w _ huw _ =>
          have hw := hds u w huw
          rcases hw with rfl | rfl | rfl | rfl
          · exact (h1 rfl).elim
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, huw⟩)))
          · exact (h2 rfl).elim
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, huw⟩)))
  let k₁ : ℕ := L₁.card
  let k₂ : ℕ := L₂.card
  let p₁ : ℕ := k₁ / 2
  let r₁ : ℕ := k₁ % 2
  let p₂ : ℕ := k₂ / 2
  let r₂ : ℕ := k₂ % 2
  have hcard_V : Fintype.card V = 2 + k₁ + k₂ := by
    have hunion : insert c₁ (insert c₂ (L₁ ∪ L₂)) = Finset.univ := by
      ext u; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hV_cov u with rfl | rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_insert_of_notMem (by simp [hc_ne, hc1_notL1, hc1_notL2]),
      Finset.card_insert_of_notMem (by simp [hc2_notL1, hc2_notL2]),
      Finset.card_union_of_disjoint hL_disj, Finset.card_univ] at h1
    dsimp only [k₁, k₂]; omega
  have hcard_E : T.edgeFinset.card = 1 + k₁ + k₂ := by
    have h1 := hT.card_edgeFinset; omega
  let e₁ : ↥L₁ ≃ Fin k₁ := L₁.equivFin
  let e₂ : ↥L₂ ≃ Fin k₂ := L₂.equivFin
  let L₁out : Finset V := L₁.filter fun u => ∃ hu : u ∈ L₁, (e₁ ⟨u, hu⟩).val < p₁
  let L₁in : Finset V := L₁.filter fun u => ∃ hu : u ∈ L₁, p₁ ≤ (e₁ ⟨u, hu⟩).val
  let L₂in : Finset V := L₂.filter fun u => ∃ hu : u ∈ L₂, (e₂ ⟨u, hu⟩).val < p₂
  let L₂out : Finset V := L₂.filter fun u => ∃ hu : u ∈ L₂, p₂ ≤ (e₂ ⟨u, hu⟩).val
  have hL1_disj : Disjoint L₁out L₁in := by
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hge⟩ := (Finset.mem_filter.mp h2).2
    omega
  have hL1_union : L₁out ∪ L₁in = L₁ := by
    ext u; simp only [Finset.mem_union, L₁out, L₁in, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu; by_cases h : (e₁ ⟨u, hu⟩).val < p₁
      · exact Or.inl ⟨hu, hu, h⟩
      · exact Or.inr ⟨hu, hu, by omega⟩
  have hL2_disj : Disjoint L₂in L₂out := by
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hge⟩ := (Finset.mem_filter.mp h2).2
    omega
  have hL2_union : L₂in ∪ L₂out = L₂ := by
    ext u; simp only [Finset.mem_union, L₂in, L₂out, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu; by_cases h : (e₂ ⟨u, hu⟩).val < p₂
      · exact Or.inl ⟨hu, hu, h⟩
      · exact Or.inr ⟨hu, hu, by omega⟩
  have hL1out_card : L₁out.card = p₁ := by
    have hbij : L₁out.card = (Finset.range p₁).card := by
      refine Finset.card_bij (fun u hu => (e₁ ⟨u, (Finset.mem_filter.mp hu).1⟩).val) ?_ ?_ ?_
      · intro u hu; obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr hlt
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (e₁.injective (Fin.ext heq))
      · intro t ht
        have htk : t < k₁ := by have := Finset.mem_range.mp ht; dsimp only [p₁] at this; omega
        refine ⟨(e₁.symm ⟨t, htk⟩).1, Finset.mem_filter.mpr ⟨(e₁.symm ⟨t, htk⟩).2, (e₁.symm ⟨t, htk⟩).2, ?_⟩, ?_⟩
        · have heq : e₁ ⟨(e₁.symm ⟨t, htk⟩).1, (e₁.symm ⟨t, htk⟩).2⟩ = ⟨t, htk⟩ := e₁.apply_symm_apply ⟨t, htk⟩
          rw [heq]; exact Finset.mem_range.mp ht
        · have heq : e₁ ⟨(e₁.symm ⟨t, htk⟩).1, (e₁.symm ⟨t, htk⟩).2⟩ = ⟨t, htk⟩ := e₁.apply_symm_apply ⟨t, htk⟩
          rw [heq]
    rw [hbij, Finset.card_range]
  have hL1in_card : L₁in.card = p₁ + r₁ := by
    have := congrArg Finset.card hL1_union
    rw [Finset.card_union_of_disjoint hL1_disj, hL1out_card] at this
    dsimp only [k₁, p₁, r₁] at *; omega
  have hL2in_card : L₂in.card = p₂ := by
    have hbij : L₂in.card = (Finset.range p₂).card := by
      refine Finset.card_bij (fun u hu => (e₂ ⟨u, (Finset.mem_filter.mp hu).1⟩).val) ?_ ?_ ?_
      · intro u hu; obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr hlt
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (e₂.injective (Fin.ext heq))
      · intro t ht
        have htk : t < k₂ := by have := Finset.mem_range.mp ht; dsimp only [p₂] at this; omega
        refine ⟨(e₂.symm ⟨t, htk⟩).1, Finset.mem_filter.mpr ⟨(e₂.symm ⟨t, htk⟩).2, (e₂.symm ⟨t, htk⟩).2, ?_⟩, ?_⟩
        · have heq : e₂ ⟨(e₂.symm ⟨t, htk⟩).1, (e₂.symm ⟨t, htk⟩).2⟩ = ⟨t, htk⟩ := e₂.apply_symm_apply ⟨t, htk⟩
          rw [heq]; exact Finset.mem_range.mp ht
        · have heq : e₂ ⟨(e₂.symm ⟨t, htk⟩).1, (e₂.symm ⟨t, htk⟩).2⟩ = ⟨t, htk⟩ := e₂.apply_symm_apply ⟨t, htk⟩
          rw [heq]
    rw [hbij, Finset.card_range]
  have hL2out_card : L₂out.card = p₂ + r₂ := by
    have := congrArg Finset.card hL2_union
    rw [Finset.card_union_of_disjoint hL2_disj, hL2in_card] at this
    dsimp only [k₂, p₂, r₂] at *; omega
  let D : Digraph V :=
    ⟨fun u v => (u = c₁ ∧ v = c₂) ∨ (u ∈ L₁in ∧ v = c₁) ∨ (u = c₁ ∧ v ∈ L₁out) ∨
      (u ∈ L₂in ∧ v = c₂) ∨ (u = c₂ ∧ v ∈ L₂out)⟩
  have hL1in_sub : L₁in ⊆ L₁ := Finset.filter_subset _ L₁
  have hL1out_sub : L₁out ⊆ L₁ := Finset.filter_subset _ L₁
  have hL2in_sub : L₂in ⊆ L₂ := Finset.filter_subset _ L₂
  have hL2out_sub : L₂out ⊆ L₂ := Finset.filter_subset _ L₂
  have h1ne : ∀ x ∈ L₁in, x ≠ c₁ ∧ x ≠ c₂ := fun x hx =>
    ⟨fun h => hc1_notL1 (h ▸ hL1in_sub hx), fun h => hc2_notL1 (h ▸ hL1in_sub hx)⟩
  have h1one : ∀ x ∈ L₁out, x ≠ c₁ ∧ x ≠ c₂ := fun x hx =>
    ⟨fun h => hc1_notL1 (h ▸ hL1out_sub hx), fun h => hc2_notL1 (h ▸ hL1out_sub hx)⟩
  have h2ne : ∀ x ∈ L₂in, x ≠ c₁ ∧ x ≠ c₂ := fun x hx =>
    ⟨fun h => hc1_notL2 (h ▸ hL2in_sub hx), fun h => hc2_notL2 (h ▸ hL2in_sub hx)⟩
  have h2one : ∀ x ∈ L₂out, x ≠ c₁ ∧ x ≠ c₂ := fun x hx =>
    ⟨fun h => hc1_notL2 (h ▸ hL2out_sub hx), fun h => hc2_notL2 (h ▸ hL2out_sub hx)⟩
  have hD_ori : D.IsOrientation T := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨hu, rfl⟩ | ⟨rfl, hv⟩ | ⟨hu, rfl⟩ | ⟨rfl, hv⟩
      · exact hc_adj
      · exact (Finset.mem_filter.mp (hL1in_sub hu)).2.2
      · exact (Finset.mem_filter.mp (hL1out_sub hv)).2.2.symm
      · exact (Finset.mem_filter.mp (hL2in_sub hu)).2.2
      · exact (Finset.mem_filter.mp (hL2out_sub hv)).2.2.symm
    · intro u v huv
      have hcases := hds u v huv
      constructor
      · intro hduv hdvu
        rcases hduv with ⟨hu1, hv2⟩ | ⟨hu, hv1⟩ | ⟨hu1, hv⟩ | ⟨hu, hv2⟩ | ⟨hu2, hv⟩
        · rcases hdvu with ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv1, _⟩ | ⟨_, hu2⟩ | ⟨_, hu'⟩
          · exact hc_ne (hv1.symm.trans hv2)
          · exact (h1ne v hv').2 hv2
          · exact hc_ne (hv1.symm.trans hv2)
          · exact hc_ne (hu1.symm.trans hu2)
          · exact (h2one u hu').1 hu1
        · rcases hdvu with ⟨_, hu2⟩ | ⟨_, hu1⟩ | ⟨_, hu'⟩ | ⟨_, hu2⟩ | ⟨hv2, _⟩
          · exact (h1ne u hu).2 hu2
          · exact (h1ne u hu).1 hu1
          · exact Finset.disjoint_left.mp hL1_disj hu' hu
          · exact (h1ne u hu).2 hu2
          · exact hc_ne (hv1.symm.trans hv2)
        · rcases hdvu with ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv2, _⟩
          · exact (h1one v hv).1 hv1
          · exact Finset.disjoint_left.mp hL1_disj hv hv'
          · exact (h1one v hv).1 hv1
          · exact Finset.disjoint_left.mp hL_disj (hL1out_sub hv) (hL2in_sub hv')
          · exact (h1one v hv).2 hv2
        · rcases hdvu with ⟨hv1, _⟩ | ⟨_, hu1⟩ | ⟨hv1, _⟩ | ⟨_, hu2⟩ | ⟨_, hu'⟩
          · exact hc_ne (hv1.symm.trans hv2)
          · exact (h2ne u hu).1 hu1
          · exact hc_ne (hv1.symm.trans hv2)
          · exact (h2ne u hu).2 hu2
          · exact Finset.disjoint_left.mp hL2_disj hu hu'
        · rcases hdvu with ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv2, _⟩
          · exact (h2one v hv).1 hv1
          · exact Finset.disjoint_left.mp hL_disj (hL1in_sub hv') (hL2out_sub hv)
          · exact (h2one v hv).1 hv1
          · exact Finset.disjoint_left.mp hL2_disj hv' hv
          · exact (h2one v hv).2 hv2
      · intro hnot
        rcases hcases with rfl | rfl | rfl | rfl
        · by_cases hv2 : v = c₂
          · subst hv2; exact Or.inl ⟨rfl, rfl⟩
          · have hvL1 : v ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, huv.symm⟩
            rcases Finset.mem_union.mp (hL1_union.symm ▸ hvL1) with hvout | hvin
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hvout⟩))
            · exact (hnot (Or.inr (Or.inl ⟨hvin, rfl⟩))).elim
        · by_cases hu2 : u = c₂
          · subst hu2; exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
          · have huL1 : u ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2, huv⟩
            rcases Finset.mem_union.mp (hL1_union.symm ▸ huL1) with huout | huin
            · exact (hnot (Or.inr (Or.inr (Or.inl ⟨rfl, huout⟩)))).elim
            · exact Or.inr (Or.inl ⟨huin, rfl⟩)
        · by_cases hv1 : v = c₁
          · subst hv1; exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
          · have hvL2 : v ∈ L₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, huv.symm⟩
            rcases Finset.mem_union.mp (hL2_union.symm ▸ hvL2) with hvin | hvout
            · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨hvin, rfl⟩))))).elim
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvout⟩)))
        · by_cases hu1 : u = c₁
          · subst hu1; exact Or.inl ⟨rfl, rfl⟩
          · have huL2 : u ∈ L₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, huv⟩
            rcases Finset.mem_union.mp (hL2_union.symm ▸ huL2) with huin | huout
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨huin, rfl⟩)))
            · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, huout⟩))))).elim
  refine ⟨D, hD_ori, ?_⟩
  intro W
  let L : Finset V := L₁ ∪ L₂
  have hc1_notL : c₁ ∉ L := by simp [L, hc1_notL1, hc1_notL2]
  have hc2_notL : c₂ ∉ L := by simp [L, hc2_notL1, hc2_notL2]
  let eV : (Fin 2 ⊕ ↥L) ≃ V :=
    { toFun := fun s => match s with
        | Sum.inl 0 => c₁
        | Sum.inl 1 => c₂
        | Sum.inr u => u.1
      invFun := fun v =>
        if h1 : v = c₁ then Sum.inl 0
        else if h2 : v = c₂ then Sum.inl 1
        else Sum.inr ⟨v, by
          rcases hV_cov v with rfl | rfl | hv1 | hv2
          · exact (h1 rfl).elim
          · exact (h2 rfl).elim
          · exact Finset.mem_union_left L₂ hv1
          · exact Finset.mem_union_right L₁ hv2⟩
      left_inv := fun s => by
        rcases s with i | u
        · fin_cases i
          · simp
          · simp [hc_ne.symm]
        · have h1 : u.1 ≠ c₁ := fun h => hc1_notL (h ▸ u.2)
          have h2 : u.1 ≠ c₂ := fun h => hc2_notL (h ▸ u.2)
          simp [h1, h2]
      right_inv := fun v => by
        by_cases h1 : v = c₁
        · simp [h1]
        · by_cases h2 : v = c₂
          · simp [h2, hc_ne.symm]
          · simp [h1, h2] }
  let D' : Digraph (Fin 2 ⊕ ↥L) := ⟨fun a b => D.Adj (eV a) (eV b)⟩
  refine le_trans (b := tournamentonHomDensity D' W) (le_of_eq ?_) ?_
  · convert OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1.density_comap
      eV.symm D' D (fun u v => by simp [D']) W
  unfold tournamentonHomDensity
  let g : ↥L → (unitInterval × unitInterval) → unitInterval → ℝ := fun u p t =>
    if u.1 ∈ L₁in then (W (t, p.1) : ℝ)
    else if u.1 ∈ L₁out then (W (p.1, t) : ℝ)
    else if u.1 ∈ L₂in then (W (t, p.2) : ℝ)
    else (W (p.2, t) : ℝ)
  let edgeOfLeaf : ↥L → (Fin 2 ⊕ ↥L) × (Fin 2 ⊕ ↥L) := fun u =>
    if u.1 ∈ L₁in then (Sum.inr u, Sum.inl 0)
    else if u.1 ∈ L₁out then (Sum.inl 0, Sum.inr u)
    else if u.1 ∈ L₂in then (Sum.inr u, Sum.inl 1)
    else (Sum.inl 1, Sum.inr u)
  have hD'_edges : digraphEdgeFinset D' =
      insert (Sum.inl 0, Sum.inl 1) ((Finset.univ : Finset ↥L).image edgeOfLeaf) := by
    ext q
    simp only [digraphEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hq
      rcases hq with ⟨h1, h2⟩ | ⟨hu, h2⟩ | ⟨h1, hv⟩ | ⟨hu, h2⟩ | ⟨h1, hv⟩
      · left
        have hq1 : q.1 = Sum.inl 0 := eV.injective (by simpa [eV] using h1)
        have hq2 : q.2 = Sum.inl 1 := eV.injective (by simpa [eV] using h2)
        exact Prod.ext hq1 hq2
      · right
        have huL : eV q.1 ∈ L := Finset.mem_union_left L₂ (hL1in_sub hu)
        refine ⟨⟨eV q.1, huL⟩, ?_⟩
        have hq1 : q.1 = Sum.inr ⟨eV q.1, huL⟩ := eV.injective rfl
        have hq2 : q.2 = Sum.inl 0 := eV.injective (by simpa [eV] using h2)
        simp only [edgeOfLeaf, hu, ↓reduceIte]
        exact Prod.ext hq1.symm hq2.symm
      · right
        have hvL : eV q.2 ∈ L := Finset.mem_union_left L₂ (hL1out_sub hv)
        have hni : eV q.2 ∉ L₁in := Finset.disjoint_left.mp hL1_disj hv
        refine ⟨⟨eV q.2, hvL⟩, ?_⟩
        have hq1 : q.1 = Sum.inl 0 := eV.injective (by simpa [eV] using h1)
        have hq2 : q.2 = Sum.inr ⟨eV q.2, hvL⟩ := eV.injective rfl
        simp only [edgeOfLeaf, hni, hv, ↓reduceIte]
        exact Prod.ext hq1.symm hq2.symm
      · right
        have huL : eV q.1 ∈ L := Finset.mem_union_right L₁ (hL2in_sub hu)
        have hn1i : eV q.1 ∉ L₁in := fun h => Finset.disjoint_left.mp hL_disj (hL1in_sub h) (hL2in_sub hu)
        have hn1o : eV q.1 ∉ L₁out := fun h => Finset.disjoint_left.mp hL_disj (hL1out_sub h) (hL2in_sub hu)
        refine ⟨⟨eV q.1, huL⟩, ?_⟩
        have hq1 : q.1 = Sum.inr ⟨eV q.1, huL⟩ := eV.injective rfl
        have hq2 : q.2 = Sum.inl 1 := eV.injective (by simpa [eV] using h2)
        simp only [edgeOfLeaf, hn1i, hn1o, hu, ↓reduceIte]
        exact Prod.ext hq1.symm hq2.symm
      · right
        have hvL : eV q.2 ∈ L := Finset.mem_union_right L₁ (hL2out_sub hv)
        have hn1i : eV q.2 ∉ L₁in := fun h => Finset.disjoint_left.mp hL_disj (hL1in_sub h) (hL2out_sub hv)
        have hn1o : eV q.2 ∉ L₁out := fun h => Finset.disjoint_left.mp hL_disj (hL1out_sub h) (hL2out_sub hv)
        have hn2i : eV q.2 ∉ L₂in := Finset.disjoint_right.mp hL2_disj hv
        refine ⟨⟨eV q.2, hvL⟩, ?_⟩
        have hq1 : q.1 = Sum.inl 1 := eV.injective (by simpa [eV] using h1)
        have hq2 : q.2 = Sum.inr ⟨eV q.2, hvL⟩ := eV.injective rfl
        simp only [edgeOfLeaf, hn1i, hn1o, hn2i, ↓reduceIte]
        exact Prod.ext hq1.symm hq2.symm
    · rintro (rfl | ⟨u, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · dsimp only [edgeOfLeaf]
        by_cases h1i : u.1 ∈ L₁in
        · rw [if_pos h1i]; exact Or.inr (Or.inl ⟨h1i, rfl⟩)
        · rw [if_neg h1i]
          by_cases h1o : u.1 ∈ L₁out
          · rw [if_pos h1o]; exact Or.inr (Or.inr (Or.inl ⟨rfl, h1o⟩))
          · rw [if_neg h1o]
            by_cases h2i : u.1 ∈ L₂in
            · rw [if_pos h2i]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2i, rfl⟩)))
            · rw [if_neg h2i]
              have h2o : u.1 ∈ L₂out := by
                rcases Finset.mem_union.mp u.2 with hu1 | hu2
                · rcases Finset.mem_union.mp (hL1_union.symm ▸ hu1) with h | h
                  · exact (h1o h).elim
                  · exact (h1i h).elim
                · rcases Finset.mem_union.mp (hL2_union.symm ▸ hu2) with h | h
                  · exact (h2i h).elim
                  · exact h
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h2o⟩)))
  have hnot_mem_c : (Sum.inl 0, Sum.inl 1) ∉ (Finset.univ : Finset ↥L).image edgeOfLeaf := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u h
    dsimp only [edgeOfLeaf] at h
    split_ifs at h <;> simp at h
  have hedge_inj : ∀ u ∈ (Finset.univ : Finset ↥L), ∀ v ∈ (Finset.univ : Finset ↥L),
      edgeOfLeaf u = edgeOfLeaf v → u = v := by
    intro u _ v _ huv
    dsimp only [edgeOfLeaf] at huv
    split_ifs at huv <;> simp at huv <;> exact huv
  have hD'_int : ∀ x : (Fin 2 ⊕ ↥L) → unitInterval,
      tournamentonHomIntegrand D' W x =
        (W (x (Sum.inl 0), x (Sum.inl 1)) : ℝ) *
        ∏ u : ↥L, g u (x (Sum.inl 0), x (Sum.inl 1)) (x (Sum.inr u)) := by
    intro x
    unfold tournamentonHomIntegrand
    rw [hD'_edges, Finset.prod_insert hnot_mem_c, Finset.prod_image hedge_inj]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    dsimp only [edgeOfLeaf, g]
    split_ifs <;> rfl
  simp_rw [hD'_int]
  let group := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ ↥L => unitInterval)
  let pair : (Fin 2 → unitInterval) ≃ᵐ unitInterval × unitInterval := MeasurableEquiv.finTwoArrow
  let eMeas : ((Fin 2 ⊕ ↥L) → unitInterval) ≃ᵐ (unitInterval × unitInterval) × (↥L → unitInterval) :=
    group.trans (pair.prodCongr (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving eMeas
      (Measure.pi fun _ : Fin 2 ⊕ ↥L => (volume : Measure unitInterval))
      ((volume.prod volume).prod (Measure.pi fun _ : ↥L => (volume : Measure unitInterval))) := by
    have h1 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ ↥L => unitInterval)
    have h2 := (volume_preserving_finTwoArrow unitInterval).prod
      (MeasurePreserving.id (Measure.pi fun _ : ↥L => (volume : Measure unitInterval)))
    exact h2.comp h1
  let Hfun : (unitInterval × unitInterval) × (↥L → unitInterval) → ℝ :=
    fun z => (W z.1 : ℝ) * ∏ u : ↥L, g u z.1 (z.2 u)
  have hrew : ∀ x : (Fin 2 ⊕ ↥L) → unitInterval,
      (W (x (Sum.inl 0), x (Sum.inl 1)) : ℝ) *
        (∏ u : ↥L, g u (x (Sum.inl 0), x (Sum.inl 1)) (x (Sum.inr u))) = Hfun (eMeas x) := fun _ => rfl
  simp_rw [hrew]
  change (∫ x, Hfun (eMeas x) ∂Measure.pi fun _ => volume) ≤ _
  rw [hmp.integral_comp' Hfun]
  have hH_int : Integrable Hfun ((volume.prod volume).prod (Measure.pi fun _ : ↥L => volume)) := by
    have hH_meas : Measurable Hfun := by
      refine (continuous_subtype_val.measurable.comp (W.measurable.comp measurable_fst)).mul ?_
      refine Finset.measurable_prod Finset.univ fun u _ => ?_
      dsimp only [g]
      split_ifs
      · exact continuous_subtype_val.measurable.comp
          (W.measurable.comp (((measurable_pi_apply u).comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)))
      · exact continuous_subtype_val.measurable.comp
          (W.measurable.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_pi_apply u).comp measurable_snd)))
      · exact continuous_subtype_val.measurable.comp
          (W.measurable.comp (((measurable_pi_apply u).comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
      · exact continuous_subtype_val.measurable.comp
          (W.measurable.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply u).comp measurable_snd)))
    refine Integrable.of_bound hH_meas.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun z => ?_
    have hg0 : ∀ u : ↥L, 0 ≤ g u z.1 (z.2 u) := fun u => by dsimp only [g]; split_ifs <;> exact (W _).2.1
    have hg1 : ∀ u : ↥L, g u z.1 (z.2 u) ≤ 1 := fun u => by dsimp only [g]; split_ifs <;> exact (W _).2.2
    have hnn : 0 ≤ Hfun z := mul_nonneg (W z.1).2.1 (Finset.prod_nonneg fun u _ => hg0 u)
    have hle1 : Hfun z ≤ 1 := mul_le_one₀ (W z.1).2.2 (Finset.prod_nonneg fun u _ => hg0 u)
      (Finset.prod_le_one (fun u _ => hg0 u) (fun u _ => hg1 u))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle1
  rw [MeasureTheory.integral_prod _ hH_int]
  let d : unitInterval → ℝ := fun x => ∫ y : unitInterval, (W (x, y) : ℝ)
  have hinner : ∀ p : unitInterval × unitInterval,
      (∫ y : ↥L → unitInterval, Hfun (p, y) ∂Measure.pi fun _ => volume) =
        (W p : ℝ) * ((1 - d p.1) ^ (p₁ + r₁) * d p.1 ^ p₁ * (1 - d p.2) ^ p₂ * d p.2 ^ (p₂ + r₂)) := by
    intro p
    dsimp only [Hfun]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod]
    congr 1
    have hfac : ∀ u : ↥L, (∫ t : unitInterval, g u p t) =
        if u.1 ∈ L₁in then 1 - d p.1
        else if u.1 ∈ L₁out then d p.1
        else if u.1 ∈ L₂in then 1 - d p.2
        else d p.2 := by
      intro u
      dsimp only [g]
      split_ifs
      · exact integral_W_left W p.1
      · rfl
      · exact integral_W_left W p.2
      · rfl
    simp_rw [hfac]
    let S1i : Finset ↥L := Finset.univ.filter fun u => u.1 ∈ L₁in
    let S1o : Finset ↥L := Finset.univ.filter fun u => u.1 ∈ L₁out
    let S2i : Finset ↥L := Finset.univ.filter fun u => u.1 ∈ L₂in
    let S2o : Finset ↥L := Finset.univ.filter fun u => u.1 ∈ L₂out
    have hS1i : S1i.card = p₁ + r₁ := by
      rw [← hL1in_card]
      refine Finset.card_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv =>
          ⟨⟨v, Finset.mem_union_left L₂ (hL1in_sub hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hS1o : S1o.card = p₁ := by
      rw [← hL1out_card]
      refine Finset.card_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv =>
          ⟨⟨v, Finset.mem_union_left L₂ (hL1out_sub hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hS2i : S2i.card = p₂ := by
      rw [← hL2in_card]
      refine Finset.card_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv =>
          ⟨⟨v, Finset.mem_union_right L₁ (hL2in_sub hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hS2o : S2o.card = p₂ + r₂ := by
      rw [← hL2out_card]
      refine Finset.card_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv =>
          ⟨⟨v, Finset.mem_union_right L₁ (hL2out_sub hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hpart : S1i ∪ (S1o ∪ (S2i ∪ S2o)) = Finset.univ := by
      ext u
      simp only [S1i, S1o, S2i, S2o, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases Finset.mem_union.mp u.2 with hu1 | hu2
      · rcases Finset.mem_union.mp (hL1_union.symm ▸ hu1) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rcases Finset.mem_union.mp (hL2_union.symm ▸ hu2) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have hd1 : Disjoint S1i (S1o ∪ (S2i ∪ S2o)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have hu1 : u.1 ∈ L₁in := (Finset.mem_filter.mp h1).2
      simp only [S1o, S2i, S2o, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with h | h | h
      · exact Finset.disjoint_left.mp hL1_disj h hu1
      · exact Finset.disjoint_left.mp hL_disj (hL1in_sub hu1) (hL2in_sub h)
      · exact Finset.disjoint_left.mp hL_disj (hL1in_sub hu1) (hL2out_sub h)
    have hd2 : Disjoint S1o (S2i ∪ S2o) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have hu1 : u.1 ∈ L₁out := (Finset.mem_filter.mp h1).2
      simp only [S2i, S2o, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with h | h
      · exact Finset.disjoint_left.mp hL_disj (hL1out_sub hu1) (hL2in_sub h)
      · exact Finset.disjoint_left.mp hL_disj (hL1out_sub hu1) (hL2out_sub h)
    have hd3 : Disjoint S2i S2o := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact Finset.disjoint_left.mp hL2_disj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← hpart, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_union hd3]
    have hp1i : (∏ u ∈ S1i, if u.1 ∈ L₁in then 1 - d p.1 else if u.1 ∈ L₁out then d p.1 else if u.1 ∈ L₂in then 1 - d p.2 else d p.2) =
        (1 - d p.1) ^ (p₁ + r₁) := by
      rw [Finset.prod_congr rfl fun u hu => if_pos (Finset.mem_filter.mp hu).2, Finset.prod_const, hS1i]
    have hp1o : (∏ u ∈ S1o, if u.1 ∈ L₁in then 1 - d p.1 else if u.1 ∈ L₁out then d p.1 else if u.1 ∈ L₂in then 1 - d p.2 else d p.2) =
        d p.1 ^ p₁ := by
      rw [Finset.prod_congr rfl fun u hu => by
        have h := (Finset.mem_filter.mp hu).2
        rw [if_neg (Finset.disjoint_left.mp hL1_disj h), if_pos h], Finset.prod_const, hS1o]
    have hp2i : (∏ u ∈ S2i, if u.1 ∈ L₁in then 1 - d p.1 else if u.1 ∈ L₁out then d p.1 else if u.1 ∈ L₂in then 1 - d p.2 else d p.2) =
        (1 - d p.2) ^ p₂ := by
      rw [Finset.prod_congr rfl fun u hu => by
        have h := (Finset.mem_filter.mp hu).2
        have hn1i : u.1 ∉ L₁in := fun h' => Finset.disjoint_left.mp hL_disj (hL1in_sub h') (hL2in_sub h)
        have hn1o : u.1 ∉ L₁out := fun h' => Finset.disjoint_left.mp hL_disj (hL1out_sub h') (hL2in_sub h)
        rw [if_neg hn1i, if_neg hn1o, if_pos h], Finset.prod_const, hS2i]
    have hp2o : (∏ u ∈ S2o, if u.1 ∈ L₁in then 1 - d p.1 else if u.1 ∈ L₁out then d p.1 else if u.1 ∈ L₂in then 1 - d p.2 else d p.2) =
        d p.2 ^ (p₂ + r₂) := by
      rw [Finset.prod_congr rfl fun u hu => by
        have h := (Finset.mem_filter.mp hu).2
        have hn1i : u.1 ∉ L₁in := fun h' => Finset.disjoint_left.mp hL_disj (hL1in_sub h') (hL2out_sub h)
        have hn1o : u.1 ∉ L₁out := fun h' => Finset.disjoint_left.mp hL_disj (hL1out_sub h') (hL2out_sub h)
        have hn2i : u.1 ∉ L₂in := Finset.disjoint_right.mp hL2_disj h
        rw [if_neg hn1i, if_neg hn1o, if_neg hn2i], Finset.prod_const, hS2o]
    rw [hp1i, hp1o, hp2i, hp2o]; ring
  simp_rw [hinner]
  have hd_meas : Measurable d := outdeg_measurable W
  have hd_bounds : ∀ x : unitInterval, 0 ≤ d x ∧ d x ≤ 1 := outdeg_bounds W
  have hW_meas : Measurable (fun p : unitInterval × unitInterval => (W p : ℝ)) :=
    continuous_subtype_val.measurable.comp W.measurable
  have hLHS_int : Integrable (fun p : unitInterval × unitInterval =>
      (W p : ℝ) * ((1 - d p.1) ^ (p₁ + r₁) * d p.1 ^ p₁ * (1 - d p.2) ^ p₂ * d p.2 ^ (p₂ + r₂))) (volume.prod volume) := by
    have hm : Measurable (fun p : unitInterval × unitInterval =>
        (W p : ℝ) * ((1 - d p.1) ^ (p₁ + r₁) * d p.1 ^ p₁ * (1 - d p.2) ^ p₂ * d p.2 ^ (p₂ + r₂))) :=
      hW_meas.mul (((((measurable_const.sub (hd_meas.comp measurable_fst)).pow_const _).mul
        ((hd_meas.comp measurable_fst).pow_const _)).mul
        ((measurable_const.sub (hd_meas.comp measurable_snd)).pow_const _)).mul
        ((hd_meas.comp measurable_snd).pow_const _))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun p => ?_
    obtain ⟨h01, h11⟩ := hd_bounds p.1
    obtain ⟨h02, h12⟩ := hd_bounds p.2
    have hnn : 0 ≤ (W p : ℝ) * ((1 - d p.1) ^ (p₁ + r₁) * d p.1 ^ p₁ * (1 - d p.2) ^ p₂ * d p.2 ^ (p₂ + r₂)) :=
      mul_nonneg (W p).2.1 (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h01 _))
        (pow_nonneg (by linarith) _)) (pow_nonneg h02 _))
    have hle : (W p : ℝ) * ((1 - d p.1) ^ (p₁ + r₁) * d p.1 ^ p₁ * (1 - d p.2) ^ p₂ * d p.2 ^ (p₂ + r₂)) ≤ 1 :=
      mul_le_one₀ (W p).2.2
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h01 _)) (pow_nonneg (by linarith) _)) (pow_nonneg h02 _))
        (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (by linarith) (by linarith)) (pow_nonneg h01 _) (pow_le_one₀ h01 h11))
          (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith) (by linarith))) (pow_nonneg h02 _) (pow_le_one₀ h02 h12))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have hCore_int : Integrable (fun p : unitInterval × unitInterval =>
      (1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂) (volume.prod volume) := by
    have hm : Measurable (fun p : unitInterval × unitInterval => (1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂) :=
      (((measurable_const.sub (hd_meas.comp measurable_fst)).pow_const _).mul hW_meas).mul
        ((hd_meas.comp measurable_snd).pow_const _)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun p => ?_
    obtain ⟨h01, h11⟩ := hd_bounds p.1
    obtain ⟨h02, h12⟩ := hd_bounds p.2
    have hnn : 0 ≤ (1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂ :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (W p).2.1) (pow_nonneg h02 _)
    have hle : (1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂ ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (by linarith) (by linarith)) (W p).2.1 (W p).2.2)
        (pow_nonneg h02 _) (pow_le_one₀ h02 h12)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have hpt : ∀ p : unitInterval × unitInterval,
      (W p : ℝ) * ((1 - d p.1) ^ (p₁ + r₁) * d p.1 ^ p₁ * (1 - d p.2) ^ p₂ * d p.2 ^ (p₂ + r₂)) ≤
        ((1 / 4 : ℝ) ^ p₁ * (1 / 4 : ℝ) ^ p₂) * ((1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂) := by
    intro p
    obtain ⟨h01, h11⟩ := hd_bounds p.1
    obtain ⟨h02, h12⟩ := hd_bounds p.2
    have h1 : ((1 - d p.1) * d p.1) ^ p₁ ≤ (1 / 4 : ℝ) ^ p₁ :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) h01) (by nlinarith [sq_nonneg (d p.1 - 1 / 2)]) p₁
    have h2 : ((1 - d p.2) * d p.2) ^ p₂ ≤ (1 / 4 : ℝ) ^ p₂ :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) h02) (by nlinarith [sq_nonneg (d p.2 - 1 / 2)]) p₂
    have hcore_nn : 0 ≤ (1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂ :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (W p).2.1) (pow_nonneg h02 _)
    calc (W p : ℝ) * ((1 - d p.1) ^ (p₁ + r₁) * d p.1 ^ p₁ * (1 - d p.2) ^ p₂ * d p.2 ^ (p₂ + r₂))
        = (((1 - d p.1) * d p.1) ^ p₁ * ((1 - d p.2) * d p.2) ^ p₂) *
          ((1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂) := by
          rw [pow_add, pow_add, mul_pow, mul_pow]; ring
      _ ≤ ((1 / 4 : ℝ) ^ p₁ * (1 / 4 : ℝ) ^ p₂) * ((1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (pow_nonneg (mul_nonneg (by linarith) h02) _) (pow_nonneg (by norm_num) _))
            hcore_nn
  have hcore := core_bound_tournamenton W r₁ r₂ (by dsimp only [r₁]; omega) (by dsimp only [r₂]; omega)
  have hk1_eq : k₁ = 2 * p₁ + r₁ := (Nat.div_add_mod k₁ 2).symm
  have hk2_eq : k₂ = 2 * p₂ + r₂ := (Nat.div_add_mod k₂ 2).symm
  calc (∫ p : unitInterval × unitInterval,
        (W p : ℝ) * ((1 - d p.1) ^ (p₁ + r₁) * d p.1 ^ p₁ * (1 - d p.2) ^ p₂ * d p.2 ^ (p₂ + r₂)) ∂(volume.prod volume))
      ≤ ∫ p : unitInterval × unitInterval,
        ((1 / 4 : ℝ) ^ p₁ * (1 / 4 : ℝ) ^ p₂) * ((1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂) ∂(volume.prod volume) :=
        MeasureTheory.integral_mono hLHS_int (hCore_int.const_mul _) hpt
    _ = ((1 / 4 : ℝ) ^ p₁ * (1 / 4 : ℝ) ^ p₂) *
        (∫ p : unitInterval × unitInterval, (1 - d p.1) ^ r₁ * (W p : ℝ) * d p.2 ^ r₂ ∂(volume.prod volume)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ ((1 / 4 : ℝ) ^ p₁ * (1 / 4 : ℝ) ^ p₂) * (1 / 2 : ℝ) ^ (1 + r₁ + r₂) :=
        mul_le_mul_of_nonneg_left hcore (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
    _ = (1 / 2 : ℝ) ^ T.edgeFinset.card := by
        rw [hcard_E, show 1 + k₁ + k₂ = 2 * p₁ + 2 * p₂ + (1 + r₁ + r₂) by omega,
          pow_add (1 / 2 : ℝ) (2 * p₁ + 2 * p₂), pow_add (1 / 2 : ℝ) (2 * p₁),
          pow_mul (1 / 2 : ℝ) 2 p₁, pow_mul (1 / 2 : ℝ) 2 p₂]
        norm_num

private lemma small_non_star_is_double_star {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnstar : ¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) (hle4 : Fintype.card V ≤ 4) :
    ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂ := by
  have : Nonempty V := hT.connected.nonempty
  have hne1 : Fintype.card V ≠ 1 := by
    intro h1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (Finset.univ : Finset V).card = 1 by rw [Finset.card_univ, h1])
    exact hnstar ⟨c, fun u v _ => Or.inl (Finset.mem_singleton.mp (hc ▸ Finset.mem_univ u))⟩
  have hne2 : Fintype.card V ≠ 2 := by
    intro h2
    obtain ⟨c₁, c₂, _, hc⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset V).card = 2 by rw [Finset.card_univ, h2])
    refine hnstar ⟨c₁, fun u v huv => ?_⟩
    have hu : u = c₁ ∨ u = c₂ := by
      have : u ∈ ({c₁, c₂} : Finset V) := hc ▸ Finset.mem_univ u; simpa using this
    have hv : v = c₁ ∨ v = c₂ := by
      have : v ∈ ({c₁, c₂} : Finset V) := hc ▸ Finset.mem_univ v; simpa using this
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (T.loopless.irrefl _ huv).elim
  have hne3 : Fintype.card V ≠ 3 := by
    intro h3
    obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp (show (Finset.univ : Finset V).card = 3 by rw [Finset.card_univ, h3])
    have hmem : ∀ w : V, w = x ∨ w = y ∨ w = z := fun w => by
      have : w ∈ ({x, y, z} : Finset V) := huniv ▸ Finset.mem_univ w; simpa [or_assoc] using this
    have hnot_tri : ¬ (T.Adj x y ∧ T.Adj y z ∧ T.Adj z x) := by
      rintro ⟨h1, h2, h3⟩
      let cyc : T.Walk x x := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
      have hcyc : cyc.IsCycle := Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨by simp [cyc, hxy, hxz, hyz, hxy.symm, hxz.symm]⟩ (by simp [cyc]))
        (by simp [cyc, hyz, hxy.symm, hxz.symm])
      exact hT.isAcyclic cyc hcyc
    by_cases h1 : ¬ T.Adj x y
    · exact hnstar ⟨z, fun u v huv => by
        rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl
        · exact (T.loopless.irrefl _ huv).elim
        · exact (h1 huv).elim
        · exact Or.inr rfl
        · exact (h1 huv.symm).elim
        · exact (T.loopless.irrefl _ huv).elim
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl⟩
    · by_cases h2 : ¬ T.Adj y z
      · exact hnstar ⟨x, fun u v huv => by
          rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (T.loopless.irrefl _ huv).elim
          · exact (h2 huv).elim
          · exact Or.inr rfl
          · exact (h2 huv.symm).elim
          · exact (T.loopless.irrefl _ huv).elim⟩
      · have h3' : ¬ T.Adj z x := fun hzx => hnot_tri ⟨not_not.mp h1, not_not.mp h2, hzx⟩
        exact hnstar ⟨y, fun u v huv => by
          rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl
          · exact (T.loopless.irrefl _ huv).elim
          · exact Or.inr rfl
          · exact (h3' huv.symm).elim
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact (h3' huv).elim
          · exact Or.inr rfl
          · exact (T.loopless.irrefl _ huv).elim⟩
  have hcard4 : Fintype.card V = 4 := by have := Fintype.card_pos (α := V); omega
  have hex_edge : ∃ a b : V, T.Adj a b := by
    have hE3 : T.edgeFinset.card = 3 := by have := hT.card_edgeFinset; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < T.edgeFinset.card)
    induction e using Sym2.ind with | _ a b => exact ⟨a, b, mem_edgeFinset.mp he⟩
  obtain ⟨a, b, hab⟩ := hex_edge
  by_cases hcov : ∀ u v : V, T.Adj u v → u = a ∨ v = a ∨ u = b ∨ v = b
  · exact ⟨a, b, hab, hcov⟩
  · push Not at hcov
    obtain ⟨c, d, hcd, hca, hda, hcb, hdb⟩ := hcov
    have hne_ab : a ≠ b := T.ne_of_adj hab
    have hne_cd : c ≠ d := T.ne_of_adj hcd
    have huniv : ({a, b, c, d} : Finset V) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [hne_ab, hca.symm, hda.symm]),
        Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
        Finset.card_insert_of_notMem (by simp [hne_cd]), Finset.card_singleton, hcard4]
    have hmem : ∀ w : V, w = a ∨ w = b ∨ w = c ∨ w = d := fun w => by
      have : w ∈ ({a, b, c, d} : Finset V) := huniv.symm ▸ Finset.mem_univ w
      simpa [or_assoc] using this
    have hbridge : ∃ x y : V, (x = a ∨ x = b) ∧ (y = c ∨ y = d) ∧ T.Adj x y := by
      obtain ⟨p⟩ := hT.connected a c
      have hex_k : ∃ k : ℕ, k ≤ p.length ∧ (p.getVert k = c ∨ p.getVert k = d) :=
        ⟨p.length, le_rfl, Or.inl (Walk.getVert_length p)⟩
      let k := Nat.find hex_k
      have hk_spec := Nat.find_spec hex_k
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        have h1 := hk_spec.2; change p.getVert k = c ∨ p.getVert k = d at h1
        rw [hk0, Walk.getVert_zero] at h1
        rcases h1 with h | h
        · exact hca h.symm
        · exact hda h.symm
      have hprev : p.getVert (k - 1) = a ∨ p.getVert (k - 1) = b := by
        rcases hmem (p.getVert (k - 1)) with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, Or.inl h⟩).elim
        · exact (Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, Or.inr h⟩).elim
      have hadj : T.Adj (p.getVert (k - 1)) (p.getVert k) := by
        have := p.adj_getVert_succ (show k - 1 < p.length by omega)
        rw [show k - 1 + 1 = k by omega] at this; exact this
      exact ⟨p.getVert (k - 1), p.getVert k, hprev, hk_spec.2, hadj⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hbridge
    refine ⟨x, y, hxy, fun u v huv => ?_⟩
    have hE3 : T.edgeFinset.card = 3 := by have := hT.card_edgeFinset; omega
    let E3 : Finset (Sym2 V) := {s(a, b), s(c, d), s(x, y)}
    have hE3_sub : E3 ⊆ T.edgeFinset := by
      intro e he; simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rw [mem_edgeFinset]
      · exact hab
      · exact hcd
      · exact hxy
    have hE3_card : E3.card = 3 := by
      dsimp only [E3]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Sym2.eq_iff, not_or]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact ⟨fun ⟨h, _⟩ => hca h, fun ⟨_, h⟩ => hda h⟩
        · exact ⟨fun ⟨h, _⟩ => hca h, fun ⟨_, h⟩ => hda h⟩
        · exact ⟨fun ⟨h, _⟩ => hcb h, fun ⟨_, h⟩ => hdb h⟩
        · exact ⟨fun ⟨h, _⟩ => hcb h, fun ⟨_, h⟩ => hdb h⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun ⟨h, _⟩ => hca h.symm, fun ⟨h, _⟩ => hda h.symm⟩, ?_⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact ⟨fun ⟨_, h⟩ => hcb h.symm, fun ⟨h, _⟩ => hca h.symm⟩
        · exact ⟨fun ⟨_, h⟩ => hdb h.symm, fun ⟨h, _⟩ => hda h.symm⟩
        · exact ⟨fun ⟨_, h⟩ => hcb h.symm, fun ⟨h, _⟩ => hca h.symm⟩
        · exact ⟨fun ⟨_, h⟩ => hdb h.symm, fun ⟨h, _⟩ => hda h.symm⟩
    have hE3_eq : E3 = T.edgeFinset := Finset.eq_of_subset_of_card_le hE3_sub (by omega)
    have hmem_e : s(u, v) ∈ E3 := hE3_eq.symm ▸ mem_edgeFinset.mpr huv
    simp only [E3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem_e
    rcases hmem_e with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · rcases hx with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · rcases hy with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
    · rcases hy with rfl | rfl; exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 5 ≤ Fintype.card V →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
    (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →
    (∃ a b c : V, a ≠ b ∧ (∀ x, T.Adj a x ↔ x = c) ∧ (∀ x, T.Adj b x ↔ x = c)) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 5 ≤ Fintype.card V →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
    (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

theorem main : H1 → H2 →
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1.H2 := by
  intro h1 h2 V _ _ T _ hT hnstar
  by_cases hds : ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂
  · obtain ⟨c₁, c₂, hc_adj, hcov⟩ := hds
    exact double_star_anti_sidorenko_tournamenton T hT c₁ c₂ hc_adj hcov
  · have h5 : 5 ≤ Fintype.card V := by
      by_contra hlt
      exact hds (small_non_star_is_double_star T hT hnstar (by omega))
    by_cases hch : ∃ a b c : V, a ≠ b ∧ (∀ x, T.Adj a x ↔ x = c) ∧ (∀ x, T.Adj b x ↔ x = c)
    · exact h1 T hT h5 hnstar hds hch
    · exact h2 T hT h5 hnstar hds (fun a b c hab ha hb => hch ⟨a, b, c, hab, ha, hb⟩)

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1
