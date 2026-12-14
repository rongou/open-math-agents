import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1
/-!
# Coloring triangle-free graphs of large maximum degree

Count extensions of a coloring outside a vertex and its neighborhood.
Independence of the neighborhood turns the extension counts into products.
-/

-- Credit: @mrcoven94

open Finset
open OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1

namespace NeighborhoodCounting

variable {m q Δ : ℕ}

section Counting

variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (q : ℕ) [NeZero q]

private def A (S : Finset (Fin m)) : Finset (Fin m → Fin q) :=
  univ.filter fun f => (∀ u ∉ S, f u = 0) ∧
    ∀ u ∈ S, ∀ w ∈ S, H.Adj u w → f u ≠ f w

private noncomputable def Z (S : Finset (Fin m)) : ℝ := (A H q S).card

variable {q}

private def L (R : Finset (Fin m)) (g : Fin m → Fin q) (u : Fin m) :=
  univ.filter fun c => ∀ w ∈ R, H.Adj u w → g w ≠ c

private def choices (R T : Finset (Fin m)) (g : Fin m → Fin q) (u : Fin m) :=
  if u ∈ T then L H R g u else {g u}

private lemma extensions {R T : Finset (Fin m)} (hd : Disjoint R T)
    (hi : ∀ u ∈ T, ∀ w ∈ T, ¬ H.Adj u w) (F : (Fin m → Fin q) → ℝ) :
    ∑ f ∈ A H q (R ∪ T), F f =
      ∑ g ∈ A H q R, ∑ f ∈ Fintype.piFinset (choices H R T g), F f := by
  let res := fun (f : Fin m → Fin q) u => if u ∈ R then f u else 0
  have hr (f) (hf : f ∈ A H q (R ∪ T)) : res f ∈ A H q R := by
    refine mem_filter.mpr ⟨mem_univ _, fun u hu => if_neg hu, ?_⟩
    intro u hu w hw a
    simpa only [res, if_pos hu, if_pos hw] using
      (mem_filter.mp hf).2.2 u (mem_union_left _ hu) w (mem_union_left _ hw) a
  rw [← sum_fiberwise_of_maps_to hr]
  refine sum_congr rfl fun g hg => sum_congr ?_ fun _ _ => rfl
  obtain ⟨hzero, hproper⟩ := (mem_filter.mp hg).2
  ext f
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hf, rfl⟩ u
    obtain ⟨hz, hp⟩ := (mem_filter.mp hf).2
    by_cases hu : u ∈ T
    · rw [choices, if_pos hu, L, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      intro w hw a
      simpa only [res, if_pos hw] using
        hp w (mem_union_left _ hw) u (mem_union_right _ hu) a.symm
    · rw [choices, if_neg hu, mem_singleton]
      by_cases h : u ∈ R
      · exact (if_pos h).symm
      · simpa only [res, if_neg h] using hz u (by simp [h, hu])
  · intro hf
    have he u (hu : u ∉ T) : f u = g u := by simpa [choices, hu] using hf u
    have heR u (hu : u ∈ R) := he u (disjoint_left.mp hd hu)
    have cross u (hu : u ∈ T) w (hw : w ∈ R) (a : H.Adj u w) : f w ≠ f u := by
      have h := hf u
      rw [choices, if_pos hu, L, mem_filter] at h
      rw [heR w hw]
      exact h.2 w hw a
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · intro u hu
      simp only [mem_union, not_or] at hu
      exact (he u hu.2).trans (hzero u hu.1)
    · intro u hu w hw a
      rcases mem_union.mp hu with ur | ut <;> rcases mem_union.mp hw with wr | wt
      · rw [heR u ur, heR w wr]
        exact hproper u ur w wr a
      · exact cross w wt u ur a.symm
      · exact (cross u ut w wr a).symm
      · exact (hi u ut w wt a).elim
    · funext u
      by_cases hu : u ∈ R
      · exact (if_pos hu).trans (heR u hu)
      · exact (if_neg hu).trans (hzero u hu).symm

private lemma count_union {R T : Finset (Fin m)} (hd : Disjoint R T)
    (hi : ∀ u ∈ T, ∀ w ∈ T, ¬ H.Adj u w) :
    Z H q (R ∪ T) = ∑ g ∈ A H q R, ∏ u ∈ T, ((L H R g u).card : ℝ) := by
  simpa [Z, Fintype.card_piFinset, choices, apply_ite Finset.card, prod_ite_mem] using
    extensions H hd hi (fun _ : Fin m → Fin q => (1 : ℝ))

end Counting

variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

private lemma count_center [NeZero q] {R N : Finset (Fin m)} {v : Fin m}
    (hd : Disjoint R N) (hi : ∀ u ∈ N, ∀ w ∈ N, ¬ H.Adj u w)
    (hv : v ∉ R ∪ N) (hn : ∀ u ∈ N, H.Adj v u) (hr : ∀ w ∈ R, ¬ H.Adj v w) :
    Z H q (insert v (R ∪ N)) =
      ∑ g ∈ A H q R, ∑ c : Fin q, ∏ u ∈ N, (((L H R g u).erase c).card : ℝ) := by
  simp only [mem_union, not_or] at hv
  have hdis : Disjoint (insert v R) N := disjoint_insert_left.mpr ⟨hv.2, hd⟩
  have hsing : Disjoint R {v} := disjoint_singleton_right.mpr hv.1
  have hind : ∀ u ∈ ({v} : Finset _), ∀ w ∈ ({v} : Finset _), ¬ H.Adj u w := by simp
  rw [← insert_union, count_union H hdis hi, ← union_singleton, extensions H hsing hind]
  refine sum_congr rfl fun g _ => ?_
  refine sum_bij (fun f _ => f v) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro f hf f' hf' he
    funext u
    by_cases hu : u = v
    · exact hu.symm ▸ he
    · have h := Fintype.mem_piFinset.mp hf u
      have h' := Fintype.mem_piFinset.mp hf' u
      simp [choices, hu] at h h'
      exact h.trans h'.symm
  · intro c _
    refine ⟨Function.update g v c, Fintype.mem_piFinset.mpr ?_, Function.update_self ..⟩
    intro u
    by_cases hu : u = v
    · subst u
      simp only [choices, mem_singleton, ↓reduceIte, L, mem_filter, mem_univ, true_and]
      exact fun w hw a => (hr w hw a).elim
    · simp [choices, hu]
  · intro f hf
    refine prod_congr rfl fun u hu => ?_
    have eq : L H (insert v R) f u = (L H R g u).erase (f v) := by
      ext c
      simp only [L, mem_filter, mem_univ, true_and, forall_mem_insert, mem_erase,
        (hn u hu).symm, true_implies]
      rw [ne_comm]
      have he (w) (hw : w ∈ R) : f w = g w := by
        have hwv : w ≠ v := by rintro rfl; exact hv.1 hw
        simpa [choices, hwv] using Fintype.mem_piFinset.mp hf w
      exact and_congr_right fun _ => forall_congr' fun w =>
        forall_congr' fun hw => by rw [he w hw]
    rw [union_singleton, eq]

private lemma exp_bound : (1 : ℝ) / 8 ≤ Real.exp (-2) := by
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (Real.exp_pos 2)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private lemma tangent (y : ℝ) : Real.exp (-2) * (3 - y) ≤ Real.exp (-y) := by
  calc
    _ ≤ Real.exp (-2) * Real.exp (2 - y) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (2 - y)]
    _ = _ := by rw [← Real.exp_add]; ring_nf

-- Each list spreads its total penalty equally among its colors.
private noncomputable def cost (s : Finset (Fin q)) (c : Fin q) : ℝ :=
  if c ∈ s then (1 + 2 / (s.card : ℝ)) / s.card else 0

private lemma cost_sum (s : Finset (Fin q)) (hs : s.card ≠ 0) :
    ∑ c, cost s c = 1 + 2 / (s.card : ℝ) := by
  unfold cost
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast hs

private lemma factor (s : Finset (Fin q)) (c : Fin q) (hs : s.card ≠ 1) :
    Real.exp (-cost s c) * s.card ≤ ((s.erase c).card : ℝ) := by
  by_cases hc : c ∈ s
  · have hp := card_pos.mpr (show s.Nonempty from ⟨c, hc⟩)
    have h2 : (2 : ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
    have h : (0 : ℝ) < s.card - 1 := by linarith
    rw [card_erase_of_mem hc, Nat.cast_sub hp, Nat.cast_one, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ (cost s c + 1) * (s.card - 1 : ℝ) := by
        rw [cost, if_pos hc]
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) h.le
  · simp [cost, hc]

private lemma color_bound (N : Finset (Fin m)) (D : Fin m → Finset (Fin q)) (c : Fin q) :
    Real.exp (-2) * (3 - ∑ u ∈ N, cost (D u) c) * (∏ u ∈ N, ((D u).card : ℝ)) ≤
      ∏ u ∈ N, (((D u).erase c).card : ℝ) := by
  by_cases bad : ∃ u ∈ N, (D u).card = 1 ∧ c ∈ D u
  · obtain ⟨u, hu, he, hc⟩ := bad
    have h : (3 : ℝ) ≤ ∑ w ∈ N, cost (D w) c := by
      have hh : cost (D u) c = 3 := by norm_num [cost, he, hc]
      rw [← hh]
      exact single_le_sum (f := fun w => cost (D w) c)
        (fun w _ => by unfold cost; split <;> positivity) hu
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h))
      (by positivity)) (by positivity)
  · apply le_trans (mul_le_mul_of_nonneg_right (tangent _) (by positivity))
    rw [← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => by positivity)
    intro u hu
    by_cases hc : c ∈ D u
    · exact factor _ _ fun he => bad ⟨u, hu, he, hc⟩
    · simp [cost, hc]

private lemma fiber_bound {N : Finset (Fin m)} (hN : N.card ≤ Δ)
    (D : Fin m → Finset (Fin q)) :
    Real.exp (-2) * ((3 * (q : ℝ) - Δ) * (∏ u ∈ N, ((D u).card : ℝ)) -
      2 * ∑ u ∈ N, ∏ w ∈ N.erase u, ((D w).card : ℝ)) ≤
      ∑ c : Fin q, ∏ u ∈ N, (((D u).erase c).card : ℝ) := by
  let d := fun u => ((D u).card : ℝ)
  let P := ∏ u ∈ N, d u
  have hp : 0 ≤ P := by unfold P d; positivity
  have hcost (u) (hu : u ∈ N) :
      (∑ c, cost (D u) c) * P ≤ P + 2 * ∏ w ∈ N.erase u, d w := by
    unfold P
    rw [← prod_erase_mul N d hu]
    by_cases hz : (D u).card = 0
    · simp only [d, hz, Nat.cast_zero, mul_zero, zero_add]
      positivity
    · rw [cost_sum _ hz]
      have hn : d u ≠ 0 := by unfold d; exact_mod_cast hz
      change (1 + 2 / d u) * _ ≤ _
      field_simp
      exact le_rfl
  have hs := sum_le_sum hcost
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  apply le_trans _ (sum_le_sum (fun c _ => color_bound N D c))
  rw [← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hd : (N.card : ℝ) * P ≤ Δ * P :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hp
  change (3 * (q : ℝ) - Δ) * P - 2 * (∑ u ∈ N, ∏ w ∈ N.erase u, d w) ≤
    ((q : ℝ) * 3 - ∑ u ∈ N, ∑ c, cost (D u) c) * P
  linarith only [hs, hd]

private lemma recurrence [NeZero q] {R N : Finset (Fin m)} {v : Fin m}
    (hd : Disjoint R N) (hi : ∀ u ∈ N, ∀ w ∈ N, ¬ H.Adj u w)
    (hv : v ∉ R ∪ N) (hn : ∀ u ∈ N, H.Adj v u) (hr : ∀ w ∈ R, ¬ H.Adj v w)
    (hN : N.card ≤ Δ) :
    Real.exp (-2) * ((3 * (q : ℝ) - Δ) * Z H q (R ∪ N) -
      2 * ∑ u ∈ N, Z H q ((R ∪ N).erase u)) ≤ Z H q (insert v (R ∪ N)) := by
  have hdel (u) (hu : u ∈ N) :
      Z H q ((R ∪ N).erase u) =
        ∑ g ∈ A H q R, ∏ w ∈ N.erase u, ((L H R g w).card : ℝ) := by
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp hd hu)]
    exact count_union H (hd.mono_right (erase_subset _ _)) fun a ha b hb =>
      hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  rw [count_center H hd hi hv hn hr, count_union H hd hi, sum_congr rfl hdel, sum_comm,
    mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun g _ => fiber_bound hN (L H R g)

private lemma growth [NeZero q] (hΔ : 524 ≤ Δ) (hq : (Δ : ℝ) / 2 + 2 ≤ q)
    (ht : H.CliqueFree 3) (hm : H.maxDegree ≤ Δ) {S : Finset (Fin m)} {v : Fin m}
    (hv : v ∉ S) (ih : ∀ u ∈ S, (Δ : ℝ) / 40 * Z H q (S.erase u) ≤ Z H q S) :
    (Δ : ℝ) / 40 * Z H q S ≤ Z H q (insert v S) := by
  let N := S.filter (H.Adj v)
  let R := S \ N
  have hsub : N ⊆ S := filter_subset _ _
  have he : R ∪ N = S := sdiff_union_of_subset hsub
  have hn (u) (hu : u ∈ N) := (mem_filter.mp hu).2
  have hi (u) (hu : u ∈ N) (w) (hw : w ∈ N) :=
    not_adj_of_triangleFree ht (hn u hu) (hn w hw)
  have hr (w) (hw : w ∈ R) : ¬ H.Adj v w := fun a =>
    (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, a⟩)
  have hN : N.card ≤ Δ := by
    have hne : N ⊆ H.neighborFinset v := fun u hu => (H.mem_neighborFinset v u).mpr (hn u hu)
    exact (card_le_card hne).trans (by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (H.degree_le_maxDegree v).trans hm)
  have recBound := recurrence (q := q) H (show Disjoint R N from sdiff_disjoint)
    hi (by rw [he]; exact hv : v ∉ R ∪ N) hn hr hN
  rw [he] at recBound
  have hd : (524 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hz : 0 ≤ Z H q S := by unfold Z; positivity
  have hs : (∑ u ∈ N, Z H q (S.erase u)) ≤ 40 * Z H q S := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Δ / 40 by linarith)
    rw [mul_sum]
    apply le_trans (sum_le_sum (fun u hu => ih u (hsub hu)))
    rw [sum_const, nsmul_eq_mul]
    have hle : (N.card : ℝ) ≤ Δ := by exact_mod_cast hN
    linarith only [mul_le_mul_of_nonneg_right hle hz]
  apply le_trans _ recBound
  have hcoef : 8 * ((Δ : ℝ) / 40) ≤ 3 * (q : ℝ) - Δ - 80 := by linarith
  calc
    _ = 1 / 8 * (8 * ((Δ : ℝ) / 40) * Z H q S) := by ring
    _ ≤ Real.exp (-2) * (8 * ((Δ : ℝ) / 40) * Z H q S) :=
      mul_le_mul_of_nonneg_right exp_bound (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith only [hs, mul_le_mul_of_nonneg_right hcoef hz]

private lemma positive_count [NeZero q] (hΔ : 524 ≤ Δ) (hq : (Δ : ℝ) / 2 + 2 ≤ q)
    (ht : H.CliqueFree 3) (hm : H.maxDegree ≤ Δ) (S : Finset (Fin m)) :
    0 < Z H q S ∧ ∀ u ∈ S, (Δ : ℝ) / 40 * Z H q (S.erase u) ≤ Z H q S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have step (u) (hu : u ∈ S) : (Δ : ℝ) / 40 * Z H q (S.erase u) ≤ Z H q S := by
      have h := growth H hΔ hq ht hm (notMem_erase u S) (ih _ (erase_ssubset hu)).2
      rwa [insert_erase hu] at h
    refine ⟨?_, step⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · unfold Z
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => 0, by simp [A]⟩)
    · have hd : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
      exact lt_of_lt_of_le (mul_pos (by positivity) (ih _ (erase_ssubset hu)).1) (step u hu)

end NeighborhoodCounting

open NeighborhoodCounting

theorem OMA.solution : OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1.H1 := by
  intro m Δ H _ hΔ ht _ hm _ _ _
  let q := (Δ + 1) / 2 + 2
  have : NeZero q := ⟨by unfold q; omega⟩
  have hq : (Δ : ℝ) / 2 + 2 ≤ q := by
    have h : (Δ : ℝ) + 4 ≤ 2 * q := by
      exact_mod_cast (show Δ + 4 ≤ 2 * q by unfold q; omega)
    linarith
  have h := (positive_count H hΔ hq ht hm univ).1
  obtain ⟨f, hf⟩ := card_pos.mp (Nat.cast_pos.mp h)
  exact ⟨SimpleGraph.Coloring.mk f (fun {u w} a =>
    (mem_filter.mp hf).2.2 u (mem_univ _) w (mem_univ _) a)⟩
