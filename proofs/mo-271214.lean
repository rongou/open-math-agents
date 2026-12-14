import OMAStatements.S_mo_271214
import Mathlib

-- Problem: mo-271214
-- Upstream: https://mathoverflow.net/questions/271214
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux271214

open Metric Set OMA.S_mo_271214

theorem refine_cover {X : Type*} [MetricSpace X] (K : ℕ)
    (hd : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T) :
    ∀ (j : ℕ) (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ^ j ∧ Covers (r / 2 ^ j) (ball x r) T := by
  classical
  intro j
  induction j with
  | zero =>
    intro x r hr
    exact ⟨{x}, by simp, fun y hy => ⟨x, Finset.mem_singleton_self x, by simpa using hy⟩⟩
  | succ j ih =>
    intro x r hr
    obtain ⟨T, hT, hcov⟩ := ih x r hr
    have hr' : 0 < r / 2 ^ j := by positivity
    choose S hS hScov using fun t => hd t (r / 2 ^ j) hr'
    refine ⟨T.biUnion S, ?_, ?_⟩
    · calc (T.biUnion S).card ≤ ∑ t ∈ T, (S t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ T, K := Finset.sum_le_sum (fun t _ => hS t)
        _ = T.card * K := by simp
        _ ≤ K ^ j * K := Nat.mul_le_mul_right _ hT
        _ = K ^ (j + 1) := (pow_succ _ _).symm
    · intro y hy
      obtain ⟨t, ht, hyt⟩ := hcov y hy
      obtain ⟨s, hs, hys⟩ := hScov t y hyt
      refine ⟨s, Finset.mem_biUnion.2 ⟨t, ht, hs⟩, ?_⟩
      have : r / 2 ^ (j + 1) = r / 2 ^ j / 2 := by rw [pow_succ, div_div]
      rw [this]; exact hys

theorem fine_cover {X : Type*} [MetricSpace X] (K : ℕ) (hK : 1 ≤ K)
    (hd : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T)
    (x : X) (r ε : ℝ) (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ T : Finset X, Covers ε (ball x r) T ∧
      (T.card : ℝ) ≤ K * (r / ε) ^ (Real.logb 2 (K : ℝ)) := by
  classical
  have hr : 0 < r := lt_of_lt_of_le hε hεr
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hd0 : 0 ≤ Real.logb 2 (K : ℝ) := Real.logb_nonneg (by norm_num) hK1
  have hex : ∃ n : ℕ, r / ε ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / ε) (one_lt_two (α := ℝ))
    exact ⟨n, hn.le⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j : ℕ, r / ε ≤ 2 ^ j ∧ ∀ i < j, ¬ r / ε ≤ 2 ^ i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  obtain ⟨T, hT, hcov⟩ := refine_cover K hd j x r hr
  have hrε : r / 2 ^ j ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at hj
    linarith
  refine ⟨T, fun y hy => ?_, ?_⟩
  · obtain ⟨t, ht, hyt⟩ := hcov y hy
    exact ⟨t, ht, ball_subset_ball hrε hyt⟩
  · have hT' : (T.card : ℝ) ≤ (K : ℝ) ^ j := by exact_mod_cast hT
    have h1 : (1 : ℝ) ≤ r / ε := by rw [le_div_iff₀ hε]; linarith
    refine hT'.trans ?_
    rcases j with _ | i
    · have : (1 : ℝ) ≤ (r / ε) ^ (Real.logb 2 (K : ℝ)) := Real.one_le_rpow h1 hd0
      simp only [pow_zero]
      nlinarith
    · have hi : (2 : ℝ) ^ i ≤ r / ε := (not_le.1 (hmin i (Nat.lt_succ_self i))).le
      have hKd : (2 : ℝ) ^ (Real.logb 2 (K : ℝ)) = K :=
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      have e : (K : ℝ) ^ i = ((2 : ℝ) ^ i) ^ (Real.logb 2 (K : ℝ)) := by
        conv_lhs => rw [← hKd]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [pow_succ, mul_comm, e]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hi hd0) (by linarith)

theorem not_countable {X : Type*} [MetricSpace X] [CompactSpace X] (K : ℕ) (hK : 2 ≤ K)
    (hd : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T)
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (hg : ∀ ε : ℝ, 0 < ε → ε < δ → ∀ T : Finset X, Covers ε univ T →
        c * ε ^ (-Real.logb 2 (K : ℝ)) ≤ (T.card : ℝ)) : ¬ Countable X := by
  classical
  intro hcount
  obtain ⟨f, hf⟩ := exists_injective_nat X
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  set d := Real.logb 2 (K : ℝ) with hd_def
  have hd0 : 0 < d := Real.logb_pos (by norm_num) (by linarith)
  let a : ℕ → ℝ := fun n => c / (2 * K) / 2 / 2 ^ n
  have ha : ∀ n, 0 < a n := fun n => by positivity
  let ρ : ℕ → ℝ := fun n => (a n) ^ (d⁻¹)
  have hρpos : ∀ n, 0 < ρ n := fun n => Real.rpow_pos_of_pos (ha n) _
  have hρ : ∀ n, ρ n ^ d = a n := fun n => Real.rpow_inv_rpow (ha n).le hd0.ne'
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => ball x (ρ (f x)))
    (fun x _ => ball_mem_nhds x (hρpos _))
  have key : ∀ t : Finset X, ∃ ε0 > 0, ∀ x ∈ t, ε0 ≤ ρ (f x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert b s hb ih =>
      obtain ⟨e, he, h⟩ := ih
      refine ⟨min e (ρ (f b)), lt_min he (hρpos _), fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h x hx)
  obtain ⟨ε0, hε0, hε0le⟩ := key t
  set ε := min ε0 (δ / 2) with hε_def
  have hε : 0 < ε := lt_min hε0 (by linarith)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hex : ∀ x, ∃ T : Finset X, x ∈ t →
      (Covers ε (ball x (ρ (f x))) T ∧ (T.card : ℝ) ≤ K * (ρ (f x) / ε) ^ d) := by
    intro x
    by_cases hx : x ∈ t
    · obtain ⟨T, h⟩ := fine_cover K (by omega) hd x (ρ (f x)) ε hε
        ((min_le_left _ _).trans (hε0le x hx))
      exact ⟨T, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose S hS using hex
  have hcov : Covers ε univ (t.biUnion S) := by
    intro y _
    have hy := ht (mem_univ y)
    simp only [mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    obtain ⟨s, hs, hys⟩ := (hS x hx).1 y hyx
    exact ⟨s, Finset.mem_biUnion.2 ⟨x, hx, hs⟩, hys⟩
  have hsum : ∑ x ∈ t, a (f x) ≤ c / (2 * K) := by
    rw [← Finset.sum_image (f := a) (s := t) (g := f) (fun x _ y _ h => hf h)]
    exact sum_le_hasSum _ (fun n _ => (ha n).le) (hasSum_geometric_two' _)
  have hεd : 0 < ε ^ (-d) := Real.rpow_pos_of_pos hε _
  have hcard : ((t.biUnion S).card : ℝ) ≤ c / 2 * ε ^ (-d) := by
    calc ((t.biUnion S).card : ℝ) ≤ ((∑ x ∈ t, (S x).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ x ∈ t, ((S x).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ x ∈ t, (K * a (f x) * ε ^ (-d)) := Finset.sum_le_sum (fun x hx => by
          have h := (hS x hx).2
          rw [Real.div_rpow (hρpos _).le hε.le, hρ, div_eq_mul_inv, ← Real.rpow_neg hε.le,
            ← mul_assoc] at h
          exact h)
      _ = K * ε ^ (-d) * ∑ x ∈ t, a (f x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros; ring
      _ ≤ K * ε ^ (-d) * (c / (2 * K)) := by
          apply mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = c / 2 * ε ^ (-d) := by field_simp
  have := hg ε hε hεδ _ hcov
  nlinarith

end OMA.Aux271214

open Metric Set Cardinal OMA.S_mo_271214 OMA.Aux271214 in
theorem OMA.solution : type_of% @OMA.S_mo_271214.main := by
  intro X _ _ K hK hd hgrow
  obtain ⟨c, δ, hc, hδ, hg⟩ := hgrow
  have hne : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h := hg (δ / 2) (by linarith) (by linarith) ∅ (fun x _ => (hne.false x).elim)
    have hp : 0 < (δ / 2) ^ (-Real.logb 2 (K : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    simp only [Finset.card_empty, Nat.cast_zero] at h
    nlinarith
  split_ifs with h1
  · subst h1
    refine Cardinal.eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, hne⟩
    by_contra hxy
    have hdist : 0 < dist x y := dist_pos.2 hxy
    have hr : 0 < dist x y + 1 := by linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < dist x y / (2 * (dist x y + 1)) by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨T, hT, hcov⟩ := refine_cover 1 hd n x (dist x y + 1) hr
    rw [one_pow] at hT
    obtain ⟨t, ht, hxt⟩ := hcov x (mem_ball_self hr)
    obtain ⟨t', ht', hyt⟩ := hcov y (by rw [mem_ball, dist_comm]; linarith)
    have htt : t = t' := Finset.card_le_one.1 hT t ht t' ht'
    subst htt
    rw [mem_ball] at hxt hyt
    have h1 : dist x y < 2 * ((dist x y + 1) / 2 ^ n) := by
      have := dist_triangle_right x y t
      linarith
    have h2 : 2 * ((dist x y + 1) / 2 ^ n) = 2 * (dist x y + 1) * (1 / 2) ^ n := by
      rw [one_div_pow]; ring
    have h3 : 2 * (dist x y + 1) * (1 / 2) ^ n
        < 2 * (dist x y + 1) * (dist x y / (2 * (dist x y + 1))) :=
      mul_lt_mul_of_pos_left hn (by positivity)
    have h4 : 2 * (dist x y + 1) * (dist x y / (2 * (dist x y + 1))) = dist x y := by
      field_simp
    linarith
  · have hK2 : 2 ≤ K := by omega
    have hnc : ¬ Countable X := not_countable K hK2 hd c δ hc hδ hg
    apply le_antisymm
    · let g : X → (ℕ → ℝ) := fun x n => dist x (TopologicalSpace.denseSeq X n)
      have hginj : Function.Injective g := by
        intro x y hxy
        by_contra hne'
        have hdist : 0 < dist x y := dist_pos.2 hne'
        obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x
          (half_pos hdist)
        have h1 : dist x (TopologicalSpace.denseSeq X n) = dist y (TopologicalSpace.denseSeq X n) :=
          congrFun hxy n
        have := dist_triangle_right x y (TopologicalSpace.denseSeq X n)
        linarith
      have h := Cardinal.lift_mk_le'.2 ⟨⟨g, hginj⟩⟩
      have e : Cardinal.mk (ℕ → ℝ) = Cardinal.continuum := by
        simp [Cardinal.mk_real, Cardinal.continuum_power_aleph0]
      rw [e] at h
      simpa using h
    · obtain ⟨g, -, -, hginj⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable
        (α := X) (by rwa [countable_univ_iff])
      have h := Cardinal.lift_mk_le'.2 ⟨⟨g, hginj⟩⟩
      have e : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
        simp
      rw [e] at h
      simpa using h
