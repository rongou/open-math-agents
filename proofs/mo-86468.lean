import OMAStatements.S_mo_86468

open OMA.S_mo_86468 Filter Finset
open scoped Topology BigOperators

namespace OMA.Mo86468

private theorem bdd_comp {A B : Type} {g : A → ℝ} (hg : Bdd g) (s : B → A) :
    Bdd (fun x => g (s x)) := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun x => hC (s x)⟩

private noncomputable def average (g : ℤ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range (n + 1), g ((i : ℤ) + 1)) / ((n : ℝ) + 1)

private noncomputable def tailFilter : Ultrafilter ℕ :=
  Ultrafilter.of atTop

-- Bounded sequences of averages converge along the chosen ultrafilter.
private noncomputable def rayMean (g : ℤ → ℝ) : ℝ :=
  limUnder (tailFilter : Filter ℕ) (average g)

private theorem average_bound {g : ℤ → ℝ} {C : ℝ} (hC : ∀ k, |g k| ≤ C) (n : ℕ) :
    |average g n| ≤ C := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [average, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc
    _ ≤ ∑ i ∈ range (n + 1), |g ((i : ℤ) + 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (n + 1), C := sum_le_sum fun i _ => hC _
    _ = _ := by simp [mul_comm]

private theorem ray_tendsto {g : ℤ → ℝ} (hg : Bdd g) :
    Tendsto (average g) (tailFilter : Filter ℕ) (𝓝 (rayMean g)) := by
  obtain ⟨C, hC⟩ := hg
  have hmem : Set.Icc (-C) C ∈ (tailFilter.map (average g) : Filter ℝ) := by
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.Eventually.of_forall (fun n => abs_le.mp (average_bound hC n))
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (tailFilter.map (average g)) hmem
  exact tendsto_nhds_limUnder ⟨a, by simpa only [Tendsto, Ultrafilter.coe_map] using ha⟩

private theorem ray_constant {g : ℤ → ℝ} {c : ℝ} (hg : ∀ i : ℕ, g ((i : ℤ) + 1) = c) :
    rayMean g = c := by
  have ht : Tendsto (average g) (tailFilter : Filter ℕ) (𝓝 c) := by
    apply tendsto_const_nhds.congr
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    simp [average, hg, hn]
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨c, ht⟩) ht

private theorem ray_isMean : IsMean rayMean := by
  refine ⟨?_, ?_, ?_, ray_constant (fun _ => rfl)⟩
  · intro g h hg hh
    have hsum : Bdd (g + h) := by
      obtain ⟨C, hC⟩ := hg
      obtain ⟨D, hD⟩ := hh
      exact ⟨C + D, fun x => (abs_add_le (g x) (h x)).trans (add_le_add (hC x) (hD x))⟩
    apply tendsto_nhds_unique (ray_tendsto hsum)
    apply ((ray_tendsto hg).add (ray_tendsto hh)).congr
    intro n
    simp [average, sum_add_distrib, add_div]
  · intro c g hg
    have hscaled : Bdd (c • g) := by
      obtain ⟨C, hC⟩ := hg
      refine ⟨|c| * C, fun x => ?_⟩
      change |c * g x| ≤ |c| * C
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
    apply tendsto_nhds_unique (ray_tendsto hscaled)
    apply ((ray_tendsto hg).const_mul c).congr
    intro n
    simp only [average, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]
  · intro g hg hnonneg
    apply ge_of_tendsto' (ray_tendsto hg)
    intro n
    exact div_nonneg (sum_nonneg (fun i _ => hnonneg _)) (by positivity)

private theorem ray_shift_one {g : ℤ → ℝ} (hg : Bdd g) :
    rayMean (fun k => g (k + 1)) = rayMean g := by
  have hshift : Bdd (fun k => g (k + 1)) := bdd_comp hg (fun k => k + 1)
  -- Shifting the average changes only its two endpoints.
  have hdiff (n : ℕ) : average (fun k => g (k + 1)) n - average g n =
      (g (((n : ℤ) + 1) + 1) - g 1) / ((n : ℝ) + 1) := by
    simp only [average, ← sub_div, ← sum_sub_distrib]
    congr 1
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] using
      sum_range_sub (fun i : ℕ => g ((i : ℤ) + 1)) (n + 1)
  obtain ⟨C, hC⟩ := hg
  have hupper : Tendsto (fun n : ℕ => (C + C) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C + C)
    rw [mul_zero] at ht
    refine ht.congr (fun n => ?_)
    change (C + C) * (1 / ((n : ℝ) + 1)) = (C + C) / ((n : ℝ) + 1)
    rw [← mul_div_assoc, mul_one]
  have hlower : Tendsto (fun n : ℕ => -((C + C) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hupper.neg
  have hbound (n : ℕ) : |average (fun k => g (k + 1)) n - average g n| ≤
      (C + C) / ((n : ℝ) + 1) := by
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (hC _) (hC _))) (by positivity)
  have hzero : Tendsto (fun n => average (fun k => g (k + 1)) n - average g n)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      (fun n => (abs_le.mp (hbound n)).1) (fun n => (abs_le.mp (hbound n)).2)
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique ((ray_tendsto hshift).sub (ray_tendsto ⟨C, hC⟩))
    (hzero.mono_left (Ultrafilter.of_le atTop))

private theorem ray_shift {g : ℤ → ℝ} (hg : Bdd g) (a : ℤ) :
    rayMean (fun k => g (k + a)) = rayMean g := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have h := ray_shift_one (bdd_comp hg (fun k : ℤ => k + (n : ℤ)))
    simpa only [add_right_comm, add_assoc] using h
  | pred n ih =>
    rw [← ih]
    have h := ray_shift_one (bdd_comp hg (fun k : ℤ => k + (-(n : ℤ) - 1)))
    change rayMean (fun k : ℤ => g ((k + 1) + (-(n : ℤ) - 1))) = _ at h
    have heq (k : ℤ) : (k + 1) + (-(n : ℤ) - 1) = k + -(n : ℤ) := by omega
    simpa only [heq] using h.symm

private abbrev D := DihedralGroup 0

open DihedralGroup

private def rotation (k : ℤ) : D := r k

private def reflection (k : ℤ) : D := sr k

-- Give equal weight to the positive-index rotations and reflections.
private noncomputable def leftMean (g : D → ℝ) : ℝ :=
  (rayMean (fun k : ℤ => g (rotation k)) + rayMean (fun k : ℤ => g (reflection k))) / 2

private theorem leftMean_isMean : IsMean leftMean := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    change (rayMean ((fun k : ℤ => g (rotation k)) + (fun k : ℤ => h (rotation k))) +
      rayMean ((fun k : ℤ => g (reflection k)) + (fun k : ℤ => h (reflection k)))) / 2 = _
    rw [ray_isMean.1 _ _ (bdd_comp hg rotation) (bdd_comp hh rotation),
      ray_isMean.1 _ _ (bdd_comp hg reflection) (bdd_comp hh reflection)]
    unfold leftMean
    ring
  · intro c g hg
    change (rayMean (c • (fun k : ℤ => g (rotation k))) +
      rayMean (c • (fun k : ℤ => g (reflection k)))) / 2 = _
    rw [ray_isMean.2.1 c _ (bdd_comp hg rotation), ray_isMean.2.1 c _ (bdd_comp hg reflection)]
    unfold leftMean
    ring
  · intro g hg hnonneg
    exact div_nonneg
      (add_nonneg (ray_isMean.2.2.1 _ (bdd_comp hg rotation) (fun k => hnonneg (rotation k)))
        (ray_isMean.2.2.1 _ (bdd_comp hg reflection) (fun k => hnonneg (reflection k)))) (by norm_num)
  · change (rayMean (1 : ℤ → ℝ) + rayMean (1 : ℤ → ℝ)) / 2 = 1
    rw [ray_isMean.2.2.2]
    norm_num

private theorem leftMean_inv : IsLeftInv leftMean := by
  intro a g hg
  have hr := ray_shift (bdd_comp hg rotation)
  have hs := ray_shift (bdd_comp hg reflection)
  cases a with
  | r a =>
    let b : ℤ := a
    change (rayMean (fun k => g (rotation (b + k))) +
      rayMean (fun k => g (reflection (k - b)))) / 2 = leftMean g
    simp only [add_comm b, sub_eq_add_neg, hr b, hs (-b), leftMean]
  | sr a =>
    let b : ℤ := a
    change (rayMean (fun k => g (reflection (b + k))) +
      rayMean (fun k => g (rotation (k - b)))) / 2 = leftMean g
    simp only [add_comm b, sub_eq_add_neg, hs b, hr (-b), leftMean]
    rw [add_comm]

private noncomputable def indicator : D → ℝ
  | r k => if 0 ≤ (show ℤ from k) then 1 else 0
  | sr k => if 0 < (show ℤ from k) then 1 else 0

private theorem indicator_bdd : Bdd indicator := by
  refine ⟨1, ?_⟩
  rintro (k | k) <;> simp only [indicator] <;> split <;> norm_num

private theorem leftMean_indicator : leftMean indicator = 1 := by
  unfold leftMean
  rw [ray_constant (c := 1) (g := fun k : ℤ => indicator (rotation k)),
    ray_constant (c := 1) (g := fun k : ℤ => indicator (reflection k))]
  · norm_num
  · intro n
    have hn : (0 : ℤ) < (n : ℤ) + 1 := by omega
    simp only [reflection, indicator, if_pos hn]
  · intro n
    have hn : (0 : ℤ) ≤ (n : ℤ) + 1 := by omega
    simp only [rotation, indicator, if_pos hn]

private theorem reflection_complement :
    indicator + (fun x : D => indicator (x * sr 0)) = 1 := by
  funext x
  change indicator x + indicator (x * sr 0) = 1
  cases x with
  | r k =>
    let j : ℤ := k
    change (if (0 : ℤ) ≤ j then (1 : ℝ) else 0) +
      (if (0 : ℤ) < 0 - j then 1 else 0) = 1
    by_cases hk : (0 : ℤ) ≤ j
    · simp [hk]
    · simp [hk]
  | sr k =>
    let j : ℤ := k
    change (if (0 : ℤ) < j then (1 : ℝ) else 0) +
      (if (0 : ℤ) ≤ 0 - j then 1 else 0) = 1
    by_cases hk : (0 : ℤ) < j
    · simp [hk]
    · simp [hk]

private theorem rightMean_indicator {ρ : (D → ℝ) → ℝ}
    (hρ : IsMean ρ) (hr : IsRightInv ρ) : ρ indicator = 1 / 2 := by
  have h := hρ.1 indicator (fun x => indicator (x * sr 0))
    indicator_bdd (bdd_comp indicator_bdd (fun x => x * sr 0))
  rw [reflection_complement, hρ.2.2.2, hr (sr 0) indicator indicator_bdd] at h
  linarith

private theorem phi_right {ρ : (D → ℝ) → ℝ}
    (hρ : IsMean ρ) (hr : IsRightInv ρ) : Phi indicator leftMean ρ = 1 / 2 := by
  have heq : (fun y : D => ρ (fun x => indicator (x * y))) = (1 / 2 : ℝ) • (1 : D → ℝ) := by
    funext y
    change ρ (fun x => indicator (x * y)) = (1 / 2 : ℝ) * 1
    rw [hr y indicator indicator_bdd, rightMean_indicator hρ hr, mul_one]
  rw [Phi, heq, leftMean_isMean.2.1 _ _]
  · rw [leftMean_isMean.2.2.2, mul_one]
  · exact ⟨1, by simp⟩

private def pointMean (g : D → ℝ) : ℝ := g 1

private theorem pointMean_isMean : IsMean pointMean :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ hg => hg 1, rfl⟩

private theorem phi_point : Phi indicator leftMean pointMean = 1 := by
  simpa only [Phi, pointMean, one_mul] using leftMean_indicator

end OMA.Mo86468

open OMA.Mo86468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86468.main) := by
  intro h
  let : Countable (ZMod 0) := (inferInstance : Countable ℤ)
  let : Countable D := Countable.of_equiv _ DihedralGroup.equivSum.symm
  obtain ⟨ρ, hρ, hr, hmax⟩ :=
    h D ⟨leftMean, leftMean_isMean, leftMean_inv⟩ indicator indicator_bdd
      leftMean leftMean_isMean leftMean_inv
  have hle := hmax pointMean pointMean_isMean
  rw [phi_point, phi_right hρ hr] at hle
  norm_num at hle
