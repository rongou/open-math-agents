import OMAStatements.S_mo_82784

namespace OMA.MO82784

open OMA.S_mo_82784

-- The ray with one point added at coordinate -a.
noncomputable def coord (a : ℝ) : ℕ → ℝ
  | 0 => -a
  | k + 1 => k

noncomputable def line (a : ℝ) (x y : ℕ) : ℝ :=
  |coord a x - coord a y|

lemma coord_step (a : ℝ) (x : ℕ) :
    coord a (x + 1) - coord a x = if x = 0 then a else 1 := by
  cases x <;> simp [coord, Nat.cast_succ]

lemma coord_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (coord a) := by
  apply strictMono_nat_of_lt_succ
  intro x
  apply sub_pos.mp
  rw [coord_step]
  split <;> positivity

lemma line_symm (a : ℝ) (x y : ℕ) : line a x y = line a y x :=
  abs_sub_comm _ _

lemma line_metric {a : ℝ} (ha : 0 < a) : IsMetric (line a) := by
  refine ⟨?_, line_symm a, ?_⟩
  · intro x y
    rw [line, abs_eq_zero, sub_eq_zero]
    exact ⟨fun h => (coord_strictMono ha).injective h, congrArg (coord a)⟩
  · intro x y z
    exact abs_sub_le _ _ _

lemma line_finite (a : ℝ) : LocallyFinite (line a) := by
  intro x r
  obtain ⟨M, hM⟩ := exists_nat_gt (coord a x + r)
  apply (Set.finite_Iio (M + 1)).subset
  intro y hy
  change line a x y ≤ r at hy
  change y < M + 1
  cases y with
  | zero => omega
  | succ k =>
    have hreal : (k : ℝ) < (M : ℝ) := by
      have h := (abs_le.mp hy).1
      change -r ≤ coord a x - (k : ℝ) at h
      linarith
    exact Nat.succ_lt_succ (by exact_mod_cast hreal)

lemma line_step {a : ℝ} (ha : 0 < a) (x : ℕ) :
    line a (x + 1) x = if x = 0 then a else 1 := by
  unfold line
  rw [coord_step, abs_of_nonneg]
  split <;> positivity

lemma line_ge_one_of_lt {a : ℝ} (ha : 0 < a) {x y : ℕ} (hxy : x < y)
    (hy : 2 ≤ y) : 1 ≤ line a y x := by
  have hmono := coord_strictMono ha
  rw [line, abs_of_nonneg (sub_nonneg.mpr (hmono hxy).le)]
  by_cases hx : x = 0
  · subst x
    have h₂ : coord a 2 ≤ coord a y := hmono.monotone hy
    have hc : coord a 2 = 1 := by norm_num [coord]
    rw [hc] at h₂
    change 1 ≤ coord a y - -a
    linarith
  · have hsucc : coord a (x + 1) ≤ coord a y := hmono.monotone (by omega)
    have hstep := coord_step a x
    rw [if_neg hx] at hstep
    linarith

noncomputable def radius (a : ℝ) (x : ℕ) : ℝ :=
  if x < 2 then a else 1

lemma radius_bounds {a : ℝ} (ha : a ≤ 1) (x : ℕ) :
    a ≤ radius a x ∧ radius a x ≤ 1 := by
  unfold radius
  split <;> exact ⟨by linarith, by linarith⟩

lemma radius_le_line {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {x y : ℕ}
    (hxy : y ≠ x) : radius a x ≤ line a x y := by
  by_cases h : x < 2 ∧ y < 2
  · have hpair : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [line_symm a 0 1, line_step ha 0]
      simp [radius]
    · rw [line_step ha 0]
      simp [radius]
  · apply (radius_bounds ha' x).2.trans
    rcases lt_or_gt_of_ne hxy.symm with hlt | hgt
    · rw [line_symm]
      exact line_ge_one_of_lt ha hlt (by omega)
    · exact line_ge_one_of_lt ha hgt (by omega)

lemma rad_line {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (x : ℕ) :
    rad (line a) x = radius a x := by
  have hw : ∃ y : ℕ, y ≠ x ∧ line a x y ≤ radius a x := by
    by_cases hx : x = 1
    · subst x
      refine ⟨0, by omega, ?_⟩
      rw [line_step ha 0]
      simp [radius]
    · refine ⟨x + 1, by omega, ?_⟩
      rw [line_symm, line_step ha]
      by_cases hx₀ : x = 0
      · simp [hx₀, radius]
      · have hx₂ : ¬ x < 2 := by omega
        simp [hx₀, radius, hx₂]
  have hlower : ∀ r ∈ {r : ℝ | ∃ y, y ≠ x ∧ line a x y ≤ r}, radius a x ≤ r := by
    intro r hr
    obtain ⟨y, hne, hle⟩ := hr
    exact (radius_le_line ha ha' hne).trans hle
  exact le_antisymm (csInf_le ⟨radius a x, hlower⟩ hw) (le_csInf ⟨radius a x, hw⟩ hlower)

lemma line_chains {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    Chains (line b) (line a) (1 - a) := by
  have hstep (i : ℕ) : line b (i + 1) i ≤ 1 := by
    rw [line_step hb]
    split <;> linarith
  have hbound (i j : ℕ) :
      1 ≤ min (rad (line a) i + (1 - a)) (rad (line a) j + (1 - a)) := by
    rw [rad_line ha ha', rad_line ha ha', le_min_iff]
    constructor
    · linarith [(radius_bounds ha' i).1]
    · linarith [(radius_bounds ha' j).1]
  intro x y
  rcases le_total x y with hxy | hyx
  · refine ⟨y - x, fun i => x + i, by simp, by dsimp; omega, ?_⟩
    intro i _
    change line b (x + (i + 1)) (x + i) ≤ _
    rw [← Nat.add_assoc]
    exact (hstep (x + i)).trans (hbound _ _)
  · refine ⟨x - y, fun i => x - i, by simp, by dsimp; omega, ?_⟩
    intro i hi
    change line b (x - (i + 1)) (x - i) ≤ _
    have heq : x - i = (x - (i + 1)) + 1 := by omega
    have hle : line b (x - (i + 1)) (x - i) ≤ 1 := by
      rw [line_symm, heq]
      exact hstep _
    exact hle.trans (hbound _ _)

lemma line_delta {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    DeltaConnected (line a) (1 - a) := by
  refine ⟨by linarith, ?_, ?_, line_chains ha ha' ha ha'⟩
  · intro x y
    rw [rad_line ha ha', rad_line ha ha', abs_le]
    obtain ⟨hx₁, hx₂⟩ := radius_bounds ha' x
    obtain ⟨hy₁, hy₂⟩ := radius_bounds ha' y
    constructor <;> linarith
  · intro δ' _ hδ'
    have h := hδ' 2 0
    rw [rad_line ha ha', rad_line ha ha'] at h
    norm_num [radius, abs_of_nonneg (sub_nonneg.mpr ha')] at h
    linarith

lemma coord_one (x : ℕ) : coord 1 x + 1 = (x : ℝ) := by
  cases x <;> simp [coord, Nat.cast_succ]

-- Taking predecessors collapses only the first two labels.
lemma line_projection {a : ℝ} (ha : 0 ≤ a) (x y : ℕ) :
    |line a x y - line 1 x.pred y.pred| ≤ a := by
  have hshift (k : ℕ) : coord a k - (k.pred : ℝ) = if k = 0 then -a else 0 := by
    cases k <;> simp [coord]
  have hcoord : coord 1 x.pred - coord 1 y.pred = (x.pred : ℝ) - (y.pred : ℝ) := by
    linarith [coord_one x.pred, coord_one y.pred]
  unfold line
  rw [hcoord]
  calc
    _ ≤ |(coord a x - coord a y) - ((x.pred : ℝ) - (y.pred : ℝ))| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = |(if x = 0 then -a else 0) - (if y = 0 then -a else 0)| := by
      rw [← hshift x, ← hshift y]
      congr 1
      ring
    _ ≤ a := by
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
        simp [hx, hy, abs_of_nonneg ha, ha]

noncomputable def gap (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 2)

lemma gap_pos (n : ℕ) : 0 < gap n := by
  unfold gap
  positivity

lemma gap_le_half (n : ℕ) : gap n ≤ 1 / 2 := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold gap
  apply (div_le_iff₀ (by positivity)).2
  linarith

lemma gap_le_one (n : ℕ) : gap n ≤ 1 :=
  (gap_le_half n).trans (by norm_num)

lemma line_gh : GHTendsto (fun n => line (gap n)) (line 1) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹)
  refine ⟨N, ?_⟩
  intro n hn
  have hnn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgap : gap n ≤ ε := by
    unfold gap
    apply (div_le_iff₀ (by positivity)).2
    calc
      1 = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  refine ⟨fun x y => x.pred = y, fun x => ⟨x.pred, rfl⟩, fun y => ⟨y + 1, rfl⟩, ?_⟩
  intro x y x' y' h h'
  change x.pred = y at h
  change x'.pred = y' at h'
  subst y
  subst y'
  exact (line_projection (gap_pos n).le x x').trans hgap

end OMA.MO82784

open OMA.MO82784 OMA.S_mo_82784

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82784.main) := by
  intro h
  obtain ⟨δ, ht, hδ⟩ := h ℕ (fun n => line (gap n)) (line 1) (fun n => 1 - gap n)
    (fun n => line_metric (gap_pos n)) (line_metric (by norm_num))
    (fun n => line_finite _) (line_finite _)
    (fun n => line_delta (gap_pos n) (gap_le_one n))
    (fun n => line_chains (gap_pos n) (gap_le_one n) (by norm_num) le_rfl) line_gh
  have hrad (x : ℕ) : rad (line 1) x = 1 := by
    rw [rad_line (by norm_num) le_rfl]
    simp [radius]
  have hδ₀ : δ = 0 := by
    refine le_antisymm (hδ.2.2.1 0 le_rfl ?_) hδ.1
    intro x y
    rw [hrad, hrad]
    simp
  subst δ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
  have hh := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (gap_le_one N))] at hh
  linarith [gap_le_half N]
