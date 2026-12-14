import OMAStatements.S_mo_99732
import Mathlib.Analysis.Calculus.Deriv.Shift

open OMA.S_mo_99732

private lemma fold_add_two (x : ℝ) : fold (x + 2) = fold x := by
  simp only [fold]
  have h1 : (x + 2 + 1) / 2 = (x + 1) / 2 + 1 := by ring
  rw [h1, Int.floor_add_one]
  push_cast
  congr 1; ring

private lemma fold_add_two_mul_int (x : ℝ) (k : ℤ) : fold (x + 2 * (k : ℝ)) = fold x := by
  simp only [fold]
  have h1 : (x + 2 * (k : ℝ) + 1) / 2 = (x + 1) / 2 + (k : ℝ) := by ring
  rw [h1, Int.floor_add_intCast]
  push_cast
  congr 1; ring

private lemma fold_mem_Icc (x : ℝ) : fold x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [fold, Set.mem_Icc]
  refine ⟨abs_nonneg _, ?_⟩
  have hle := Int.floor_le ((x + 1) / 2)
  have hlt := Int.lt_floor_add_one ((x + 1) / 2)
  rw [abs_le]
  constructor <;> linarith

private lemma fold_eq_self_of_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : fold x = x := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp only [fold]
    have hfl : ⌊((1 : ℝ) + 1) / 2⌋ = 1 := by norm_num
    rw [hfl]; norm_num
  · simp only [fold]
    have hfl : ⌊(x + 1) / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl]
    simp [abs_of_nonneg h0]

private lemma fold_eq_abs_of_Ioo {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : fold x = |x| := by
  simp only [fold]
  have hfl : ⌊(x + 1) / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]; simp

private lemma fold_eq_two_sub_of_Ioo {x : ℝ} (h1 : 1 < x) (h2 : x < 2) : fold x = 2 - x := by
  simp only [fold]
  have hfl : ⌊(x + 1) / 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
    constructor <;> linarith
  rw [hfl]
  have hneg : x - 2 * ((1 : ℤ) : ℝ) < 0 := by norm_num; linarith
  rw [abs_of_neg hneg]
  norm_num

private lemma fold_eq_one_sub_abs_of_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < 2) :
    fold x = 1 - |x - 1| := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · rw [fold_eq_self_of_Icc h1.le hlt.le, abs_of_neg (by linarith)]; ring
  · rw [fold_eq_self_of_Icc zero_le_one le_rfl]; norm_num
  · rw [fold_eq_two_sub_of_Ioo hgt h2, abs_of_pos (by linarith)]; ring

private lemma fold_mem_Ioo_of_int {m : ℤ} {x : ℝ} (h1 : (m : ℝ) < x) (h2 : x < (m : ℝ) + 1) :
    fold x ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · have hshift : fold x = fold (x - 2 * (k : ℝ)) := by
      have := fold_add_two_mul_int (x - 2 * (k : ℝ)) k
      simpa [sub_add_cancel] using this
    rw [hshift]
    push_cast at h1 h2
    have h0' : 0 < x - 2 * (k : ℝ) := by linarith
    have h1' : x - 2 * (k : ℝ) < 1 := by linarith
    rw [fold_eq_self_of_Icc h0'.le h1'.le]
    exact ⟨h0', h1'⟩
  · have hshift : fold x = fold (x - 2 * (k : ℝ)) := by
      have := fold_add_two_mul_int (x - 2 * (k : ℝ)) k
      simpa [sub_add_cancel] using this
    rw [hshift]
    push_cast at h1 h2
    have h1' : 1 < x - 2 * (k : ℝ) := by linarith
    have h2' : x - 2 * (k : ℝ) < 2 := by linarith
    rw [fold_eq_two_sub_of_Ioo h1' h2']
    exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_comp_fold_zero {g : ℝ → ℝ} (hg : HasDerivAt g 0 0) :
    HasDerivAt (fun x : ℝ => g (fold x)) 0 0 := by
  have h_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hg)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rcases Metric.eventually_nhds_iff.mp (h_o hc) with ⟨δ, hδ, hball⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro x hx
  have hx1 : |x| < 1 := by
    rw [Real.dist_eq, sub_zero] at hx
    exact hx.trans_le (min_le_right _ _)
  have hxd : |x| < δ := by
    rw [Real.dist_eq, sub_zero] at hx
    exact hx.trans_le (min_le_left _ _)
  have hfold : fold x = |x| := fold_eq_abs_of_Ioo (abs_lt.mp hx1).1 (abs_lt.mp hx1).2
  have hfold0 : fold 0 = 0 := fold_eq_self_of_Icc le_rfl zero_le_one
  have hdist : dist (|x|) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_abs]
    exact hxd
  have hb := hball hdist
  rw [hfold, hfold0]
  simpa [Real.norm_eq_abs] using hb

private lemma hasDerivAt_comp_fold_one {g : ℝ → ℝ} (hg : HasDerivAt g 0 1) :
    HasDerivAt (fun x : ℝ => g (fold x)) 0 1 := by
  have h_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hg)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rcases Metric.eventually_nhds_iff.mp (h_o hc) with ⟨δ, hδ, hball⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro x hx
  have hx1 : |x - 1| < 1 := by
    rw [Real.dist_eq] at hx
    exact hx.trans_le (min_le_right _ _)
  have hxd : |x - 1| < δ := by
    rw [Real.dist_eq] at hx
    exact hx.trans_le (min_le_left _ _)
  have hfold : fold x = 1 - |x - 1| :=
    fold_eq_one_sub_abs_of_Ioo (by linarith [(abs_lt.mp hx1).1]) (by linarith [(abs_lt.mp hx1).2])
  have hfold1 : fold 1 = 1 := fold_eq_self_of_Icc zero_le_one le_rfl
  have hdist : dist (1 - |x - 1|) 1 < δ := by
    rw [Real.dist_eq]
    have : 1 - |x - 1| - 1 = -|x - 1| := by ring
    rw [this, abs_neg, abs_abs]
    exact hxd
  have hb := hball hdist
  rw [hfold, hfold1]
  have hsub : 1 - |x - 1| - 1 = -|x - 1| := by ring
  simpa [Real.norm_eq_abs, hsub] using hb

private lemma differentiableAt_comp_fold {g : ℝ → ℝ}
    (hg_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g u)
    (hg0 : deriv g 0 = 0) (hg1 : deriv g 1 = 0) (x : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => g (fold t)) x := by
  set k : ℤ := ⌊x / 2⌋
  set y : ℝ := x - 2 * (k : ℝ)
  have hy0 : 0 ≤ y := by
    have := Int.floor_le (x / 2)
    simp only [y, k]; linarith
  have hy2 : y < 2 := by
    have := Int.lt_floor_add_one (x / 2)
    simp only [y, k]; linarith
  have hshift : (fun t : ℝ => g (fold t)) = fun t : ℝ => g (fold (t - 2 * (k : ℝ))) := by
    ext t
    have := fold_add_two_mul_int (t - 2 * (k : ℝ)) k
    simp only [sub_add_cancel] at this
    rw [this]
  rw [hshift]
  have hlin : HasDerivAt (fun t : ℝ => t - 2 * (k : ℝ)) 1 x :=
    (hasDerivAt_id x).sub_const _
  suffices hdiff_y : DifferentiableAt ℝ (fun t : ℝ => g (fold t)) y by
    change DifferentiableAt ℝ ((fun t : ℝ => g (fold t)) ∘ (fun t : ℝ => t - 2 * (k : ℝ))) x
    exact hdiff_y.comp x hlin.differentiableAt
  rcases eq_or_lt_of_le hy0 with hy_eq0 | hy_pos
  · rw [← hy_eq0]
    have h0 : HasDerivAt g 0 0 := by
      have := (hg_diff 0 ⟨le_rfl, zero_le_one⟩).hasDerivAt
      rwa [hg0] at this
    exact (hasDerivAt_comp_fold_zero h0).differentiableAt
  · rcases lt_trichotomy y 1 with hy_lt1 | hy_eq1 | hy_gt1
    · have hev : (fun t : ℝ => g (fold t)) =ᶠ[nhds y] g := by
        filter_upwards [Ioo_mem_nhds hy_pos hy_lt1] with t ht
        rw [fold_eq_self_of_Icc ht.1.le ht.2.le]
      exact hev.differentiableAt_iff.mpr (hg_diff y ⟨hy_pos.le, hy_lt1.le⟩)
    · rw [hy_eq1]
      have h1 : HasDerivAt g 0 1 := by
        have := (hg_diff 1 ⟨zero_le_one, le_rfl⟩).hasDerivAt
        rwa [hg1] at this
      exact (hasDerivAt_comp_fold_one h1).differentiableAt
    · have hev : (fun t : ℝ => g (fold t)) =ᶠ[nhds y] fun t => g (2 - t) := by
        filter_upwards [Ioo_mem_nhds hy_gt1 hy2] with t ht
        rw [fold_eq_two_sub_of_Ioo ht.1 ht.2]
      rw [hev.differentiableAt_iff]
      have h2y : 2 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact (hg_diff (2 - y) h2y).comp y ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id y)).differentiableAt

private lemma deriv_comp_fold_int {g : ℝ → ℝ}
    (hg_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g u)
    (hg0 : deriv g 0 = 0) (hg1 : deriv g 1 = 0) (m : ℤ) :
    deriv (fun t : ℝ => g (fold t)) (m : ℝ) = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · have hshift : (fun t : ℝ => g (fold t)) = fun t : ℝ => g (fold (t - 2 * (k : ℝ))) := by
      ext t
      have := fold_add_two_mul_int (t - 2 * (k : ℝ)) k
      simp only [sub_add_cancel] at this; rw [this]
    rw [hshift]
    have h0 : HasDerivAt g 0 0 := by
      have := (hg_diff 0 ⟨le_rfl, zero_le_one⟩).hasDerivAt
      rwa [hg0] at this
    have hlin : HasDerivAt (fun t : ℝ => t - 2 * (k : ℝ)) 1 ((2 * k : ℤ) : ℝ) :=
      (hasDerivAt_id _).sub_const _
    have hval : ((2 * k : ℤ) : ℝ) - 2 * (k : ℝ) = 0 := by push_cast; ring
    have hcomp0 : HasDerivAt (fun t : ℝ => g (fold t)) 0 (((2 * k : ℤ) : ℝ) - 2 * (k : ℝ)) := by
      rw [hval]; exact hasDerivAt_comp_fold_zero h0
    have hcomp := hcomp0.comp ((2 * k : ℤ) : ℝ) hlin
    simpa [Function.comp_def] using hcomp.deriv
  · have hshift : (fun t : ℝ => g (fold t)) = fun t : ℝ => g (fold (t - 2 * (k : ℝ))) := by
      ext t
      have := fold_add_two_mul_int (t - 2 * (k : ℝ)) k
      simp only [sub_add_cancel] at this; rw [this]
    rw [hshift]
    have h1 : HasDerivAt g 0 1 := by
      have := (hg_diff 1 ⟨zero_le_one, le_rfl⟩).hasDerivAt
      rwa [hg1] at this
    have hlin : HasDerivAt (fun t : ℝ => t - 2 * (k : ℝ)) 1 ((2 * k + 1 : ℤ) : ℝ) :=
      (hasDerivAt_id _).sub_const _
    have hval : ((2 * k + 1 : ℤ) : ℝ) - 2 * (k : ℝ) = 1 := by push_cast; ring
    have hcomp1 : HasDerivAt (fun t : ℝ => g (fold t)) 0 (((2 * k + 1 : ℤ) : ℝ) - 2 * (k : ℝ)) := by
      rw [hval]; exact hasDerivAt_comp_fold_one h1
    have hcomp := hcomp1.comp ((2 * k + 1 : ℤ) : ℝ) hlin
    simpa [Function.comp_def] using hcomp.deriv

private lemma deriv2_comp_fold_int {g : ℝ → ℝ} {m : ℤ} {x : ℝ}
    (h1 : (m : ℝ) < x) (h2 : x < (m : ℝ) + 1) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => g (fold s)) t) x =
      deriv (deriv g) (fold x) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · push_cast at h1 h2
    have hev : (fun s : ℝ => g (fold s)) =ᶠ[nhds x] fun s => g (s - 2 * (k : ℝ)) := by
      filter_upwards [Ioo_mem_nhds h1 h2] with s hs
      have hshift := fold_add_two_mul_int (s - 2 * (k : ℝ)) k
      simp only [sub_add_cancel] at hshift
      rw [hshift, fold_eq_self_of_Icc (by linarith [hs.1]) (by linarith [hs.2])]
    have hev1 : (fun t : ℝ => deriv (fun s : ℝ => g (fold s)) t) =ᶠ[nhds x]
        fun t => deriv g (t - 2 * (k : ℝ)) := by
      filter_upwards [hev.eventuallyEq_nhds] with t ht
      rw [ht.deriv_eq]
      exact deriv_comp_sub_const g (2 * (k : ℝ)) t
    rw [hev1.deriv_eq, deriv_comp_sub_const (deriv g) (2 * (k : ℝ)) x]
    have hshift := fold_add_two_mul_int (x - 2 * (k : ℝ)) k
    simp only [sub_add_cancel] at hshift
    rw [hshift, fold_eq_self_of_Icc (by linarith) (by linarith)]
  · push_cast at h1 h2
    have hev : (fun s : ℝ => g (fold s)) =ᶠ[nhds x] fun s => g ((2 * (k : ℝ) + 2) - s) := by
      filter_upwards [Ioo_mem_nhds h1 h2] with s hs
      have hshift := fold_add_two_mul_int (s - 2 * (k : ℝ)) k
      simp only [sub_add_cancel] at hshift
      rw [hshift, fold_eq_two_sub_of_Ioo (by linarith [hs.1]) (by linarith [hs.2])]
      congr 1; ring
    have hev1 : (fun t : ℝ => deriv (fun s : ℝ => g (fold s)) t) =ᶠ[nhds x]
        fun t => -deriv g ((2 * (k : ℝ) + 2) - t) := by
      filter_upwards [hev.eventuallyEq_nhds] with t ht
      rw [ht.deriv_eq]
      exact deriv_comp_const_sub g (2 * (k : ℝ) + 2) t
    rw [hev1.deriv_eq]
    have hneg_fn : (fun t : ℝ => -deriv g ((2 * (k : ℝ) + 2) - t)) =
        -(fun t : ℝ => deriv g ((2 * (k : ℝ) + 2) - t)) := rfl
    rw [hneg_fn, deriv.neg']
    dsimp only
    rw [deriv_comp_const_sub (deriv g) (2 * (k : ℝ) + 2) x, neg_neg]
    have hshift := fold_add_two_mul_int (x - 2 * (k : ℝ)) k
    simp only [sub_add_cancel] at hshift
    rw [hshift, fold_eq_two_sub_of_Ioo (by linarith) (by linarith)]
    congr 1; ring

theorem OMA.solution : type_of% @OMA.S_mo_99732.main := by
  intro f hdiff hdx hdy hharm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [reflectExt2D, fold_eq_self_of_Icc hx.1 hx.2, fold_eq_self_of_Icc hy.1 hy.2]
  · intro x y
    simp only [reflectExt2D, fold_add_two, and_self]
  · intro x y
    constructor
    · exact differentiableAt_comp_fold (g := fun t => f t (fold y))
        (fun u hu => (hdiff u hu (fold y) (fold_mem_Icc y)).1)
        (hdx (fold y) (fold_mem_Icc y)).1 (hdx (fold y) (fold_mem_Icc y)).2 x
    · exact differentiableAt_comp_fold (g := fun t => f (fold x) t)
        (fun v hv => (hdiff (fold x) (fold_mem_Icc x) v hv).2)
        (hdy (fold x) (fold_mem_Icc x)).1 (hdy (fold x) (fold_mem_Icc x)).2 y
  · intro k y
    exact deriv_comp_fold_int (g := fun t => f t (fold y))
      (fun u hu => (hdiff u hu (fold y) (fold_mem_Icc y)).1)
      (hdx (fold y) (fold_mem_Icc y)).1 (hdx (fold y) (fold_mem_Icc y)).2 k
  · intro x k
    exact deriv_comp_fold_int (g := fun t => f (fold x) t)
      (fun v hv => (hdiff (fold x) (fold_mem_Icc x) v hv).2)
      (hdy (fold x) (fold_mem_Icc x)).1 (hdy (fold x) (fold_mem_Icc x)).2 k
  · intro m n x y hx1 hx2 hy1 hy2
    simp only [reflectExt2D]
    rw [deriv2_comp_fold_int (g := fun t => f t (fold y)) hx1 hx2,
      deriv2_comp_fold_int (g := fun t => f (fold x) t) hy1 hy2]
    exact hharm (fold x) (fold_mem_Ioo_of_int hx1 hx2) (fold y) (fold_mem_Ioo_of_int hy1 hy2)
