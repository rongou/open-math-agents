import OMAStatements.S_mo_428242

noncomputable section
open Set Filter
open scoped Topology ZeroAtInfty
namespace OMA.S_mo_428242

section
theorem component (x : Seq) (n : ℕ) : |x n| ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.toBCF n

theorem dist_le_coords (x y : Seq) (r : ℝ) :
    dist x y ≤ r ↔ ∀ n, |x n-y n| ≤ r := by
  change dist x.toBCF y.toBCF ≤ r ↔ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  rfl

theorem axis_dist (n : ℕ) (s t : ℝ) : dist (axis n s) (axis n t) = |s-t| := by
  apply le_antisymm
  · apply (dist_le_coords _ _ _).mpr
    intro m
    by_cases h : m = n <;> simp [axis,h]
  · exact (by simpa [axis] using (dist_le_coords (axis n s) (axis n t) _).mp le_rfl n)

theorem bound_pos (x : Seq) (n : ℕ) (r : ℝ) (hr : 2*‖x‖ ≤ r) :
    dist x (axis n r) ≤ r-x n := by
  apply (dist_le_coords _ _ _).mpr
  intro m
  have en := abs_le.mp (component x n)
  by_cases h : m = n
  · subst m
    change |x n - (if n = n then r else 0)| ≤ _
    rw [if_pos rfl,abs_of_nonpos (by linarith [norm_nonneg x] : x n-r ≤ 0)]
    linarith
  · simpa [axis,h] using ((component x m).trans (by linarith : ‖x‖ ≤ r-x n))

theorem bound_neg (x : Seq) (n : ℕ) (r : ℝ) (hr : 2*‖x‖ ≤ r) :
    dist (axis n (-r)) x ≤ r+x n := by
  apply (dist_le_coords _ _ _).mpr
  intro m
  have en := abs_le.mp (component x n)
  by_cases h : m = n
  · subst m
    change |(if n = n then -r else 0) - x n| ≤ _
    rw [if_pos rfl,abs_of_nonpos (by linarith [norm_nonneg x] : -r-x n ≤ 0)]
    linarith
  · simpa [axis,h] using ((component x m).trans (by linarith : ‖x‖ ≤ r+x n))
end

section
theorem coord_le {M : Type*} [MetricSpace M] (f : Seq → M) (x y : Seq)
    (n : ℕ) (r : ℝ) (hx : 2*‖x‖ ≤ r) (hy : 2*‖y‖ ≤ r)
    (low : dist (f (axis n (-r))) (f x) ≤ dist (axis n (-r)) x)
    (high : dist (f y) (f (axis n r)) ≤ dist y (axis n r))
    (sep : dist (f (axis n (-r))) (f (axis n r)) = 2*r) :
    y n - x n ≤ dist (f x) (f y) := by
  have t := dist_triangle (f (axis n (-r))) (f x) (f (axis n r))
  have s := dist_triangle (f x) (f y) (f (axis n r))
  rw [sep] at t
  linarith [low.trans (bound_neg x n r hx),high.trans (bound_pos y n r hy)]

theorem rigidity {M : Type*} [MetricSpace M] (f : Seq → M) (hf : Short f) :
    Isometry f ↔ AxisTests f := by
  constructor
  · intro h n k
    rw [h.dist_eq,axis_dist,abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) k] : -(k:ℝ)-k ≤ 0)]
    ring
  · intro hh
    apply Isometry.of_dist_eq
    intro x y
    apply le_antisymm (hf x y)
    apply (dist_le_coords _ _ _).mpr
    intro n
    obtain ⟨k,hk⟩ := exists_nat_ge (max (2*‖x‖) (2*‖y‖))
    have hx := (le_max_left _ _).trans hk
    have hy := (le_max_right _ _).trans hk
    have a := coord_le f x y n k hx hy (hf _ _) (hf _ _) (hh n k)
    have b := coord_le f y x n k hy hx (hf _ _) (hf _ _) (hh n k)
    rw [dist_comm (f y) (f x)] at b
    exact abs_le.mpr ⟨by linarith,b⟩

theorem axes_criterion (M : Type*) [MetricSpace M] (ext : ExtensionProperty M) :
    (∃ f : Seq → M, Isometry f) ↔
    ∃ g : integerAxes → M, Short g ∧
      ∀ n k : ℕ, dist (g (anchor n (-(k:ℤ)))) (g (anchor n k)) = 2*k := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun a => f a,fun a b => (hf.dist_eq a.val b.val).le,?_⟩
    intro n k
    simpa [anchor] using (rigidity f (fun a b => (hf.dist_eq a b).le)).mp hf n k
  · rintro ⟨g,hg,h⟩
    obtain ⟨f,hf,eq⟩ := ext Seq integerAxes g hg
    refine ⟨f,(rigidity f hf).mpr ?_⟩
    intro n k
    have hh := h n k
    rw [← eq,← eq] at hh
    simpa [anchor] using hh
end

section
theorem axis_zero (n : ℕ) : axis n 0 = 0 := by
  ext m
  simp [axis]

theorem norm_axis (n : ℕ) (r : ℝ) : ‖axis n r‖ = |r| := by
  simpa [axis_zero] using axis_dist n r 0

theorem axis_smul (n : ℕ) (r : ℝ) : axis n r = r • axis n 1 := by
  ext m
  by_cases h : m = n <;> simp [axis,h,ZeroAtInftyContinuousMap.smul_apply]

theorem linear_test (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M]
    (T : Seq →L[ℝ] M) (ht : ‖T‖ ≤ 1) :
    Isometry T ↔ ∀ n, ‖T (axis n 1)‖ = 1 := by
  have short : Short T := by
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (T.le_opNorm _).trans (by nlinarith [norm_nonneg (x-y)] )
  constructor
  · intro hi n
    have h := hi.dist_eq (axis n 1) 0
    simpa [norm_axis] using h
  · intro unit
    apply (rigidity T short).mpr
    intro n k
    rw [axis_smul n (-(k:ℝ)),axis_smul n (k:ℝ),map_smul,map_smul,dist_eq_norm,← sub_smul,
      norm_smul,unit,Real.norm_eq_abs,abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) k] : -(k:ℝ)-k ≤ 0)]
    ring

def ballPole (n : ℕ) (b : Bool) : Ball 2 :=
  ⟨axis n (if b then 2 else -2), by cases b <;> norm_num [norm_axis]⟩

theorem ball_test (M : Type*) [MetricSpace M] (g : Ball 2 → M) (hg : Short g)
    (sep : ∀ n (a b : Ball 2), a.val = axis n (-2) → b.val = axis n 2 → dist (g a) (g b) = 4) :
    Isometry (g ∘ enlarge) := by
  classical
  let f (x : Seq) := if h : ‖x‖ ≤ 2 then g ⟨x,h⟩ else g (ballPole 0 false)
  have agree (x : Ball 2) : f x = g x := by simp [f,x.property]
  have ends (n : ℕ) : dist (f (axis n (-2))) (f (axis n 2)) = 2*(2:ℝ) := by
    change dist (f (ballPole n false).val) (f (ballPole n true).val) = _
    rw [agree,agree,sep n _ _ rfl rfl]
    norm_num
  have c (x y : Ball 1) (n : ℕ) : y.val n - x.val n ≤ dist (g (enlarge x)) (g (enlarge y)) := by
    have a := hg (ballPole n false) (enlarge x)
    have b := hg (enlarge y) (ballPole n true)
    rw [← agree,← agree] at a b
    have hh := coord_le f x.val y.val n 2 (by linarith [x.property]) (by linarith [y.property]) a b (ends n)
    change _ ≤ dist (f (enlarge x).val) (f (enlarge y).val) at hh
    simpa only [agree] using hh
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm (hg (enlarge x) (enlarge y))
  apply (dist_le_coords x.val y.val _).mpr
  intro n
  have a := c x y n
  have b := c y x n
  rw [dist_comm (g (enlarge y)) (g (enlarge x))] at b
  exact abs_le.mpr ⟨by change -(dist (g (enlarge x)) (g (enlarge y))) ≤ _; linarith, b⟩
end

section
def tip (n : ℕ) (s : ℝ) (hs : |s| ≤ 1) : Ball 1 := ⟨axis n s, by simpa [norm_axis] using hs⟩

theorem off_axis (s t : ℝ) (hs : |s|=1) (ht : |t|=1) :
    dist (axis 0 s) (axis 1 t) = 1 := by
  apply le_antisymm
  · apply (dist_le_coords _ _ _).mpr
    intro n
    by_cases h0 : n=0
    · subst n; simpa [axis] using hs.le
    by_cases h1 : n=1
    · subst n; simpa [axis] using ht.le
    simp [axis,h0,h1]
  · simpa [axis,hs] using (dist_le_coords (axis 0 s) (axis 1 t) _).mp le_rfl 0

theorem strict_obstruction (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [StrictConvexSpace ℝ M] :
    ¬ ∃ g : Ball 1 → M, Isometry g := by
  rintro ⟨g,hg⟩
  let a := tip 0 (-1) (by norm_num)
  let b := tip 0 1 (by norm_num)
  have ab : dist (g a) (g b) = 2 := by
    rw [hg.dist_eq]; change dist (axis 0 (-1)) (axis 0 1) = 2
    rw [axis_dist];norm_num
  have mid (s : ℝ) (hs : |s|=1) :
      g (tip 1 s hs.le) = midpoint ℝ (g a) (g b) := by
    apply eq_midpoint_of_dist_eq_half
    · rw [ab,hg.dist_eq]
      change dist (axis 0 (-1)) (axis 1 s) = 2/2
      rw [off_axis (-1) s (by norm_num) hs];norm_num
    · rw [ab,hg.dist_eq,dist_comm]
      change dist (axis 0 1) (axis 1 s) = 2/2
      rw [off_axis 1 s (by norm_num) hs];norm_num
  have eq := hg.injective ((mid 1 (by norm_num)).trans (mid (-1) (by norm_num)).symm)
  have hh := congrArg (fun x : Ball 1 => x.val 1) eq
  norm_num [tip,axis] at hh

theorem full : (∀ (M : Type*) [MetricSpace M] (f : Seq → M), Short f → (Isometry f ↔ AxisTests f)) ∧
    (∀ (M : Type*) [MetricSpace M], ExtensionProperty M →
      ((∃ f : Seq → M, Isometry f) ↔ ∃ g : integerAxes → M, Short g ∧
        ∀ n k : ℕ, dist (g (anchor n (-(k:ℤ)))) (g (anchor n k)) = 2*k)) ∧
    (∀ (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] (T : Seq →L[ℝ] M),
      ‖T‖ ≤ 1 → (Isometry T ↔ ∀ n, ‖T (axis n 1)‖ = 1)) ∧
    (∀ (M : Type*) [MetricSpace M] (g : Ball 2 → M), Short g →
      (∀ n (a b : Ball 2), a.val = axis n (-2) → b.val = axis n 2 → dist (g a) (g b) = 4) → Isometry (g ∘ enlarge)) ∧
    (∀ (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [StrictConvexSpace ℝ M],
      ¬ ∃ g : Ball 1 → M, Isometry g) := by
  exact ⟨fun M _ => rigidity, axes_criterion, linear_test, ball_test, strict_obstruction⟩
end

end OMA.S_mo_428242

theorem OMA.solution : type_of% @OMA.S_mo_428242.main := by
  exact OMA.S_mo_428242.full
