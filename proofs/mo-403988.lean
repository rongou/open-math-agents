import OMAStatements.S_mo_403988

namespace OMA

abbrev CG := Matrix.SpecialLinearGroup (Fin 3) ℤ
abbrev CM := Matrix (Fin 3) (Fin 3) ℤ

def ent (g : CG) (i j : Fin 3) : ℝ := ((g : CM) i j : ℝ)

noncomputable def size (g : CG) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3 × Fin 3)).Nonempty)
    (fun p => |ent g p.1 p.2|)

lemma ent_le (g : CG) (i j : Fin 3) : |ent g i j| ≤ size g :=
  Finset.le_sup' (f := fun p : Fin 3 × Fin 3 => |ent g p.1 p.2|) (Finset.mem_univ (i, j))

lemma size_le {g : CG} {b : ℝ} (h : ∀ i j, |ent g i j| ≤ b) : size g ≤ b :=
  Finset.sup'_le _ _ (fun p _ => h p.1 p.2)

lemma size_attain (g : CG) : ∃ i j, size g = |ent g i j| := by
  obtain ⟨⟨i,j⟩, _, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3 × Fin 3)).Nonempty)
    (fun p => |ent g p.1 p.2|)
  exact ⟨i,j,h⟩

lemma size_ge (g : CG) : 1 ≤ size g := by
  by_contra! h
  have hz : (g : CM) = 0 := by
    ext i j
    have hh := (ent_le g i j).trans_lt h
    rw [abs_lt] at hh
    change -(1 : ℝ) < ((g : CM) i j : ℝ) ∧ ((g : CM) i j : ℝ) < 1 at hh
    have h1 : (-1 : ℤ) < (g : CM) i j := by exact_mod_cast hh.1
    have h2 : (g : CM) i j < (1 : ℤ) := by exact_mod_cast hh.2
    change (g : CM) i j = 0
    omega
  have hh := g.prop
  rw [hz, Matrix.det_zero] at hh
  norm_num at hh

lemma size_pos (g : CG) : 0 < size g := lt_of_lt_of_le zero_lt_one (size_ge g)

lemma ent_mul (g h : CG) (i j : Fin 3) :
    ent (g * h) i j = ∑ k : Fin 3, ent g i k * ent h k j := by
  simp [ent, Matrix.mul_apply]

lemma size_mul (g h : CG) : size (g * h) ≤ 3 * size g * size h := by
  apply size_le
  intro i j
  rw [ent_mul]
  calc
    |∑ k : Fin 3, ent g i k * ent h k j| ≤ ∑ k : Fin 3, |ent g i k * ent h k j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, size g * size h := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (ent_le g i k) (ent_le h k j) (abs_nonneg _) (size_pos g).le
    _ = 3 * size g * size h := by simp [mul_assoc]

def mid (j : Fin 3) : Fin 3 := j + 1
def tail (j : Fin 3) : Fin 3 := j + 2

def boostM (j : Fin 3) : CM := fun i k =>
  if i = k then 1 else
  if i = j ∧ k = tail j then 100 else
  if (i = j ∧ k = mid j) ∨ (i = mid j ∧ k = tail j) then 10 else 0

def smallM (j : Fin 3) : CM := fun i k =>
  if i = k then 1 else
  if (i = j ∧ k = mid j) ∨ (i = mid j ∧ k = tail j) then -10 else 0

def boost (j : Fin 3) : CG := ⟨boostM j, by
  fin_cases j <;> rw [Matrix.det_fin_three] <;> decide⟩

lemma boost_inv (j : Fin 3) : ((boost j)⁻¹ : CG).val = smallM j := by
  have h : boostM j * smallM j = 1 := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> fin_cases i <;> fin_cases k <;> decide
  have hh : ((boost j)⁻¹ : CG).val * (boostM j * smallM j) = ((boost j)⁻¹ : CG).val * 1 :=
    congrArg (fun m : CM => ((boost j)⁻¹ : CG).val * m) h
  rw [← mul_assoc] at hh
  have hh' : ((boost j)⁻¹ : CG).val * boostM j = 1 :=
    congrArg (fun g : CG => g.val) (inv_mul_cancel (boost j))
  simpa only [hh', one_mul, mul_one] using hh.symm

lemma small_ent (j i k : Fin 3) : |ent (boost j)⁻¹ i k| ≤ 10 := by
  change |(((boost j)⁻¹ : CG).val i k : ℝ)| ≤ 10
  rw [boost_inv]
  unfold smallM
  split_ifs <;> norm_num

lemma boost_ent (j i k : Fin 3) : |ent (boost j) i k| ≤ 100 := by
  change |(boostM j i k : ℝ)| ≤ 100
  unfold boostM
  split_ifs <;> norm_num

lemma sum_cyclic (f : Fin 3 → ℝ) (j : Fin 3) : ∑ k, f k = f j + f (mid j) + f (tail j) := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    ring
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    ring

lemma boost_right (g : CG) (i j : Fin 3) :
    ent (g * boost j) i (tail j) = 100 * ent g i j + 10 * ent g i (mid j) + ent g i (tail j) := by
  rw [ent_mul, sum_cyclic _ j]
  have h1 : boostM j j (tail j) = 100 := by fin_cases j <;> decide
  have h2 : boostM j (mid j) (tail j) = 10 := by fin_cases j <;> decide
  have h3 : boostM j (tail j) (tail j) = 1 := by fin_cases j <;> decide
  simp [ent, boost, h1, h2, h3, mul_comm]

lemma boost_left (g : CG) (i j : Fin 3) :
    ent (boost (mid j) * g) (mid j) i = 100 * ent g j i + 10 * ent g (tail j) i + ent g (mid j) i := by
  rw [ent_mul, sum_cyclic _ j]
  have h1 : boostM (mid j) (mid j) j = 100 := by fin_cases j <;> decide
  have h2 : boostM (mid j) (mid j) (mid j) = 1 := by fin_cases j <;> decide
  have h3 : boostM (mid j) (mid j) (tail j) = 10 := by fin_cases j <;> decide
  simp [ent, boost, h1, h2, h3]
  ring

lemma abs_growth {s a b c : ℝ} (ha : |a| = s) (hb : |b| ≤ s) (hc : |c| ≤ s) :
    60 * s ≤ |100 * a + 10 * b + c| := by
  have h1 := abs_add_le (100 * a + 10 * b + c) (-(10 * b + c))
  rw [show 100 * a + 10 * b + c + -(10 * b + c) = 100 * a by ring, abs_mul, abs_neg] at h1
  have h2 := abs_add_le (10 * b) c
  rw [abs_mul] at h2
  norm_num at h1 h2
  linarith only [ha, h1, h2, hb, hc, abs_nonneg a]

noncomputable def height (g : CG) : ℝ := Real.log (size g) - Real.log (size g⁻¹)

noncomputable def weight (g : CG) : ℝ := 3 * max (size g) (size g⁻¹)

lemma weight_ge (g : CG) : 1 ≤ weight g := by
  unfold weight
  linarith [(size_ge g).trans (le_max_left (size g) (size g⁻¹))]

lemma weight_pos (g : CG) : 0 < weight g := zero_lt_one.trans_le (weight_ge g)

lemma weight_inv (g : CG) : weight g⁻¹ = weight g := by simp [weight, max_comm]

lemma weight_boost (j : Fin 3) : weight (boost j) ≤ 300 := by
  have h1 : size (boost j) ≤ 100 := size_le (boost_ent j)
  have h2 : size (boost j)⁻¹ ≤ 100 := (size_le (small_ent j)).trans (by norm_num)
  unfold weight
  linarith [max_le h1 h2]

lemma log_size_mul (g h : CG) :
    Real.log (size (g * h)) ≤ Real.log (size g) + Real.log (weight h) ∧
    Real.log (size (h * g)) ≤ Real.log (size g) + Real.log (weight h) := by
  rw [← Real.log_mul (size_pos g).ne' (weight_pos h).ne']
  have hb : 3 * size g * size h ≤ size g * weight h := by
    rw [weight, show size g * (3 * max (size h) (size h⁻¹)) =
      3 * size g * max (size h) (size h⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (by norm_num) (size_pos g).le)
  exact ⟨Real.log_le_log (size_pos _) ((size_mul g h).trans hb),
    Real.log_le_log (size_pos _) ((size_mul h g).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hb))⟩

lemma height_diff (x h : CG) : height (x * h) - height x ≤ 2 * Real.log (weight h) := by
  have h1 := (log_size_mul x h).1
  have h2 := (log_size_mul (x * h)⁻¹ h).2
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] at h2
  simp only [height, mul_inv_rev]
  linarith

lemma height_abs (x h : CG) : |height (x * h) - height x| ≤ 2 * Real.log (weight h) := by
  have h1 := height_diff x h
  have h2 := height_diff (x * h) h⁻¹
  rw [mul_assoc, mul_inv_cancel, mul_one, weight_inv] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma log_grow {g h : CG} (hh : 60 * size g ≤ size h) :
    Real.log 60 + Real.log (size g) ≤ Real.log (size h) := by
  rw [← Real.log_mul (by norm_num) (size_pos g).ne']
  exact Real.log_le_log (mul_pos (by norm_num) (size_pos g)) hh

lemma log_small {g h : CG} (hh : size h ≤ 30 * size g) :
    Real.log (size h) ≤ Real.log 30 + Real.log (size g) := by
  rw [← Real.log_mul (by norm_num) (size_pos g).ne']
  exact Real.log_le_log (size_pos h) hh

lemma log_factor : Real.log 2 + Real.log 30 = Real.log 60 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

lemma height_up (x : CG) : ∃ j, height x + Real.log 2 ≤ height (x * boost j) := by
  obtain ⟨i, j, hj⟩ := size_attain x
  refine ⟨j, ?_⟩
  have h1 : 60 * size x ≤ size (x * boost j) := by
    refine le_trans ?_ (ent_le (x * boost j) i (tail j))
    rw [boost_right]
    exact abs_growth hj.symm (ent_le x i (mid j)) (ent_le x i (tail j))
  have h2 : size (boost j)⁻¹ ≤ 10 := size_le (small_ent j)
  have h3 : size ((x * boost j)⁻¹) ≤ 30 * size x⁻¹ := by
    rw [mul_inv_rev]
    have hh := size_mul (boost j)⁻¹ x⁻¹
    nlinarith only [hh, mul_nonneg (size_pos x⁻¹).le (sub_nonneg.mpr h2)]
  unfold height
  linarith [log_grow h1, log_small h3, log_factor]

lemma height_dn (x : CG) : ∃ j, height (x * (boost j)⁻¹) + Real.log 2 ≤ height x := by
  obtain ⟨j, i, hj⟩ := size_attain x⁻¹
  refine ⟨mid j, ?_⟩
  have h1 : 60 * size x⁻¹ ≤ size ((x * (boost (mid j))⁻¹)⁻¹) := by
    rw [mul_inv_rev, inv_inv]
    refine le_trans ?_ (ent_le (boost (mid j) * x⁻¹) (mid j) i)
    rw [boost_left]
    exact abs_growth hj.symm (ent_le _ (tail j) i) (ent_le _ (mid j) i)
  have h2 : size (boost (mid j))⁻¹ ≤ 10 := size_le (small_ent _)
  have h3 : size (x * (boost (mid j))⁻¹) ≤ 30 * size x := by
    have hh := size_mul x (boost (mid j))⁻¹
    nlinarith only [hh, mul_nonneg (size_pos x).le (sub_nonneg.mpr h2)]
  unfold height
  linarith [log_grow h1, log_small h3, log_factor]

section
variable {X : Type*} [MetricSpace X]

lemma walk (q : X → ℝ) (D c B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (step : ∀ x, ∃ z, dist x z ≤ D ∧ q x + c ≤ q z ∧ q z ≤ q x + B)
    (x : X) (y : ℝ) (hy : q x ≤ y) (n : ℕ) :
    ∃ z, dist x z ≤ (n : ℝ) * D ∧ min y (q x + (n : ℝ) * c) ≤ q z ∧ q z ≤ y + B := by
  induction n with
  | zero => exact ⟨x, by simp, by simp, by linarith⟩
  | succ n ih =>
    obtain ⟨z, hz, hq, hq'⟩ := ih
    by_cases h : y ≤ q z
    · refine ⟨z, hz.trans ?_, (min_le_left _ _).trans h, hq'⟩
      rw [Nat.cast_succ]
      linarith
    · obtain ⟨w, hw, hwq, hwq'⟩ := step z
      have hlt : q z < y := lt_of_not_ge h
      have hn : q x + (n : ℝ) * c ≤ q z := by
        rcases min_le_iff.mp hq with h' | h'
        · exact (h h').elim
        · exact h'
      refine ⟨w, (dist_triangle x z w).trans ?_, (min_le_right _ _).trans ?_, by linarith⟩
      · rw [Nat.cast_succ]
        linarith
      · rw [Nat.cast_succ]
        linarith

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_403988.main := by
  classical
  intro d hinv hfin
  let : MetricSpace CG := d
  let D : ℝ := ∑ j : Fin 3, (dist (1 : CG) (boost j) + dist (1 : CG) (boost j)⁻¹)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => add_nonneg dist_nonneg dist_nonneg
  let B : ℝ := 2 * Real.log 300
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  let c : ℝ := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  have shift (x h : CG) : dist x (x * h) = dist (1 : CG) h := by
    simpa only [mul_one] using hinv x 1 h
  have stepbound (j : Fin 3) : dist (1 : CG) (boost j) + dist (1 : CG) (boost j)⁻¹ ≤ D := by
    dsimp only [D]
    apply Finset.single_le_sum _ (Finset.mem_univ j)
    intro k _
    exact add_nonneg dist_nonneg dist_nonneg
  have up (x : CG) : ∃ z, dist x z ≤ D ∧ height x + c ≤ height z ∧ height z ≤ height x + B := by
    obtain ⟨j, hj⟩ := height_up x
    refine ⟨x * boost j, ?_, hj, ?_⟩
    · rw [shift]
      linarith [stepbound j, dist_nonneg (x := (1 : CG)) (y := (boost j)⁻¹)]
    · have h := Real.log_le_log (weight_pos _) (weight_boost j)
      have h' := (abs_le.mp (height_abs x (boost j))).2
      dsimp [B]
      linarith
  have dn (x : CG) : ∃ z, dist x z ≤ D ∧ -height x + c ≤ -height z ∧ -height z ≤ -height x + B := by
    obtain ⟨j, hj⟩ := height_dn x
    refine ⟨x * (boost j)⁻¹, ?_, by linarith [show c = Real.log 2 from rfl], ?_⟩
    · rw [shift]
      linarith [stepbound j, dist_nonneg (x := (1 : CG)) (y := boost j)]
    · have h := Real.log_le_log (weight_pos _) (weight_boost j)
      have h' := (abs_le.mp (height_abs x (boost j)⁻¹)).1
      rw [weight_inv] at h'
      dsimp [B]
      linarith
  refine ⟨height, B + 1, by linarith, ?_⟩
  intro R hR
  obtain ⟨n, hn⟩ := exists_nat_gt (R / c)
  have hn' := (div_lt_iff₀ hc).mp hn
  let F := (hfin R).toFinset
  let T : ℝ := ∑ h ∈ F, 2 * Real.log (weight h)
  have hnT (h : CG) : 0 ≤ 2 * Real.log (weight h) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (weight_ge h))
  have hT : 0 ≤ T := Finset.sum_nonneg fun h _ => hnT h
  let S := max (T + 1) ((n : ℝ) * D + 1)
  have hST : T < S := (lt_add_of_pos_right T zero_lt_one).trans_le (le_max_left _ _)
  have hSD : (n : ℝ) * D < S := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  have hreach (f : CG → ℝ) (x : CG) (y : ℝ) (hy : f x ≤ y) (hyR : y ≤ f x + R)
      (step : ∀ u, ∃ v, dist u v ≤ D ∧ f u + c ≤ f v ∧ f v ≤ f u + B) :
      ∃ z, dist x z < S ∧ |y - f z| < B + 1 := by
    obtain ⟨z, hz, hl, hu⟩ := walk f D c B hD hB step x y hy n
    rw [min_eq_left (by linarith : y ≤ f x + (n : ℝ) * c)] at hl
    exact ⟨z, hz.trans_lt hSD, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨S, hT.trans_lt hST, fun x => ⟨?_, ?_⟩⟩
  · intro z hz
    have he : x * (x⁻¹ * z) = z := mul_inv_cancel_left x z
    have hm : x⁻¹ * z ∈ F := by
      apply (Set.Finite.mem_toFinset _).2
      change dist (1 : CG) (x⁻¹ * z) ≤ R
      rw [← shift x, he]
      exact hz.le
    have hb : 2 * Real.log (weight (x⁻¹ * z)) ≤ T :=
      Finset.single_le_sum (fun h _ => hnT h) hm
    have hv := height_abs x (x⁻¹ * z)
    rw [he] at hv
    exact (hv.trans hb).trans_lt hST
  · intro y hy
    have hh := abs_lt.mp hy
    by_cases hxy : height x ≤ y
    · exact hreach height x y hxy (by linarith [hh.2]) up
    · obtain ⟨z, hz, hq⟩ := hreach (fun u => -height u) x (-y)
        (by linarith [lt_of_not_ge hxy]) (by linarith [hh.1]) dn
      refine ⟨z, hz, ?_⟩
      simpa only [show -y - -height z = -(y - height z) by ring, abs_neg] using hq