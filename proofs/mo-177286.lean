import OMAStatements.S_mo_177286

namespace MO177286Proof

open OMA.S_mo_177286

private def M4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 1]]

private def X54 : Matrix (Fin 5) (Fin 4) ℝ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]

private def Y45 : Matrix (Fin 4) (Fin 5) ℝ :=
  ![![1, 1, 0, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 1, 1, 0], ![1, 0, 0, 1, 0]]

private def U3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]]

private def M3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]

private noncomputable def N4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![3 / 8, -1 / 8, -1 / 8, 3 / 8], ![3 / 8, 3 / 8, -1 / 8, -1 / 8],
    ![-1 / 8, 3 / 8, 3 / 8, -1 / 8], ![-1 / 8, -1 / 8, 3 / 8, 3 / 8]]

private lemma Y45_rank_lt : Y45.rank < 4 := by
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => u 0 - u 1 + u 2 - u 3
      map_add' := fun u v => by simp; ring
      map_smul' := fun c u => by simp; ring }
  have hle : LinearMap.range Y45.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨v, rfl⟩
    change (Y45.mulVec v) 0 - (Y45.mulVec v) 1 + (Y45.mulVec v) 2 - (Y45.mulVec v) 3 = 0
    simp [Matrix.mulVec, dotProduct, Y45, Fin.sum_univ_five]
    ring
  have hne : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hmem : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ LinearMap.ker φ := by
      rw [htop]; trivial
    change (1 : ℝ) - 0 + 0 - 0 = 0 at hmem
    norm_num at hmem
  calc Y45.rank = Module.finrank ℝ (LinearMap.range Y45.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (LinearMap.ker φ) := Submodule.finrank_mono hle
    _ < Module.finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_lt hne
    _ = 4 := by simp

private lemma norm_X54 : entryL1Norm X54 = 4 := by
  simp [entryL1Norm, X54, Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

private lemma norm_Y45 : entryL1Norm Y45 = 8 := by
  simp [entryL1Norm, Y45, Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

private lemma M3_mul_U3 : M3 * U3 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [M3, U3]

private lemma U3_mul_M3 : U3 * M3 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [M3, U3]

private lemma M4_mul_N4_mul_M4 : M4 * N4 * M4 = M4 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [M4, N4] <;> norm_num

private lemma bilin_W_le (u0 u1 u2 u3 v0 v1 v2 v3 : ℝ)
    (hu : u0 - u1 + u2 - u3 = 0) (hv : v0 - v1 + v2 - v3 = 0) :
    u0 * (3 * v0 + 3 * v1 - v2 - v3) +
    u1 * (-v0 + 3 * v1 + 3 * v2 - v3) +
    u2 * (-v0 - v1 + 3 * v2 + 3 * v3) +
    u3 * (3 * v0 - v1 - v2 + 3 * v3)
      ≤ 2 * (|u0| + |u1| + |u2| + |u3|) * (|v0| + |v1| + |v2| + |v3|) := by
  set nv := |v0| + |v1| + |v2| + |v3|
  have hnv0 : 0 ≤ nv := by positivity
  have hv0_le : 2 * |v0| ≤ nv := by
    have h1 : |v0| ≤ |v1| + |v2| + |v3| := by
      have : v0 = v1 - v2 + v3 := by linarith
      rw [this]
      linarith [abs_add_le (v1 - v2) v3, abs_sub v1 v2]
    linarith
  have hv1_le : 2 * |v1| ≤ nv := by
    have h1 : |v1| ≤ |v0| + |v2| + |v3| := by
      have : v1 = v0 + v2 - v3 := by linarith
      rw [this]
      linarith [abs_sub (v0 + v2) v3, abs_add_le v0 v2]
    linarith
  have hv2_le : 2 * |v2| ≤ nv := by
    have h1 : |v2| ≤ |v0| + |v1| + |v3| := by
      have : v2 = v1 - v0 + v3 := by linarith
      rw [this]
      linarith [abs_add_le (v1 - v0) v3, abs_sub v1 v0]
    linarith
  have hv3_le : 2 * |v3| ≤ nv := by
    have h1 : |v3| ≤ |v0| + |v1| + |v2| := by
      have : v3 = v0 - v1 + v2 := by linarith
      rw [this]
      linarith [abs_add_le (v0 - v1) v2, abs_sub v0 v1]
    linarith
  have habs0 : -|v0| ≤ v0 ∧ v0 ≤ |v0| := abs_le.mp le_rfl
  have habs1 : -|v1| ≤ v1 ∧ v1 ≤ |v1| := abs_le.mp le_rfl
  have habs2 : -|v2| ≤ v2 ∧ v2 ≤ |v2| := abs_le.mp le_rfl
  have habs3 : -|v3| ≤ v3 ∧ v3 ≤ |v3| := abs_le.mp le_rfl
  set z0 := 3 * v0 + 3 * v1 - v2 - v3
  set z1 := -(-v0 + 3 * v1 + 3 * v2 - v3)
  set z2 := -v0 - v1 + 3 * v2 + 3 * v3
  set z3 := -(3 * v0 - v1 - v2 + 3 * v3)
  set mx := max (max z0 z1) (max z2 z3)
  set mn := min (min z0 z1) (min z2 z3)
  set lam := (mx + mn) / 2
  have hdiff : mx - mn ≤ 4 * nv := by
    have h01 : z0 - z1 = 8 * v1 := by linarith
    have h21 : z2 - z1 = 8 * v2 := by linarith
    have h23 : z2 - z3 = 8 * v3 := by linarith
    have h03 : z0 - z3 = 8 * v0 := by linarith
    have h02 : z0 - z2 = 4 * (v0 + v1 - v2 - v3) := by linarith
    have h31 : z3 - z1 = 4 * (-v0 + v1 + v2 - v3) := by linarith
    have hbound_le : ∀ a : ℝ, (a = z0 ∨ a = z1 ∨ a = z2 ∨ a = z3) → a - 4 * nv ≤ mn := by
      intro a ha
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
        rcases ha with rfl | rfl | rfl | rfl <;> linarith
    have hmx : mx ≤ mn + 4 * nv := max_le
      (max_le (by linarith [hbound_le z0 (Or.inl rfl)])
              (by linarith [hbound_le z1 (Or.inr (Or.inl rfl))]))
      (max_le (by linarith [hbound_le z2 (Or.inr (Or.inr (Or.inl rfl)))])
              (by linarith [hbound_le z3 (Or.inr (Or.inr (Or.inr rfl)))]))
    linarith
  have hlam_def : 2 * lam = mx + mn := by simp only [lam]; ring
  have hz0 : |z0 - lam| ≤ 2 * nv := by
    have h1 : mn ≤ z0 := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : z0 ≤ mx := le_trans (le_max_left _ _) (le_max_left _ _)
    rw [abs_le]; constructor <;> linarith
  have hz1 : |z1 - lam| ≤ 2 * nv := by
    have h1 : mn ≤ z1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : z1 ≤ mx := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [abs_le]; constructor <;> linarith
  have hz2 : |z2 - lam| ≤ 2 * nv := by
    have h1 : mn ≤ z2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : z2 ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [abs_le]; constructor <;> linarith
  have hz3 : |z3 - lam| ≤ 2 * nv := by
    have h1 : mn ≤ z3 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : z3 ≤ mx := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [abs_le]; constructor <;> linarith
  have hshift :
      u0 * (3 * v0 + 3 * v1 - v2 - v3) +
      u1 * (-v0 + 3 * v1 + 3 * v2 - v3) +
      u2 * (-v0 - v1 + 3 * v2 + 3 * v3) +
      u3 * (3 * v0 - v1 - v2 + 3 * v3) =
      u0 * (z0 - lam) - u1 * (z1 - lam) + u2 * (z2 - lam) - u3 * (z3 - lam) := by
    have hlam : (u0 - u1 + u2 - u3) * lam = 0 := by rw [hu, zero_mul]
    simp only [z0, z1, z2, z3]
    linarith
  rw [hshift]
  have hb0 : u0 * (z0 - lam) ≤ |u0| * (2 * nv) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz0 (abs_nonneg _))
  have hb1 : -(u1 * (z1 - lam)) ≤ |u1| * (2 * nv) :=
    le_trans (neg_le_abs _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz1 (abs_nonneg _))
  have hb2 : u2 * (z2 - lam) ≤ |u2| * (2 * nv) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz2 (abs_nonneg _))
  have hb3 : -(u3 * (z3 - lam)) ≤ |u3| * (2 * nv) :=
    le_trans (neg_le_abs _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz3 (abs_nonneg _))
  linarith

private lemma am_gm_four {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h1 : 4 ≤ x * y) (h2 : 4 ≤ z * w) : 8 ≤ x * w + z * y := by
  have hsq : (8 : ℝ) ^ 2 ≤ (x * w + z * y) ^ 2 := by
    nlinarith [sq_nonneg (x * w - z * y)]
  nlinarith [mul_nonneg hx hw, mul_nonneg hz hy]

end MO177286Proof

theorem OMA.solution : type_of% @OMA.S_mo_177286.main := by
  open MO177286Proof OMA.S_mo_177286 in
  intro h
  obtain ⟨X', Y', hmul, hX'le, hY'le⟩ :=
    h 5 5 4 (by omega) (by omega) (by omega) X54 Y45 Y45_rank_lt
  rw [norm_X54] at hX'le
  rw [norm_Y45] at hY'le
  let A : Matrix (Fin 4) (Fin 3) ℝ := fun i k => X' i.castSucc k
  let B : Matrix (Fin 3) (Fin 4) ℝ := fun k j => Y' k j.castSucc
  have hAB : A * B = M4 := by
    ext i j
    have hij := congrFun (congrFun hmul i.castSucc) j.castSucc
    have hXY : (X54 * Y45) i.castSucc j.castSucc = M4 i j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [X54, Y45, M4]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, hXY] at hij
    exact hij
  have hA_le : entryL1Norm A ≤ 4 := by
    have hsub : entryL1Norm A ≤ entryL1Norm X' := by
      rw [entryL1Norm, entryL1Norm, Fin.sum_univ_castSucc (n := 4)]
      have h0 : 0 ≤ ∑ j : Fin 3, |X' (Fin.last 4) j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      change (∑ i : Fin 4, ∑ j : Fin 3, |X' i.castSucc j|) ≤ _
      linarith
    linarith
  have hB_le : entryL1Norm B ≤ 8 := by
    have hsub : entryL1Norm B ≤ entryL1Norm Y' := by
      rw [entryL1Norm, entryL1Norm]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Fin.sum_univ_castSucc (n := 4)]
      change (∑ j : Fin 4, |Y' k j.castSucc|) ≤ _
      linarith [abs_nonneg (Y' k (Fin.last 4))]
    linarith
  let A0 : Matrix (Fin 3) (Fin 3) ℝ := fun i k => A i.castSucc k
  let B0 : Matrix (Fin 3) (Fin 3) ℝ := fun k j => B k j.castSucc
  have hA0B0 : A0 * B0 = M3 := by
    ext i j
    have hij := congrFun (congrFun hAB i.castSucc) j.castSucc
    have hM : M4 i.castSucc j.castSucc = M3 i j := by
      fin_cases i <;> fin_cases j <;> simp [M4, M3]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, hM] at hij
    exact hij
  have hA0_right : A0 * (B0 * U3) = 1 := by
    rw [← Matrix.mul_assoc, hA0B0, M3_mul_U3]
  have hA0_left : (B0 * U3) * A0 = 1 := mul_eq_one_comm.mp hA0_right
  have hB0_left : (U3 * A0) * B0 = 1 := by
    rw [Matrix.mul_assoc, hA0B0, U3_mul_M3]
  have hB0_right : B0 * (U3 * A0) = 1 := mul_eq_one_comm.mp hB0_left
  have hcA : ∀ k : Fin 3, A 0 k - A 1 k + A 2 k - A 3 k = 0 := by
    let r : Matrix (Fin 1) (Fin 3) ℝ := fun _ k => A 0 k - A 1 k + A 2 k - A 3 k
    have hrB0 : r * B0 = 0 := by
      ext i j
      fin_cases i
      have h0 := congrFun (congrFun hAB 0) j.castSucc
      have h1 := congrFun (congrFun hAB 1) j.castSucc
      have h2 := congrFun (congrFun hAB 2) j.castSucc
      have h3 := congrFun (congrFun hAB 3) j.castSucc
      have hM : M4 0 j.castSucc - M4 1 j.castSucc + M4 2 j.castSucc - M4 3 j.castSucc = 0 := by
        fin_cases j <;> simp [M4]
      simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three] at h0 h1 h2 h3 ⊢
      simp only [r, B0]
      linarith
    have hr0 : r = 0 := by
      calc r = r * 1 := (Matrix.mul_one r).symm
        _ = r * (B0 * (U3 * A0)) := by rw [hB0_right]
        _ = (r * B0) * (U3 * A0) := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hrB0, Matrix.zero_mul]
    intro k
    exact congrFun (congrFun hr0 0) k
  have hBc : ∀ k : Fin 3, B k 0 - B k 1 + B k 2 - B k 3 = 0 := by
    let s : Matrix (Fin 3) (Fin 1) ℝ := fun k _ => B k 0 - B k 1 + B k 2 - B k 3
    have hA0s : A0 * s = 0 := by
      ext i j
      fin_cases j
      have h0 := congrFun (congrFun hAB i.castSucc) 0
      have h1 := congrFun (congrFun hAB i.castSucc) 1
      have h2 := congrFun (congrFun hAB i.castSucc) 2
      have h3 := congrFun (congrFun hAB i.castSucc) 3
      have hM : M4 i.castSucc 0 - M4 i.castSucc 1 + M4 i.castSucc 2 - M4 i.castSucc 3 = 0 := by
        fin_cases i <;> simp [M4]
      simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three] at h0 h1 h2 h3 ⊢
      simp only [s, A0]
      linarith
    have hs0 : s = 0 := by
      calc s = 1 * s := (Matrix.one_mul s).symm
        _ = ((B0 * U3) * A0) * s := by rw [hA0_left]
        _ = (B0 * U3) * (A0 * s) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hA0s, Matrix.mul_zero]
    intro k
    exact congrFun (congrFun hs0 k) 0
  have hBNA : B * N4 * A = 1 := by
    have hfull : A * (B * N4 * A) * B = A * B := by
      calc A * (B * N4 * A) * B = (A * B) * N4 * (A * B) := by simp [Matrix.mul_assoc]
        _ = M4 * N4 * M4 := by rw [hAB]
        _ = M4 := M4_mul_N4_mul_M4
        _ = A * B := hAB.symm
    have hsub : A0 * (B * N4 * A) * B0 = A0 * B0 := by
      ext i j
      have hij := congrFun (congrFun hfull i.castSucc) j.castSucc
      simp only [Matrix.mul_apply] at hij ⊢
      exact hij
    calc B * N4 * A = 1 * (B * N4 * A) * 1 := by simp
      _ = ((B0 * U3) * A0) * (B * N4 * A) * (B0 * (U3 * A0)) := by rw [hA0_left, hB0_right]
      _ = (B0 * U3) * (A0 * (B * N4 * A) * B0) * (U3 * A0) := by simp [Matrix.mul_assoc]
      _ = (B0 * U3) * (A0 * B0) * (U3 * A0) := by rw [hsub]
      _ = ((B0 * U3) * A0) * (B0 * (U3 * A0)) := by simp [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hA0_left, hB0_right]
      _ = 1 := by simp
  let a : Fin 3 → ℝ := fun k => |A 0 k| + |A 1 k| + |A 2 k| + |A 3 k|
  let b : Fin 3 → ℝ := fun k => |B k 0| + |B k 1| + |B k 2| + |B k 3|
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by positivity
  have hb_nn : ∀ k, 0 ≤ b k := fun k => by positivity
  have hab_ge : ∀ k : Fin 3, 4 ≤ a k * b k := by
    intro k
    have hdiag : (B * N4 * A) k k = 1 := by rw [hBNA]; simp
    have hexpand :
        A 0 k * (3 * B k 0 + 3 * B k 1 - B k 2 - B k 3) +
        A 1 k * (-B k 0 + 3 * B k 1 + 3 * B k 2 - B k 3) +
        A 2 k * (-B k 0 - B k 1 + 3 * B k 2 + 3 * B k 3) +
        A 3 k * (3 * B k 0 - B k 1 - B k 2 + 3 * B k 3) = 8 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four] at hdiag
      simp only [N4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiag
      linarith
    have hbound := bilin_W_le (A 0 k) (A 1 k) (A 2 k) (A 3 k)
      (B k 0) (B k 1) (B k 2) (B k 3) (hcA k) (hBc k)
    change _ ≤ 2 * a k * b k at hbound
    linarith
  have hsumA : entryL1Norm A = a 0 + a 1 + a 2 := by
    simp only [entryL1Norm, a, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  have hsumB : entryL1Norm B = b 0 + b 1 + b 2 := by
    simp only [entryL1Norm, b, Fin.sum_univ_four, Fin.sum_univ_three]
  have h01 := am_gm_four (ha_nn 0) (hb_nn 0) (ha_nn 1) (hb_nn 1) (hab_ge 0) (hab_ge 1)
  have h02 := am_gm_four (ha_nn 0) (hb_nn 0) (ha_nn 2) (hb_nn 2) (hab_ge 0) (hab_ge 2)
  have h12 := am_gm_four (ha_nn 1) (hb_nn 1) (ha_nn 2) (hb_nn 2) (hab_ge 1) (hab_ge 2)
  have hprod_ge : 36 ≤ entryL1Norm A * entryL1Norm B := by
    rw [hsumA, hsumB]
    have h00 := hab_ge 0
    have h11 := hab_ge 1
    have h22 := hab_ge 2
    nlinarith
  have hA_nn : 0 ≤ entryL1Norm A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_nn : 0 ≤ entryL1Norm B :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprod_le : entryL1Norm A * entryL1Norm B ≤ 32 := by nlinarith
  linarith
