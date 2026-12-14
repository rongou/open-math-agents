import OMAStatements.S_mo_293159
import Mathlib

namespace OMA.P_mo_293159

open Matrix Finset

theorem cauchy_det : ∀ (n : ℕ) (x y : Fin n → ℝ), (∀ i j, x i + y j ≠ 0) →
    (Matrix.of fun i j => (x i + y j)⁻¹).det =
      (∏ i, (x i + y i)⁻¹) * ∏ i, ∏ j,
        (if i < j then (x j - x i) * (y j - y i) / ((x i + y j) * (x j + y i)) else 1)
  | 0, x, y, _ => by simp
  | n + 1, x, y, h => by
    have IH := cauchy_det n (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i j => h _ _)
    set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j => if i = 0 then 1 else (x i + y j)⁻¹ with hB
    set r : Fin (n + 1) → ℝ := fun i => if i = 0 then 1 else x 0 - x i with hr
    set s : Fin (n + 1) → ℝ := fun j => (x 0 + y j)⁻¹ with hs
    have h1 : (Matrix.of fun i j => (x i + y j)⁻¹).det =
        (∏ i, r i) * ((∏ j, s j) * B.det) := by
      have e1 : (Matrix.of fun i j => (x i + y j)⁻¹).det =
          (Matrix.of fun i j => r i * (s j * B i j)).det := by
        apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else 1) 0 (by simp)
        intro i j
        by_cases hi : i = 0
        · subst hi
          simp [hB, hr, hs]
        · have h0 := h 0 j
          have hij := h i j
          simp only [hB, hr, hs, of_apply, hi, if_false, if_true]
          field_simp
          ring
      have e2 := det_mul_column r (Matrix.of fun i j => s j * B i j)
      have e3 := det_mul_row s B
      simp only [of_apply] at e2 e3
      rw [e1, e2, e3]
    set D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j => if i = 0 then (if j = 0 then 1 else 0)
        else if j = 0 then 1 else (x i + y j)⁻¹ with hD
    set cy : Fin (n + 1) → ℝ := fun j => if j = 0 then 1 else y 0 - y j with hcy
    set rx : Fin (n + 1) → ℝ := fun i => if i = 0 then 1 else (x i + y 0)⁻¹ with hrx
    have h2 : B.det = (∏ j, cy j) * ((∏ i, rx i) * D.det) := by
      have e1 : B.det = (Matrix.of fun i j => cy j * (rx i * D i j)).det := by
        rw [← det_transpose B, ← det_transpose (Matrix.of fun i j => cy j * (rx i * D i j))]
        apply det_eq_of_forall_row_eq_smul_add_const (fun j => if j = 0 then 0 else 1) 0 (by simp)
        intro j i
        simp only [transpose_apply]
        by_cases hj : j = 0
        · subst hj
          by_cases hi : i = 0
          · subst hi; simp [hB, hD, hcy, hrx]
          · simp [hB, hD, hcy, hrx, hi]
        · by_cases hi : i = 0
          · subst hi; simp [hB, hD, hcy, hrx, hj]
          · have h0 := h i 0
            have hij := h i j
            simp only [hB, hD, hcy, hrx, of_apply, hi, hj, if_false, if_true]
            field_simp
            ring
      have e2 := det_mul_row cy (Matrix.of fun i j => rx i * D i j)
      have e3 := det_mul_column rx D
      simp only [of_apply] at e2 e3
      rw [e1, e2, e3]
    have h3 :
        D.det = (Matrix.of fun i j => ((x ∘ Fin.succ) i + (y ∘ Fin.succ) j)⁻¹).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [hD, Fin.succAbove_zero, Fin.succ_ne_zero]
      rfl
    rw [h1, h2, h3, IH]
    simp only [Fin.prod_univ_succ, hr, hs, hcy, hrx, Function.comp_apply, Fin.succ_ne_zero,
      if_true, if_false, Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.not_lt_zero, one_mul]
    have key : (∏ j : Fin n, (x j.succ - x 0) * (y j.succ - y 0) /
          ((x 0 + y j.succ) * (x j.succ + y 0))) =
        (∏ j : Fin n, (x 0 - x j.succ)) * (∏ j : Fin n, (x 0 + y j.succ)⁻¹) *
          (∏ j : Fin n, (y 0 - y j.succ)) * ∏ j : Fin n, (x j.succ + y 0)⁻¹ := by
      rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [key]
    ring

open Real

theorem sine_det (k : ℕ) (β : Fin k → ℝ) (hβ : ∀ i, 0 < β i ∧ β i < π / 2) :
    (Matrix.of fun i j => 1 / sin (β i + β j)).det =
      (∏ i, 1 / sin (2 * β i)) * ∏ i, ∏ j,
        (if i < j then (sin (β j - β i) / sin (β i + β j)) ^ 2 else 1) := by
  have hc : ∀ i, 0 < cos (β i) := fun i =>
    cos_pos_of_mem_Ioo ⟨by linarith [hβ i, pi_pos], (hβ i).2⟩
  have hsn : ∀ i, 0 < sin (β i) := fun i =>
    sin_pos_of_pos_of_lt_pi (hβ i).1 (by linarith [(hβ i).2, pi_pos])
  set t : Fin k → ℝ := fun i => sin (β i) / cos (β i) with htdef
  have ht : ∀ i, 0 < t i := fun i => div_pos (hsn i) (hc i)
  have hM : (Matrix.of fun i j => 1 / sin (β i + β j)) =
      Matrix.of fun i j => (cos (β i))⁻¹ * ((cos (β j))⁻¹ * (t i + t j)⁻¹) := by
    ext i j
    have h1 := (hc i).ne'
    have h2 := (hc j).ne'
    simp only [of_apply, sin_add, htdef]
    field_simp
  rw [hM]
  have e2 := det_mul_column (fun i => (cos (β i))⁻¹)
    (Matrix.of fun i j => (cos (β j))⁻¹ * (t i + t j)⁻¹)
  have e3 := det_mul_row (fun j => (cos (β j))⁻¹) (Matrix.of fun i j => (t i + t j)⁻¹)
  simp only [of_apply] at e2 e3
  rw [e2, e3, cauchy_det k t t (fun i j => (add_pos (ht i) (ht j)).ne')]
  have hd : ∏ i, 1 / sin (2 * β i) =
      (∏ i, (cos (β i))⁻¹) * ((∏ i, (cos (β i))⁻¹) * ∏ i, (t i + t i)⁻¹) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h1 := (hc i).ne'
    have h2 := (hsn i).ne'
    rw [sin_two_mul]
    simp only [htdef]
    field_simp
    ring
  have hp :
      (∏ i, ∏ j, (if i < j then (sin (β j - β i) / sin (β i + β j)) ^ 2 else (1 : ℝ))) =
        ∏ i, ∏ j,
          (if i < j then (t j - t i) * (t j - t i) / ((t i + t j) * (t j + t i)) else 1) := by
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    split_ifs
    · have h1 := (hc i).ne'
      have h2 := (hc j).ne'
      simp only [htdef, sin_sub, sin_add]
      field_simp
      ring
    · rfl
  rw [hd, hp]
  ring

open OMA.S_mo_293159

theorem angle_pos (m : ℕ) (i : Fin m) : 0 < angle m i := by
  have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
  unfold angle
  positivity

theorem angle_lt (m : ℕ) (i : Fin m) : angle m i < π / 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  unfold angle
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

theorem angle_lt_angle (m : ℕ) (i j : Fin m) (h : i < j) : angle m i < angle m j := by
  have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
  have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
  unfold angle
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith [pi_pos]

theorem minor_eq_weight (m : ℕ) (s : Finset (Fin m)) :
    ((G m).submatrix (Subtype.val : s → Fin m) Subtype.val).det = weight s := by
  set e := s.orderIsoOfFin rfl
  rw [← det_submatrix_equiv_self e.toEquiv]
  have hβ : ∀ i, 0 < angle m (e i).val ∧ angle m (e i).val < π / 2 :=
    fun i => ⟨angle_pos m _, angle_lt m _⟩
  have key := sine_det s.card (fun i => angle m (e i).val) hβ
  have hmat :
      ((G m).submatrix (Subtype.val : s → Fin m) Subtype.val).submatrix e.toEquiv e.toEquiv =
        Matrix.of fun i j => 1 / sin (angle m (e i).val + angle m (e j).val) := by
    ext i j
    simp [G]
  rw [hmat, key]
  unfold weight
  congr 1
  · exact Fintype.prod_equiv e.toEquiv _ _ (fun i => rfl)
  · refine Fintype.prod_equiv e.toEquiv _ _ (fun i => ?_)
    refine Fintype.prod_equiv e.toEquiv _ _ (fun j => ?_)
    simp [e.lt_iff_lt]

theorem weight_pos (m : ℕ) (s : Finset (Fin m)) : 0 < weight s := by
  unfold weight
  apply mul_pos
  · refine prod_pos fun i _ => one_div_pos.mpr (sin_pos_of_pos_of_lt_pi ?_ ?_)
    · linarith [angle_pos m i.val]
    · linarith [angle_lt m i.val]
  · refine prod_pos fun i _ => prod_pos fun j _ => ?_
    split_ifs with hij
    · have hlt : angle m i.val < angle m j.val := angle_lt_angle m _ _ hij
      apply pow_pos
      apply div_pos
      · exact sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [angle_pos m i.val, angle_lt m j.val])
      · exact sin_pos_of_pos_of_lt_pi (by linarith [angle_pos m i.val, angle_pos m j.val])
          (by linarith [angle_lt m i.val, angle_lt m j.val])
    · exact one_pos

theorem G_isHermitian (m : ℕ) : (G m).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp [G, add_comm]

theorem esymm_eq (m j : ℕ) :
    ∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ l ∈ t, (G_isHermitian m).eigenvalues l =
      ∑ s ∈ (univ : Finset (Fin m)).powersetCard j, weight s := by
  by_cases hj : j ≤ m
  · have h1 := charpoly_coeff_eq_sum_minors (G m) j (by simpa using hj)
    rw [(G_isHermitian m).charpoly_eq] at h1
    simp only [RCLike.ofReal_real_eq_id, id, Fintype.card_fin] at h1
    have h3 := Finset.prod_X_add_C_coeff (univ : Finset (Fin m))
      (fun i => -(G_isHermitian m).eigenvalues i) (k := m - j) (by simp)
    have hprod : (∏ i, (Polynomial.X - Polynomial.C ((G_isHermitian m).eigenvalues i))) =
        ∏ i ∈ univ, (Polynomial.X + Polynomial.C (-(G_isHermitian m).eigenvalues i)) := by
      refine prod_congr rfl fun i _ => ?_
      rw [map_neg, sub_eq_add_neg]
    have h4 :
        ∑ t ∈ (univ : Finset (Fin m)).powersetCard j,
          ∏ i ∈ t, -(G_isHermitian m).eigenvalues i =
        (-1) ^ j * ∑ t ∈ (univ : Finset (Fin m)).powersetCard j,
          ∏ i ∈ t, (G_isHermitian m).eigenvalues i := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [prod_neg, (mem_powersetCard.mp ht).2]
    rw [card_univ, Fintype.card_fin, Nat.sub_sub_self hj, h4, ← hprod, h1] at h3
    have hne : ((-1 : ℝ)) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← mul_left_cancel₀ hne h3]
    exact sum_congr rfl fun s _ => minor_eq_weight m s
  · have he : (univ : Finset (Fin m)).powersetCard j = ∅ :=
      powersetCard_eq_empty.mpr (by simpa using not_le.mp hj)
    simp [he]

theorem sum_E_pos (m : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    0 < ∑ j ∈ range (m + 1),
      τ ^ j * ∑ s ∈ (univ : Finset (Fin m)).powersetCard j, weight s := by
  have h0 : 0 < τ ^ 0 * ∑ s ∈ (univ : Finset (Fin m)).powersetCard 0, weight s := by
    rw [pow_zero, one_mul]
    exact sum_pos (fun s _ => weight_pos m s) (powersetCard_nonempty.mpr (Nat.zero_le _))
  refine lt_of_lt_of_le h0 (single_le_sum
    (f := fun j => τ ^ j * ∑ s ∈ (univ : Finset (Fin m)).powersetCard j, weight s)
    (fun j _ => mul_nonneg (pow_nonneg hτ j) (sum_nonneg fun s _ => (weight_pos m s).le))
    (mem_range.mpr (Nat.succ_pos m)))

theorem prod_one_add_eq (m : ℕ) (τ : ℝ) :
    ∏ l, (1 + τ * (G_isHermitian m).eigenvalues l) =
      ∑ j ∈ range (m + 1),
        τ ^ j * ∑ s ∈ (univ : Finset (Fin m)).powersetCard j, weight s := by
  rw [prod_one_add, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (m + 1))
    (fun t _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ t)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← powersetCard_eq_filter, ← esymm_eq m j, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2]

theorem det_eq_weight (m : ℕ) :
    ∏ l, (G_isHermitian m).eigenvalues l = weight (univ : Finset (Fin m)) := by
  have h := esymm_eq m m
  have hs : (univ : Finset (Fin m)).powersetCard m = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin m))
  rw [hs, sum_singleton, sum_singleton] at h
  exact h

theorem eig_pos (m : ℕ) (i : Fin m) : 0 < (G_isHermitian m).eigenvalues i := by
  by_contra hneg'
  have hneg := not_lt.mp hneg'
  rcases hneg.lt_or_eq with hlt | heq
  · have hz :
        ∏ l, (1 + (-((G_isHermitian m).eigenvalues i)⁻¹) * (G_isHermitian m).eigenvalues l) =
          0 :=
      prod_eq_zero (mem_univ i) (by rw [neg_mul, inv_mul_cancel₀ hlt.ne, add_neg_cancel])
    rw [prod_one_add_eq] at hz
    exact (sum_E_pos m _ (neg_nonneg.mpr (inv_nonpos.mpr hneg))).ne' hz
  · have hz : ∏ l, (G_isHermitian m).eigenvalues l = 0 := prod_eq_zero (mem_univ i) heq
    rw [det_eq_weight] at hz
    exact (weight_pos m univ).ne' hz

theorem trace_hcfc {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i, f (hA.eigenvalues i) := by
  rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc]
  simp [trace_diagonal]

theorem trace_pow_succ (m k : ℕ) :
    ((G m) ^ (k + 1)).trace = ∑ i, (G_isHermitian m).eigenvalues i ^ (k + 1) := by
  have hA := G_isHermitian m
  rw [← cfc_pow_id (R := ℝ) (G m) (k + 1) hA.isSelfAdjoint, hA.cfc_eq, trace_hcfc]

theorem coeff_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ) (j : ℕ) :
    PowerSeries.coeff j (∏ l ∈ s, (1 + PowerSeries.C (a l) * PowerSeries.X)) =
      ∑ t ∈ s.powersetCard j, ∏ l ∈ t, a l := by
  classical
  rw [prod_one_add]
  have h : ∀ t : Finset ι, ∏ l ∈ t, (PowerSeries.C (a l) * PowerSeries.X : PowerSeries ℝ) =
      PowerSeries.C (∏ l ∈ t, a l) * PowerSeries.X ^ t.card := by
    intro t
    rw [prod_mul_distrib, prod_const, map_prod]
  simp_rw [h, map_sum, PowerSeries.coeff_C_mul_X_pow]
  rw [powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t.card = j
  · simp [ht]
  · simp [ht, Ne.symm ht]

theorem derivative_prod_eq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → PowerSeries ℝ)
    (h : ∀ l, PowerSeries.derivative ℝ (f l) = g l * f l) :
    PowerSeries.derivative ℝ (∏ l ∈ s, f l) = (∑ l ∈ s, g l) * ∏ l ∈ s, f l := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, h a]
    ring

theorem geom_factor (c : ℝ) :
    PowerSeries.derivative ℝ (1 + PowerSeries.C (-c) * PowerSeries.X) =
      (PowerSeries.mk fun k => -(c ^ (k + 1))) * (1 + PowerSeries.C (-c) * PowerSeries.X) := by
  have hd :
      PowerSeries.derivative ℝ (1 + PowerSeries.C (-c) * PowerSeries.X) = PowerSeries.C (-c) := by
    simp
  rw [hd, mul_add, mul_one, ← mul_assoc]
  ext n
  rcases n with _ | n
  · simp
  · rw [map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_C]
    simp [pow_succ]

theorem Q_eq_prod (m : ℕ) :
    Q m = ∏ l, (1 + PowerSeries.C (-(G_isHermitian m).eigenvalues l) * PowerSeries.X) := by
  ext j
  rw [coeff_prod_one_add, Q, PowerSeries.coeff_mk, ← esymm_eq m j, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_neg, (mem_powersetCard.mp ht).2]

theorem trace_series (m k : ℕ) :
    -PowerSeries.coeff k (PowerSeries.derivative ℝ (Q m) * (Q m)⁻¹) =
      ∑ i, (G_isHermitian m).eigenvalues i ^ (k + 1) := by
  have hd : PowerSeries.derivative ℝ (Q m) =
      (∑ l, PowerSeries.mk fun k => -((G_isHermitian m).eigenvalues l ^ (k + 1))) * Q m := by
    rw [Q_eq_prod]
    exact derivative_prod_eq _ _ _ (fun l => geom_factor _)
  have hc : PowerSeries.constantCoeff (Q m) ≠ 0 := by
    rw [Q_eq_prod, map_prod]
    simp
  rw [hd, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one, map_sum]
  simp

open scoped Matrix.Norms.L2Operator in
theorem log_trace (m : ℕ) :
    (CFC.log (G m)).trace = Real.log (weight (univ : Finset (Fin m))) := by
  have hA := G_isHermitian m
  rw [CFC.log, hA.cfc_eq, trace_hcfc, ← Real.log_prod (fun i _ => (eig_pos m i).ne'),
    det_eq_weight]

end OMA.P_mo_293159

open OMA.P_mo_293159 in
theorem OMA.solution : type_of% @OMA.S_mo_293159.main := by
  intro m _
  refine ⟨(G_isHermitian m).posDef_iff_eigenvalues_pos.mpr (eig_pos m), by simp, fun k => ?_,
    log_trace m⟩
  rw [trace_pow_succ, trace_series]
