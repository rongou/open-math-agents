import OMAReductions.R_mo_3307_R1

/-!
# Proof of the Periodic Empty-Strip Lemma (H1 of MO 3307 R1)

We prove `OMA.R_mo_3307_R1.H1`: if `S ⊆ ℝ²` has uniform density `1` (in particular, `S ∩ ball 0 r`
is finite for all sufficiently large `r`) and is invariant under translation by a nonzero vector `v`,
then `S` is disjoint from a closed strip of positive width parallel to `v`.

-- Credit: @bigdegenenergy
-/

namespace OMA.P_mo_3307_R1_H1

open Metric

private lemma mem_periodic_int_smul
    {S : Set (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)}
    (hper : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ S ↔ x + v ∈ S)
    (x : EuclideanSpace ℝ (Fin 2)) (m : ℤ) :
    x ∈ S ↔ x + (m : ℝ) • v ∈ S := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [ih]
    push_cast
    rw [add_smul, one_smul, ← add_assoc]
    exact hper _
  | pred i ih =>
    rw [ih]
    push_cast
    rw [sub_smul, one_smul]
    have hback : x + (-(i : ℝ) • v - v) + v ∈ S ↔ x + (-(i : ℝ) • v - v) ∈ S :=
      (hper (x + (-(i : ℝ) • v - v))).symm
    have heq : x + (-(i : ℝ) • v - v) + v = x + -(i : ℝ) • v := by abel
    rwa [heq] at hback

private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma fin2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

theorem solution_aux : OMA.R_mo_3307_R1.H1 := by
  intro S hdens ⟨v, hv_ne, hv_per⟩
  obtain ⟨R, hR⟩ := hdens 1 one_pos
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [fin2_norm_sq, fin2_norm_sq]
      simp [w]
      ring
    nlinarith [norm_nonneg w, norm_nonneg v]
  let u : EuclideanSpace ℝ (Fin 2) := (‖v‖⁻¹) • w
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), hw_norm,
      inv_mul_cancel₀ (ne_of_gt hv_pos)]
  have hvw_inner : inner ℝ v w = 0 := by
    rw [fin2_inner]
    simp [w]
    ring
  have hvu_inner : inner ℝ v u = 0 := by
    rw [real_inner_smul_right, hvw_inner, mul_zero]
  let r : ℝ := max R (‖v‖ + 2)
  have hfin : (S ∩ ball 0 r).Finite := (hR 0 r (le_max_left _ _)).1
  let T : Set ℝ := (fun y => inner ℝ y u) '' (S ∩ ball 0 r)
  have hT_fin : T.Finite := hfin.image _
  have hIoo_inf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  have hdiff_ne : (Set.Ioo (0 : ℝ) 1 \ T).Nonempty := (hIoo_inf.sdiff hT_fin).nonempty
  obtain ⟨c, hc_Ioo, hc_not_T⟩ := hdiff_ne
  have hdiff_open : IsOpen (Set.Ioo (0 : ℝ) 1 \ T) :=
    isOpen_Ioo.sdiff hT_fin.isClosed
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hdiff_open c ⟨hc_Ioo, hc_not_T⟩
  refine ⟨u, hu_norm, c, η / 2, half_pos hη_pos, ?_⟩
  rw [Set.disjoint_left]
  intro y hy_strip hy_S
  simp only [Set.mem_ofPred, Set.mem_Icc] at hy_strip
  have hy_ball_η : inner ℝ y u ∈ Metric.ball c η := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨hy_Ioo, hy_not_T⟩ := hη_sub hy_ball_η
  let t : ℝ := inner ℝ y v / ‖v‖ ^ 2
  let k : ℤ := ⌊t⌋
  let y' : EuclideanSpace ℝ (Fin 2) := y + ((-k : ℤ) : ℝ) • v
  have hy'_S : y' ∈ S := (mem_periodic_int_smul hv_per y (-k)).mp hy_S
  have hy'_inner_u : inner ℝ y' u = inner ℝ y u := by
    simp only [y', inner_add_left, real_inner_smul_left, hvu_inner, mul_zero, add_zero]
  have hy_decomp : y = t • v + (inner ℝ y u) • u := by
    ext i
    fin_cases i
    · have hu0 : u 0 = -v 1 / ‖v‖ := by simp [u, w, div_eq_inv_mul]
      have hu1 : u 1 = v 0 / ‖v‖ := by simp [u, w, div_eq_inv_mul]
      have hinner_v : inner ℝ y v = y 0 * v 0 + y 1 * v 1 := fin2_inner y v
      have hinner_u : inner ℝ y u = (y 0 * (-v 1) + y 1 * v 0) / ‖v‖ := by
        rw [fin2_inner, hu0, hu1]
        ring
      have hnv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fin2_norm_sq v
      change y 0 = t * v 0 + inner ℝ y u * u 0
      rw [show t = (y 0 * v 0 + y 1 * v 1) / (v 0 ^ 2 + v 1 ^ 2) by simp [t, hinner_v, hnv]]
      rw [hinner_u, hu0]
      have hnv_ne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by rw [← hnv]; exact ne_of_gt hv_sq_pos
      have hv_ne' : ‖v‖ ≠ 0 := ne_of_gt hv_pos
      field_simp
      rw [hnv]
      ring
    · have hu0 : u 0 = -v 1 / ‖v‖ := by simp [u, w, div_eq_inv_mul]
      have hu1 : u 1 = v 0 / ‖v‖ := by simp [u, w, div_eq_inv_mul]
      have hinner_v : inner ℝ y v = y 0 * v 0 + y 1 * v 1 := fin2_inner y v
      have hinner_u : inner ℝ y u = (y 0 * (-v 1) + y 1 * v 0) / ‖v‖ := by
        rw [fin2_inner, hu0, hu1]
        ring
      have hnv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fin2_norm_sq v
      change y 1 = t * v 1 + inner ℝ y u * u 1
      rw [show t = (y 0 * v 0 + y 1 * v 1) / (v 0 ^ 2 + v 1 ^ 2) by simp [t, hinner_v, hnv]]
      rw [hinner_u, hu1]
      have hnv_ne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by rw [← hnv]; exact ne_of_gt hv_sq_pos
      have hv_ne' : ‖v‖ ≠ 0 := ne_of_gt hv_pos
      field_simp
      rw [hnv]
      ring
  have hy'_eq : y' = (t - (k : ℝ)) • v + (inner ℝ y u) • u := by
    simp only [y', Int.cast_neg, neg_smul]
    calc
      y + -((k : ℝ) • v) = t • v + (inner ℝ y u) • u + -((k : ℝ) • v) := by
        conv_lhs => rw [hy_decomp]
      _ = (t - (k : ℝ)) • v + (inner ℝ y u) • u := by
        rw [sub_smul]
        abel
  have htk_nonneg : 0 ≤ t - (k : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have htk_lt_one : t - (k : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  have hy'_norm_lt : ‖y'‖ < r := by
    have h1 : ‖(t - (k : ℝ)) • v‖ < ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg htk_nonneg]
      exact mul_lt_of_lt_one_left hv_pos htk_lt_one
    have h2 : ‖(inner ℝ y u) • u‖ < 1 := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hy_Ioo.1.le]
      exact hy_Ioo.2
    calc
      ‖y'‖ = ‖(t - (k : ℝ)) • v + (inner ℝ y u) • u‖ := by rw [hy'_eq]
      _ ≤ ‖(t - (k : ℝ)) • v‖ + ‖(inner ℝ y u) • u‖ := norm_add_le _ _
      _ < ‖v‖ + 1 := add_lt_add h1 h2
      _ < ‖v‖ + 2 := by linarith
      _ ≤ r := le_max_right _ _
  have hy'_ball : y' ∈ ball 0 r := by
    rwa [mem_ball_zero_iff]
  exact hy_not_T ⟨y', ⟨hy'_S, hy'_ball⟩, hy'_inner_u⟩

end OMA.P_mo_3307_R1_H1

theorem OMA.solution : OMA.R_mo_3307_R1.H1 := OMA.P_mo_3307_R1_H1.solution_aux
