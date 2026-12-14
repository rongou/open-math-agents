import OMAReductions.R_mo_388758_R1
import Mathlib

-- Step mo-388758.R1.H4


open OMA.S_mo_388758 (IsUniformRegular probL2Norm adjOp)

namespace OMA.H4sol

theorem incidence {V A : Type} [Fintype V] [DecidableEq V] [AddCommMonoid A]
    (E : Finset (Finset V)) (w : Finset V → V → A) :
    (∑ v, ∑ e ∈ E.filter (fun e => v ∈ e), w e v) = ∑ e ∈ E, ∑ v ∈ e, w e v := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem pair_swap {V : Type} [DecidableEq V] (s : Finset V) (w : V → V → ℂ) :
    (∑ u ∈ s, ∑ v ∈ s.erase u, w u v) = ∑ v ∈ s, ∑ u ∈ s.erase v, w u v := by
  simp_rw [← Finset.filter_ne', Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u = v
  · subst u; simp
  · simp [h, Ne.symm h]

theorem pairing {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (f g : V → ℂ) :
    (∑ u, f u * adjOp E g u) = ∑ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, f u * g v := by
  simp only [adjOp, Finset.mul_sum]
  exact incidence E _

theorem row {V : Type} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    {k d : ℕ} (h : IsUniformRegular E k d) (a : ℂ) (u : V) :
    adjOp E (fun _ => a) u = ((k - 1 : ℕ) : ℂ) * (d : ℂ) * a := by
  unfold adjOp
  calc
    _ = ∑ _e ∈ E.filter (fun e => u ∈ e), ((k - 1 : ℕ) : ℂ) * a := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
        h.1 e (Finset.mem_filter.mp he).1, nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_const, h.2, nsmul_eq_mul]; ring

theorem col {V : Type} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    {k d : ℕ} (h : IsUniformRegular E k d) (f : V → ℂ) :
    (∑ u, adjOp E f u) = ((k - 1 : ℕ) : ℂ) * (d : ℂ) * ∑ u, f u := by
  calc
    _ = ∑ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, f v := by unfold adjOp; exact incidence E _
    _ = ∑ e ∈ E, ∑ v ∈ e, ∑ _u ∈ e.erase v, f v := by
      exact Finset.sum_congr rfl (fun e _ => pair_swap e (fun _ v => f v))
    _ = ∑ u, f u * adjOp E (fun _ => 1) u := by
      rw [pairing]; simp
    _ = _ := by simp_rw [row h]; simp only [mul_one, mul_comm (_ : ℂ) (((k - 1 : ℕ) : ℂ) * d), ← Finset.mul_sum]

theorem adj_sub {V : Type} [DecidableEq V] (E : Finset (Finset V)) (b : V → ℂ) (c : ℂ) (u : V) :
    adjOp E (fun v => b v - c) u = adjOp E b u - adjOp E (fun _ => c) u := by
  unfold adjOp
  simp only [Finset.sum_sub_distrib]

theorem ind_sum {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    (∑ v, (if v ∈ S then (1:ℂ) else 0)) = (S.card : ℂ) := by
  rw [Finset.sum_boole]; simp

theorem norm_part {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (hn : 0 < Fintype.card V) :
    (∑ v, ‖(if v ∈ S then (1:ℂ) else 0) - ((((S.card : ℝ) / (Fintype.card V : ℝ)) : ℝ) : ℂ)‖ ^ 2)
      = (S.card : ℝ) * (1 - S.card / (Fintype.card V : ℝ)) := by
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  have h1 : ∀ v, ‖(if v ∈ S then (1:ℂ) else 0) - ((((S.card : ℝ) / (Fintype.card V : ℝ)) : ℝ) : ℂ)‖ ^ 2
      = (if v ∈ S then (1:ℝ) else 0) * (1 - 2 * (S.card / (Fintype.card V : ℝ)))
        + (S.card / (Fintype.card V : ℝ)) ^ 2 := by
    intro v
    split_ifs
    · rw [show (1:ℂ) - ((((S.card : ℝ) / (Fintype.card V : ℝ)) : ℝ) : ℂ)
          = ((1 - (S.card : ℝ) / (Fintype.card V : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    · rw [show (0:ℂ) - ((((S.card : ℝ) / (Fintype.card V : ℝ)) : ℝ) : ℂ)
          = ((- ((S.card : ℝ) / (Fintype.card V : ℝ)) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_const]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, Finset.card_univ]
  field_simp
  ring

theorem sum_center {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (hn : 0 < Fintype.card V) :
    (∑ v, ((if v ∈ S then (1:ℂ) else 0) - ((((S.card : ℝ) / (Fintype.card V : ℝ)) : ℝ) : ℂ))) = 0 := by
  have hn' : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, ind_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem x_count {V : Type} [DecidableEq V] (E : Finset (Finset V)) (S T : Finset V) :
    (∑ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, (if u ∈ S then (1:ℂ) else 0) * (if v ∈ T then (1:ℂ) else 0))
      = (((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℝ) : ℂ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs
  · simp only [one_mul]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  · simp

theorem sqrt_part (N A B : ℝ) (hN : 0 < N) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    N * Real.sqrt (A / N) * Real.sqrt (B / N) = Real.sqrt (A * B) := by
  rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hA hN.le)]
  conv_lhs => rw [← Real.sqrt_sq hN.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  rw [Real.sq_sqrt (sq_nonneg _)]
  ring

end OMA.H4sol

open OMA.S_mo_388758 (IsUniformRegular probL2Norm adjOp) in
theorem OMA.solution : OMA.R_mo_388758_R1.H4 := by
  intro V _ _ hn k d E h S T n r f g
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  have hnc : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.H4sol.sum_center T hn
  · show (Fintype.card V : ℝ) * probL2Norm f * probL2Norm g = _
    unfold probL2Norm
    simp only [f, g, n]
    rw [OMA.H4sol.norm_part S hn, OMA.H4sol.norm_part T hn]
    have hS : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast S.card_le_univ
    have hT : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast T.card_le_univ
    have hA : 0 ≤ (S.card : ℝ) * (1 - S.card / (Fintype.card V : ℝ)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one₀ hn').2 hS))
    have hB : 0 ≤ (T.card : ℝ) * (1 - T.card / (Fintype.card V : ℝ)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one₀ hn').2 hT))
    rw [OMA.H4sol.sqrt_part _ _ _ hn' hA hB]
    congr 1
    ring
  · have hfz : (∑ v, f v) = 0 := OMA.H4sol.sum_center S hn
    have hg : ∀ u, adjOp E g u = adjOp E (fun v => if v ∈ T then (1:ℂ) else 0) u
        - ((k - 1 : ℕ) : ℂ) * (d : ℂ) * ((((T.card : ℝ) / n) : ℝ) : ℂ) := by
      intro u
      rw [show g = fun v => (if v ∈ T then (1:ℂ) else 0) - ((((T.card : ℝ) / n) : ℝ) : ℂ) from rfl,
        OMA.H4sol.adj_sub, OMA.H4sol.row h]
    simp_rw [hg, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hfz, zero_mul, sub_zero]
    simp only [f, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, OMA.H4sol.col h, OMA.H4sol.ind_sum, OMA.H4sol.pairing, OMA.H4sol.x_count]
    simp only [r, n]
    push_cast
    field_simp
