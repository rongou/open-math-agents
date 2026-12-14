import OMAStatements.S_mo_219705

open OMA.S_mo_219705

namespace OMA.P_mo_219705
open MeasureTheory

lemma term (a c : ℝ) (hc1 : 1 ≤ c) :
    Integrable (fun t : ℝ => (if c ≤ t then a else 0) * t ^ (-2 : ℝ))
      (volume.restrict (Set.Ici 1)) ∧
    ∫ t : ℝ in Set.Ici 1, (if c ≤ t then a else 0) * t ^ (-2 : ℝ) = a * c⁻¹ := by
  have hfun : (fun t : ℝ => (if c ≤ t then a else 0) * t ^ (-2 : ℝ))
      = Set.indicator (Set.Ici c) (fun t => a * t ^ (-2 : ℝ)) := by
    funext t
    simp only [Set.indicator, Set.mem_Ici]
    split_ifs <;> simp
  have hint1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  rw [hfun]
  refine ⟨(hint1.const_mul a).indicator measurableSet_Ici, ?_⟩
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.Ici_inter_Ici, sup_eq_left.mpr hc1, integral_const_mul, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
  norm_num [Real.rpow_neg_one]

end OMA.P_mo_219705

theorem OMA.solution : type_of% @OMA.S_mo_219705.main := by
  intro P hP
  have hc1 : ∀ S ∈ P.powerset, (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    intro S hS
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hP p (Finset.mem_powerset.mp hS hp)).ne_zero)
  rw [MeasureTheory.integral_finsetSum _
    (fun S hS => (OMA.P_mo_219705.term ((-1 : ℝ) ^ S.card) _ (hc1 S hS)).1)]
  rw [Finset.sum_congr rfl
    (fun S hS => (OMA.P_mo_219705.term ((-1 : ℝ) ^ S.card) _ (hc1 S hS)).2)]
  rw [show ∏ p ∈ P, (1 - (p : ℝ)⁻¹) = ∏ p ∈ P, ((-1) * (p : ℝ)⁻¹ + 1) from
    Finset.prod_congr rfl (fun _ _ => by ring), Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_inv_distrib, Nat.cast_prod]
