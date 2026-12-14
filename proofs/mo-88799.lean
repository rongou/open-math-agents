import OMAStatements.S_mo_88799

open OMA.S_mo_88799

open MeasureTheory

namespace OMA.P_mo_88799

lemma expand (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) (h : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (x : ℝ × ℝ) :
    h x = ∑ i : Fin 3, b.coord i x * h (b i) := by
  conv_lhs => rw [← b.affineCombination_coord_eq_self x]
  rw [Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x),
    Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
  simp [smul_eq_mul]

lemma integ (P : Set (ℝ × ℝ)) (hP : IsCompact P) (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ))
    (i j : Fin 3) : IntegrableOn (fun x => b.coord i x * b.coord j x) P := by
  have hi : Continuous (b.coord i) := AffineMap.continuous_of_finiteDimensional _
  have hj : Continuous (b.coord j) := AffineMap.continuous_of_finiteDimensional _
  exact (hi.mul hj).continuousOn.integrableOn_compact hP

end OMA.P_mo_88799

theorem OMA.solution : type_of% @OMA.S_mo_88799.main := by
  intro P hP b f g
  have key : ∀ x, f x * g x = ∑ i : Fin 3, ∑ j : Fin 3,
      (f (b i) * g (b j)) * (b.coord i x * b.coord j x) := by
    intro x
    rw [OMA.P_mo_88799.expand b f x, OMA.P_mo_88799.expand b g x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  simp_rw [key]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      exact integral_const_mul _ _
    · intro j _
      exact (OMA.P_mo_88799.integ P hP b i j).const_mul _
  · intro i _
    exact integrable_finset_sum _ (fun j _ => (OMA.P_mo_88799.integ P hP b i j).const_mul _)
