import OMAStatements.S_wp_advances_in_mathematics

namespace OMA.Helper
open OMA.S_wp_advances_in_mathematics

lemma not_regular (I : Type) (D : Ultrafilter I) : ¬ IsRegularUltrafilter I D := by
  rintro ⟨J, hJ, X, hXD, hX⟩
  have hne : ∀ j, (X j).Nonempty := fun j => Ultrafilter.nonempty_of_mem (hXD j)
  rcases finite_or_infinite I with hI | hI
  · obtain ⟨i, rfl⟩ := Ultrafilter.eq_pure_of_finite D
    have hc : Cardinal.mk {j // i ∈ X j} = Cardinal.mk J :=
      Cardinal.mk_congr (Equiv.subtypeUnivEquiv (fun j => hXD j))
    have := hX i
    rw [hc, hJ] at this
    exact lt_irrefl _ this
  · have h1 : Cardinal.mk J ≤ Cardinal.mk (Σ i : I, {j // i ∈ X j}) := by
      refine Cardinal.mk_le_of_injective (f := fun j => ⟨(hne j).some, j, (hne j).some_mem⟩) ?_
      intro a b h
      exact congrArg (fun s : (Σ i : I, {j // i ∈ X j}) => s.2.1) h
    rw [Cardinal.mk_sigma] at h1
    have h2 : Cardinal.sum (fun i => Cardinal.mk {j // i ∈ X j}) ≤
        Cardinal.sum (fun _ : I => Cardinal.mk I) :=
      Cardinal.sum_le_sum _ _ (fun i => Order.lt_succ_iff.mp (hX i))
    rw [Cardinal.sum_const] at h2
    simp only [Cardinal.lift_id] at h2
    rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk I)] at h2
    have := h1.trans h2
    rw [hJ] at this
    exact absurd this (not_le.mpr (Order.lt_succ (Cardinal.mk I)))

end OMA.Helper

open OMA.S_wp_advances_in_mathematics in
theorem OMA.solution : type_of% @OMA.S_wp_advances_in_mathematics.main := by
  intro L
  refine ⟨fun _ _ _ _ => Or.inl (fun I D h => absurd h (OMA.Helper.not_regular I D)), ?_⟩
  rintro ⟨f, -, hf⟩
  exact (hf 0).2 (fun I D h => absurd h (OMA.Helper.not_regular I D))
