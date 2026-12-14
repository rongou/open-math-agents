import OMAStatements.S_mo_446042
import Mathlib

open OMA.S_mo_446042 in
theorem OMA.solution : type_of% @OMA.S_mo_446042.main := by
  intro G _ _ α _
  have hn : 0 < Fintype.card G := Fintype.card_pos
  have hS : ∀ g, {z : ℂˣ | z ^ Fintype.card G = ∏ h, α g h}.Finite := by
    intro g
    refine Set.Finite.of_finite_image (f := (Units.val : ℂˣ → ℂ)) ?_ (Units.val_injective.injOn)
    apply (Polynomial.nthRoots (Fintype.card G) ((∏ h, α g h : ℂˣ) : ℂ)).toFinset.finite_toSet.subset
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_setOf_eq] at hz
    simp [Polynomial.mem_nthRoots hn, ← Units.val_pow_eq_pow_val, hz]
  refine ⟨(Set.Finite.pi (t := fun g => {z : ℂˣ | z ^ Fintype.card G = ∏ h, α g h}) hS).subset
    (fun b hb g _ => hb g), ⟨fun ⟨b, hb⟩ => ⟨b, ?_, hb⟩, fun ⟨b, _, hb⟩ => ⟨b, hb⟩⟩⟩
  intro g
  simp only [hb]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [show ∏ h, b (g * h) = ∏ h, b h from Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)]
  simp
