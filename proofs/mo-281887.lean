import OMAStatements.S_mo_281887
import Mathlib
open OMA.S_mo_281887
theorem OMA.solution : type_of% @OMA.S_mo_281887.main := by
  intro R _ _ _ _ f hf u
  have hir : IsUnit f ∨ Irreducible f := by
    by_cases h : IsUnit f
    · exact Or.inl h
    right
    refine ⟨h, ?_⟩
    intro a b hab
    by_contra! hn
    apply hf.resolve_left h
    rw [hab, pow_two]
    exact Ideal.mul_mem_mul hn.1 hn.2
  have hr : red f = Ideal.span {f} := by
    rcases hir with h|h
    · simp [red, Ideal.span_singleton_eq_top.mpr h]
    · exact Ideal.radical_eq_iff.mpr (Ideal.isPrime_span_singleton_of_prime h.prime).isRadical
  have hn : f ≠ 0 := hir.elim IsUnit.ne_zero Irreducible.ne_zero
  let L : R →ₗ[R] red f :=
    { toFun := fun x => ⟨x * u * f, by rw [hr]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f))⟩
      map_add' := by intro x y; ext; simp [add_mul]
      map_smul' := by intro x y; ext; simp [mul_assoc] }
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro a b h
    have he : a * u * f = b * u * f := congrArg Subtype.val h
    exact mul_right_cancel₀ u.ne_zero (mul_right_cancel₀ hn he)
  · rintro ⟨y,hy⟩
    rw [hr, Ideal.mem_span_singleton] at hy
    obtain ⟨c,hc⟩ := hy
    refine ⟨c * ↑u⁻¹, Subtype.ext ?_⟩
    change c * ↑u⁻¹ * ↑u * f = y
    rw [hc, mul_assoc c, Units.inv_mul, mul_one, mul_comm]
