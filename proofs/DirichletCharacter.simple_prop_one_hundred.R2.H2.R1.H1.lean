import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `DirichletCharacter.simple_prop_one_hundred.R2.H2.R1.H1`

We prove:
1. Every Dirichlet character modulo `2` equals `1`, hence has conductor `1 ≠ 2` and cannot be
   primitive.
2. For modulus `1`, `χ.LFunction = riemannZeta` by `DirichletCharacter.LFunction_modOne_eq`.
3. For any primitive Dirichlet character `χ` of modulus `M ≥ 3`, `χ ≠ 1` (since `conductor 1 = 1
   < 3 ≤ M = conductor χ`), and therefore `χ.LFunction` is entire by
   `DirichletCharacter.differentiable_LFunction`.
-/

private lemma dirichlet_mod_two_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  apply MulChar.ext
  intro a
  have hne : (a : ZMod 2) ≠ 0 := by
    intro h0
    have h1 := a.mul_inv
    rw [h0, zero_mul] at h1
    exact (by decide : (0 : ZMod 2) ≠ 1) h1
  have hval_lt : (a : ZMod 2).val < 2 := ZMod.val_lt _
  have hval_ne0 : (a : ZMod 2).val ≠ 0 := by
    intro hv0
    apply hne
    rw [← ZMod.natCast_zmod_val (a : ZMod 2), hv0]
    rfl
  have hval1 : (a : ZMod 2).val = 1 := by omega
  have ha1 : (a : ZMod 2) = 1 := by
    rw [← ZMod.natCast_zmod_val (a : ZMod 2), hval1]
    rfl
  rw [ha1, map_one, map_one]

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro χ hχ
    have h1 : χ = 1 := dirichlet_mod_two_eq_one χ
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hχ
    omega
  · intro χ
    exact DirichletCharacter.LFunction_modOne_eq
  · intro M _ hM3 χ hχ
    have hne1 : χ ≠ 1 := by
      intro h1
      rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hχ
      omega
    exact ⟨hne1, DirichletCharacter.differentiable_LFunction hne1⟩
