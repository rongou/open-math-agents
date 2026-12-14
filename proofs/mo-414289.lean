import OMAStatements.S_mo_414289
import Mathlib

open OMA.S_mo_414289

theorem OMA.ratAlgHom_eq (f g : ℚ →ₐ[ℚ] ℚ) : f = g := by
  ext

theorem OMA.c3AlgHom_eq (f g : MonoidAlgebra ℚ (Multiplicative (ZMod 3)) →ₐ[ℚ] ℚ) : f = g := by
  have key : ∀ (h : MonoidAlgebra ℚ (Multiplicative (ZMod 3)) →ₐ[ℚ] ℚ)
      (x : Multiplicative (ZMod 3)), h (MonoidAlgebra.single x 1) = 1 := by
    intro h x
    have h3 : (MonoidAlgebra.single x (1:ℚ))^3 = 1 := by
      rw [MonoidAlgebra.single_pow]
      have : x ^ 3 = 1 := by
        have := pow_card_eq_one (G := Multiplicative (ZMod 3)) (x := x)
        simpa using this
      simp [this, MonoidAlgebra.one_def]
    have : (h (MonoidAlgebra.single x 1))^3 = 1 := by rw [← map_pow, h3, map_one]
    set y := h (MonoidAlgebra.single x 1)
    nlinarith [sq_nonneg (y - 1), sq_nonneg (y+1), sq_nonneg y]
  apply MonoidAlgebra.algHom_ext
  all_goals first
    | exact OMA.ratAlgHom_eq _ _
    | (intro x; rw [key f x, key g x])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414289.main) := by
  intro h
  have e : Pts (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) ≃* Pts ℚ :=
    { toFun := fun _ => (Bialgebra.counitAlgHom ℚ ℚ : ℚ →ₐ[ℚ] ℚ)
      invFun := fun _ => (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :
        MonoidAlgebra ℚ (Multiplicative (ZMod 3)) →ₐ[ℚ] ℚ)
      left_inv := fun x => OMA.c3AlgHom_eq _ _
      right_inv := fun x => OMA.ratAlgHom_eq _ _
      map_mul' := fun x y => OMA.ratAlgHom_eq _ _ }
  obtain ⟨b⟩ := h (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) ℚ ⟨e⟩
  have h1 : Module.finrank ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) = 3 := by
    rw [(MonoidAlgebra.coeffLinearEquiv ℚ).finrank_eq, Module.finrank_finsupp_self]
    rfl
  have h2 := (b.toLinearEquiv).finrank_eq
  rw [h1, Module.finrank_self] at h2
  omega
