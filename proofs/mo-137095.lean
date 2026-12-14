import OMAStatements.S_mo_137095
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_137095.main := by
  intro N w hN hw hpos hrad hmax h0 heq hmem
  have hz : ∀ f ∈ Submodule.span ℝ (Set.range (fun i : Fin N => OMA.S_mo_137095.coordinateDeriv i w)),
      f 0 = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩
      unfold OMA.S_mo_137095.coordinateDeriv
      have : IsLocalMax (fun t : ℝ => w (0 + t • Pi.single i (1 : ℝ))) 0 := by
        refine Filter.Eventually.of_forall (fun t => ?_)
        simp only [zero_add, zero_smul]
        simpa using hmax _
      exact this.deriv_eq_zero
    · rfl
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  have h1 := hz _ hmem
  unfold OMA.S_mo_137095.dilationMode OMA.S_mo_137095.dilated at h1
  simp only [smul_zero, h0, mul_one] at h1
  have hd : HasDerivAt (fun s : ℝ => Real.rpow s (((N : ℝ) - 2) / 2)) ((((N : ℝ) - 2) / 2) * (1:ℝ) ^ ((((N : ℝ) - 2) / 2) - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [hd.deriv] at h1
  have : (3:ℝ) ≤ N := by exact_mod_cast hN
  simp at h1
  linarith