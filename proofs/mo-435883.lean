import OMAStatements.S_mo_435883
import Mathlib

-- Credit: @pankajarm

namespace OMA.X199w1B

theorem part1 (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (j : Fin n)
    (hφ : DifferentiableAt ℝ (fun t => φ (Function.update x j t)) (x j))
    (hu : DifferentiableAt ℝ (fun t => u (Function.update x j t)) (x j)) :
      ‖Complex.exp (-Complex.I * (φ x : ℂ)) * u x‖ = ‖u x‖ ∧
      Complex.exp (-Complex.I * (φ x : ℂ)) *
        (-Complex.I * deriv (fun t => Complex.exp (Complex.I * (φ (Function.update x j t) : ℂ)) *
          u (Function.update x j t)) (x j)) =
        -Complex.I * deriv (fun t => u (Function.update x j t)) (x j) +
          (deriv (fun t => φ (Function.update x j t)) (x j) : ℂ) * u x := by
  constructor
  · rw [norm_mul, Complex.norm_exp]
    simp
  · have h1 := ((hφ.hasDerivAt.ofReal_comp).const_mul Complex.I).cexp
    have h2 := h1.mul hu.hasDerivAt
    have h3 : deriv (fun t => Complex.exp (Complex.I * (φ (Function.update x j t) : ℂ)) *
          u (Function.update x j t)) (x j) = _ := h2.deriv
    have h4 : deriv (fun t => ((φ (Function.update x j t) : ℝ) : ℂ)) (x j) =
        ((deriv (fun t => φ (Function.update x j t)) (x j) : ℝ) : ℂ) :=
      (hφ.hasDerivAt.ofReal_comp).deriv
    rw [h3]
    simp only [Function.update_eq_self]
    have hE : Complex.exp (-Complex.I * (φ x : ℂ)) * Complex.exp (Complex.I * (φ x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    refine Eq.trans (b := -Complex.I * deriv (fun t => u (Function.update x j t)) (x j) +
        ((deriv (fun t => φ (Function.update x j t)) (x j) : ℝ) : ℂ) * u x) ?_ ?_
    · linear_combination (u x * ((deriv (fun t => φ (Function.update x j t)) (x j) : ℝ) : ℂ) -
        Complex.I * deriv (fun t => u (Function.update x j t)) (x j)) * hE
        - Complex.exp (-Complex.I * (φ x : ℂ)) * Complex.exp (Complex.I * (φ x : ℂ)) * u x *
          ((deriv (fun t => φ (Function.update x j t)) (x j) : ℝ) : ℂ) * Complex.I_sq
    · exact congrArg (fun z => -Complex.I * deriv (fun t => u (Function.update x j t)) (x j) + z * u x)
        h4.symm

theorem part2 (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      (U : H ≃ₗᵢ[ℂ] H) (M_f G : H →L[ℂ] H)
      (hc : M_f.comp U.toLinearIsometry.toContinuousLinearMap =
        U.toLinearIsometry.toContinuousLinearMap.comp M_f) :
      ‖M_f.comp (U.toLinearIsometry.toContinuousLinearMap.comp
          (G.comp U.symm.toLinearIsometry.toContinuousLinearMap))‖ =
        ‖M_f.comp G‖ ∧
      ∀ v : H, ‖(M_f.comp (U.toLinearIsometry.toContinuousLinearMap.comp
          (G.comp U.symm.toLinearIsometry.toContinuousLinearMap))) (U v)‖ =
        ‖(M_f.comp G) v‖ := by
  have key : M_f.comp (U.toLinearIsometry.toContinuousLinearMap.comp
          (G.comp U.symm.toLinearIsometry.toContinuousLinearMap)) =
      U.toLinearIsometry.toContinuousLinearMap.comp
        ((M_f.comp G).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [← ContinuousLinearMap.comp_assoc, hc]
    rfl
  rw [key]
  constructor
  · rw [LinearIsometry.norm_toContinuousLinearMap_comp]
    rcases subsingleton_or_nontrivial H with hH | hH
    · have e1 : (M_f.comp G).comp U.symm.toLinearIsometry.toContinuousLinearMap = 0 :=
        ContinuousLinearMap.ext fun y => Subsingleton.elim _ _
      have e2 : M_f.comp G = 0 := ContinuousLinearMap.ext fun y => Subsingleton.elim _ _
      rw [e1, e2]
    · exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ U.symm
  · intro v
    simp

end OMA.X199w1B

theorem OMA.solution : type_of% @OMA.S_mo_435883.main :=
  ⟨fun n φ u x j hφ hu => OMA.X199w1B.part1 n φ u x j hφ hu,
   fun H _ _ U M_f G hc => OMA.X199w1B.part2 H U M_f G hc⟩
