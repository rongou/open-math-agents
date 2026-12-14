import OMAStatements.S_mo_360463

open scoped BigOperators TensorProduct
open OMA.S_mo_360463

namespace OMA.MoHelper

private theorem xi_coeffs :
    PowerSeries.coeff 0 xiSeries = 0 ∧
    PowerSeries.coeff 1 xiSeries = 1 ∧
    PowerSeries.coeff 2 xiSeries = MvPolynomial.X 0 := by
  norm_num [xiSeries, Finset.sum_range_succ, xi]

private theorem xi_sq_coeff :
    PowerSeries.coeff 2 (xiSeries ^ 2) = 1 := by
  rcases xi_coeffs with ⟨h0, h1, h2⟩
  rw [pow_two, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i xiSeries * PowerSeries.coeff j xiSeries)]
  norm_num [Finset.sum_range_succ, h0, h1, h2]

private theorem rho_one :
    rho (z 1) = MvPolynomial.X 0 ⊗ₜ[F₂] (1 : HomologyMO) +
      (1 : DualSteenrod) ⊗ₜ[F₂] MvPolynomial.X 0 := by
  have hz : z 1 = b 1 := by rw [z]; simp
  rw [hz]
  change rho (MvPolynomial.X 0) = _
  simp [rho, Finset.sum_range_succ, xi_coeffs.2.2, xi_sq_coeff, b]

private theorem zeta_one : zeta 1 = MvPolynomial.X 0 := by
  rw [zeta]
  simp [zeta, xi]

end OMA.MoHelper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360463.main) := by
  intro h
  have hh := h 1
  change rho (z 1) = _ at hh
  rw [OMA.MoHelper.rho_one] at hh
  have hz : z 1 = MvPolynomial.X 0 := by rw [z]; simp [b]
  norm_num [Finset.sum_range_succ, OMA.MoHelper.zeta_one, zeta, z,
    hz, b] at hh
  let l : DualSteenrod →ₐ[F₂] Polynomial F₂ :=
    MvPolynomial.aeval (fun _ : ℕ => Polynomial.X)
  let r : HomologyMO →ₐ[F₂] Polynomial F₂ :=
    MvPolynomial.aeval (fun _ : ℕ => 0)
  let t := Algebra.TensorProduct.lift l r (fun x y => Commute.all (l x) (r y))
  have he := congrArg t hh
  simp [t, l, r, Algebra.TensorProduct.lift_tmul] at he
  have hk := congrArg (fun p : Polynomial F₂ => p.coeff 1) he
  simpa [Polynomial.coeff_X_pow] using hk
