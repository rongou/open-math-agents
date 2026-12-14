import OMAStatements.S_mo_338139
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Rat.Defs

namespace OMA.P_mo_338139

abbrev A := MvPolynomial (Fin 2) ℚ
abbrev M := Fin 5 → A

noncomputable def e (i : Fin 5) : M := Pi.single i (1 : A)

noncomputable def d0 : Derivation ℚ A M where
  toFun f i := if i = 0 then MvPolynomial.pderiv 0 f else if i = 1 then MvPolynomial.pderiv 1 f else 0
  map_add' f g := by funext i; fin_cases i <;> simp
  map_smul' r f := by funext i; fin_cases i <;> simp
  map_one_eq_zero' := by funext i; fin_cases i <;> simp
  leibniz' f g := by
    funext i
    fin_cases i <;> simp [Derivation.leibniz]

lemma d0_X0 : d0 (MvPolynomial.X 0) = e 0 := by
  funext i
  fin_cases i <;> simp [d0, e, MvPolynomial.pderiv_X]

lemma d0_X1 : d0 (MvPolynomial.X 1) = e 1 := by
  funext i
  fin_cases i <;> simp [d0, e, MvPolynomial.pderiv_X]

noncomputable def altMap : ∀ i : ℕ, M [⋀^Fin i]→ₗ[A] A
  | 5 => Matrix.detRowAlternating
  | _ => 0

noncomputable def phi : ExteriorAlgebra A M →ₗ[A] A :=
  ExteriorAlgebra.liftAlternating altMap

private lemma detRowAlternating_e {R : Type*} [CommRing R] :
    Matrix.detRowAlternating (fun i : Fin 5 => Pi.single i (1 : R)) = 1 := by
  have h : (fun i : Fin 5 => Pi.single i (1 : R)) = (1 : Matrix (Fin 5) (Fin 5) R) := by
    funext i j
    simp only [Pi.single_apply, Matrix.one_apply]
    split_ifs <;> first | rfl | (exfalso; omega)
  exact (congrArg Matrix.detRowAlternating h).trans Matrix.det_one

lemma phi_basis_prod :
    phi (ExteriorAlgebra.ι A (e 0) * ExteriorAlgebra.ι A (e 2) *
      (ExteriorAlgebra.ι A (e 1) * (ExteriorAlgebra.ι A (e 3) * ExteriorAlgebra.ι A (e 4)))) =
      (-1 : A) := by
  have hprod :
      ExteriorAlgebra.ι A (e 0) * ExteriorAlgebra.ι A (e 2) *
        (ExteriorAlgebra.ι A (e 1) * (ExteriorAlgebra.ι A (e 3) * ExteriorAlgebra.ι A (e 4))) =
      ExteriorAlgebra.ιMulti A 5 ![e 0, e 2, e 1, e 3, e 4] := by
    simp [ExteriorAlgebra.ιMulti_apply, mul_assoc]
  rw [hprod, phi, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp only [altMap]
  have hswap : (![e 0, e 2, e 1, e 3, e 4] : Fin 5 → M) =
      e ∘ Equiv.swap (1 : Fin 5) 2 := by
    funext i
    fin_cases i <;> rfl
  rw [hswap, AlternatingMap.map_perm]
  have he : e = fun i : Fin 5 => Pi.single i (1 : A) := rfl
  rw [he, detRowAlternating_e]
  simp [Equiv.Perm.sign_swap (show (1 : Fin 5) ≠ 2 by decide)]

lemma mem_deg0 (a : A) :
    algebraMap A (ExteriorAlgebra A M) a ∈
      (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ 0 := by
  rw [pow_zero, Submodule.one_eq_span, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton 1))

lemma mem_deg1 (m : M) :
    ExteriorAlgebra.ι A m ∈
      (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ 1 := by
  rw [pow_one]
  exact LinearMap.mem_range_self _ m

lemma mem_deg2 (m₁ m₂ : M) :
    ExteriorAlgebra.ι A m₁ * ExteriorAlgebra.ι A m₂ ∈
      (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ 2 := by
  rw [pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m₁) (LinearMap.mem_range_self _ m₂)

end OMA.P_mo_338139

open OMA.P_mo_338139 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338139.main) := by
  intro hmain
  obtain ⟨D, hD0, hDdeg, hD2, hDmul⟩ := hmain ℚ A M d0
  set t0 : A := MvPolynomial.X 0
  set t1 : A := MvPolynomial.X 1
  set x : ExteriorAlgebra A M := algebraMap A _ t0 * ExteriorAlgebra.ι A (e 2)
  set y : ExteriorAlgebra A M :=
    algebraMap A _ t1 * (ExteriorAlgebra.ι A (e 3) * ExteriorAlgebra.ι A (e 4))
  have hx1 : x ∈ (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ 1 := by
    have : x = ExteriorAlgebra.ι A (t0 • e 2) := by
      rw [map_smul, Algebra.smul_def]
    rw [this]
    exact mem_deg1 _
  have hy2 : y ∈ (LinearMap.range (ExteriorAlgebra.ι A : M →ₗ[A] ExteriorAlgebra A M)) ^ 2 := by
    have : y = ExteriorAlgebra.ι A (t1 • e 3) * ExteriorAlgebra.ι A (e 4) := by
      rw [map_smul, Algebra.smul_def, mul_assoc]
    rw [this]
    exact mem_deg2 _ _
  have hDx2 := hDdeg 1 x hx1
  have hDy3 := hDdeg 2 y hy2
  have hDxy : D (x * y) = D x * y + x * D y := by
    have h := hDmul 1 2 x y hx1 hy2
    simpa using h
  have hD2xy : D (D (x * y)) = D x * D y + D x * D y := by
    rw [hDxy, map_add]
    have h1 := hDmul 2 2 (D x) y hDx2 hy2
    have h2 := hDmul 1 3 x (D y) hx1 hDy3
    rw [hD2 x, zero_mul, zero_add] at h1
    rw [hD2 y, mul_zero, smul_zero, add_zero] at h2
    simp only [h1, h2]
    norm_num
  have hzero : D x * D y + D x * D y = 0 := by
    rw [← hD2xy, hD2]
  have hDx : D x = ExteriorAlgebra.ι A (e 0) * ExteriorAlgebra.ι A (e 2) +
      t0 • D (ExteriorAlgebra.ι A (e 2)) := by
    have h := hDmul 0 1 (algebraMap A _ t0) (ExteriorAlgebra.ι A (e 2))
      (mem_deg0 t0) (mem_deg1 (e 2))
    rw [hD0 t0, d0_X0] at h
    simpa [x, Algebra.smul_def] using h
  have hDy : D y = ExteriorAlgebra.ι A (e 1) * (ExteriorAlgebra.ι A (e 3) * ExteriorAlgebra.ι A (e 4)) +
      t1 • D (ExteriorAlgebra.ι A (e 3) * ExteriorAlgebra.ι A (e 4)) := by
    have h := hDmul 0 2 (algebraMap A _ t1) (ExteriorAlgebra.ι A (e 3) * ExteriorAlgebra.ι A (e 4))
      (mem_deg0 t1) (mem_deg2 (e 3) (e 4))
    rw [hD0 t1, d0_X1] at h
    simpa [y, Algebra.smul_def] using h
  have hphi_zero : phi (D x * D y) + phi (D x * D y) = 0 := by
    rw [← map_add, hzero, map_zero]
  let ev0 : A →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ : Fin 2 => (0 : ℚ))
  have hev_t0 : ev0 t0 = 0 := by simp [ev0, t0]
  have hev_t1 : ev0 t1 = 0 := by simp [ev0, t1]
  have hphi_val : ev0 (phi (D x * D y)) = -1 := by
    rw [hDx, hDy]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      smul_eq_mul, map_mul, hev_t0, hev_t1, zero_mul, mul_zero, add_zero, phi_basis_prod,
      map_neg, map_one]
  have hcontra : ev0 (phi (D x * D y)) + ev0 (phi (D x * D y)) = 0 := by
    rw [← map_add, hphi_zero, map_zero]
  rw [hphi_val] at hcontra
  norm_num at hcontra
