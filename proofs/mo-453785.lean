import OMAStatements.S_mo_453785
import Mathlib
open OMA.S_mo_453785 Polynomial
open scoped Polynomial
private noncomputable def P (M : Mat) : ℝ[X] := C (M 1 0) * (X^2 + C (if 0 < M.det then -1 else 1) * X^4) + C (M 1 1 - M 0 0) * X - C (M 0 1)
theorem OMA.solution : type_of% @OMA.S_mo_453785.main := by
  classical
  intro B A _ _ _ _ _ _ _ m f K β _
  constructor
  · intro h
    letI : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
    letI : Countable Bˣ := (Units.val_injective (α := B)).countable
    have hc : (⋃ q : Bˣ, ((P (m (q:B))).roots.toFinset : Set ℝ)).Countable := Set.countable_iUnion fun _ => Finset.countable_toSet _
    have hu := hc.insert 0
    let S := insert (0:ℝ) (⋃ q : Bˣ, ((P (m (q:B))).roots.toFinset : Set ℝ))
    have hs : S ≠ Set.univ := by
      intro e
      change S.Countable at hu
      rw [e] at hu
      exact not_countable (α := ℝ) (Set.countable_univ_iff.mp hu)
    obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr hs
    change x ∉ insert (0:ℝ) (⋃ q : Bˣ, ((P (m (q:B))).roots.toFinset : Set ℝ)) at hx
    have hx0 : x ≠ 0 := fun e => hx (Or.inl e)
    let z : UpperHalfPlane := ⟨⟨x,x^2⟩,sq_pos_of_ne_zero hx0⟩
    obtain ⟨q,k,hk,he,hm⟩ := h z 1
    let M := m (q:B)
    change (z:ℂ) * ((M 1 0 : ℂ) * (if 0 < M.det then (z:ℂ) else star (z:ℂ)) + M 1 1) = _ at hm
    have hp : (P M).eval x = 0 := by
      have hh := congrArg Complex.re hm
      change _ = Complex.re ((M 0 0 : ℂ) * (if 0 < M.det then (z:ℂ) else star (z:ℂ)) + M 0 1) at hh
      by_cases hd : 0 < M.det <;> simp [P,z,hd,Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im] at hh ⊢ <;> linarith only [hh]
    have hp0 : P M = 0 := by
      by_contra hn
      apply hx
      right
      apply Set.mem_iUnion.mpr
      exact ⟨q, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hp)⟩
    have coeff (i : ℕ) := congrArg (fun p : ℝ[X] => p.coeff i) hp0
    have h2 := coeff 2
    have h1 := coeff 1
    have h0 := coeff 0
    simp [P, mul_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h2 h1 h0
    have hM : M = Matrix.scalar _ (M 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply] at * <;> linarith
    have hcen : (q:B) ∈ Subalgebra.center ℚ B := by
      apply Subsemigroup.mem_center_iff.mpr
      intro b
      apply m.injective
      simp only [map_mul]
      change m b * M = M * m b
      rw [hM]
      exact (Algebra.commutes (M 0 0) (m b)).symm
    obtain ⟨r,hr⟩ := Algebra.IsCentral.out (K := ℚ) (D := B) hcen
    have hr0 : r ≠ 0 := by
      intro e
      have : (q : B) = 0 := by simpa [e] using hr.symm
      exact q.ne_zero this
    refine ⟨Units.mk0 r hr0,k,hk,?_⟩
    simp only [one_mul,mul_one] at he
    rw [he]
    congr 1
    apply Units.ext
    change f (q:B) = algebraMap ℚ A r
    rw [← hr]
    exact f.commutes r
  · rintro ⟨r,k,hk,rfl⟩ z g
    refine ⟨Units.map (algebraMap ℚ B).toMonoidHom r,k,hk,?_,?_⟩
    · have hh : Units.map f.toMonoidHom (Units.map (algebraMap ℚ B).toMonoidHom r) = Units.map (algebraMap ℚ A).toMonoidHom r := Units.ext (f.commutes _)
      rw [hh, ← mul_assoc]
      congr 1
      apply Units.ext
      exact (Algebra.commutes (r:ℚ) (g:A)).symm
    · dsimp only
      have e : m (↑(Units.map (algebraMap ℚ B).toMonoidHom r) : B) = algebraMap ℚ Mat (r:ℚ) := m.commutes _
      rw [e]
      have hn : (0:ℝ) < (r:ℚ) * (r:ℝ) := mul_self_pos.mpr (by exact_mod_cast r.ne_zero)
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.det_fin_two, mul_comm, hn]
