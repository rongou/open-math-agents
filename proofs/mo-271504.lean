import OMAStatements.S_mo_271504
import Mathlib

/-!
Write a special unitary matrix as a pair of complex numbers with
conjugate second row. Cayley conjugation becomes a real linear change
of four coordinates, preserving determinant and multiplication.
-/

open OMA.S_mo_271504 Matrix ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_271504.main := by
  let P := fun z w : ℂ => !![z,w;conj w,conj z]
  let F := fun A : Matrix (Fin 2) (Fin 2) ℝ => P
    ⟨(A 0 0 + A 1 1)/2,(A 1 0 - A 0 1)/2⟩
    ⟨(A 0 0 - A 1 1)/2,(A 1 0 + A 0 1)/2⟩
  let G := fun z w : ℂ => !![z.re+w.re,w.im-z.im;z.im+w.im,z.re-w.re]
  have detF (A : Matrix (Fin 2) (Fin 2) ℝ) : (F A).det = (A.det : ℂ) := by
    rw [det_fin_two,det_fin_two]
    apply Complex.ext <;> simp [F,P] <;> ring
  have unit (z w : ℂ) (h : (P z w).det = 1) :
      (P z w)ᴴ * hermForm * P z w = hermForm := by
    simp [P,det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P,hermForm,mul_apply,Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination -h
  let f : SpecialLinearGroup (Fin 2) ℝ → SU11 := fun A =>
    ⟨⟨F A.val,by rw [detF,A.property,Complex.ofReal_one]⟩,
      unit _ _ (by change (F A.val).det = 1; rw [detF,A.property,Complex.ofReal_one])⟩
  have gf (A : Matrix (Fin 2) (Fin 2) ℝ) : G (F A 0 0) (F A 0 1) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F,P,G] <;> ring
  have fg (z w : ℂ) : F (G z w) = P z w := by
    unfold F
    congr 1 <;> apply Complex.ext <;> simp [G] <;> ring
  have inj : Function.Injective f := by
    intro A B h
    have e : F A.val = F B.val := congrArg (fun U : SU11 => U.val.val) h
    apply Subtype.ext
    exact (gf A.val).symm.trans (by rw [e,gf])
  have sur : Function.Surjective f := by
    intro B
    let A := B.val.val
    let D := !![A 1 1,-A 0 1;-A 1 0,A 0 0]
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      rw [← det_fin_two]
      exact B.val.property
    have ad : A * D = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D,mul_apply,Fin.sum_univ_two,one_apply]
      · linear_combination hd
      · ring
      · ring
      · linear_combination hd
    have h : Aᴴ * hermForm * A = hermForm := B.property
    have e := congrArg (fun X => X * D) h
    rw [Matrix.mul_assoc,ad,Matrix.mul_one] at e
    have e₀ := congrArg (fun X => X 0 0) e
    have e₁ := congrArg (fun X => X 1 0) e
    simp [D,hermForm,mul_apply,Fin.sum_univ_two] at e₀ e₁
    have pa : P (A 0 0) (A 0 1) = A := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P,e₀,e₁]
    let U := G (A 0 0) (A 0 1)
    have eu : F U = A := (fg _ _).trans pa
    have hu : U.det = 1 := by
      apply Complex.ofReal_injective
      rw [← detF,eu,Complex.ofReal_one]
      exact B.val.property
    exact ⟨⟨U,hu⟩,Subtype.ext (Subtype.ext eu)⟩
  refine ⟨{ Equiv.ofBijective f ⟨inj,sur⟩ with map_mul' := ?_ }⟩
  intro A B
  apply Subtype.ext
  apply Subtype.ext
  change F (A.val * B.val) = F A.val * F B.val
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [F,P,mul_apply,Fin.sum_univ_two] <;> ring
