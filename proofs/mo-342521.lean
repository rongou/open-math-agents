import OMAStatements.S_mo_342521
import Mathlib
open OMA.S_mo_342521 MvPolynomial
noncomputable section
private def f : Fin 3 → R := ![X 0 * X 0, X 0 * X 1, X 1 * X 1]
private def h (p : Fin 2 → ℂ) (j : Fin 2) : R := X j - C (p j)
private theorem forms (p : Fin 2 → ℂ) (i : Fin 3) : rems f p i = ![h p 0 * h p 0, h p 0 * h p 1, h p 1 * h p 1] i := by
  fin_cases i <;> simp [rems,f,h,Fin.sum_univ_two] <;> ring
private def dir (v : Fin 2 → ℂ) : Fin 3 → ℂ := ![v 0 * v 0, v 0 * v 1, v 1 * v 1]
private def line (p v : Fin 2 → ℂ) := eval₂Hom Polynomial.C (fun j => Polynomial.C (p j) + Polynomial.C (v j) * Polynomial.X)
private theorem atZero (p v : Fin 2 → ℂ) (a : R) : Polynomial.eval 0 (line p v a) = eval p a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [line]
  | add a b ha hb => simpa using congrArg₂ (· + ·) ha hb
  | mul_X a j ha => simp [line] at ha ⊢; exact Or.inl ha
private theorem restricted (p v : Fin 2 → ℂ) (i : Fin 3) : line p v (rems f p i) = Polynomial.C (dir v i) * Polynomial.X ^ 2 := by
  rw [forms]; fin_cases i <;> simp [line,h,dir] <;> ring
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342521.main) := by
  classical
  intro H
  obtain ⟨p,d,A,B,hd,he⟩ := H f (by
    intro p q e
    have a := e 0; have b := e 2
    simp [forms,h] at a b
    funext i; fin_cases i <;> grind)
  let M := (A * B).map (eval p)
  have eqn (v : Fin 2 → ℂ) (i : Fin 3) : eval p d * dir v i = ∑ j, M i j * dir v j := by
    have e := congrArg (line p v) (he i)
    simp only [map_mul,map_sum,restricted,← mul_assoc,← Finset.sum_mul] at e
    have e' := mul_right_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) e
    have ee := congrArg (Polynomial.eval 0) e'
    simpa [M, Fin.sum_univ_three, Matrix.mul_apply, atZero] using ee
  have ident : M = Matrix.diagonal (fun _ => eval p d) := by
    ext i j
    have a := eqn ![1,0] i; have b := eqn ![0,1] i; have c := eqn ![1,1] i
    fin_cases i <;> fin_cases j <;> simp [dir,Fin.sum_univ_three,Matrix.diagonal] at * <;> grind
  have hz : M.det = 0 := by
    rw [Matrix.det_fin_three]
    simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [ident,Matrix.det_diagonal] at hz
  exact (Finset.prod_ne_zero_iff.mpr (by simp [hd])) hz
