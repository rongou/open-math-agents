import OMAStatements.S_mo_253025
import Mathlib
open OMA.S_mo_253025
private lemma contEval (f : Pol) (p : Plane) : Continuous (fun z : ℂ => MvPolynomial.eval (fun i => z * p i) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous (fun _ : ℂ => a))
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf => simp only [map_mul, MvPolynomial.eval_X]; exact hf.mul (continuous_id.mul (continuous_const : Continuous (fun _ : ℂ => p i)))
private lemma eqAtZero (f : Inv) (p : Plane) : MvPolynomial.eval (0 : Plane) f.val = MvPolynomial.eval p f.val := by
  have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  have hc := isClosed_eq (contEval f.val p) (continuous_const : Continuous (fun _ : ℂ => MvPolynomial.eval p f.val))
  have hs : ({0}ᶜ : Set ℂ) ⊆ {z | MvPolynomial.eval (fun i => z * p i) f.val = MvPolynomial.eval p f.val} := fun z hz => f.property (Units.mk0 z hz) p
  have h0 := closure_minimal hs hc (hd (0 : ℂ))
  change MvPolynomial.eval (fun i => 0 * p i) f.val = _ at h0
  simpa using h0
private lemma resEval (f : Pol) (p : U) : res f p = MvPolynomial.eval p.val f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [res]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf => simp [map_mul, hf, res, Pi.mul_apply] at *
theorem OMA.solution : type_of% @OMA.S_mo_253025.main := by
  let s : Reg := ⟨res (MvPolynomial.X 1) * (fun p : U => (p.val 0)⁻¹), Reg.mul_mem ((show res.range ≤ Reg from le_sup_left) (show res (MvPolynomial.X 1) ∈ res.range from ⟨_,rfl⟩)) ((show Algebra.adjoin ℂ {fun p : U => (p.val 0)⁻¹} ≤ Reg from le_sup_right) (Algebra.subset_adjoin (Set.mem_singleton _)))⟩
  have hs (p : U) : s.val p = p.val 1 / p.val 0 := by simp [s, res, div_eq_mul_inv]
  refine ⟨Polynomial.aeval s, ?_, ?_⟩
  · intro r t p
    induction r using Polynomial.induction_on' with
    | add f g hf hg => simpa using congrArg₂ (· + ·) hf hg
    | monomial n a => rw [Polynomial.aeval_monomial]; change a * (s.val (actU t p))^n = a * (s.val p)^n; rw [hs (actU t p), hs p]; simp [actU, act, mul_div_mul_left]
  · rintro ⟨ψ, he⟩
    have h := DFunLike.congr_fun he Polynomial.X
    have ev (p : U) : MvPolynomial.eval p.val (ψ Polynomial.X).val = p.val 1 / p.val 0 := by
      rw [← resEval, ← hs]; exact congrArg (fun v : Reg => v.val p) (by simpa [restriction] using h : restriction (ψ Polynomial.X) = s)
    let a : U := ⟨![1,0], by norm_num⟩
    let b : U := ⟨![1,1], by norm_num⟩
    have e := (ev a).symm.trans (((eqAtZero (ψ Polynomial.X) a.val).symm.trans (eqAtZero (ψ Polynomial.X) b.val)).trans (ev b))
    norm_num [a,b] at e
