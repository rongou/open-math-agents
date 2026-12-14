import OMAStatements.S_mo_219791
import Mathlib
open OMA.S_mo_219791 MvPolynomial
private noncomputable def k (x : ℝ) := (x + Real.sqrt (x^2+4))/2
private theorem kp (x : ℝ) : 0 < k x := by
 have a := Real.sq_sqrt (show 0 ≤ x^2+4 by positivity)
 have b := Real.sqrt_nonneg (x^2+4)
 unfold k
 nlinarith [sq_nonneg (x + Real.sqrt (x^2+4)), mul_self_lt_mul_self (show 0 ≤ |x| by positivity) (show |x| < Real.sqrt (x^2+4) by nlinarith [sq_abs x]) , neg_abs_le x, (show |x| < Real.sqrt (x^2+4) by nlinarith [sq_abs x])]
private theorem hk (x : ℝ) : k x - 1/k x = x := by
 have a := Real.sq_sqrt (show 0 ≤ x^2+4 by positivity)
 field_simp [(kp x).ne']; unfold k; nlinarith
private theorem frac {n} (p : MvPolynomial (Fin n) ℝ) : ∃ a b : MvPolynomial (Fin n) ℝ, ∀ y ∈ U n, 0 < eval y b ∧ eval y a = eval (h y) p * eval y b := by
 induction p using MvPolynomial.induction_on with
 | C r => exact ⟨C r,1,by simp⟩
 | add p q hp hq =>
   obtain ⟨a,b,H⟩ := hp; obtain ⟨c,d,J⟩ := hq
   refine ⟨a*d+c*b,b*d,?_⟩; intro y hy; simp; rw [(H y hy).2,(J y hy).2]; exact ⟨mul_pos (H y hy).1 (J y hy).1,by ring⟩
 | mul_X p i hp =>
   obtain ⟨a,b,H⟩ := hp
   refine ⟨a*(X i^2-1),b*X i,?_⟩; intro y hy; simp [eval_X]; rw [(H y hy).2]; refine ⟨mul_pos (H y hy).1 (hy i),?_⟩; unfold h; field_simp [(hy i).ne']

theorem OMA.solution : type_of% @OMA.S_mo_219791.main := by
 classical
 intro n P Q nz
 constructor
 · let e : U n ≃ₜ V n := { toFun := fun y => h y.val, invFun := fun x => ⟨fun i => k (x i),fun i => kp _⟩, left_inv := by
                                           intro y; apply Subtype.ext; funext i; change k (h y.val i) = y.val i
                                           have A := hk (h y.val i); have B := kp (h y.val i); have C := y.property i
                                           change k (h y.val i) - 1 / k (h y.val i) = y.val i - 1/y.val i at A
                                           field_simp [B.ne',C.ne'] at A
                                           by_contra H; exact (mul_ne_zero (sub_ne_zero.mpr H) (show y.val i * k (h y.val i) + 1 ≠ 0 by positivity)) (by nlinarith : (k (h y.val i) - y.val i) * (y.val i*k (h y.val i)+1)=0)
                                         , right_inv := by intro x; funext i; exact hk _
                                         , continuous_toFun := continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).sub (continuous_const.div ((continuous_apply i).comp continuous_subtype_val) (fun y => (y.property i).ne'))
                                         , continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by unfold k; fun_prop) _ }
   exact ⟨e,fun _ => rfl⟩
 · choose a b H using fun i => frac (P i)
   choose c d J using fun i => frac (Q i)
   let D := fun i => b i * c i ^ 2 * (1 + X i ^ 2)
   refine ⟨fun i => (∏ j ∈ Finset.univ.erase i, D j) * a i * d i * c i * X i^2,fun y => eval y (∏ j, D j), ?_,?_⟩
   · exact (MvPolynomial.continuous_eval _).continuousOn
   intro y hy
   have cn (i) : eval y (c i) ≠ 0 := by rw [(J i y hy).2]; exact mul_ne_zero (nz _ _) (J i y hy).1.ne'
   have dp (i) : 0 < eval y (D i) := by simp [D, eval_X]; exact mul_pos (mul_pos (H i y hy).1 (sq_pos_of_ne_zero (cn i))) (by positivity)
   constructor
   · change 0 < eval y (∏ j, D j)
     rw [map_prod]; exact Finset.prod_pos fun i _ => dp i
   intro i
   let g := eval y ((∏ j ∈ Finset.univ.erase i, D j) * a i * d i * c i * X i^2)
   have L : HasDerivAt (fun t : ℝ => y i + t*g) g 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const g).const_add (y i)
   apply (L.sub ((hasDerivAt_const _ (1:ℝ)).div L (by simpa using (hy i).ne'))).congr_deriv
   rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
   simp [g, D, eval_X]
   rw [(H i y hy).2,(J i y hy).2]; field_simp [(hy i).ne',nz (h y) i]; ring
