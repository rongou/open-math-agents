import OMAStatements.S_mo_73538

open OMA.S_mo_73538

namespace OMA.P_mo_73538

lemma line_eval (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    (linePolynomial p x v).eval t = MvPolynomial.eval (fun i => x i + t * v i) p := by
  unfold linePolynomial
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    ring

lemma line_convex (q : Polynomial ℝ) (h : ∀ t : ℝ, 0 ≤ q.derivative.derivative.eval t) :
    ConvexOn ℝ Set.univ (fun t => q.eval t) := by
  have hd : deriv (fun t => q.eval t) = fun t => q.derivative.eval t := by
    funext t; exact Polynomial.deriv q
  apply convexOn_univ_of_deriv2_nonneg (Polynomial.differentiable q)
  · rw [hd]; exact Polynomial.differentiable _
  · intro t
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    rw [hd]
    have : deriv (fun t => q.derivative.eval t) t = q.derivative.derivative.eval t :=
      Polynomial.deriv _
    rw [this]; exact h t

end OMA.P_mo_73538

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro p hp c x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  have hc := OMA.P_mo_73538.line_convex (linePolynomial p y (x - y)) (hp y (x - y))
  have key := hc.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) ha hb hab
  simp only [OMA.P_mo_73538.line_eval, smul_eq_mul] at key
  have e1 : (fun i => y i + (a * 1 + b * 0) * (x - y) i) = a • x + b • y := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring
  have e2 : (fun i => y i + (1:ℝ) * (x - y) i) = x := by
    funext i; simp
  have e3 : (fun i => y i + (0:ℝ) * (x - y) i) = y := by
    funext i; simp
  rw [e1, e2, e3] at key
  calc MvPolynomial.eval (a • x + b • y) p ≤ a * MvPolynomial.eval x p + b * MvPolynomial.eval y p := key
    _ ≤ a * c + b * c := by gcongr
    _ = c := by rw [← add_mul, hab, one_mul]
