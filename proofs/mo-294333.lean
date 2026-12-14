import OMAStatements.S_mo_294333
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open OMA.S_mo_294333 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_294333.main := by
  constructor
  · intro n Λ a u v x hsymm hu hv hfu hfv
    have hcoord : ∀ i : Fin n,
        partialDeriv i (fun y => v y * flux Λ u y i - u y * flux Λ v y i) x =
          (partialDeriv i v x * flux Λ u x i + v x * partialDeriv i (fun y => flux Λ u y i) x) -
          (partialDeriv i u x * flux Λ v x i + u x * partialDeriv i (fun y => flux Λ v y i) x) := by
      intro i
      unfold partialDeriv
      have h1 : HasDerivAt (fun t : ℝ => v (Function.update x i t) * flux Λ u (Function.update x i t) i)
          (deriv (fun t : ℝ => v (Function.update x i t)) (x i) * flux Λ u (Function.update x i (x i)) i +
            v (Function.update x i (x i)) * deriv (fun t : ℝ => flux Λ u (Function.update x i t) i) (x i))
          (x i) :=
        (hv i).hasDerivAt.mul (hfu i).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => u (Function.update x i t) * flux Λ v (Function.update x i t) i)
          (deriv (fun t : ℝ => u (Function.update x i t)) (x i) * flux Λ v (Function.update x i (x i)) i +
            u (Function.update x i (x i)) * deriv (fun t : ℝ => flux Λ v (Function.update x i t) i) (x i))
          (x i) :=
        (hu i).hasDerivAt.mul (hfv i).hasDerivAt
      have h12 : HasDerivAt
          (fun t : ℝ => v (Function.update x i t) * flux Λ u (Function.update x i t) i -
            u (Function.update x i t) * flux Λ v (Function.update x i t) i)
          ((deriv (fun t : ℝ => v (Function.update x i t)) (x i) * flux Λ u (Function.update x i (x i)) i +
            v (Function.update x i (x i)) * deriv (fun t : ℝ => flux Λ u (Function.update x i t) i) (x i)) -
           (deriv (fun t : ℝ => u (Function.update x i t)) (x i) * flux Λ v (Function.update x i (x i)) i +
            u (Function.update x i (x i)) * deriv (fun t : ℝ => flux Λ v (Function.update x i t) i) (x i)))
          (x i) := h1.sub h2
      simpa [Function.update_eq_self] using h12.deriv
    have hcross : ∑ i : Fin n, partialDeriv i v x * flux Λ u x i =
        ∑ i : Fin n, partialDeriv i u x * flux Λ v x i := by
      simp only [flux, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : Λ x i j = Λ x j i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) i
      rw [hij]
      ring
    unfold ellipticOp divOp
    simp_rw [hcoord]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hcross]
    simp_rw [← Finset.mul_sum]
    ring
  · intro a b u v lam q hu hv hlu hlv hint
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => v t * (lam t * deriv u t) - u t * (lam t * deriv v t))
          (v x * (deriv (fun t => lam t * deriv u t) x - q x * u x) -
            u x * (deriv (fun t => lam t * deriv v t) x - q x * v x)) x := by
      intro x hx
      have h1 := (hv x hx).hasDerivAt.mul (hlu x hx).hasDerivAt
      have h2 := (hu x hx).hasDerivAt.mul (hlv x hx).hasDerivAt
      have h12 : HasDerivAt
          (fun t => v t * (lam t * deriv u t) - u t * (lam t * deriv v t))
          ((deriv v x * (lam x * deriv u x) + v x * deriv (fun t => lam t * deriv u t) x) -
           (deriv u x * (lam x * deriv v x) + u x * deriv (fun t => lam t * deriv v t) x)) x :=
        h1.sub h2
      convert h12 using 1
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
