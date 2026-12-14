import OMAStatements.S_mo_333528
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finite

namespace OMA_Helpers

open OMA.S_mo_333528 Filter Topology

private lemma C0_eq_mul_exp (f : C0) : ∃ c : ℝ, f.1 = fun x => c * Real.exp x := by
  let g : ℝ → ℝ := fun x => f.1 x * Real.exp (-x)
  have hg_diff : Differentiable ℝ g :=
    (f.2.1.differentiable (by simp)).mul (Real.differentiable_exp.comp differentiable_neg)
  have hg_deriv : ∀ x : ℝ, deriv g x = 0 := by
    intro x
    have hdf : HasDerivAt f.1 (f.1 x) x := by
      have h := (f.2.1.differentiable (by simp) x).hasDerivAt
      rwa [congrFun f.2.2 x] at h
    have hde : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hmul : HasDerivAt g (f.1 x * Real.exp (-x) + f.1 x * (Real.exp (-x) * -1)) x :=
      hdf.mul hde
    rw [hmul.deriv]
    ring
  have hconst : ∀ x : ℝ, g x = g 0 := fun x => is_const_of_deriv_eq_zero hg_diff hg_deriv x 0
  refine ⟨f.1 0, ?_⟩
  funext x
  have hx := hconst x
  simp only [g, neg_zero, Real.exp_zero, mul_one] at hx
  calc f.1 x = (f.1 x * Real.exp (-x)) * Real.exp x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = f.1 0 * Real.exp x := by rw [hx]

private def monomC1 (n : ℕ) : C1 :=
  ⟨fun x => x ^ n, by
    show ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ n)
    exact contDiff_id.pow n⟩

private lemma monom_linearIndependent :
    LinearIndependent ℝ (fun n : ℕ => Submodule.Quotient.mk (p := LinearMap.range d0) (monomC1 n)) := by
  rw [linearIndependent_iff']
  intro s a hsum
  have hmem : (∑ n ∈ s, a n • monomC1 n) ∈ LinearMap.range d0 := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (Submodule.mkQ (LinearMap.range d0)) (∑ n ∈ s, a n • monomC1 n) = 0
    rw [map_sum]
    simpa [map_smul] using hsum
  rcases hmem with ⟨f, hf⟩
  rcases C0_eq_mul_exp f with ⟨c, hc⟩
  have hval : ∀ x : ℝ, ∑ n ∈ s, a n * x ^ n = c * Real.exp x := by
    intro x
    have h1 := congrArg (fun g : C1 => g.1 x) hf
    have h2 : (d0 f).1 x = c * Real.exp x := by
      change deriv f.1 x = c * Real.exp x
      rw [congrFun f.2.2 x, hc]
    have h3 : (∑ n ∈ s, a n • monomC1 n).1 x = ∑ n ∈ s, a n * x ^ n := by
      simp [Submodule.coe_sum, Finset.sum_apply, monomC1]
    rw [h2, h3] at h1
    exact h1.symm
  have hc0 : c = 0 := by
    have hlim : Tendsto (fun x : ℝ => ∑ n ∈ s, a n * (x ^ n * Real.exp (-x))) atTop (𝓝 0) := by
      have h0 : ∑ n ∈ s, (0 : ℝ) = 0 := Finset.sum_const_zero
      rw [← h0]
      refine tendsto_finsetSum s fun n _ => ?_
      have hterm := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
      simpa using hterm.const_mul (a n)
    have hconst_eq : (fun x : ℝ => ∑ n ∈ s, a n * (x ^ n * Real.exp (-x))) = fun _ => c := by
      funext x
      have hsum_mul : ∑ n ∈ s, a n * (x ^ n * Real.exp (-x)) =
          (∑ n ∈ s, a n * x ^ n) * Real.exp (-x) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _; ring
      rw [hsum_mul, hval x, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hconst_eq] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  let P : Polynomial ℝ := ∑ n ∈ s, Polynomial.C (a n) * Polynomial.X ^ n
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set ℝ) ⊆ (P.roots.toFinset : Set ℝ) := by
      intro x _
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      have heval : P.eval x = ∑ n ∈ s, a n * x ^ n := by
        simp [P, Polynomial.eval_finsetSum]
      rw [heval, hval x, hc0, zero_mul]
    exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)
  intro n hn
  have hcoeff : P.coeff n = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hcoeff_calc : P.coeff n = a n := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn.symm]
    · intro h; exact (h hn).elim
  rw [hcoeff_calc] at hcoeff
  exact hcoeff

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333528.main) := by
  intro hfin
  let d := Module.finrank ℝ (OMA.S_mo_333528.C1 ⧸ LinearMap.range OMA.S_mo_333528.d0)
  have hli : LinearIndependent ℝ
      (fun i : Fin (d + 1) =>
        Submodule.Quotient.mk (p := LinearMap.range OMA.S_mo_333528.d0) (OMA_Helpers.monomC1 i.1)) :=
    OMA_Helpers.monom_linearIndependent.comp Fin.val Fin.val_injective
  have hle := LinearIndependent.fintype_card_le_finrank hli
  simp [d] at hle
