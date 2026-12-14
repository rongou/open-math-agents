import OMAStatements.S_mo_377008
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open OMA.S_mo_377008 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_377008.main := by
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_two]
      norm_num
    · intro ξ
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq1 : 0 ≤ (ξ 0 + (20 / 9 : ℝ) * ξ 1) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (ξ 1) ^ 2 := sq_nonneg _
      nlinarith
  · intro N A P c a b u hc hab hPsymm hcoerc hu hu' hu'' hua hub
    set B : Matrix (Fin N) (Fin N) ℝ := P * A
    have hPA_sym : ∀ i k : Fin N, (P * A + A.transpose * P) i k = B i k + B k i := by
      intro i k
      simp only [Matrix.add_apply, B, Matrix.mul_apply, Matrix.transpose_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpjk : P j k = P k j := by
        have h := congrFun (congrFun hPsymm k) j
        simpa [Matrix.transpose_apply] using h
      rw [hpjk, mul_comm]
    have h1_eq : ∀ x : ℝ,
        ∑ i : Fin N, ∑ j : Fin N, P i j * u i x * (∑ k : Fin N, A j k * deriv (deriv (u k)) x) =
          ∑ i : Fin N, ∑ k : Fin N, B i k * u i x * deriv (deriv (u k)) x := by
      intro x
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [B, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2_eq : ∀ x : ℝ,
        2 * (∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x) =
          ∑ i : Fin N, ∑ k : Fin N, (P * A + A.transpose * P) i k * deriv (u i) x * deriv (u k) x := by
      intro x
      have hswap :
          ∑ i : Fin N, ∑ k : Fin N, B k i * deriv (u i) x * deriv (u k) x =
            ∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      calc
        2 * (∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x)
          = (∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x) +
            (∑ i : Fin N, ∑ k : Fin N, B k i * deriv (u i) x * deriv (u k) x) := by
              rw [hswap]; ring
        _ = ∑ i : Fin N, ∑ k : Fin N, (B i k + B k i) * deriv (u i) x * deriv (u k) x := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              ring
        _ = ∑ i : Fin N, ∑ k : Fin N,
              (P * A + A.transpose * P) i k * deriv (u i) x * deriv (u k) x := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              rw [hPA_sym i k]
    have hcont1 : Continuous (fun x => ∑ i : Fin N, ∑ k : Fin N, B i k * u i x * deriv (deriv (u k)) x) :=
      continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
        (continuous_const.mul (hu i).continuous).mul (hu'' k)
    have hcont2 : Continuous (fun x => ∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x) :=
      continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
        (continuous_const.mul (hu' i).continuous).mul (hu' k).continuous
    have hF_deriv : ∀ x : ℝ,
        HasDerivAt
          (fun t => ∑ i : Fin N, ∑ k : Fin N, B i k * u i t * deriv (u k) t)
          ((∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x) +
            (∑ i : Fin N, ∑ k : Fin N, B i k * u i x * deriv (deriv (u k)) x)) x := by
      intro x
      have hpair : ∀ i k : Fin N,
          HasDerivAt (fun t => B i k * u i t * deriv (u k) t)
            (B i k * deriv (u i) x * deriv (u k) x + B i k * u i x * deriv (deriv (u k)) x) x := by
        intro i k
        have hmul := ((hu i x).hasDerivAt.const_mul (B i k)).mul (hu' k x).hasDerivAt
        exact hmul
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hpair i k
      have hval :
          ∑ i : Fin N, ∑ k : Fin N,
            (B i k * deriv (u i) x * deriv (u k) x + B i k * u i x * deriv (deriv (u k)) x) =
          (∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x) +
            (∑ i : Fin N, ∑ k : Fin N, B i k * u i x * deriv (deriv (u k)) x) := by
        simp_rw [Finset.sum_add_distrib]
      rw [← hval]
      exact hsum
    have hFTC :
        (∫ x in a..b, ∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x) +
          (∫ x in a..b, ∑ i : Fin N, ∑ k : Fin N, B i k * u i x * deriv (deriv (u k)) x) = 0 := by
      rw [← intervalIntegral.integral_add (hcont2.intervalIntegrable a b) (hcont1.intervalIntegrable a b)]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hF_deriv x) ((hcont2.add hcont1).intervalIntegrable a b)
      simpa [hua, hub] using h
    have hid :
        2 * (∫ x in a..b,
              ∑ i : Fin N, ∑ j : Fin N, P i j * u i x * (∑ k : Fin N, A j k * deriv (deriv (u k)) x)) =
          -(∫ x in a..b,
              ∑ i : Fin N, ∑ j : Fin N, (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x) := by
      have hfun1 : (fun x => ∑ i : Fin N, ∑ j : Fin N, P i j * u i x * (∑ k : Fin N, A j k * deriv (deriv (u k)) x)) =
          fun x => ∑ i : Fin N, ∑ k : Fin N, B i k * u i x * deriv (deriv (u k)) x := funext h1_eq
      have hfun2 : (fun x => ∑ i : Fin N, ∑ j : Fin N, (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x) =
          fun x => 2 * (∑ i : Fin N, ∑ k : Fin N, B i k * deriv (u i) x * deriv (u k) x) :=
        funext fun x => (h2_eq x).symm
      rw [hfun1, hfun2, intervalIntegral.integral_const_mul]
      linarith
    refine ⟨hid, ?_⟩
    rw [hid]
    have hcont_rhs : Continuous (fun x => ∑ i : Fin N, ∑ j : Fin N,
        (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x) :=
      continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_const.mul (hu' i).continuous).mul (hu' j).continuous
    have hcont_norm : Continuous (fun x => ∑ i : Fin N, (deriv (u i) x) ^ 2) :=
      continuous_finset_sum _ fun i _ => (hu' i).continuous.pow 2
    have hmono :
        c * (∫ x in a..b, ∑ i : Fin N, (deriv (u i) x) ^ 2) ≤
          ∫ x in a..b, ∑ i : Fin N, ∑ j : Fin N,
            (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab
        ((continuous_const.mul hcont_norm).intervalIntegrable a b)
        (hcont_rhs.intervalIntegrable a b)
        fun x _ => hcoerc (fun i => deriv (u i) x)
    linarith
