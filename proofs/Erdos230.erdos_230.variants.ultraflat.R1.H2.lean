import OMAReductions.R_Erdos230_erdos_230_variants_ultraflat_R1
import Mathlib

open Real
/-! Exponential moment averaging over all sign vectors. For each j, the sum over sign
vectors of exp(t X_j) factors as a product over k of exp(t w) + exp(-t w) = 2 cosh(t w),
which is at most 2 exp((t w)^2/2). Summing over j, some sign vector has total at most
card J times exp(t^2 V/2), and taking logarithms gives the bound for every j. -/

open Finset Real

namespace OMA.P2b230

theorem pair_le (x : ℝ) : exp x + exp (-x) ≤ 2 * exp (x ^ 2 / 2) := by
  have h := cosh_le_exp_half_sq x
  rw [cosh_eq] at h
  linarith

theorem col (n : ℕ) (v : Fin n → ℝ) (t : ℝ) :
    ∑ s : Fin n → Bool, exp (t * ∑ k, (if s k then (1:ℝ) else -1) * v k) ≤
      2 ^ n * exp (t ^ 2 * (∑ k, v k ^ 2) / 2) := by
  simp_rw [Finset.mul_sum _ _ t, exp_sum]
  rw [← Fintype.prod_sum (fun k (b : Bool) => exp (t * ((if b then (1:ℝ) else -1) * v k)))]
  have h2 : ∀ k, ∑ b : Bool, exp (t * ((if b then (1:ℝ) else -1) * v k)) ≤
      2 * exp ((t * v k) ^ 2 / 2) := fun k => by
    simpa [Fintype.sum_bool] using pair_le (t * v k)
  calc ∏ k, ∑ b : Bool, exp (t * ((if b then (1:ℝ) else -1) * v k))
      ≤ ∏ k, 2 * exp ((t * v k) ^ 2 / 2) :=
        Finset.prod_le_prod (fun k _ => Finset.sum_nonneg (fun b _ => (exp_pos _).le))
          (fun k _ => h2 k)
    _ = 2 ^ n * exp (t ^ 2 * (∑ k, v k ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← exp_sum]
        congr 2
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring

theorem sol : OMA.R_Erdos230_erdos_230_variants_ultraflat_R1.H2 := by
  unfold OMA.R_Erdos230_erdos_230_variants_ultraflat_R1.H2
  intro n J _ _ w V t ht hV
  have hj : ∀ j, ∑ s : Fin n → Bool, exp (t * ∑ k, (if s k then (1:ℝ) else -1) * w j k) ≤
      2 ^ n * exp (t ^ 2 * V / 2) := fun j => (col n (w j) t).trans (by have := hV j; gcongr)
  have htot : ∑ s : Fin n → Bool, ∑ j, exp (t * ∑ k, (if s k then (1:ℝ) else -1) * w j k) ≤
      ∑ s : Fin n → Bool, (Fintype.card J : ℝ) * exp (t ^ 2 * V / 2) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    simp
    ring
  obtain ⟨s, -, hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
  refine ⟨s, fun j => ?_⟩
  have hcard : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have := log_le_log (exp_pos _) (le_trans (Finset.single_le_sum (f := fun j => exp (t * ∑ k, (if s k then (1:ℝ) else -1) * w j k))
      (fun j _ => (exp_pos _).le) (Finset.mem_univ j)) hs)
  rwa [log_exp, log_mul hcard.ne' (exp_pos _).ne', log_exp] at this

end OMA.P2b230

theorem OMA.solution : OMA.R_Erdos230_erdos_230_variants_ultraflat_R1.H2 := OMA.P2b230.sol
