import OMAStatements.S_arxiv_2405_02758
import Mathlib

open Finset

namespace OMA.S_arxiv_2405_02758

lemma angular_pow (θ : ℝ) (n : ℕ) : angularPart θ ^ n = angularPart (n * θ) := by
  unfold angularPart
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_mul_I_pow, Complex.ofReal_cos,
    Complex.ofReal_sin]
  push_cast; ring_nf

lemma pair_count (m : ℕ) : ∑ i : Fin m, #(Ioi i) = m * (m - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m]
  rw [← Finset.sum_range_id]
  exact Finset.sum_range_reflect (fun i => i) m

end OMA.S_arxiv_2405_02758

open Finset OMA.S_arxiv_2405_02758 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α _ q g n _ _ pb hgen hdim e θ he
  refine ⟨?_, ?_⟩
  · rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [hgen, map_pow, map_pow]; ring
  · have hsq : ((Real.sqrt q : ℂ) ^ n) ^ 2 = (q : ℂ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      push_cast; ring
    have hfac : ∀ i j : Fin pb.dim, (e i α ^ n - e j α ^ n) ^ 2 =
        (q : ℂ) ^ n * (angularPart (n * θ i) - angularPart (n * θ j)) ^ 2 := by
      intro i j
      rw [he, he, mul_pow, mul_pow, angular_pow, angular_pow, ← hsq]
      ring
    simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum, pair_count, ← pow_mul]
    congr 2
    rw [hdim, show 2 * g * (2 * g - 1) = 2 * (g * (2 * g - 1)) by ring, Nat.mul_div_cancel_left _ two_pos]
    ring
