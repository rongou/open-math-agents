import OMAStatements.S_arxiv_2611_06509
import Mathlib
open scoped Polynomial
open OMA.S_arxiv_2611_06509
private lemma rp {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
  (pairFactor RatFunc.X (RatFunc.C r))⁻¹ * algebraMap K[X] (RatFunc K) (regularPair r) = RatFunc.X / RatFunc.C r := by
  have h (s : K) : (1 + Polynomial.X * Polynomial.C s : K[X]) ≠ 0 := by
    intro e
    have := congrArg (Polynomial.eval 0) e
    simpa using this
  have hh (s : K) : (1 + RatFunc.X * RatFunc.C s : RatFunc K) ≠ 0 := by
    simpa only [map_add, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_zero] using (RatFunc.algebraMap_injective K).ne (h s)
  have hc : RatFunc.C r ≠ 0 := (map_ne_zero RatFunc.C).2 hr
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hs : 1 + (RatFunc.X : RatFunc K)⁻¹ * RatFunc.C r ≠ 0 := by
    intro e
    apply hh r⁻¹
    rw [map_inv₀]
    field_simp at e ⊢
    linear_combination e
  simp only [regularPair, map_mul, map_add, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_inv₀, pairFactor]
  have hsum : (RatFunc.C r + RatFunc.X : RatFunc K) ≠ 0 := by
    intro e
    apply hs
    field_simp
    linear_combination e
  field_simp [hh, hs, hc, hx] <;> ring_nf
  rw [← add_mul, mul_inv_cancel₀ hsum]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx
  dsimp only
  refine ⟨?_, ?_, div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)), ?_⟩
  · simp [coefficient, pairFactor, mul_comm]
  · simp [regularDenominator, regularPair, Polynomial.eval_prod]
  · unfold coefficient regularDenominator
    rw [map_prod, ← Finset.prod_mul_distrib]
    simp only [map_mul, mul_inv_rev]
    have step (i : Fin 4) := rp (a / x i) (div_ne_zero ha (hx i))
    have step' (i : Fin 4) := rp (b / x i) (div_ne_zero hb (hx i))
    simp_rw [show ∀ i : Fin 4, (pairFactor RatFunc.X (RatFunc.C (b / x i)))⁻¹ * (pairFactor RatFunc.X (RatFunc.C (a / x i)))⁻¹ * (algebraMap K[X] (RatFunc K) (regularPair (a / x i)) * algebraMap K[X] (RatFunc K) (regularPair (b / x i))) = (RatFunc.X / RatFunc.C (a / x i)) * (RatFunc.X / RatFunc.C (b / x i)) from fun i => by rw [← step, ← step']; ac_rfl]
    simp [map_div₀, map_pow, map_mul, map_prod, div_eq_mul_inv, Fin.prod_univ_four] <;> ring
