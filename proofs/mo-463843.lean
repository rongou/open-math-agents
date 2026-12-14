import OMAStatements.S_mo_463843
import Mathlib
open OMA.S_mo_463843
private lemma bounds (m : ℕ) : 1/2 ≤ scale m * J m ∧ scale m * J m ≤ 2 := by
  have hh (k : ℕ) : ‖term m k‖ ≤ (1/4:ℝ)^k := by
    have h1 : (m.factorial : ℝ) ≤ (m+k).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_add_right m k)
    have h2 : (0:ℝ) < (m+k).factorial := by positivity
    have h3 : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    simp only [term,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),Nat.abs_cast]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ (1/4:ℝ)^k * 1 := mul_le_mul_of_nonneg_left ((div_le_one h2).2 h1) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ)<1)
  have ht : HasSum (fun k : ℕ => (1/4:ℝ)^(k+1)) ((1-1/4:ℝ)⁻¹*(1/4)) := by simpa only [pow_succ] using hg.mul_right (1/4 : ℝ)
  have ha := ht.summable.of_nonneg_of_le (fun k => norm_nonneg (term m (k+1))) (fun k => hh (k+1))
  have hb := (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum (fun k => hh (k+1)) ht.summable)
  rw [ht.tsum_eq, Real.norm_eq_abs, abs_le] at hb
  have hs : scale m ≠ 0 := by unfold scale; positivity
  unfold J
  field_simp [hs]
  constructor <;> linarith [hb.1,hb.2]
private lemma kn (s : ℤ → ℂ) (n : ℤ) : scale n.natAbs ^ 2 * ‖K s n‖ = (scale n.natAbs * J n.natAbs)^2 * ‖s n‖ := by rw [K,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; ring
theorem OMA.solution : type_of% @OMA.S_mo_463843.main := by
  intro f
  constructor
  · rintro ⟨s,hs,rfl⟩
    apply (hs.mul_left 16).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    rw [kn,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := bounds n.natAbs
    norm_num1 at *
    nlinarith [sq_nonneg (scale n.natAbs * J n.natAbs),mul_self_le_mul_self (by linarith : 0 ≤ scale n.natAbs * J n.natAbs) h.2, mul_self_le_mul_self (sq_nonneg (scale n.natAbs * J n.natAbs)) (show (scale n.natAbs * J n.natAbs)^2 ≤ 4 by nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ scale n.natAbs * J n.natAbs) h.2])]
  · intro hf
    let s := fun n : ℤ => f n / ((J n.natAbs ^ 2 : ℝ) : ℂ)
    have he : K s = f := by
      funext n
      have h := (bounds n.natAbs).1
      have hn : J n.natAbs ≠ 0 := by intro hz; rw [hz,mul_zero] at h; norm_num at h
      have hc : ((J n.natAbs ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hn
      change ((J n.natAbs ^ 2 : ℝ) : ℂ) * (f n / ((J n.natAbs ^ 2 : ℝ) : ℂ)) = f n
      rw [mul_comm, div_mul_cancel₀ _ hc] 
    refine ⟨s, ?_,he⟩
    rw [← he] at hf
    apply (hf.mul_left 16).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    rw [kn,mul_pow,← mul_assoc]
    conv_lhs => rw [← one_mul (‖s n‖^2)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := (bounds n.natAbs).1
    have h2 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) h
    have h3 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2*(1/2)) h2
    nlinarith
