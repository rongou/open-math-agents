import OMAStatements.S_oeis_a002467

-- Plouffe, OEIS A002467; statement @rot13maxi.
-- First Lean formalization @MartinFoxy (#28112), platform credit.
-- Alternative: alternating-series remainder (Leibniz), not Real.exp_bound.
-- The normalized factorial identity uses Mathlib's numDerangements_sum,
-- as in Mathlib.Combinatorics.Derangements.Exponential.
open Finset NormedSpace OMA.S_oeis_a002467

private theorem ratio (n : ℕ) : (numDerangements n : ℝ)/n.factorial =
    ∑ k ∈ range (n+1), (-1:ℝ)^k*(1/k.factorial) := by
  rw [← Int.cast_natCast,numDerangements_sum]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  have h := mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div,add_tsub_cancel_of_le h]
  push_cast [Nat.factorial_dvd_factorial h]
  field

private theorem err (n : ℕ) :
    |(n.factorial:ℝ)*Real.exp (-1)-(numDerangements n:ℝ)| ≤ 1/((n:ℝ)+1) := by
  have hm : Antitone (fun k : ℕ => (1:ℝ)/k.factorial) := by
    intro i j h
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le h)
  have hs : Summable (fun k : ℕ => (1:ℝ)/k.factorial) := by
    simpa using Real.summable_pow_div_factorial 1
  have ht : HasSum (fun k : ℕ => (-1:ℝ)^k*(1/k.factorial)) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv] using expSeries_div_hasSum_exp (-1:ℝ)
  have h := alternating_series_error_bound _ hm hs (n+1)
  rw [ht.tsum_eq,← ratio,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  have hf : 0 < (n.factorial:ℝ) := by positivity
  calc
    _ = |(n.factorial:ℝ)*(Real.exp (-1)-(numDerangements n:ℝ)/n.factorial)| := by
      congr 1
      field_simp
    _ = (n.factorial:ℝ)*|Real.exp (-1)-(numDerangements n:ℝ)/n.factorial| := by rw [abs_mul,abs_of_pos hf]
    _ ≤ (n.factorial:ℝ)*(1/(((n:ℝ)+1)*n.factorial)) := mul_le_mul_of_nonneg_left h hf.le
    _ = _ := by field_simp

theorem OMA.solution : type_of% @OMA.S_oeis_a002467.main := by
  intro n hn
  have hd : numDerangements n ≤ n.factorial := by
    rw [← card_derangements_fin_eq_numDerangements]
    calc
      _ ≤ Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = _ := by rw [Fintype.card_perm,Fintype.card_fin]
  have h := err n
  rw [show (1:ℝ)/Real.exp 1=Real.exp (-1) by rw [Real.exp_neg,one_div],eq_comm,round_eq_iff]
  simp only [Set.mem_Ico,a,Nat.cast_sub hd,Int.cast_sub,Int.cast_natCast]
  rcases n with _|_|k
  · omega
  · norm_num at h ⊢
    have hp := Real.exp_pos (-1)
    constructor <;> linarith
  · have hlt : (1:ℝ)/(((k+2:ℕ):ℝ)+1) < 1/2 := by
      apply one_div_lt_one_div_of_lt (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    obtain ⟨hl,hu⟩ := abs_lt.mp (h.trans_lt hlt)
    constructor <;> linarith
