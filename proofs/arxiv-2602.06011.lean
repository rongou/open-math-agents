import OMAStatements.S_arxiv_2602_06011
import Mathlib

open OMA.S_arxiv_2602_06011


theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  have h1 : ∀ spins : C → Bool, ∏ v ∈ A, sign (spins (cluster v)) =
      ∏ c, sign (spins c) ^ (A.filter fun v => cluster v = c).card := by
    intro spins
    rw [← Finset.prod_fiberwise A cluster (fun v => sign (spins (cluster v)))]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => sign (spins c))
      (fun v hv => by rw [(Finset.mem_filter.mp hv).2]), Finset.prod_const]
  have h2 : ∀ n : ℕ, ∑ b : Bool, sign b ^ n = if Even n then 2 else 0 := by
    intro n
    rcases Nat.even_or_odd n with h | h
    · simp [sign, Fintype.sum_bool, h.neg_one_pow, h] <;> norm_num
    · have h' : ¬ Even n := Nat.not_even_iff_odd.mpr h
      simp [sign, Fintype.sum_bool, h.neg_one_pow, h']
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun c b => sign b ^ (A.filter fun v => cluster v = c).card)]
  simp_rw [h2]
  rw [Fintype.prod_ite_zero]
  split_ifs <;> simp_all
