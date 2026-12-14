import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4.H3 := by
  intro p n hp hs
  haveI : Fact p.Prime := ⟨hp⟩
  have hd : (p - 1) * padicValNat p ((n + n).choose n) =
      (p.digits n).sum + (p.digits n).sum - (p.digits (n + n)).sum := by
    first
    | exact sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
    | (have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := n) (n := n + n)
          (by omega)
       rwa [Nat.add_sub_cancel] at h)
  have h2 : 2 * n = n + n := two_mul n
  rw [h2] at hs
  have hv : 0 < padicValNat p ((n + n).choose n) := by
    rcases Nat.eq_zero_or_pos (padicValNat p ((n + n).choose n)) with h0 | h0
    · rw [h0, mul_zero] at hd
      omega
    · exact h0
  have hlog : Nat.log p (n + n) < 2 * n + 1 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · apply Nat.log_lt_of_lt_pow (by omega)
      calc n + n < 2 * n + 1 := by omega
        _ < p ^ (2 * n + 1) := Nat.lt_pow_self hp.one_lt
  have hv' : 0 < ((Finset.Ico 1 (2 * n + 1)).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card := by
    first
    | (rw [padicValNat_choose' hlog] at hv; exact hv)
    | (rw [padicValNat_choose (by omega : n ≤ n + n) hlog, Nat.add_sub_cancel] at hv; exact hv)
  have heq : ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      ((Finset.Ico 1 (2 * n + 1)).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    apply Finset.filter_congr
    intro x _
    rw [two_mul]
  first
  | (rw [heq]; omega)
  | simpa [two_mul] using hv'
