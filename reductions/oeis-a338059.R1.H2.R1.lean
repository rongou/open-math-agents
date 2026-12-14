import OMAReductions.R_oeis_a338059_R1

/-!
Split the surjectivity of A338059 into the non-prime-power terms of the base
sequence and the availability of a place to insert each prime power.

Nathan Myles Nichols proves the first assertion in Theorem 1.1 of
https://arxiv.org/abs/2609.18054v5. Lemma 4.1 proves qualitative prime
recurrence. The lag-two rule and injectivity imply the second assertion
from this recurrence. The proof below uses those assertions as hypotheses.
-/

namespace OMA.R_oeis_a338059_R1_H2_R1

open OMA.S_oeis_a338059

-- The prefix argument uses @LudovicTuncay's desk note #894248.
private theorem prefixBlocksSucc (n : ℕ) : (blocks n).IsPrefix (blocks (n+1)) := by
  rw [blocks, List.append_assoc]
  exact List.prefix_append _ _

private theorem prefixBlocks {n m : ℕ} (h : n ≤ m) : (blocks n).IsPrefix (blocks m) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m _ ih => exact ih.trans (prefixBlocksSucc m)

private theorem appears_of_mem {n x : ℕ} (h : x ∈ blocks n) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  let m := max n (j+1)
  have h₁ : n ≤ m := Nat.le_max_left _ _
  have h₂ : j+1 ≤ m := Nat.le_max_right _ _
  have hjm : j < (blocks m).length := lt_of_lt_of_le hj (prefixBlocks h₁).length_le
  have hja : j < (blocks (j+1)).length := by
    have hlen : ∀ i : ℕ, i ≤ (blocks i).length := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        rw [blocks]
        simp only [List.length_append, List.length_singleton]
        omega
    exact lt_of_lt_of_le (by omega) (hlen (j+1))
  refine ⟨j+1, by omega, ?_⟩
  rw [a, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hja]
  rw [(prefixBlocks h₂).getElem hja, ← (prefixBlocks h₁).getElem hj]
  exact he

private theorem W_mem_blocks (i : ℕ) : W (i+1) ∈ blocks (i+1) := by
  rw [blocks]
  simp

/-- Each positive value that is not a prime power occurs in the base sequence. -/
def H1 : Prop :=
  ∀ v : ℕ, 0 < v → ¬ IsPrimePow v → ∃ i : ℕ, 0 < i ∧ W i = v

/-- Run starts for a prime occur with arbitrarily large successor terms. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ bound : ℕ,
    ∃ i : ℕ, 0 < i ∧ p ∣ W i ∧ ¬ p ∣ W (i-1) ∧ bound < W (i+1)

theorem main : H1 → H2 → OMA.R_oeis_a338059_R1.H2 := by
  intro h1 h2 q hq
  by_cases hpow : IsPrimePow q
  · obtain ⟨p,e,hp,he,hEq⟩ := (isPrimePow_nat_iff q).mp hpow
    obtain ⟨i,hi,hpd,hnd,hbig⟩ := h2 p hp q
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    by_cases hmem : q ∈ blocks j
    · exact appears_of_mem hmem
    by_cases hw : q = W (j+1)
    · rw [hw]
      exact appears_of_mem (W_mem_blocks j)
    have hpq : p ∣ q := hEq ▸ dvd_pow_self _ he.ne'
    have hpos : 0 < q := hEq ▸ pow_pos hp.pos _
    have hgcd : 1 < Nat.gcd q (W (j+1)) :=
      hp.one_lt.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hpq hpd))
    have hcop : Nat.gcd q (W j) = 1 :=
      hEq ▸ ((hp.coprime_iff_not_dvd.mpr (by simpa using hnd)).pow_left e).gcd_eq_one
    apply appears_of_mem (n := j+1)
    rw [blocks]
    apply List.mem_append_right
    exact List.mem_filter.mpr
      ⟨List.mem_range.mpr hbig, decide_eq_true ⟨hpow, hmem, hw, hgcd, hcop⟩⟩
  · obtain ⟨i,hi,rfl⟩ := h1 q (by omega) hpow
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact appears_of_mem (W_mem_blocks j)

end OMA.R_oeis_a338059_R1_H2_R1

