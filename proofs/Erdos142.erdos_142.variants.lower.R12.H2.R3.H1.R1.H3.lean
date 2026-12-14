import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1

/-! Drop `n = 0` (where `w 0 = 0`) and bound `w n ≤ b (Nat.log 2 n)`. Grouping by `j = Nat.log 2 n`
(`Finset.sum_comp`), the `j`-th fibre of `A` is a `k`-AP-free subset of `[1, 2 ^ (j + 1)]`, so it has
at most `r k (2 ^ (j + 1))` elements. The resulting finite sum of nonnegative terms is at most the
full series (`Summable.sum_le_tsum`). -/

open Erdos142 Real

namespace OMA.ProverW31

theorem fibre_le (k j : ℕ) (A : Finset ℕ) (hA : (A : Set ℕ).IsAPOfLengthFree k) :
    ((A.filter (fun n => n ≠ 0)).filter (fun n => Nat.log 2 n = j)).card ≤
      r k (2 ^ (j + 1)) := by
  set B := (A.filter (fun n => n ≠ 0)).filter (fun n => Nat.log 2 n = j) with hBdef
  have hBsub : B ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
    intro n hn
    rw [hBdef, Finset.mem_filter, Finset.mem_filter] at hn
    obtain ⟨⟨_, hn0⟩, hlog⟩ := hn
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [hlog] at this
    rw [Finset.mem_Icc]
    omega
  have hBfree : (B : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
    intro t ht hap
    apply hA t _ hap
    intro x hx
    have := ht hx
    rw [Finset.mem_coe, hBdef, Finset.mem_filter, Finset.mem_filter] at this
    exact this.1.1
  have hbdd : BddAbove ({x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 (2 ^ (j + 1))),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)), S.card = x} : Set ℕ) := by
    refine ⟨2 ^ (j + 1), ?_⟩
    rintro x ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  exact le_csSup hbdd ⟨B, hBsub, hBfree, rfl⟩

theorem wsum : ∀ (k : ℕ) (A : Finset ℕ), (A : Set ℕ).IsAPOfLengthFree k →
    ∀ (w b : ℕ → ℝ), w 0 = 0 → (∀ j, 0 ≤ b j) →
    (∀ j n : ℕ, 2 ^ j ≤ n → n < 2 ^ (j + 1) → w n ≤ b j) →
    Summable (fun j ↦ b j * (r k (2 ^ (j + 1)) : ℝ)) →
    ∑ n ∈ A, w n ≤ ∑' j, b j * (r k (2 ^ (j + 1)) : ℝ) := by
  intro k A hA w b hw0 hb hwb hsum
  have h1 : ∑ n ∈ A, w n = ∑ n ∈ A.filter (fun n => n ≠ 0), w n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs with h
    · rfl
    · push_neg at h
      rw [h, hw0]
  have h2 : ∑ n ∈ A.filter (fun n => n ≠ 0), w n ≤
      ∑ n ∈ A.filter (fun n => n ≠ 0), b (Nat.log 2 n) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
    exact hwb _ n (Nat.pow_log_le_self 2 hn0) (Nat.lt_pow_succ_log_self (by norm_num) n)
  have h3 := Finset.sum_comp (s := A.filter (fun n => n ≠ 0)) b (Nat.log 2)
  have h4 : ∑ j ∈ (A.filter (fun n => n ≠ 0)).image (Nat.log 2),
      ((A.filter (fun n => n ≠ 0)).filter (fun n => Nat.log 2 n = j)).card • b j ≤
      ∑ j ∈ (A.filter (fun n => n ≠ 0)).image (Nat.log 2), b j * (r k (2 ^ (j + 1)) : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast fibre_le k j A hA) (hb j)
  have h5 := hsum.sum_le_tsum ((A.filter (fun n => n ≠ 0)).image (Nat.log 2))
    (fun j _ => mul_nonneg (hb j) (Nat.cast_nonneg _))
  rw [h1]
  calc _ ≤ _ := h2
    _ = _ := h3
    _ ≤ _ := h4
    _ ≤ _ := h5

end OMA.ProverW31

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1.H3 := OMA.ProverW31.wsum
