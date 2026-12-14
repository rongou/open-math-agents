import OMAReductions.R_Erdos940_erdos_940_variants_three_cubes_R1
import Mathlib

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_cubes_R1.H1 := fun h => Metric.tendsto_atTop.2 fun ε hε => by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨K, hK⟩ := h (M + 1) (by omega)
  refine ⟨K + 1, fun N hN => ?_⟩
  have c := Set.ncard_le_ncard (s := {n : ℕ | ∃ S : Multiset ℕ, S.card ≤ 3 ∧ n = (S.map (· ^ 3)).sum} ∩ Set.univ ∩ Set.Iio N) (fun n ⟨⟨⟨S, hS, e⟩, _⟩, hn⟩ => by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, (?_ : ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 3 + b ^ 3 + c ^ 3 = n)⟩
    have hs := Multiset.pairwise_sort S (· ≤ ·)
    have hl : (S.sort (· ≤ ·)).length ≤ 3 := by rw [Multiset.length_sort]; exact hS
    rw [e, ← Multiset.sort_eq S (· ≤ ·)]
    generalize S.sort (· ≤ ·) = l at hs hl
    match l, hs, hl with
    | [], _, _ => exact ⟨0, 0, 0, le_rfl, le_rfl, by simp⟩
    | [x], _, _ => exact ⟨0, 0, x, le_rfl, Nat.zero_le _, by simp⟩
    | [x, y], hs, _ => exact ⟨0, x, y, Nat.zero_le _, by simpa using hs, by simp⟩
    | [x, y, z], hs, _ => simp at hs; exact ⟨x, y, z, hs.1.1, hs.2, by simp [add_assoc]⟩
    | _ :: _ :: _ :: _ :: _, _, hl => simp at hl; omega) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at c
  have := (Nat.mul_le_mul_left (M + 1) c).trans (hK N (by omega))
  rw [Real.dist_eq, sub_zero, Set.partialDensity, Set.univ_inter, Set.ncard_Iio_nat, abs_of_nonneg (by positivity), div_lt_iff₀ (Nat.cast_pos.2 (by omega))]
  rw [div_lt_iff₀ hε] at hM
  have := Nat.cast_le (α := ℝ).2 this
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left this hε.le, mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (α := ℝ) ({n : ℕ | ∃ S : Multiset ℕ, S.card ≤ 3 ∧ n = (S.map (· ^ 3)).sum} ∩ Set.univ ∩ Set.Iio N).ncard), mul_pos hε (Nat.cast_pos (α := ℝ).2 (by omega : 0 < N))]
