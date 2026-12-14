import OMAStatements.S_mo_127761
import Mathlib.Tactic.Ring

open scoped BigOperators
open OMA.S_mo_127761

namespace OMA.P_mo_127761

private lemma sum_two_pow_range (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℝ) ^ k = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_fin_lt_two_pow {n : ℕ} (i : Fin n) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), (2 : ℝ) ^ k.val =
      (2 : ℝ) ^ i.val - 1 := by
  rw [← sum_two_pow_range i.val]
  refine Finset.sum_nbij (fun k : Fin n => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.2 hk
  · intro a _ b _ h
    exact Fin.ext h
  · intro m hm
    have hmi : m < i.val := Finset.mem_range.1 hm
    refine ⟨⟨m, hmi.trans i.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmi
  · intro _ _; rfl

end OMA.P_mo_127761

theorem OMA.solution : type_of% @OMA.S_mo_127761.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold wilkinsonMatrix
    split_ifs <;> norm_num
  · intro i
    simp [wilkinsonL]
  · intro i j hij
    have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
    have hnot : ¬ j.val < i.val := by omega
    simp [wilkinsonL, hne, hnot]
  · intro i j hji
    have hjne : j.val ≠ n - 1 := by omega
    have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hji
    simp [wilkinsonU, hjne, hne]
  · ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j.val = n - 1
    · have hU : ∀ k : Fin n, wilkinsonU n k j = (2 : ℝ) ^ k.val := fun k => by
        simp [wilkinsonU, hj]
      simp_rw [hU]
      have hsplit :
          ∑ k : Fin n, wilkinsonL n i k * (2 : ℝ) ^ k.val =
            wilkinsonL n i i * (2 : ℝ) ^ i.val +
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val),
                wilkinsonL n i k * (2 : ℝ) ^ k.val := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun k : Fin n => k.val < i.val)]
        rw [add_comm]
        congr 1
        rw [Finset.sum_eq_single i]
        · intro k hk hki
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hne : i ≠ k := fun h => hki h.symm
          simp [wilkinsonL, hne, hk]
        · intro hi
          simp at hi
      rw [hsplit]
      have hdiag : wilkinsonL n i i = 1 := by simp [wilkinsonL]
      have hbelow :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val),
              wilkinsonL n i k * (2 : ℝ) ^ k.val =
            -(∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), (2 : ℝ) ^ k.val) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hne : i ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hk
        simp [wilkinsonL, hne, hk]
      rw [hdiag, one_mul, hbelow, OMA.P_mo_127761.sum_fin_lt_two_pow i]
      simp [wilkinsonMatrix, hj]
    · rw [Finset.sum_eq_single j]
      · simp [wilkinsonU, wilkinsonL, wilkinsonMatrix, hj]
      · intro k _ hkj
        simp [wilkinsonU, hj, hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
  · simp [wilkinsonU]
