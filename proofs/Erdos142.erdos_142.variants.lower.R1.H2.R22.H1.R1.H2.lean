import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1
import Mathlib

/-!
# Greedy shifts: the uncovered part decays exponentially

Step H2 of reduction R1.H2.R22.H1.R1 of Erdős 142 (reduction by @bennybuoy): for T ⊆ (t, t + L]
and any r there are shifts b_1, ..., b_r such that at most L exp(-r |T| / (2L)) points x of
[1, L] fail to satisfy y + L = t + x + b_j for some j and some y in T. The standard greedy
covering estimate.

Proof. Put A = T - t ⊆ [1, L]. Each x in a set U ⊆ [1, L] and a in A determine one shift
s = a + L - x < 2L, so some shift moves at least |U| |A| / (2L) points of U into A + L
(`avg`); choosing shifts greedily, after r steps at most L (1 - |A|/(2L))^r points remain
(`greedy`), and 1 - u ≤ exp(-u) (`shifted`).
-/

namespace OMACoverN

open Finset

/-- Some shift t < 2N moves at least |U| |A| / (2N) points of U into A + N. -/
theorem avg (N : ℕ) (A U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 N) (hA : A ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, U.card * A.card ≤ (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N) := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hU0 : U.card = 0 := by
      rw [card_eq_zero]
      apply subset_empty.1
      rw [hN] at hU
      simpa using hU
    have h0 := h 0
    rw [hU0] at h0
    simp at h0
  · have hsum : ∑ t ∈ range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card = U.card * A.card := by
      simp_rw [card_filter]
      rw [sum_comm]
      have hx : ∀ x ∈ U, ∑ t ∈ range (2 * N),
          (if ∃ a ∈ A, x + t = a + N then 1 else 0) = A.card := by
        intro x hxU
        have hxb := mem_Icc.1 (hU hxU)
        rw [← card_filter]
        apply card_bij (fun t _ => x + t - N)
        · intro t ht
          obtain ⟨a, ha, e⟩ := (mem_filter.1 ht).2
          rw [show x + t - N = a by omega]
          exact ha
        · intro t ht t' ht' hab
          obtain ⟨a, ha, e⟩ := (mem_filter.1 ht).2
          obtain ⟨a', ha', e'⟩ := (mem_filter.1 ht').2
          have hab' : x + t - N = x + t' - N := hab
          omega
        · intro a ha
          have hab := mem_Icc.1 (hA ha)
          refine ⟨a + N - x, ?_, ?_⟩
          · rw [mem_filter, mem_range]
            exact ⟨by omega, a, ha, by omega⟩
          · show x + (a + N - x) - N = a
            omega
      rw [sum_congr rfl hx]
      simp
    have hlt : ∑ t ∈ range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N)
        < ∑ _t ∈ range (2 * N), U.card * A.card :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) (fun t _ => h t)
    rw [← sum_mul, hsum, sum_const, card_range, smul_eq_mul, mul_comm]
      at hlt
    exact lt_irrefl _ hlt

/-- Greedy choice of n shifts leaves at most N (1 - |A|/(2N))^n points of [1, N] outside the
union of the shifted copies of A. -/
theorem greedy (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ n : ℕ, ∃ t : Fin n → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset ℕ,
        U = (Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := ⟨_, rfl⟩
    rw [← hU] at ht
    have hUsub : U ⊆ Finset.Icc 1 N := by
      rw [hU]
      exact filter_subset _ _
    obtain ⟨t0, ht0⟩ := avg N A U hUsub hA
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Finset.Icc 1 N).filter
        (fun x => ∀ i : Fin (n + 1), ¬ ∃ a ∈ A, x + (Fin.cons t0 t : Fin (n + 1) → ℕ) i = a + N)
        = U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N) := by
      ext x
      simp only [mem_filter, hU, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := card_filter_add_card_filter_not (s := U)
      (fun x => ∃ a ∈ A, x + t0 = a + N)
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hpR : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have h1 : (U.card : ℝ) * A.card
        ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) * (2 * (N : ℝ)) := by
      exact_mod_cast ht0
    have h2 : ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        + ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ) = U.card := by
      exact_mod_cast hsplit
    have hle : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
      have h := card_le_card hA
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      have h' : (A.card : ℝ) ≤ N := by exact_mod_cast h
      linarith
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one hpR]
      exact hle
    have h3 : ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := by
      have h4 : (U.card : ℝ) * A.card / (2 * (N : ℝ))
          ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) := by
        rw [div_le_iff₀ hpR]
        exact h1
      have h5 : (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ)))
          = U.card - U.card * A.card / (2 * (N : ℝ)) := by ring
      linarith
    calc ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := h3
      _ ≤ ((N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n)
            * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right ht hr0
      _ = (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (n + 1) := by ring

/-- The greedy bound in shifted form: T in (t, t + L], shifts b_j, and the exponential
bound L exp(-r |T| / (2L)). -/
theorem shifted (L t r : ℕ) (T : Finset ℕ) (hL : 0 < L) (hT : T ⊆ Finset.Ioc t (t + L)) :
    ∃ b : Fin r → ℕ,
      (((Finset.Icc 1 L).filter (fun x =>
        ¬ ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + b j)).card : ℝ) ≤
        L * Real.exp (-((r : ℝ) * T.card / (2 * L))) := by
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hTb : ∀ y ∈ T, t < y ∧ y ≤ t + L := fun y hy => mem_Ioc.1 (hT hy)
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = T.image (fun y => y - t) := ⟨_, rfl⟩
  have hAsub : A ⊆ Finset.Icc 1 L := by
    intro z hz
    rw [hA, mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have h := hTb y hy
    rw [mem_Icc]
    omega
  have hAcard : A.card = T.card := by
    rw [hA]
    apply card_image_of_injOn
    intro y hy y' hy' h
    have h1 := hTb y (mem_coe.1 hy)
    have h2 := hTb y' (mem_coe.1 hy')
    have h' : y - t = y' - t := h
    omega
  obtain ⟨b, hb⟩ := greedy L hL A hAsub r
  rw [hAcard] at hb
  refine ⟨b, ?_⟩
  have hsub : (Finset.Icc 1 L).filter (fun x => ¬ ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + b j)
      ⊆ (Finset.Icc 1 L).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + b i = a + L) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, fun i hi => hx.2 ?_⟩
    obtain ⟨a, ha, e⟩ := hi
    rw [hA, mem_image] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    have h := hTb y hy
    exact ⟨i, y, hy, by omega⟩
  have hc : (((Finset.Icc 1 L).filter
      (fun x => ¬ ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + b j)).card : ℝ)
      ≤ (((Finset.Icc 1 L).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + b i = a + L)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have h2L : (0 : ℝ) < 2 * (L : ℝ) := by linarith
  have hle : (T.card : ℝ) ≤ 2 * (L : ℝ) := by
    have h := card_le_card hAsub
    rw [Nat.card_Icc, Nat.add_sub_cancel, hAcard] at h
    have h' : (T.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast h
    linarith
  have hr0 : 0 ≤ 1 - (T.card : ℝ) / (2 * (L : ℝ)) := by
    rw [sub_nonneg, div_le_one h2L]
    exact hle
  have hpow : (1 - (T.card : ℝ) / (2 * (L : ℝ))) ^ r
      ≤ Real.exp (-((r : ℝ) * T.card / (2 * L))) := by
    calc (1 - (T.card : ℝ) / (2 * (L : ℝ))) ^ r
        ≤ Real.exp (-((T.card : ℝ) / (2 * (L : ℝ)))) ^ r :=
          pow_le_pow_left₀ hr0
            (by linarith [Real.add_one_le_exp (-((T.card : ℝ) / (2 * (L : ℝ))))]) _
      _ = Real.exp ((r : ℝ) * -((T.card : ℝ) / (2 * (L : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((r : ℝ) * T.card / (2 * L))) := by
          congr 1
          ring
  exact le_trans hc (le_trans hb (mul_le_mul_of_nonneg_left hpow hLR.le))

end OMACoverN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1.H2 :=
  fun L t r T hL hT => OMACoverN.shifted L t r T hL hT
