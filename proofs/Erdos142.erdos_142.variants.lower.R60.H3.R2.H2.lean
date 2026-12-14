import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2
import Mathlib

/-!
# Covering N + [1, N] by few translates of a subset of [1, N]

Step H2 of reduction R60.H3.R2 of Erdős 142 (reduction by @bennybuoy): for all large N and
every nonempty A ⊆ [1, N] there are q shifts t with q |A| ≤ 4 N log N such that every x in
[1, N] satisfies N + x = t_j + b for some j and some b in A. The standard greedy covering
lemma.

Proof. For U ⊆ [1, N] and B ⊆ [1, N], each x in U and b in B determine one shift
b + N - x < 2N, so some shift moves at least |U| |B| / (2N) points of U into B + N (`avg`),
and n greedy shifts leave at most N (1 - |B|/(2N))^n points (`greedy`). Apply this to the
reflection B = N + 1 - A with n = ⌊2 N log N / |A|⌋ + 1: every reflected point is covered,
which says x + N = t + y, and n |A| ≤ 4 N log N for N ≥ 3 (`cover2`, `cover2b`).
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

/-- Translates t + A, t in T, cover N + [1, N], with |T| |A| ≤ 4 N log N. Apply `greedy` to the
reflection N + 1 - A. -/
theorem cover2 (N : ℕ) (hN3 : 3 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hne : A.Nonempty) :
    ∃ T : Finset ℕ, (T.card : ℝ) * A.card ≤ 4 * N * Real.log N ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ A, x + N = t + y := by
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hAb : ∀ y ∈ A, 1 ≤ y ∧ y ≤ N := fun y hy => mem_Icc.1 (hA hy)
  obtain ⟨A', hA'⟩ : ∃ A' : Finset ℕ, A' = A.image (fun y => N + 1 - y) := ⟨_, rfl⟩
  have hA'sub : A' ⊆ Finset.Icc 1 N := by
    intro z hz
    rw [hA', mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have h := hAb y hy
    rw [mem_Icc]
    omega
  have hA'card : A'.card = A.card := by
    rw [hA']
    apply card_image_of_injOn
    intro y hy y' hy' h
    have h1 := hAb y (mem_coe.1 hy)
    have h2 := hAb y' (mem_coe.1 hy')
    have h' : N + 1 - y = N + 1 - y' := h
    omega
  have hcpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hne.card_pos
  have hcle : (A.card : ℝ) ≤ (N : ℝ) := by
    have h := card_le_card hA
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNR]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hX0 : 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hcpos.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ)⌋₊ + 1 :=
    ⟨_, rfl⟩
  have hn_gt : 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) < (n : ℝ) := by
    rw [hn]
    push_cast
    exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) + 1 := by
    rw [hn]
    push_cast
    linarith [Nat.floor_le hX0]
  obtain ⟨t, ht⟩ := greedy N hNpos A' hA'sub n
  rw [hA'card] at ht
  refine ⟨univ.image t, ?_, ?_⟩
  · have hT : ((univ.image t).card : ℝ) ≤ (n : ℝ) := by
      have h := card_image_le (s := (univ : Finset (Fin n))) (f := t)
      rw [card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    have h1 : ((univ.image t).card : ℝ) * (A.card : ℝ) ≤ (n : ℝ) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right hT hcpos.le
    have h2 : (n : ℝ) * (A.card : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) + (A.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hn_le hcpos.le
      rw [add_mul, div_mul_cancel₀ _ hcpos.ne', one_mul] at h
      exact h
    have h3 : (N : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog1 hNR.le]
    linarith
  · have h2N : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have hρ : Real.log (N : ℝ) < (n : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) := by
      have h := (div_lt_iff₀ hcpos).1 hn_gt
      rw [← mul_div_assoc, lt_div_iff₀ h2N]
      linarith
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one h2N]
      linarith
    have hpow : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n < Real.exp (-Real.log (N : ℝ)) := by
      calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n
          ≤ Real.exp (-((A.card : ℝ) / (2 * (N : ℝ)))) ^ n :=
            pow_le_pow_left₀ hr0
              (by linarith [Real.add_one_le_exp (-((A.card : ℝ) / (2 * (N : ℝ))))]) _
        _ = Real.exp ((n : ℝ) * -((A.card : ℝ) / (2 * (N : ℝ)))) :=
            (Real.exp_nat_mul _ _).symm
        _ < Real.exp (-Real.log (N : ℝ)) := Real.exp_lt_exp.2 (by linarith)
    have hsmall : (((Finset.Icc 1 N).filter
        (fun x => ∀ i, ¬ ∃ a ∈ A', x + t i = a + N)).card : ℝ) < 1 := by
      calc (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A', x + t i = a + N)).card : ℝ)
          ≤ (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n := ht
        _ < (N : ℝ) * Real.exp (-Real.log (N : ℝ)) := mul_lt_mul_of_pos_left hpow hNR
        _ = 1 := by rw [Real.exp_neg, Real.exp_log hNR, mul_inv_cancel₀ hNR.ne']
    have hzero : ((Finset.Icc 1 N).filter
        (fun x => ∀ i, ¬ ∃ a ∈ A', x + t i = a + N)).card = 0 := by
      have h : ((Finset.Icc 1 N).filter
          (fun x => ∀ i, ¬ ∃ a ∈ A', x + t i = a + N)).card < 1 := by
        exact_mod_cast hsmall
      omega
    intro x hx
    have hxb := mem_Icc.1 hx
    have hx' : N + 1 - x ∈ Finset.Icc 1 N := by
      rw [mem_Icc]
      omega
    by_contra hno
    have hmem : N + 1 - x ∈ (Finset.Icc 1 N).filter
        (fun x => ∀ i, ¬ ∃ a ∈ A', x + t i = a + N) := by
      rw [mem_filter]
      refine ⟨hx', fun i hi => hno ?_⟩
      obtain ⟨a, ha, e⟩ := hi
      rw [hA', mem_image] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      have hyb := hAb y hy
      exact ⟨t i, mem_image.2 ⟨i, mem_univ _, rfl⟩, y, hy, by omega⟩
    rw [card_eq_zero] at hzero
    rw [hzero] at hmem
    exact absurd hmem (notMem_empty _)

/-- The same covering with the shifts listed by an index set Fin q, q > 0. -/
theorem cover2b (N : ℕ) (hN3 : 3 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hne : A.Nonempty) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) * A.card ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∃ t : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N, ∃ j : Fin q, ∃ b ∈ A, x + N = b + t j := by
  obtain ⟨T, hsize, hcov⟩ := cover2 N hN3 A hA hne
  have hTne : 0 < T.card := by
    obtain ⟨t, ht, _⟩ := hcov 1 (mem_Icc.2 ⟨le_refl 1, by omega⟩)
    exact card_pos.2 ⟨t, ht⟩
  refine ⟨T.card, hTne, hsize, fun j => ((T.equivFin.symm j : T) : ℕ), fun x hx => ?_⟩
  obtain ⟨t, ht, y, hy, e⟩ := hcov x hx
  refine ⟨T.equivFin ⟨t, ht⟩, y, hy, ?_⟩
  show x + N = y + ((T.equivFin.symm (T.equivFin ⟨t, ht⟩) : T) : ℕ)
  rw [Equiv.symm_apply_apply]
  show x + N = y + t
  omega

end OMACoverN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2.H2 := by
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN A hA hne
  obtain ⟨q, _, hsize, t, hcov⟩ := OMACoverN.cover2b N hN A hA hne
  refine ⟨q, t, hsize, fun x hx => ?_⟩
  obtain ⟨j, b, hb, e⟩ := hcov x hx
  exact ⟨j, b, hb, by omega⟩
