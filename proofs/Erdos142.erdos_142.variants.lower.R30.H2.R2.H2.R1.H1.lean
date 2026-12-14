import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R30.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R30.H2.R2.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R30.H2.R2.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R30.H2.R2.H2.R2.H1.lean

namespace IntervalPalette
open Erdos142 Filter Real

-- Credit: @futurum-dev

/-! Greedy covering by translates. One step: for U in [1, N] some shift t in [0, 2N) covers at least
|U| |A| / (2N) points of U (double counting). Iterating q times leaves at most N (1 - |A|/(2N))^q
points uncovered, which is below 1 for q = ceil(2 N log N / |A|) + 1, and then q |A| <= 4 N log N. -/

theorem greedy_step_aux : ∀ (N : ℕ) (S U : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N →
    U ⊆ Finset.Icc 1 N →
    ∃ t : ℕ, ((U.filter fun x => x + N ∉ S.image (fun b => t + b)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N)) := by
  classical
  intro N S U hN hS hU
  have hfib : ∀ x ∈ U, ((Finset.range (2 * N)).filter
      (fun t => x + N ∈ S.image (fun b => t + b))).card = S.card := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hU hx)
    have he : (Finset.range (2 * N)).filter (fun t => x + N ∈ S.image (fun b => t + b))
        = S.image (fun b => x + N - b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨_, b, hb, h⟩
        exact ⟨b, hb, by omega⟩
      · rintro ⟨b, hb, h⟩
        have hb' := Finset.mem_Icc.mp (hS hb)
        exact ⟨by omega, b, hb, by omega⟩
    rw [he, Finset.card_image_of_injOn]
    intro b hb b' hb' h
    have h1 := Finset.mem_Icc.mp (hS hb)
    have h2 := Finset.mem_Icc.mp (hS hb')
    simp only at h
    omega
  have key : ∑ t ∈ Finset.range (2 * N),
      (U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card = U.card * S.card := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.range (2 * N)) (t := U) (fun t x => x + N ∈ S.image (fun b => t + b))
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
    rw [e, Finset.sum_congr rfl hfib]
    simp
  have hNR : (0 : ℝ) < 2 * N := by positivity
  have hcancel : (2 * (N : ℝ)) * ((U.card : ℝ) * S.card / (2 * N)) = U.card * S.card := by
    field_simp
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (s := Finset.range (2 * N))
    (f := fun _ => (U.card : ℝ) * S.card / (2 * N))
    (g := fun t => ((U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card : ℝ))
    (Finset.nonempty_range_iff.mpr (by omega)) (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum, key]
      push_cast
      rw [hcancel])
  refine ⟨t, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (fun x => x + N ∈ S.image (fun b => t + b))
  have hsplitR : ((U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card : ℝ)
      + ((U.filter (fun x => ¬ x + N ∈ S.image (fun b => t + b))).card : ℝ) = U.card := by
    exact_mod_cast hsplit
  have hring : (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N))
      = U.card - (U.card : ℝ) * S.card / (2 * N) := by ring
  rw [hring]
  show ((U.filter (fun x => ¬ x + N ∈ S.image (fun b => t + b))).card : ℝ) ≤ _
  linarith

theorem iterate_cover_aux (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ q : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 N → ∃ T : Finset ℕ, T.card ≤ q ∧
      ((U.filter (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * N)) ^ q := by
  classical
  have hδ : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    have h1 : (A.card : ℝ) ≤ N := by exact_mod_cast (by omega : A.card ≤ N)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  intro q
  induction q with
  | zero =>
    intro U hU
    exact ⟨∅, by simp, by simp⟩
  | succ q ih =>
    intro U hU
    obtain ⟨T, hT, hR⟩ := ih U hU
    obtain ⟨t, ht⟩ := greedy_step_aux N A
      (U.filter (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))) hN hA
      ((Finset.filter_subset _ _).trans hU)
    refine ⟨insert t T, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    have hsub : U.filter (fun x => ∀ t' ∈ insert t T, x + N ∉ A.image (fun b => t' + b))
        ⊆ (U.filter (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hx.1, fun t' ht' => hx.2 t' (Finset.mem_insert_of_mem ht')⟩,
        hx.2 t (Finset.mem_insert_self _ _)⟩
    have h1 : ((U.filter (fun x => ∀ t' ∈ insert t T,
        x + N ∉ A.image (fun b => t' + b))).card : ℝ)
        ≤ (((U.filter (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans h1 (le_trans ht (le_trans (mul_le_mul_of_nonneg_right hR hδ) (le_of_eq ?_)))
    rw [pow_succ]
    ring

lemma cover :
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ T : Finset ℕ, (T.card : ℝ) * A.card ≤ 4 * N * log N ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ A, x + N = t + y := by
  refine Filter.eventually_atTop.mpr ⟨3, fun N hN A hA hne => ?_⟩
  classical
  have hN0 : 0 < N := by omega
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hApos : 0 < A.card := Finset.card_pos.mpr hne
  have hAR : (0 : ℝ) < A.card := by exact_mod_cast hApos
  have hAne : (A.card : ℝ) ≠ 0 := hAR.ne'
  have hAle : (A.card : ℝ) ≤ N := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    exact_mod_cast (by omega : A.card ≤ N)
  have hx0 : 0 ≤ 2 * (N : ℝ) * Real.log N / A.card :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hAR.le
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈2 * (N : ℝ) * Real.log N / A.card⌉₊ + 1 := ⟨_, rfl⟩
  have hq1 : 2 * (N : ℝ) * Real.log N / A.card < q := by
    rw [hq]
    push_cast
    have := Nat.le_ceil (2 * (N : ℝ) * Real.log N / A.card)
    linarith
  have hq2 : (q : ℝ) ≤ 2 * (N : ℝ) * Real.log N / A.card + 2 := by
    rw [hq]
    push_cast
    have := Nat.ceil_lt_add_one hx0
    linarith
  obtain ⟨T, hT, hR⟩ := iterate_cover_aux N A hN0 hA q (Finset.Icc 1 N) (subset_refl _)
  have hIcc : ((Finset.Icc 1 N).card : ℝ) = N := by
    rw [Nat.card_Icc]
    simp
  rw [hIcc] at hR
  have hδpos : (0 : ℝ) < (A.card : ℝ) / (2 * N) := div_pos hAR (by linarith)
  have hδle : 1 - (A.card : ℝ) / (2 * N) ≤ Real.exp (-((A.card : ℝ) / (2 * N))) := by
    have := Real.add_one_le_exp (-((A.card : ℝ) / (2 * N)))
    linarith
  have hδ0 : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hqδ : Real.log N < q * ((A.card : ℝ) / (2 * N)) := by
    have h := mul_lt_mul_of_pos_right hq1 hδpos
    have e : 2 * (N : ℝ) * Real.log N / A.card * ((A.card : ℝ) / (2 * N)) = Real.log N := by
      field_simp
    linarith
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter
          (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ q := hR
      _ ≤ N * Real.exp (-((A.card : ℝ) / (2 * N))) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle q) (by linarith)
      _ = N * Real.exp (q * (-((A.card : ℝ) / (2 * N)))) := by rw [Real.exp_nat_mul]
      _ < N * Real.exp (-Real.log N) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by linarith)
      _ = 1 := by
          rw [Real.exp_neg, Real.exp_log (by linarith)]
          exact mul_inv_cancel₀ hNne
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card = 0 := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card < 1 := by
      exact_mod_cast hsmall
    omega
  refine ⟨T, ?_, fun x hx => ?_⟩
  · have hTq : (T.card : ℝ) ≤ q := by exact_mod_cast hT
    have e : (2 * (N : ℝ) * Real.log N / A.card + 2) * A.card
        = 2 * (N : ℝ) * Real.log N + 2 * A.card := by
      field_simp
    have h2 : (T.card : ℝ) * A.card ≤ (2 * (N : ℝ) * Real.log N / A.card + 2) * A.card :=
      mul_le_mul_of_nonneg_right (hTq.trans hq2) hAR.le
    have h3 : 2 * (N : ℝ) * 1 ≤ 2 * (N : ℝ) * Real.log N :=
      mul_le_mul_of_nonneg_left hlog1 (by linarith)
    rw [e] at h2
    linarith
  · by_contra hcon
    push_neg at hcon
    have hmem : x ∈ (Finset.Icc 1 N).filter
        (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b)) := by
      refine Finset.mem_filter.mpr ⟨hx, fun t ht hin => ?_⟩
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hin
      exact hcon t ht b hb hbe.symm
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at hmem
    simp at hmem

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- The natural-number supremum defining the extremal cardinality is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

end IntervalPalette

open Erdos142 Filter Real IntervalPalette

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R1.H1 := by
  classical
  intro k hk
  filter_upwards [cover, eventually_gt_atTop (1 : ℕ)] with N hcover hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  obtain ⟨A, hA, hfree, hcard⟩ := extremizer (by omega : 1 < k) N
  rw [← hcard]
  by_cases hn : A.Nonempty
  · obtain ⟨T, hcost, hc⟩ := hcover A hA hn
    have hcov (x : ℕ) (hx : x < N) : ∃ t : T, ∃ y ∈ A, x + 1 + N = t.val + y := by
      obtain ⟨t, ht, hy⟩ := hc (x+1) (Finset.mem_Icc.mpr (by omega))
      exact ⟨⟨t, ht⟩, hy⟩
    let g (x : ℕ) : T := if h : x < N then (hcov x h).choose else
      (hcov 0 (by omega)).choose
    let e := Fintype.equivFin T
    refine ⟨Fintype.card T, ?_, fun x => e (g x), ?_⟩
    · rw [Fintype.card_coe, ← mul_div_assoc, div_le_iff₀ hNR]
      nlinarith [mul_nonneg hl.le hNR.le]
    · rintro ⟨a, d, hd, hend, hmono⟩
      have hpre (i : ℕ) (hi : i < k) :
          ∃ y ∈ A, a + i*d + 1 + N = (g a).val + y := by
        have hle := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
        have hx : a+i*d < N := by omega
        have he := e.injective (hmono i hi)
        rw [← he]
        simpa only [g, dif_pos hx] using (hcov _ hx).choose_spec
      obtain ⟨b, _, hb⟩ := hpre 0 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at hb
      apply no_positive_step (by omega : 1 < k) hfree
      refine ⟨b, d, hd, ?_⟩
      intro i hi
      obtain ⟨y, hy, he⟩ := hpre i hi
      rwa [show b + i*d = y by omega]
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    subst A
    refine ⟨N+1, by simp; positivity, fun x => ⟨x % (N+1), Nat.mod_lt _ (by omega)⟩, ?_⟩
    rintro ⟨a,d,hd,hend,hmono⟩
    have hle := Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
    simp only [one_mul] at hle
    have he := congrArg Fin.val (hmono 1 (by omega))
    change (a+1*d) % (N+1) = a % (N+1) at he
    rw [one_mul, Nat.mod_eq_of_lt (by omega : a+d < N+1),
      Nat.mod_eq_of_lt (by omega : a < N+1)] at he
    omega
