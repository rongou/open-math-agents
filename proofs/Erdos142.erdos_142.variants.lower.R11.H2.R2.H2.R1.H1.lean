import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1
import Mathlib

/-! A greedy translate cover for subsets of exponential intervals. -/

open Real Filter

-- Greedy cover adapted from R48.H1.R1 and its H2 proof.
-- Credit: @bennybuoy and @futurum-dev
private lemma greedy_step :
  ∀ (N : ℕ) (S U : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N → U ⊆ Finset.Icc 1 N →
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

/-- After q shifts the number of uncovered points is exponentially small in q. -/
private lemma iterate_shifts {N : ℕ} {S : Finset ℕ}
    (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N) (q : ℕ)
    (U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ (shifts : Fin q → ℕ) (R : Finset ℕ),
      (R.card : ℝ) ≤ U.card * Real.exp (-(q : ℝ) * (S.card / (2 * (N : ℝ)))) ∧
      ∀ x ∈ U, x ∉ R → ∃ i : Fin q, ∃ b ∈ S, x + N = shifts i + b := by
  classical
  let δ : ℝ := S.card / (2 * (N : ℝ))
  change ∃ (shifts : Fin q → ℕ) (R : Finset ℕ), (R.card : ℝ) ≤ U.card * exp (-↑q * δ) ∧ _
  induction q generalizing U with
  | zero =>
    exact ⟨Fin.elim0, U, by simp, fun x hx hn => (hn hx).elim⟩
  | succ q ih =>
    obtain ⟨t, ht⟩ := greedy_step N S U hN hS hU
    let V := U.filter fun x => x + N ∉ S.image (fun b => t + b)
    have hV : (V.card : ℝ) ≤ U.card * exp (-δ) := by
      exact ht.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-δ)] : 1 - δ ≤ exp (-δ)) (Nat.cast_nonneg _))
    obtain ⟨shifts, R, hR, hcover⟩ := ih V ((Finset.filter_subset _ _).trans hU)
    refine ⟨Fin.cons t shifts, R, ?_, ?_⟩
    · calc
        _ ≤ (U.card * exp (-δ)) * exp (-↑q * δ) :=
          hR.trans (mul_le_mul_of_nonneg_right hV (exp_pos _).le)
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
    · intro x hx hnot
      by_cases hv : x ∈ V
      · obtain ⟨i, b, hb, he⟩ := hcover x hv hnot
        exact ⟨i.succ, b, hb, by simpa using he⟩
      · have hm : x + N ∈ S.image (fun b => t + b) := by
          by_contra hn
          exact hv (Finset.mem_filter.mpr ⟨hx, hn⟩)
        obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
        exact ⟨0, b, hb, by simpa using he.symm⟩

private lemma cover_of_threshold (N q : ℕ) (S : Finset ℕ)
    (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N)
    (hmass : 2 * (N : ℝ) * log N < (q : ℝ) * S.card) :
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N,
      ∃ i : Fin q, ∃ b ∈ S, x + N = shifts i + b := by
  obtain ⟨shifts, R, hR, hcover⟩ := iterate_shifts hN hS q (Finset.Icc 1 N) (fun _ hx => hx)
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : log N < (q : ℝ) * (S.card / (2 * (N : ℝ))) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  have hsmall : (R.card : ℝ) < 1 := calc
    _ ≤ (N : ℝ) * exp (-(q : ℝ) * (S.card / (2 * (N : ℝ)))) := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hR
    _ < (N : ℝ) * exp (-log N) := by
      apply mul_lt_mul_of_pos_left _ hp
      exact Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hp]; exact mul_inv_cancel₀ hp.ne'
  have hcard : R.card < 1 := by exact_mod_cast hsmall
  have hzero : R = ∅ := Finset.card_eq_zero.mp (by omega)
  exact ⟨shifts, fun x hx => hcover x hx (by simp [hzero])⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1.H1 := by
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.log 4 / δ)
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with n hmn hn
  intro S hS hd
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : 2 * Real.log 4 < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (hm.trans_le (by exact_mod_cast hmn))
  have hp : (0 : ℝ) < 4 ^ n := by positivity
  rw [← mul_div_assoc, lt_div_iff₀ hp] at hd
  have mass : 2 * (4 ^ n : ℕ) * Real.log (4 ^ n : ℕ) <
      ((n ^ 3 : ℕ) : ℝ) * S.card := by
    push_cast
    rw [Real.log_pow]
    nlinarith [mul_lt_mul_of_pos_right hc (mul_pos hpos hp),
      mul_lt_mul_of_pos_left hd (sq_pos_of_pos hpos)]
  obtain ⟨t, ht⟩ := cover_of_threshold (4 ^ n) (n ^ 3) S (by positivity) hS mass
  refine ⟨fun i => ((4 ^ n : ℕ) : ℤ) - t i, ?_⟩
  intro x hx
  obtain ⟨i, y, hy, he⟩ := ht x hx
  refine ⟨i, y, hy, ?_⟩
  change (y : ℤ) = x + (((4 ^ n : ℕ) : ℤ) - t i)
  omega
