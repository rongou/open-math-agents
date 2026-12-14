import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H1_R2
import Mathlib

namespace UPGap

open Finset Filter

/-- the product of (1 + 1/p) over a finite set of naturals -/
noncomputable def fp (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 + 1 / (p : ℝ))

theorem one_le_fp (S : Finset ℕ) : 1 ≤ fp S := by
  unfold fp
  have h := Finset.prod_le_prod (s := S) (f := fun _ => (1 : ℝ)) (g := fun p : ℕ => 1 + 1 / (p : ℝ))
    (fun _ _ => zero_le_one) (fun p _ => by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith)
  simpa using h

theorem small (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℕ, S.card ≤ k → (∀ p ∈ S, N < p) → fp S ≤ 1 + ε := by
  have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ k) atTop (nhds ((1 + 0) ^ k)) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow k
  have h2 : (1 + 0 : ℝ) ^ k < 1 + ε := by
    simp only [add_zero, one_pow]
    linarith
  obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds h2)).exists
  refine ⟨N, fun S hS hp => ?_⟩
  have hb : (1 : ℝ) ≤ 1 + 1 / ((N : ℝ) + 1) := by
    have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith
  calc fp S ≤ ∏ _p ∈ S, (1 + 1 / ((N : ℝ) + 1)) := by
        unfold fp
        apply Finset.prod_le_prod
        · intro p _
          positivity
        · intro p hpS
          have hNp : (N : ℝ) + 1 ≤ p := by exact_mod_cast hp p hpS
          have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1) hNp
          linarith
    _ = (1 + 1 / ((N : ℝ) + 1)) ^ S.card := by rw [Finset.prod_const]
    _ ≤ (1 + 1 / ((N : ℝ) + 1)) ^ k := pow_le_pow_right₀ hb hS
    _ ≤ 1 + ε := hN.le

theorem gap (K : ℕ) : ∀ R : ℝ, 0 < R → ∃ δ : ℝ, δ < R ∧ ∀ S : Finset ℕ, S.card ≤ K →
    (∀ p ∈ S, 0 < p) → ¬ (δ < fp S ∧ fp S < R) := by
  induction K with
  | zero =>
    intro R hR
    by_cases h1 : 1 < R
    · refine ⟨1, h1, fun S hS _ h => ?_⟩
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      rw [hS0] at h
      simp [fp] at h
    · refine ⟨R / 2, by linarith, fun S _ _ h => ?_⟩
      have := one_le_fp S
      linarith [h.2]
  | succ K ih =>
    intro R hR
    by_cases h1 : 1 < R
    swap
    · refine ⟨R / 2, by linarith, fun S _ _ h => ?_⟩
      have := one_le_fp S
      linarith [h.2]
    obtain ⟨N, hN⟩ := small (K + 1) ((R - 1) / 2) (by linarith)
    have ihp : ∀ p : ℕ, ∃ δ : ℝ, δ < R / (1 + 1 / (p : ℝ)) ∧ ∀ S : Finset ℕ, S.card ≤ K →
        (∀ q ∈ S, 0 < q) → ¬ (δ < fp S ∧ fp S < R / (1 + 1 / (p : ℝ))) :=
      fun p => ih _ (div_pos hR (by positivity))
    choose d hd1 hd2 using ihp
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
    refine ⟨max (1 + (R - 1) / 2)
      ((Finset.range (N + 1)).sup' hne (fun p => d p * (1 + 1 / (p : ℝ)))), ?_, ?_⟩
    · apply max_lt (by linarith)
      rw [Finset.sup'_lt_iff]
      intro p _
      have hpos : (0 : ℝ) < 1 + 1 / (p : ℝ) := by positivity
      exact (lt_div_iff₀ hpos).mp (hd1 p)
    · intro S hS hpos h
      obtain ⟨hlo, hhi⟩ := h
      have hlo1 := lt_of_le_of_lt (le_max_left _ _) hlo
      have hex : ∃ p ∈ S, p ≤ N := by
        by_contra hcon
        push_neg at hcon
        have := hN S hS hcon
        linarith
      obtain ⟨p, hpS, hpN⟩ := hex
      have hpp : (0 : ℝ) < 1 + 1 / (p : ℝ) := by positivity
      have hsplit : (1 + 1 / (p : ℝ)) * fp (S.erase p) = fp S := by
        unfold fp
        exact Finset.mul_prod_erase S (fun q : ℕ => 1 + 1 / (q : ℝ)) hpS
      have hdp : d p * (1 + 1 / (p : ℝ)) < fp S :=
        lt_of_le_of_lt (le_trans
          (Finset.le_sup' (fun p => d p * (1 + 1 / (p : ℝ))) (Finset.mem_range.mpr (by omega)))
          (le_max_right _ _)) hlo
      apply hd2 p (S.erase p)
      · rw [Finset.card_erase_of_mem hpS]
        omega
      · intro q hq
        exact hpos q (Finset.mem_of_mem_erase hq)
      · constructor
        · have h3 : (1 + 1 / (p : ℝ)) * d p < (1 + 1 / (p : ℝ)) * fp (S.erase p) := by
            rw [hsplit]
            linarith [mul_comm (d p) (1 + 1 / (p : ℝ))]
          exact lt_of_mul_lt_mul_left h3 hpp.le
        · rw [lt_div_iff₀ hpp]
          linarith [mul_comm (fp (S.erase p)) (1 + 1 / (p : ℝ))]

theorem bound (A B K : ℕ) (hA : 0 < A) (hB : 0 < B) : ∃ M : ℕ, ∀ m : ℕ, ∀ T : Finset ℕ,
    T.card ≤ K → (∀ p ∈ T, 0 < p) →
    A * (4 ^ m + 1) * (∏ p ∈ T, (1 + p)) = B * 4 ^ m * ∏ p ∈ T, p → m ≤ M := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R * A = B := ⟨B / A, by field_simp⟩
  have hRpos : 0 < R := by
    by_contra h
    push_neg at h
    nlinarith
  obtain ⟨δ, hδ, hgap⟩ := gap K R hRpos
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / (R - δ))
  refine ⟨n, fun m T hT hpos heq => ?_⟩
  by_contra hlt
  have hnm : n < m := by omega
  have heqr : (A : ℝ) * (4 ^ m + 1) * ∏ p ∈ T, ((1 : ℝ) + p) =
      B * 4 ^ m * ∏ p ∈ T, (p : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) heq
    push_cast at h
    exact h
  have hP : (0 : ℝ) < ∏ p ∈ T, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast hpos p hp)
  have hx : ∏ p ∈ T, ((1 : ℝ) + p) = fp T * ∏ p ∈ T, (p : ℝ) := by
    unfold fp
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp
    ring
  rw [hx] at heqr
  have hT4 : (0 : ℝ) < 4 ^ m := by positivity
  have hmain : (A : ℝ) * (4 ^ m + 1) * fp T = B * 4 ^ m := by
    apply mul_right_cancel₀ hP.ne'
    linarith
  apply hgap T hT hpos
  have h4m : (n : ℝ) < 4 ^ m := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hnm.le
    have h3 : (2 : ℝ) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    linarith
  have hW : (0 : ℝ) < (4 ^ m + 1) * A := by positivity
  have e1 : R * 4 ^ m * A = B * 4 ^ m := by rw [mul_right_comm, hR]
  constructor
  · have hpos' : 0 < R - δ := by linarith
    have hd := (div_lt_iff₀ hpos').mp (lt_trans hn h4m)
    have h3 : (δ + δ * 4 ^ m) * A < (R * 4 ^ m) * A :=
      mul_lt_mul_of_pos_right (by linarith) hAr
    have h4 : δ * ((4 ^ m + 1) * A) < fp T * ((4 ^ m + 1) * A) := by linarith
    exact lt_of_mul_lt_mul_right h4 hW.le
  · have e2 : R * ((4 ^ m + 1) * A) = (4 ^ m + 1) * (R * A) := by ring
    have h4 : fp T * ((4 ^ m + 1) * A) < R * ((4 ^ m + 1) * A) := by
      rw [e2, hR]
      linarith
    exact lt_of_mul_lt_mul_right h4 hW.le

end UPGap

open UPGap in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H1_R2.H2 := by
  exact fun A B K hA hB => bound A B K hA hB
