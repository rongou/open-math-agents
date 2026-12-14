import OMAReductions.R_Erdos396_erdos_396_R7_H2_R2
import Mathlib

open Finset

private lemma congruence_count_ap (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ i [MOD q])).card ≤ T / q + 1 := by
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.1 (mem_filter.1 ht).1
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he :=
      ((mem_filter.1 ht).2.trans (mem_filter.1 hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

private lemma telescoping_sq_sum (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B + L + 1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T / d ^ 2 * d ≤ T / d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B + L := by omega
    have ht : T / d ^ 2 + T / d ≤ T / (B + L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T / d ^ 2 * (B + L) + T / d * (B + L) := Nat.add_mul _ _ _
        _ ≤ T / d + T / d * (B + L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B + L ≤ d)).trans hc) _
        _ = T / d * d := by change _ = T / d * (B + L + 1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤
      T / B + (L + 1)
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R2.H2 := by
  intro k B M T hB2 hkB hM hsm
  let L := Nat.sqrt (M * T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B + j + 1).Prime then
      (range T).filter (fun t => M * (t + 1) ≡ i + 1 [MOD (B + j + 1) ^ 2])
    else ∅
  let bad := (range (k + 1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have hbound (i j : ℕ) : (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      dsimp [hit]
      split
      · rename_i hp
        apply congruence_count_ap
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).2
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have hbnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T / B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => hbound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_sq_sum T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => hbnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t htT ht_not_bad p hp hBp
    haveI : Fact p.Prime := ⟨hp⟩
    let n := M * (t + 1) - 1
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hkn : k < n := by dsimp [n]; omega
    have hnot_sq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i := by
      intro i hik hsq
      apply ht_not_bad
      have htM : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M htT
      have hterm : 0 < M * (t + 1) - 1 - i := by omega
      have hcut : p ≤ Nat.sqrt (M * T) :=
        Nat.le_sqrt'.2 ((Nat.le_of_dvd hterm hsq).trans (by dsimp [n] at hsq; omega))
      let j := p - (B + 1)
      have hj : B + j + 1 = p := by dsimp [j]; omega
      have hjL : j < L := by dsimp [j, L]; omega
      apply mem_biUnion.2 ⟨i, mem_range.2 (by omega), ?_⟩
      apply mem_biUnion.2 ⟨j, mem_range.2 hjL, ?_⟩
      dsimp [hit]
      rw [hj, if_pos hp]
      apply mem_filter.2 ⟨mem_range.2 htT, ?_⟩
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by omega)).2
      convert hsq using 1
      dsimp [n]
      omega
    by_cases hpdvd : p ∣ n.descFactorial (k + 1)
    · have hpdvd' : p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := hpdvd
      rw [if_pos hpdvd']
      by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
      · obtain ⟨i, hi, hidvd⟩ := hex
        have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
        have hzero : ∀ j ∈ range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
          intro j hj hji
          have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
          apply padicValNat.eq_zero_of_not_dvd
          intro hjdvd
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · have hdiff : (n - j) - (n - i) = i - j := by omega
            have hd : p ∣ i - j := by rw [← hdiff]; exact Nat.dvd_sub hjdvd hidvd
            have hle := Nat.le_of_dvd (by omega : 0 < i - j) hd
            omega
          · have hdiff : (n - i) - (n - j) = j - i := by omega
            have hd : p ∣ j - i := by rw [← hdiff]; exact Nat.dvd_sub hidvd hjdvd
            have hle := Nat.le_of_dvd (by omega : 0 < j - i) hd
            omega
        change ∑ j ∈ range (k + 1), padicValNat p (n - j) ≤ 1
        rw [sum_eq_single i hzero (fun h => (h hi).elim)]
        have hni_ne : n - i ≠ 0 := by omega
        by_contra hgt
        push_neg at hgt
        exact hnot_sq i hik ((padicValNat_dvd_iff_le hni_ne).2 (by omega))
      · push_neg at hex
        have hsum0 : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 :=
          sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
        change ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1
        omega
    · have hpdvd' : ¬ p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := hpdvd
      rw [if_neg hpdvd']
      have hsum0 : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
        apply sum_eq_zero
        intro i hi
        apply padicValNat.eq_zero_of_not_dvd
        intro hidvd
        apply hpdvd
        rw [Nat.descFactorial_eq_prod_range]
        exact hidvd.trans (dvd_prod_of_mem _ hi)
      change ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 0
      omega
