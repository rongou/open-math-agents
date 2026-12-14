import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R4
import Mathlib

open Finset

private lemma congruence_count_ap (M T q i : ℕ) (hq : q.Coprime M) :
    ((Finset.range T).filter (fun t => M * (t + 1) ≡ i [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← Finset.card_range (T / q + 1)]
  apply Finset.card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he :=
      ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

private lemma telescoping_sq_sum (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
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
    change (∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤
      T / B + (L + 1)
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R4.H2 := by
  classical
  intro k B M T hB2 hkB hM hsm
  let L := Nat.sqrt (M * T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B + j + 1).Prime then
      (Finset.range T).filter (fun t => M * (t + 1) ≡ i + 1 [MOD (B + j + 1) ^ 2])
    else ∅
  let bad := (Finset.range (k + 1)).biUnion (fun i => (Finset.range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have hbound (i j : ℕ) : (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      dsimp [hit]
      split
      · rename_i hp
        apply congruence_count_ap
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have hbnd (i : ℕ) : ((Finset.range L).biUnion (hit i)).card ≤ T / B + L := by
      apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_sum (fun j _ => hbound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_sq_sum T B L (by omega))
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum (fun i _ => hbnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t htT ht_not_bad i hik p hp hBp hsq
    apply ht_not_bad
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have htM : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M htT
    have hterm : 0 < M * (t + 1) - 1 - i := by omega
    have hcut : p ≤ Nat.sqrt (M * T) :=
      Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p - (B + 1)
    have hj : B + j + 1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j, L]; omega
    apply Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjL, ?_⟩
    dsimp [hit]
    rw [hj, if_pos hp]
    apply Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1
    omega
