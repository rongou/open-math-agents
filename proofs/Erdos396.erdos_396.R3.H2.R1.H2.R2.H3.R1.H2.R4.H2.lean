import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R4.H2`

Combining the Pomerance AP squarefree sieve (which excludes `p ^ 2 ∣ M * (t + 1) - 1 - i`
for all `p > B` and `i ≤ k` outside `E.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1)`)
with the unique-hit property (a prime `p > B > k` divides at most one block entry `n - i`
among `i ∈ range (k + 1)`), every non-exceptional `t < T` satisfies
`∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1` for all primes `p > B`.
-/

open Finset

private lemma congruence_count_ap {M q c T : ℕ} (hq : Nat.Coprime M q) (hqpos : 0 < q) :
    ((range T).filter (fun t => M * (t + 1) ≡ c [MOD q])).card ≤ T / q + 1 := by
  have hcard : ((range T).filter (fun t => M * (t + 1) ≡ c [MOD q])).card ≤
      (range (T / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun t => t / q)
    · intro t ht
      have ht' := mem_range.mp (mem_filter.mp ht).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro t ht u hu heq
      have he :=
        ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq.symm
      have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
      have ht' := Nat.mod_add_div t q
      have hu' := Nat.mod_add_div u q
      change t / q = u / q at heq
      rw [heq, hmod] at ht'
      omega
  simpa using hcard

private lemma telescoping_sq_sum (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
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
        _ ≤ T / d ^ 2 * d + T / d * (B + L) := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by dsimp [d]; omega)) _
        _ ≤ T / d + T / d * (B + L) := Nat.add_le_add_right hc _
        _ = T / d * d := by dsimp [d]; ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤
      T / B + (L + 1)
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4.H2 := by
  intro k B M T hB hkB hM hMsmooth
  let U := Nat.sqrt (M * T)
  let E := (range (k + 1)).biUnion fun i =>
    (Icc (B + 1) U).biUnion fun p =>
      if p.Prime then (range T).filter (fun t => M * (t + 1) ≡ i + 1 [MOD p ^ 2]) else ∅
  refine ⟨E, ?_, ?_, ?_⟩
  · intro t ht
    simp only [E, mem_biUnion, mem_range, mem_Icc] at ht
    obtain ⟨_, _, _, _, hmem⟩ := ht
    split_ifs at hmem with hp
    · exact (mem_filter.mp hmem).1
    · simp at hmem
  · calc E.card
        ≤ ∑ i ∈ range (k + 1),
            ((Icc (B + 1) U).biUnion fun p =>
              if p.Prime then (range T).filter (fun t => M * (t + 1) ≡ i + 1 [MOD p ^ 2]) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), (T / B + U + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ((Icc (B + 1) U).biUnion _).card
              ≤ ∑ p ∈ Icc (B + 1) U,
                  (if p.Prime then (range T).filter (fun t => M * (t + 1) ≡ i + 1 [MOD p ^ 2]) else ∅).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ p ∈ Icc (B + 1) U, (T / p ^ 2 + 1) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpB : B < p := by have := (mem_Icc.mp hp).1; omega
                split_ifs with hpr
                · have hcop : Nat.Coprime M p := (hpr.coprime_iff_not_dvd.mpr fun hd => by
                    have := hMsmooth p hpr hd; omega).symm
                  exact congruence_count_ap (hcop.pow_right 2) (pow_pos hpr.pos 2)
                · simp
            _ ≤ T / B + U + 1 := by
                by_cases hBU : U ≤ B
                · have hemp : Icc (B + 1) U = ∅ := by
                    ext x; simp only [mem_Icc, Finset.notMem_empty, iff_false]; omega
                  rw [hemp]; simp
                · let L := U - B
                  have hbij : ∑ p ∈ Icc (B + 1) U, (T / p ^ 2 + 1) =
                      ∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1) := by
                    refine Finset.sum_bij (fun p _ => p - (B + 1)) ?_ ?_ ?_ ?_
                    · intro p hp
                      have := mem_Icc.mp hp
                      exact mem_range.mpr (by dsimp [L]; omega)
                    · intro a ha b hb hab
                      have ha' := mem_Icc.mp ha
                      have hb' := mem_Icc.mp hb
                      omega
                    · intro j hj
                      have hj' := mem_range.mp hj
                      exact ⟨B + 1 + j, mem_Icc.mpr ⟨by omega, by dsimp [L] at hj'; omega⟩, by omega⟩
                    · intro p hp
                      have hp' := mem_Icc.mp hp
                      have hpeq : B + (p - (B + 1)) + 1 = p := (by omega); rw [hpeq]
                  rw [hbij]
                  have htel := telescoping_sq_sum T B L (by omega)
                  have hLU : L ≤ U := by dsimp [L]; omega
                  have hsum_le : ∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1) ≤ T / B + L :=
                    (Nat.le_add_right _ _).trans htel
                  exact hsum_le.trans (by omega)
      _ = (k + 1) * (T / B + U + 1) := by simp
  · intro t ht htE
    dsimp only
    intro p hp hpB
    have : Fact p.Prime := ⟨hp⟩
    let n := M * (t + 1) - 1
    have hMt_pos : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
    · obtain ⟨i, hi, hidvd⟩ := hex
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hzero : ∀ j ∈ range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
        intro j hj hji
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        apply padicValNat.eq_zero_of_not_dvd
        intro hjdvd
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hdiff : (n - j) - (n - i) = i - j := by dsimp [n]; omega
          have hd : p ∣ i - j := by rw [← hdiff]; exact Nat.dvd_sub hjdvd hidvd
          have hle := Nat.le_of_dvd (by omega : 0 < i - j) hd
          omega
        · have hdiff : (n - i) - (n - j) = j - i := by dsimp [n]; omega
          have hd : p ∣ j - i := by rw [← hdiff]; exact Nat.dvd_sub hidvd hjdvd
          have hle := Nat.le_of_dvd (by omega : 0 < j - i) hd
          omega
      rw [Finset.sum_eq_single i hzero (fun h => (h hi).elim)]
      have hni_pos : 0 < n - i := by dsimp [n]; omega
      have hnsq : ¬ p ^ 2 ∣ n - i := by
        intro hsq
        apply htE
        have hpsq_le : p ^ 2 ≤ M * T := by
          have h1 : p ^ 2 ≤ n - i := Nat.le_of_dvd hni_pos hsq
          have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
          dsimp [n] at h1; omega
        have hpU : p ≤ U := Nat.le_sqrt.mpr (by simpa [sq] using hpsq_le)
        have hmod : M * (t + 1) ≡ i + 1 [MOD p ^ 2] := by
          obtain ⟨q, hq⟩ := hsq
          have heq : M * (t + 1) = p ^ 2 * q + (i + 1) := by dsimp [n] at hq; omega
          rw [heq]
          simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p ^ 2) q)).add_right (i + 1)
        simp only [E, mem_biUnion, mem_range, mem_Icc]
        refine ⟨i, by omega, p, ⟨by omega, hpU⟩, ?_⟩
        rw [if_pos hp]
        exact mem_filter.mpr ⟨mem_range.mpr ht, hmod⟩
      by_contra hgt
      exact hnsq ((padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr (by omega))
    · push Not at hex
      have hsum0 : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 :=
        Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
      exact hsum0.le.trans (Nat.zero_le 1)

