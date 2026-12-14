import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R1

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R9.H2.R1.H1 (identical hypothesis statement).

namespace OMA.P_Erdos396_erdos_396_R9_H2_R1_H1

open Finset
open scoped BigOperators Classical


private lemma div_sq_step (T j : ℕ) (hj : 0 < j) :
    T / (j + 1) + T / (j + 1) ^ 2 ≤ T / j := by
  rw [Nat.le_div_iff_mul_le hj]
  have h1 : T / (j + 1) * (j + 1) ≤ T := Nat.div_mul_le_self T (j + 1)
  have h2 : T / (j + 1) ^ 2 * (j + 1) ^ 2 ≤ T := Nat.div_mul_le_self T ((j + 1) ^ 2)
  have h3 : T / (j + 1) ^ 2 * (j + 1) ≤ T / (j + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < j + 1)]
    calc T / (j + 1) ^ 2 * (j + 1) * (j + 1) = T / (j + 1) ^ 2 * (j + 1) ^ 2 := by ring
      _ ≤ T := h2
  have h4 : T / (j + 1) ^ 2 * j ≤ T / (j + 1) ^ 2 * (j + 1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

private lemma div_sq_telescope (T B l : ℕ) (hB : 0 < B) :
    (∑ j ∈ Finset.range l, T / (B + j + 1) ^ 2) + T / (B + l) ≤ T / B := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ]
    have hstep := div_sq_step T (B + l) (by omega)
    rw [show B + (l + 1) = B + l + 1 by omega]
    omega

private theorem h1_81420 :
    ∀ k B M T : ℕ, k + 1 < M → 2 ≤ B → k < B →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
        ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad := by
  intro k B M T hM hB2 hkB hMprim
  let S := Nat.sqrt (M * T)
  let P := (Finset.Ioc B S).filter Nat.Prime
  let hit : ℕ → ℕ → Finset ℕ := fun i p =>
    (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)
  let bad : Finset ℕ := (Finset.range (k + 1)).biUnion (fun i => P.biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · -- Bound card of each hit i p by T / p^2 + 1
    have hhit_le : ∀ i ∈ Finset.range (k + 1), ∀ p ∈ P, (hit i p).card ≤ T / p ^ 2 + 1 := by
      intro i hi p hpP
      have hi_le : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpP).2
      have hp_gtB : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1
      have hp_ndvdM : ¬ p ∣ M := fun hd => by linarith [hMprim p hp_pr hd]
      have hcop : Nat.Coprime (p ^ 2) M := (hp_pr.coprime_iff_not_dvd.mpr hp_ndvdM).pow_left 2
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_pr.pos 2
      -- Map t ↦ t / p^2 injects hit i p into range (T / p^2 + 1)
      have hinj : Set.InjOn (fun t => t / p ^ 2) (hit i p : Set ℕ) := by
        intro t1 ht1 t2 ht2 hdiv
        have hd1 : p ^ 2 ∣ M * (t1 + 1) - 1 - i := (Finset.mem_filter.mp ht1).2
        have hd2 : p ^ 2 ∣ M * (t2 + 1) - 1 - i := (Finset.mem_filter.mp ht2).2
        have hpos1 : 1 + i ≤ M * (t1 + 1) := by nlinarith
        have hpos2 : 1 + i ≤ M * (t2 + 1) := by nlinarith
        have hmod : t1 % p ^ 2 = t2 % p ^ 2 := by
          wlog hle : t1 ≤ t2 generalizing t1 t2
          · exact (this ht2 ht1 hdiv.symm hd2 hd1 hpos2 hpos1 (by omega)).symm
          have hsub_eq : (M * (t2 + 1) - 1 - i) - (M * (t1 + 1) - 1 - i) = M * (t2 - t1) := by
            have h1 : M * (t1 + 1) ≤ M * (t2 + 1) := Nat.mul_le_mul_left M (by omega)
            have h2 : M * (t2 + 1) - M * (t1 + 1) = M * (t2 - t1) := by
              rw [← Nat.mul_sub]; congr 1; omega
            omega
          have hdsub : p ^ 2 ∣ M * (t2 - t1) := by
            rw [← hsub_eq]; exact Nat.dvd_sub hd2 hd1
          have hdt : p ^ 2 ∣ t2 - t1 := hcop.dvd_of_dvd_mul_left hdsub
          obtain ⟨q, hq⟩ := hdt
          have ht2eq : t2 = t1 + p ^ 2 * q := by omega
          rw [ht2eq, Nat.add_mul_mod_self_left]
        have he1 := Nat.div_add_mod t1 (p ^ 2)
        have he2 := Nat.div_add_mod t2 (p ^ 2)
        dsimp only at hdiv
        rw [← he1, ← he2, hdiv, hmod]
      have hmaps : Set.MapsTo (fun t => t / p ^ 2) (hit i p : Set ℕ) (Finset.range (T / p ^ 2 + 1) : Set ℕ) := by
        intro t ht
        have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htT.le)))
      have hle := Finset.card_le_card_of_injOn (fun t => t / p ^ 2) hmaps hinj
      simpa using hle
    have hP_sum : ∀ i ∈ Finset.range (k + 1), (P.biUnion (hit i)).card ≤ T / B + S + 1 := by
      intro i hi
      calc (P.biUnion (hit i)).card
          ≤ ∑ p ∈ P, (hit i p).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := Finset.sum_le_sum (fun p hp => hhit_le i hi p hp)
        _ ≤ ∑ p ∈ Finset.Ioc B S, (T / p ^ 2 + 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∑ p ∈ Finset.Ioc B S, T / p ^ 2) + (Finset.Ioc B S).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ T / B + S + 1 := by
            have hcard : (Finset.Ioc B S).card ≤ S := by simp [Nat.card_Ioc]
            have hsum_div : ∑ p ∈ Finset.Ioc B S, T / p ^ 2 ≤ T / B := by
              by_cases hBS : S ≤ B
              · rw [Finset.Ioc_eq_empty (by omega)]; simp
              · have heq : Finset.Ioc B S = (Finset.range (S - B)).image (fun j => B + j + 1) := by
                  ext p
                  simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨p - B - 1, by omega, by omega⟩
                  · rintro ⟨j, hj, rfl⟩; omega
                rw [heq, Finset.sum_image (fun a _ b _ h => by omega)]
                have htel := div_sq_telescope T B (S - B) (by omega)
                exact (Nat.le_add_right _ _).trans htel
            omega
    calc bad.card
        ≤ ∑ i ∈ Finset.range (k + 1), (P.biUnion (hit i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + S + 1) := Finset.sum_le_sum hP_sum
      _ = (k + 1) * (T / B + S + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro t ht i hi p hp hBp hdvd
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hdvd⟩⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, ?_⟩, hp⟩
    have hM1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hpos : 0 < M * (t + 1) - 1 - i := by omega
    have hp2_le : p ^ 2 ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
    have hleMT : p * p ≤ M * T := by
      have h1 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      have h2 : p ^ 2 ≤ M * T := by omega
      simpa [sq] using h2
    exact Nat.le_sqrt.mpr hleMT

end OMA.P_Erdos396_erdos_396_R9_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1.H1 :=
  OMA.P_Erdos396_erdos_396_R9_H2_R1_H1.h1_81420
