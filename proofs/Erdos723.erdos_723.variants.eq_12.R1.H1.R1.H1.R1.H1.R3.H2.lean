import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3
import Mathlib

/- Conditional 137-to-138 extension for order 12.
   Adapts the frame and edge-model proofs from PR 101570 at deficiency 20.
   The squared Gram bound, projection estimate, low-deficit propagation
   and common reflection replace the deficiency-19 arguments. -/

-- Seed137Frame
/- Adapted from the Left to Solve R3 reduction (PR 101570).
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
   Standalone check with the original OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.H2 definition and dimension-independent
   helpers. The new seed has deficiency 20 and the frame uses 149 = 137+12. -/
namespace Seed137Frame
open Finset
open scoped BigOperators
section Incidence

lemma sum_delta_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) = 260 := by
  have hsum := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.sum_deg_eq S hsize
  rw [hcard] at hsum
  have hle : ∀ x : Fin 157, (S.filter (x ∈ ·)).card ≤ 13 := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet
  have hadd : (∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card)) +
      ∑ x : Fin 157, (S.filter (x ∈ ·)).card = ∑ _x : Fin 157, 13 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hle x)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
  omega

lemma sum_delta_sq_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 = 640 := by
  have h1 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ)) = 13 * 137 := by
    exact_mod_cast (hcard ▸ OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.sum_deg_eq S hsize)
  have h2 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ) *
      (((S.filter (x ∈ ·)).card : ℤ) - 1)) = 137 * 136 := by
    have hn := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.sum_deg_mul_pred_eq S hmeet
    rw [hcard] at hn
    have hcast : ∀ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ) =
        ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      cases h : (S.filter (x ∈ ·)).card with
      | zero => simp
      | succ k => push_cast; ring
    have hz : (∑ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ)) =
        ((137 * 136 : ℕ) : ℤ) := by exact_mod_cast hn
    simp_rw [hcast] at hz
    simpa using hz
  have hsq : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 640 := by
    have hterm : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 =
        169 - 25 * ((S.filter (x ∈ ·)).card : ℤ) +
          ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      have hle := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet x
      rw [Nat.cast_sub hle]
      push_cast
      ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  exact_mod_cast hsq

lemma sum_delta_excess_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 120 := by
  have h1 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 260 := by
    exact_mod_cast sum_delta_eq S hcard hsize hmeet
  have h2 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 640 := by
    exact_mod_cast sum_delta_sq_eq S hcard hsize hmeet
  have hterm : ∀ x : Fin 157,
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) * (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) =
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 -
        2 * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := fun _ => by ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  linarith

lemma hole_delta_sum (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    ∑ y ∈ univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L),
        (13 - (S.filter (y ∈ ·)).card) =
      (13 - (S.filter (x ∈ ·)).card) * (32 - (13 - (S.filter (x ∈ ·)).card)) := by
  classical
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  let D := S.filter (x ∈ ·)
  let Bbar := S.filter (x ∉ ·)
  have hBbar : Bbar.card = 137 - D.card := by
    have hdisj : Disjoint D Bbar := disjoint_left.mpr fun L h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : D ∪ Bbar = S := by ext L; simp only [D, Bbar, mem_union, mem_filter]; tauto
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hcard] at h
    omega
  have hsum_deg : ∑ y ∈ H, (S.filter (y ∈ ·)).card =
      (13 - D.card) * Bbar.card := by
    have h1 : ∀ y ∈ H, (S.filter (y ∈ ·)).card = ∑ L ∈ Bbar, if y ∈ L then 1 else 0 := by
      intro y hy
      rw [← card_filter]
      congr 1
      ext L
      simp only [mem_filter, Bbar]
      have hy' := (mem_filter.mp hy).2
      constructor
      · rintro ⟨hLS, hyL⟩
        exact ⟨⟨hLS, fun hxL => hy'.2 L hLS hxL hyL⟩, hyL⟩
      · rintro ⟨⟨hLS, _⟩, hyL⟩
        exact ⟨hLS, hyL⟩
    rw [sum_congr rfl h1, sum_comm]
    have hL : ∀ L ∈ Bbar, (∑ y ∈ H, if y ∈ L then 1 else 0) = 13 - D.card := by
      intro L hL
      obtain ⟨hLS, hxL⟩ := mem_filter.mp hL
      have hcard_eq : (∑ y ∈ H, if y ∈ L then 1 else 0) = (L ∩ H).card := by
        rw [← card_filter]; congr 1; ext y; simp [and_comm]
      rw [hcard_eq]
      let J := D.biUnion fun M => M.erase x
      have hdisj : (D : Set (Finset (Fin 157))).PairwiseDisjoint fun M => L ∩ M.erase x := by
        intro M hM K hK hne
        have hM' := mem_filter.mp hM
        have hK' := mem_filter.mp hK
        apply disjoint_left.mpr
        intro z hzM hzK
        have h1 := card_eq_one_iff_existsUnique.mp (hmeet M hM'.1 K hK'.1 hne)
        exact (mem_erase.mp (mem_inter.mp hzM).2).1 (h1.unique
          (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hzM).2).2,
            (mem_erase.mp (mem_inter.mp hzK).2).2⟩)
          (mem_inter.mpr ⟨hM'.2, hK'.2⟩))
      have hLJ : (L ∩ J).card = D.card := by
        rw [inter_biUnion, card_biUnion hdisj]
        have heach : ∀ M ∈ D, (L ∩ M.erase x).card = 1 := fun M hM => by
          have hM' := mem_filter.mp hM
          have e : L ∩ M.erase x = L ∩ M := by
            ext z; by_cases hz : z = x
            · subst hz; simp [hxL]
            · simp [hz]
          rw [e]
          exact hmeet L hLS M hM'.1 (fun h => hxL (h ▸ hM'.2))
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_one]
      have hLH : L ∩ H = L \ J := by
        ext z
        simp only [mem_inter, mem_sdiff, H, J, mem_filter, mem_univ, true_and, mem_biUnion,
          mem_erase, not_exists, not_and]
        constructor
        · rintro ⟨hzL, hzx, hno⟩
          exact ⟨hzL, fun M hM _ hzM => hno M (mem_filter.mp hM).1 (mem_filter.mp hM).2 hzM⟩
        · rintro ⟨hzL, hno⟩
          have hzx : z ≠ x := fun h => hxL (h ▸ hzL)
          exact ⟨hzL, hzx, fun M hMS hxM hzM => hno M (mem_filter.mpr ⟨hMS, hxM⟩) hzx hzM⟩
      rw [hLH]
      have hsplit := card_sdiff_add_card_inter L J
      rw [hLJ, hsize L hLS] at hsplit
      omega
    rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_comm]
  have hle : ∀ y ∈ H, (S.filter (y ∈ ·)).card ≤ 13 := fun y _ => OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet y
  have hadd : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) +
      ∑ y ∈ H, (S.filter (y ∈ ·)).card = 13 * H.card := by
    rw [← sum_add_distrib, show (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card + (S.filter (y ∈ ·)).card)) =
      ∑ _y ∈ H, 13 from sum_congr rfl fun y hy => Nat.sub_add_cancel (hle y hy),
      sum_const, smul_eq_mul, mul_comm]
  have hHcard : H.card = 12 * (13 - D.card) := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.holes_card S hsize hmeet x
  have hDle : D.card ≤ 13 := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet x
  rw [hsum_deg, hBbar, hHcard] at hadd
  -- Arithmetic: sum + (13 - D) * (137 - D) = 156 * (13 - D)
  have hgoal : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) + (13 - D.card) * (137 - D.card) =
      (13 - D.card) * (32 - (13 - D.card)) + (13 - D.card) * (137 - D.card) := by
    rw [hadd]
    zify [hDle, show D.card ≤ 137 by omega, show 13 - D.card ≤ 32 by omega]
    ring
  exact Nat.add_right_cancel hgoal

lemma delta_le_8 (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) (x : Fin 157) :
    13 - (S.filter (x ∈ ·)).card ≤ 8 := by
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have hsum := hole_delta_sum S hcard hsize hmeet x
  have hlb : 2 * H.card ≤ ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) := by
    calc 2 * H.card = ∑ _y ∈ H, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) :=
        sum_le_sum fun y hy => OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.hole_delta_ge_two S hsize hmeet hno12 hy
  rw [hsum, OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.holes_card S hsize hmeet x] at hlb
  by_contra hgt
  push Not at hgt
  have h1 : 13 - (S.filter (x ∈ ·)).card ≤ 13 := Nat.sub_le _ _
  have h2 : 13 - (S.filter (x ∈ ·)).card ≤ 32 := by omega
  zify [h2] at hlb
  nlinarith

lemma card_roots_ge_70 (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    70 ≤ (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card := by
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  have hsum1 : 2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) = 260 := by
    have htot : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 260 := by
      exact_mod_cast sum_delta_eq S hcard hsize hmeet
    rw [← htot]
    have hpart : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
        (if x ∈ R then 2 else 0) + (if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) := by
      intro x
      have hle := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet x
      have hne12 := hno12 x
      by_cases h11 : (S.filter (x ∈ ·)).card = 11
      · have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, h11⟩
        have hxX : x ∉ X := by simp [X, h11]
        simp [hxR, hxX, h11]
      · have hxR : x ∉ R := by simp [R, h11]
        by_cases h13 : (S.filter (x ∈ ·)).card = 13
        · have hxX : x ∉ X := by simp [X, h13]
          simp [hxR, hxX, h13]
        · have hxX : x ∈ X := by simp [X]; omega
          simp [hxR, hxX]
    have hsplit : ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
        2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
      have hRsum : (∑ x : Fin 157, if x ∈ R then (2 : ℤ) else 0) = 2 * (R.card : ℤ) := by
        rw [← sum_subset (subset_univ R) (fun x _ hx => if_neg hx),
          sum_congr rfl (fun x hx => if_pos hx), sum_const, nsmul_eq_mul]; ring
      have hXsum : (∑ x : Fin 157, if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) =
          ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
        rw [← sum_subset (subset_univ X) (fun x _ hx => if_neg hx)]
        exact sum_congr rfl fun x hx => if_pos hx
      rw [sum_congr rfl fun x _ => hpart x, sum_add_distrib, hRsum, hXsum]
    linarith
  have hsumW : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 120 := by
    have htot := sum_delta_excess_eq S hcard hsize hmeet
    rw [← htot, ← sum_subset (subset_univ X)]
    intro x _ hxX
    have hle := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet x
    have hne12 := hno12 x
    simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
    have h02 : 13 - (S.filter (x ∈ ·)).card = 0 ∨ 13 - (S.filter (x ∈ ·)).card = 2 := by omega
    rcases h02 with h | h <;> simp [h]
  have hdiff : 0 ≤ ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) := by
    apply sum_nonneg
    intro x hx
    have hge : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
    apply mul_nonneg <;> omega
  have hrel : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) =
      120 - ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
    rw [← hsumW, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change 70 ≤ R.card
  omega

lemma root_deg_ge_12 (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    {r : Fin 157} (hr : (S.filter (r ∈ ·)).card = 11) :
    12 ≤ (univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L)).card := by
  let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
  let HR := H.filter (fun y => (S.filter (y ∈ ·)).card = 11)
  let HX := H.filter (fun y => (S.filter (y ∈ ·)).card ≠ 11)
  have hsum := hole_delta_sum S hcard hsize hmeet r
  have hHcard := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.holes_card S hsize hmeet r
  rw [hr] at hsum hHcard
  change ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) = (13 - 11) * (32 - (13 - 11)) at hsum
  change H.card = 12 * (13 - 11) at hHcard
  have hXge : ∀ y ∈ HX, 3 ≤ 13 - (S.filter (y ∈ ·)).card := by
    intro y hy
    have h1 := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.hole_delta_ge_two S hsize hmeet hno12 (mem_filter.mp hy).1
    have h2 : (S.filter (y ∈ ·)).card ≠ 11 := (mem_filter.mp hy).2
    have h3 := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet y
    omega
  have hsplit : ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) =
      (∑ y ∈ HR, (13 - (S.filter (y ∈ ·)).card)) + ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) :=
    (sum_filter_add_sum_filter_not H (fun y => (S.filter (y ∈ ·)).card = 11) _).symm
  have hHRsum : ∑ y ∈ HR, (13 - (S.filter (y ∈ ·)).card) = 2 * HR.card := by
    have h2 : ∀ y ∈ HR, 13 - (S.filter (y ∈ ·)).card = 2 := fun y hy => by
      have := (mem_filter.mp hy).2; omega
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hHXsum : 3 * HX.card ≤ ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) := by
    calc 3 * HX.card = ∑ _y ∈ HX, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hXge
  have hcards : HR.card + HX.card = H.card := by
    have hdisj : Disjoint HR HX := disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : HR ∪ HX = H := by ext y; simp only [HR, HX, mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  have heqHR : HR = univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L) := by
    ext s; simp only [HR, H, mem_filter, mem_univ, true_and]; tauto
  rw [← heqHR]
  omega

end Incidence

section EuclideanFrame

lemma exists_frame_137 (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      Module.finrank ℝ V = 20 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 20 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0) := by
  classical
  -- Linear map A : EuclideanSpace ℝ (Fin 157) →ₗ[ℝ] ({L // L ∈ S} → ℝ)
  let A : EuclideanSpace ℝ (Fin 157) →ₗ[ℝ] ({L : Finset (Fin 157) // L ∈ S} → ℝ) :=
    { toFun := fun w L => ∑ p ∈ L.1, w.ofLp p
      map_add' := fun x y => by ext L; simp [sum_add_distrib]
      map_smul' := fun c x => by ext L; simp [mul_sum] }
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := LinearMap.ker A
  -- Point degree vector r and deficiency vector delta in ℝ
  let r : Fin 157 → ℝ := fun p => ((S.filter (p ∈ ·)).card : ℝ)
  let delta : Fin 157 → ℝ := fun p => ((13 - (S.filter (p ∈ ·)).card : ℕ) : ℝ)
  have hdelta_eq : ∀ p, delta p = 13 - r p := fun p => by
    simp only [delta, r]
    rw [Nat.cast_sub (OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet p)]
    norm_num
  have hsum_r_block : ∀ L ∈ S, ∑ p ∈ L, r p = 149 := by
    intro L hL
    have hr_sum : ∑ p ∈ L, (S.filter (p ∈ ·)).card = 149 := by
      have h1 : ∀ p ∈ L, (S.filter (p ∈ ·)).card = ∑ M ∈ S, if p ∈ M then 1 else 0 := fun p _ => by
        rw [card_filter]
      rw [sum_congr rfl h1, sum_comm]
      have hM : ∀ M ∈ S, (∑ p ∈ L, if p ∈ M then 1 else 0) = if M = L then 13 else 1 := by
        intro M hM
        have hcard' : (∑ p ∈ L, if p ∈ M then 1 else 0) = (L ∩ M).card := by
          rw [← card_filter]; rfl
        rw [hcard']
        by_cases hML : M = L
        · subst hML; simp [hsize M hM]
        · simp [hML, hmeet L hL M hM (Ne.symm hML)]
      rw [sum_congr rfl hM]
      have hsplit : ∑ M ∈ S, (if M = L then (13 : ℕ) else 1) = 12 + S.card := by
        have h1 : ∀ M ∈ S, (if M = L then (13 : ℕ) else 1) = (if M = L then 12 else 0) + 1 :=
          fun M _ => by split_ifs <;> rfl
        rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq', if_pos hL, sum_const, smul_eq_mul, mul_one]
      rw [hsplit, hcard]
    have hcast : ((∑ p ∈ L, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = 149 := by exact_mod_cast hr_sum
    simpa [r] using hcast
  have hsum_r_L : ∀ L ∈ S, ∑ p ∈ L, r p = 149 := hsum_r_block
  -- Surjectivity of A gives finrank ℝ V = 20
  have hA_surj : Function.Surjective A := by
    intro b
    let sB : ℝ := ∑ L : {L // L ∈ S}, b L
    let w : EuclideanSpace ℝ (Fin 157) :=
      WithLp.toLp 2 (fun p : Fin 157 =>
        (1 / 12 : ℝ) * (∑ L : {L // L ∈ S}, if p ∈ L.1 then b L else 0) -
          (1 / 1788 : ℝ) * sB * r p)
    refine ⟨w, ?_⟩
    ext ⟨L, hL⟩
    change ∑ p ∈ L, ((1 / 12 : ℝ) * (∑ M : {M // M ∈ S}, if p ∈ M.1 then b M else 0) -
      (1 / 1788 : ℝ) * sB * r p) = b ⟨L, hL⟩
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsum_r_L L hL]
    have hswap : ∑ p ∈ L, ∑ M : {M // M ∈ S}, (if p ∈ M.1 then b M else 0) =
        ∑ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro M _
      have hcard' : (∑ p ∈ L, if p ∈ M.1 then b M else 0) = ((L ∩ M.1).card : ℝ) * b M := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl
      rw [hcard']
      by_cases hML : M.1 = L
      · simp [hML, hsize L hL]
      · simp [hML, hmeet L hL M.1 M.2 (Ne.symm hML)]
    rw [hswap]
    have hsplit : ∑ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) =
        12 * b ⟨L, hL⟩ + sB := by
      have h1 : ∀ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) =
          (if M = ⟨L, hL⟩ then 12 * b M else 0) + b M := by
        intro M
        by_cases h : M = ⟨L, hL⟩
        · subst h; simp; ring
        · have hne : M.1 ≠ L := fun h1 => h (Subtype.ext h1)
          simp [h, hne]
      simp_rw [h1, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      rfl
    rw [hsplit]
    ring
  have hfinrank_V : Module.finrank ℝ V = 20 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A
    have hrange : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr hA_surj
    have htop : Module.finrank ℝ (LinearMap.range A) = 137 := by
      rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_coe, hcard]
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin 157)) = 157 := by
      rw [finrank_euclideanSpace_fin]
    have hker : Module.finrank ℝ (LinearMap.ker A) = Module.finrank ℝ V := rfl
    omega
  -- Construct y0 = 1 - (13/149) r in V
  let y0 : EuclideanSpace ℝ (Fin 157) := WithLp.toLp 2 (fun p => 1 - (13 / 149 : ℝ) * r p)
  have hy0_V : y0 ∈ V := by
    change A y0 = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (1 - (13 / 149 : ℝ) * r p) = 0
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL, ← mul_sum, hsum_r_L L hL]
    norm_num
  have hsum_r : ∑ p : Fin 157, r p = 13 * 137 := by
    have h := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.sum_deg_eq S hsize; rw [hcard] at h
    have hcast : ((∑ p : Fin 157, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = ((13 * 137 : ℕ) : ℝ) := by
      exact_mod_cast h
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hsum_r_sq : ∑ p : Fin 157, r p ^ 2 = 137 * 149 := by
    have h2 := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.sum_deg_mul_pred_eq S hmeet; rw [hcard] at h2
    have hz1 : (∑ p : Fin 157, r p) = 13 * 137 := hsum_r
    have hz2 : ∑ p : Fin 157, r p * (r p - 1) = 137 * 136 := by
      have hcast : ∀ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ) =
          r p * (r p - 1) := by
        intro p; simp only [r]
        cases h : (S.filter (p ∈ ·)).card with
        | zero => simp
        | succ k => push_cast; ring
      have hr2 : (∑ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ)) =
          ((137 * 136 : ℕ) : ℝ) := by exact_mod_cast h2
      simp_rw [hcast] at hr2
      push_cast at hr2
      linarith [hr2]
    have hsq : ∑ p : Fin 157, r p ^ 2 = ∑ p : Fin 157, (r p * (r p - 1) + r p) :=
      sum_congr rfl fun _ _ => by ring
    rw [hsq, sum_add_distrib, hz2, hz1]; norm_num
  have hinner_eq : ∀ v w : EuclideanSpace ℝ (Fin 157),
      inner ℝ v w = ∑ p : Fin 157, v.ofLp p * w.ofLp p := fun v w => by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun p _ => by simp [mul_comm]
  have hy0_sq : inner ℝ y0 y0 = 35760 / 22201 := by
    rw [hinner_eq]
    have hexp : ∀ p : Fin 157, y0.ofLp p * y0.ofLp p =
        1 - (26 / 149 : ℝ) * r p + (169 / 22201 : ℝ) * r p ^ 2 := fun p => by
      simp only [y0]; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_r, hsum_r_sq]
    norm_num
  -- Explicit orthogonal projection Pi onto V = ker A
  let Pi : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) := fun w =>
    WithLp.toLp 2 (fun p : Fin 157 =>
      w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
        (1 / 1788 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p)
  have hPi_V : ∀ w, Pi w ∈ V := by
    intro w
    change A (Pi w) = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (w.ofLp p - (1 / 12 : ℝ) * (∑ M ∈ S, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) +
      (1 / 1788 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p) = 0
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum_r_L L hL]
    have hsum_rw : ∑ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, ∑ q ∈ M, w.ofLp q := by
      have h1 : ∀ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, if q ∈ M then w.ofLp q else 0 := by
        intro q
        simp only [r, card_filter, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun M _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have hswap : ∑ p ∈ L, ∑ M ∈ S, (if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
        12 * (∑ q ∈ L, w.ofLp q) + ∑ M ∈ S, ∑ q ∈ M, w.ofLp q := by
      rw [sum_comm]
      have hM : ∀ M ∈ S, (∑ p ∈ L, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
          (if M = L then 12 * (∑ q ∈ M, w.ofLp q) else 0) + ∑ q ∈ M, w.ofLp q := by
        intro M hM
        have hcard' : (∑ p ∈ L, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
            ((L ∩ M).card : ℝ) * (∑ q ∈ M, w.ofLp q) := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl
        rw [hcard']
        by_cases hML : M = L
        · subst hML; rw [inter_self, hsize M hM]; simp; ring
        · rw [hmeet L hL M hM (Ne.symm hML)]; simp [hML]
      rw [sum_congr rfl hM, sum_add_distrib, sum_ite_eq', if_pos hL]
    rw [hswap, hsum_rw]
    ring
  have hPi_fix : ∀ w ∈ V, Pi w = w := by
    intro w hw
    have hAw : ∀ L ∈ S, ∑ q ∈ L, w.ofLp q = 0 := fun L hL => by
      have h0 := congrFun hw ⟨L, hL⟩
      simpa [A] using h0
    have hrw : ∑ q : Fin 157, r q * w.ofLp q = 0 := by
      have h1 : ∀ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, if q ∈ M then w.ofLp q else 0 := by
        intro q
        simp only [r, card_filter, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun M _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      exact sum_eq_zero fun M hM => by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]; exact hAw M hM
    ext p
    change w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
      (1 / 1788 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p = w.ofLp p
    have h0 : ∑ L ∈ S, (if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) = 0 :=
      sum_eq_zero fun L hL => by rw [hAw L hL]; simp
    rw [h0, hrw]; ring
  have hPi_symm : ∀ v w, inner ℝ (Pi v) w = inner ℝ v (Pi w) := by
    intro v w
    rw [hinner_eq, hinner_eq]
    have hblock : ∀ a b : EuclideanSpace ℝ (Fin 157),
        ∑ p : Fin 157, (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
        ∑ L ∈ S, (∑ q ∈ L, a.ofLp q) * (∑ p ∈ L, b.ofLp p) := by
      intro a b
      have h0 : ∀ p : Fin 157,
          (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
          ∑ L ∈ S, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p := fun p => sum_mul _ _ _
      simp_rw [h0]
      rw [sum_comm]
      apply sum_congr rfl
      intro L _
      have h1 : ∀ p : Fin 157, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
          if p ∈ L then (∑ q ∈ L, a.ofLp q) * b.ofLp p else 0 := fun p => by split_ifs <;> ring
      calc ∑ p : Fin 157, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p
          = ∑ p ∈ L, (∑ q ∈ L, a.ofLp q) * b.ofLp p := by
            simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = (∑ q ∈ L, a.ofLp q) * ∑ p ∈ L, b.ofLp p := (mul_sum _ _ _).symm
    have hlhs : ∑ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p)) +
        (1 / 1788 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (∑ p : Fin 157, r p * w.ofLp p) := by
      have hexp : ∀ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, v.ofLp q) else 0) * w.ofLp p) +
          (1 / 1788 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (r p * w.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    have hrhs : ∑ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p)) +
        (1 / 1788 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (∑ p : Fin 157, r p * v.ofLp p) := by
      have hexp : ∀ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) * v.ofLp p) +
          (1 / 1788 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (r p * v.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    rw [hlhs, hrhs]
    have hcomm : ∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p) =
        ∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    ring
  -- Define yhat = (149 / sqrt 35760) • y0, v0 = sqrt 20 • yhat, Pi_perp, u x
  let c_y : ℝ := 149 / Real.sqrt 35760
  let yhat : EuclideanSpace ℝ (Fin 157) := c_y • y0
  have hyhat_V : yhat ∈ V := V.smul_mem c_y hy0_V
  have hyhat_sq : inner ℝ yhat yhat = 1 := by
    rw [inner_smul_left, inner_smul_right, hy0_sq]
    simp only [c_y, conj_trivial]
    have h38 : Real.sqrt 35760 ^ 2 = 35760 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 35760 ≠ 0 := by positivity
    field_simp
    nlinarith [h38]
  let v0 : EuclideanSpace ℝ (Fin 157) := Real.sqrt 20 • yhat
  have hv0_V : v0 ∈ V := V.smul_mem _ hyhat_V
  have hv0_sq : inner ℝ v0 v0 = 20 := by
    rw [inner_smul_left, inner_smul_right, hyhat_sq]
    simp only [conj_trivial, mul_one]
    exact Real.mul_self_sqrt (by norm_num)
  let Pi_perp : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) :=
    fun w => Pi w - inner ℝ yhat w • yhat
  have hPip_V : ∀ w, Pi_perp w ∈ V := fun w => V.sub_mem (hPi_V w) (V.smul_mem _ hyhat_V)
  have hPip_orth : ∀ w, inner ℝ (Pi_perp w) yhat = 0 := fun w => by
    simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hyhat_sq, mul_one]
    rw [hPi_symm, hPi_fix yhat hyhat_V, real_inner_comm]
    ring
  let eb : Fin 157 → EuclideanSpace ℝ (Fin 157) := fun x =>
    WithLp.toLp 2 (fun p => if p = x then (1 : ℝ) else 0)
  have hinner_eb : ∀ w x, inner ℝ w (eb x) = w.ofLp x := fun w x => by
    rw [hinner_eq]
    simp [eb]
  let u : Fin 157 → EuclideanSpace ℝ (Fin 157) := fun x =>
    Real.sqrt 12 • Pi_perp (eb x) + (delta x / Real.sqrt 20) • yhat
  have hu_V : ∀ x, u x ∈ V := fun x =>
    V.add_mem (V.smul_mem _ (hPip_V _)) (V.smul_mem _ hyhat_V)
  -- Gram matrix of u
  have hGram : ∀ x y : Fin 157,
      inner ℝ (u x) (u y) = (if x = y then (12 : ℝ) else 0) + 1 -
        ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) := by
    intro x y
    have ho1 : inner ℝ (Pi_perp (eb x)) yhat = 0 := hPip_orth (eb x)
    have ho2 : inner ℝ yhat (Pi_perp (eb y)) = 0 := by
      rw [real_inner_comm]; exact hPip_orth (eb y)
    have hsplit : inner ℝ (u x) (u y) =
        12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 20 := by
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, ho1, ho2, hyhat_sq, mul_zero, add_zero, zero_add, mul_one]
      have h12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
      have h19 : Real.sqrt 20 * Real.sqrt 20 = 20 := Real.mul_self_sqrt (by norm_num)
      have hne19 : Real.sqrt 20 ≠ 0 := by positivity
      calc Real.sqrt 12 * (Real.sqrt 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y))) +
            delta y / Real.sqrt 20 * (delta x / Real.sqrt 20)
          = (Real.sqrt 12 * Real.sqrt 12) * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) +
            (delta x * delta y) / (Real.sqrt 20 * Real.sqrt 20) := by ring
        _ = 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 20 := by
            rw [h12, h19]
    have hPip_dot : inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) =
        inner ℝ (Pi (eb x)) (eb y) - inner ℝ yhat (eb x) * inner ℝ yhat (eb y) := by
      have h1 : inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) =
          inner ℝ (Pi_perp (eb x)) (Pi (eb y)) := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, ho1, mul_zero, sub_zero]
      rw [h1]
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial]
      have ha : inner ℝ (Pi (eb x)) (Pi (eb y)) = inner ℝ (Pi (eb x)) (eb y) := by
        rw [hPi_symm (eb x) (Pi (eb y)), hPi_fix (Pi (eb y)) (hPi_V _), ← hPi_symm]
      have hb : inner ℝ yhat (Pi (eb y)) = inner ℝ yhat (eb y) := by
        rw [real_inner_comm, hPi_symm, hPi_fix yhat hyhat_V, real_inner_comm]
      rw [ha, hb]
    have hPi_eb : inner ℝ (Pi (eb x)) (eb y) =
        (if x = y then (1 : ℝ) else 0) -
        (1 / 12 : ℝ) * ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) +
        (1 / 1788 : ℝ) * r x * r y := by
      rw [hinner_eb]
      change (eb x).ofLp y - (1 / 12 : ℝ) * (∑ L ∈ S, if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) +
        (1 / 1788 : ℝ) * (∑ q : Fin 157, r q * (eb x).ofLp q) * r y = _
      have heb_y : (eb x).ofLp y = if x = y then 1 else 0 := by simp [eb, eq_comm]
      have hsum_rx : ∑ q : Fin 157, r q * (eb x).ofLp q = r x := by simp [eb]
      have hsum_L : ∑ L ∈ S, (if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) =
          ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) := by
        have hterm : ∀ L ∈ S, (if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) =
            if x ∈ L ∧ y ∈ L then (1 : ℝ) else 0 := by
          intro L _
          by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L <;> simp [eb, hxL, hyL]
        rw [sum_congr rfl hterm, card_filter, Nat.cast_sum]
        exact sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [heb_y, hsum_rx, hsum_L]
    have hyhat_eb : ∀ z, inner ℝ yhat (eb z) = c_y * (1 - (13 / 149 : ℝ) * r z) := fun z => by
      rw [hinner_eb]; rfl
    have hcy_sq : c_y * c_y = 22201 / 35760 := by
      simp only [c_y]
      have h38 : Real.sqrt 35760 * Real.sqrt 35760 = 35760 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 35760 ≠ 0 := by positivity
      field_simp
      nlinarith [h38]
    rw [hsplit, hPip_dot, hPi_eb, hyhat_eb x, hyhat_eb y, hdelta_eq x, hdelta_eq y]
    have hprod : c_y * (1 - 13 / 149 * r x) * (c_y * (1 - 13 / 149 * r y)) =
        (c_y * c_y) * ((1 - 13 / 149 * r x) * (1 - 13 / 149 * r y)) := by ring
    rw [hprod, hcy_sq]
    split_ifs <;> ring
  have hGram_diag : ∀ x, inner ℝ (u x) (u x) = delta x := fun x => by
    rw [hGram x x, if_pos rfl, hdelta_eq x]
    have hfilt : S.filter (fun L => x ∈ L ∧ x ∈ L) = S.filter (x ∈ ·) := by
      ext L; simp
    rw [hfilt]; simp only [r]; ring
  have hGram_off : ∀ x y, x ≠ y → inner ℝ (u x) (u y) =
      if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0 := by
    intro x y hxy
    rw [hGram x y, if_neg hxy]
    by_cases hno : ∀ L ∈ S, x ∈ L → y ∉ L
    · have hemp : S.filter (fun L => x ∈ L ∧ y ∈ L) = ∅ := by
        ext L; simp only [mem_filter, notMem_empty, iff_false, not_and]
        exact fun hLS hxL hyL => hno L hLS hxL hyL
      rw [hemp, if_pos hno]; norm_num
    · push Not at hno
      obtain ⟨L0, hL0S, hxL0, hyL0⟩ := hno
      have hsing : S.filter (fun L => x ∈ L ∧ y ∈ L) = {L0} := by
        ext L
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hLS, hxL, hyL⟩
          by_contra hne
          have h1 := card_eq_one_iff_existsUnique.mp (hmeet L hLS L0 hL0S hne)
          exact hxy (h1.unique (mem_inter.mpr ⟨hxL, hxL0⟩) (mem_inter.mpr ⟨hyL, hyL0⟩))
        · rintro rfl; exact ⟨hL0S, hxL0, hyL0⟩
      rw [hsing, card_singleton, if_neg (by push Not; exact ⟨L0, hL0S, hxL0, hyL0⟩)]
      norm_num
  have hv0_u : ∀ x, inner ℝ v0 (u x) = delta x := fun x => by
    simp only [v0, u, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm (Pi_perp (eb x)) yhat, hPip_orth, hyhat_sq]
    have hne : Real.sqrt 20 ≠ 0 := by positivity
    field_simp
    ring
  have hsum_L_u : ∀ L ∈ S, ∑ x ∈ L, u x = v0 := by
    intro L hL
    have hsub_zero : inner ℝ ((∑ x ∈ L, u x) - v0) ((∑ x ∈ L, u x) - v0) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hv0_sq]
      have h1 : inner ℝ (∑ x ∈ L, u x) v0 = 20 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) v0 = 13 - r x := fun x _ => by
          rw [real_inner_comm, hv0_u, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      have h2 : inner ℝ v0 (∑ x ∈ L, u x) = 20 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x ∈ L, u x) (∑ x ∈ L, u x) = 20 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) (∑ y ∈ L, u y) = 13 - r x := by
          intro x hx
          rw [inner_sum]
          have hxy : ∀ y ∈ L, inner ℝ (u x) (u y) = if y = x then delta x else 0 := by
            intro y hy
            by_cases h : y = x
            · subst h; rw [if_pos rfl, hGram_diag]
            · rw [if_neg h, hGram_off x y (Ne.symm h), if_neg]
              push Not; exact ⟨L, hL, hx, hy⟩
          rw [sum_congr rfl hxy, sum_ite_eq' L x, if_pos hx, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub_zero)
  have hsum_all_u : ∑ x : Fin 157, u x = (13 : ℝ) • v0 := by
    have hsub_zero : inner ℝ ((∑ x : Fin 157, u x) - (13 : ℝ) • v0)
        ((∑ x : Fin 157, u x) - (13 : ℝ) • v0) = 0 := by
      have hsum_delta : ∑ x : Fin 157, delta x = 260 := by
        have h := sum_delta_eq S hcard hsize hmeet
        have hc : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) : ℕ) : ℝ) = ((260 : ℕ) : ℝ) := by
          exact_mod_cast h
        simp only [Nat.cast_sum, Nat.cast_ofNat] at hc
        exact hc
      have h1 : inner ℝ (∑ x : Fin 157, u x) v0 = 260 := by
        rw [sum_inner]
        have ht : ∀ x : Fin 157, inner ℝ (u x) v0 = delta x := fun x => by
          rw [real_inner_comm]; exact hv0_u x
        rw [sum_congr rfl fun x _ => ht x, hsum_delta]
      have h2 : inner ℝ v0 (∑ x : Fin 157, u x) = 260 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x : Fin 157, u x) (∑ y : Fin 157, u y) = 3380 := by
        rw [sum_inner]
        have hx : ∀ x : Fin 157, inner ℝ (u x) (∑ y : Fin 157, u y) = 13 * delta x := by
          intro x
          rw [inner_sum]
          have hsplit : ∑ y : Fin 157, inner ℝ (u x) (u y) =
              inner ℝ (u x) (u x) + ∑ y ∈ univ.erase x, inner ℝ (u x) (u y) :=
            (add_sum_erase univ (fun y => inner ℝ (u x) (u y)) (mem_univ x)).symm
          rw [hsplit, hGram_diag]
          have hoff : ∑ y ∈ univ.erase x, inner ℝ (u x) (u y) =
              ((univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card : ℝ) := by
            have h1' : ∀ y ∈ univ.erase x, inner ℝ (u x) (u y) =
                if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0 := fun y hy =>
              hGram_off x y (Ne.symm (mem_erase.mp hy).1)
            have hfeq : (univ.erase x).filter (fun y => ∀ L ∈ S, x ∈ L → y ∉ L) =
                univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L) := by
              ext y; simp [mem_erase]
            rw [sum_congr rfl h1', sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
              mul_one, hfeq]
          rw [hoff, OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.holes_card S hsize hmeet x]
          simp only [delta, Nat.cast_mul, Nat.cast_ofNat]
          ring
        rw [sum_congr rfl fun x _ => hx x, ← mul_sum, hsum_delta]
        norm_num
      have h13_1 : inner ℝ (∑ x : Fin 157, u x) ((13 : ℝ) • v0) = 13 * 260 := by
        rw [inner_smul_right, h1]
      have h13_2 : inner ℝ ((13 : ℝ) • v0) (∑ x : Fin 157, u x) = 13 * 260 := by
        rw [inner_smul_left, conj_trivial, h2]
      have h13_v : inner ℝ ((13 : ℝ) • v0) ((13 : ℝ) • v0) = 169 * 20 := by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hv0_sq]; norm_num
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h3, h13_1, h13_2, h13_v]
      norm_num
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub_zero)
  -- Tight Frame Identity on V
  have htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0 := by
    intro w hw w' hw'
    have hwu : ∀ z ∈ V, ∀ x : Fin 157,
        inner ℝ z (u x) = Real.sqrt 12 * (Pi_perp z).ofLp x +
          (inner ℝ z v0 / 20) * delta x := by
      intro z hz x
      have h1 : inner ℝ z (Pi_perp (eb x)) = (Pi_perp z).ofLp x := by
        rw [← hinner_eb (Pi_perp z) x]
        simp only [Pi_perp, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
          conj_trivial]
        rw [hPi_symm z (eb x), real_inner_comm yhat z]
        ring
      have h2 : inner ℝ z yhat = inner ℝ z v0 / Real.sqrt 20 := by
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 20 ≠ 0 := by positivity
        field_simp
      simp only [u, inner_add_right, inner_smul_right, h1, h2]
      have h19 : Real.sqrt 20 ^ 2 = 20 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 20 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hPip_delta : ∀ z ∈ V, ∑ x : Fin 157, (Pi_perp z).ofLp x * delta x = 0 := by
      intro z hz
      have hzp : Pi_perp z ∈ V := hPip_V z
      have hAw : ∀ L ∈ S, ∑ q ∈ L, (Pi_perp z).ofLp q = 0 := fun L hL => by
        have h0 := congrFun hzp ⟨L, hL⟩; simpa [A] using h0
      have hr0 : ∑ x : Fin 157, (Pi_perp z).ofLp x * r x = 0 := by
        have h1 : ∀ x : Fin 157, (Pi_perp z).ofLp x * r x =
            ∑ L ∈ S, if x ∈ L then (Pi_perp z).ofLp x else 0 := by
          intro x
          simp only [r, card_filter, Nat.cast_sum, mul_sum]
          exact sum_congr rfl fun L _ => by split_ifs <;> simp
        simp_rw [h1]; rw [sum_comm]
        exact sum_eq_zero fun L hL => by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]; exact hAw L hL
      have hy0_0 : inner ℝ (Pi_perp z) y0 = 0 := by
        have h := hPip_orth z
        simp only [yhat, inner_smul_right] at h
        have hne : c_y ≠ 0 := by simp only [c_y]; positivity
        exact (mul_eq_zero.mp h).resolve_left hne
      have h1_0 : ∑ x : Fin 157, (Pi_perp z).ofLp x = 0 := by
        rw [hinner_eq] at hy0_0
        have hexp : ∀ x : Fin 157, (Pi_perp z).ofLp x * y0.ofLp x =
            (Pi_perp z).ofLp x - (13 / 149 : ℝ) * ((Pi_perp z).ofLp x * r x) := fun x => by
          simp only [y0]; ring
        simp_rw [hexp, sum_sub_distrib, ← mul_sum, hr0] at hy0_0
        linarith
      have hterm : ∀ x : Fin 157, (Pi_perp z).ofLp x * delta x =
          13 * (Pi_perp z).ofLp x - (Pi_perp z).ofLp x * r x := fun x => by
        rw [hdelta_eq x]; ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum, h1_0, hr0]
      norm_num
    have hdelta_sq : ∑ x : Fin 157, delta x * delta x = 640 := by
      have h := sum_delta_sq_eq S hcard hsize hmeet
      have hz : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 : ℕ) : ℝ) = ((640 : ℕ) : ℝ) := by
        exact_mod_cast h
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hz
      have hsq : ∀ x : Fin 157, delta x * delta x = delta x ^ 2 := fun x => (sq (delta x)).symm
      simp_rw [hsq]
      exact hz
    have hPip_inner : inner ℝ (Pi_perp w) (Pi_perp w') =
        inner ℝ w w' - inner ℝ w v0 * inner ℝ w' v0 / 20 := by
      have h1 : inner ℝ (Pi_perp w) (Pi_perp w') = inner ℝ (Pi_perp w) (Pi w') := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, hPip_orth w, mul_zero, sub_zero]
      rw [h1, hPi_fix w' hw']
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hPi_fix w hw]
      have h2 : ∀ z, inner ℝ yhat z = inner ℝ z v0 / Real.sqrt 20 := fun z => by
        rw [real_inner_comm]
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 20 ≠ 0 := by positivity
        field_simp
      rw [h2 w, h2 w']
      have h19 : Real.sqrt 20 ^ 2 = 20 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 20 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hterm : ∀ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
        (Real.sqrt 12 * (inner ℝ w' v0 / 20)) * ((Pi_perp w).ofLp x * delta x) +
        (Real.sqrt 12 * (inner ℝ w v0 / 20)) * ((Pi_perp w').ofLp x * delta x) +
        ((inner ℝ w v0 * inner ℝ w' v0) / 400) * (delta x * delta x) := by
      intro x
      rw [hwu w hw x, hwu w' hw' x]
      have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 12 * (Pi_perp w).ofLp x + inner ℝ w v0 / 20 * delta x) *
            (Real.sqrt 12 * (Pi_perp w').ofLp x + inner ℝ w' v0 / 20 * delta x)
          = Real.sqrt 12 ^ 2 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
            (Real.sqrt 12 * (inner ℝ w' v0 / 20)) * ((Pi_perp w).ofLp x * delta x) +
            (Real.sqrt 12 * (inner ℝ w v0 / 20)) * ((Pi_perp w').ofLp x * delta x) +
            ((inner ℝ w v0 * inner ℝ w' v0) / 400) * (delta x * delta x) := by ring
        _ = _ := by rw [h12]
    simp_rw [hterm, sum_add_distrib, ← mul_sum, hPip_delta w hw, hPip_delta w' hw', hdelta_sq]
    rw [← hinner_eq (Pi_perp w) (Pi_perp w'), hPip_inner]
    ring
  exact ⟨V, u, v0, hfinrank_V, hu_V, hv0_V, hGram_diag, hGram_off, hsum_L_u, hsum_all_u,
    hv0_u, hv0_sq, htight⟩

end EuclideanFrame

/-- Remaining geometric obligation. A single direction works for every point. -/
def IntegralDirection : Prop :=
  ∀ (S : Finset (Finset (Fin 157))), S.card = 137 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 20 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 20 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
        ∀ x : Fin 157, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)

theorem extend_of_direction (direction : IntegralDirection) : OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.H2 := by
  classical
  intro S hc hs hm hn
  have meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1 :=
    fun _ hb _ hd h => OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.card_inter_one_of_existsUnique hm hb hd h
  obtain ⟨V,u,v,F⟩ := exists_frame_137 S hc hs meet
  obtain ⟨w,hw,h1,h2,hi⟩ := direction S hc hs meet hn V u v F
  obtain ⟨_,_,_,_,_,lines,total,_,_,tight⟩ := F
  obtain ⟨N,size,cross⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.new_block_of_unit_int S V u v lines total tight w hw h1 h2 hi
  have fresh : N ∉ S := by
    intro mem
    have bad := cross N mem
    rw [inter_self, size] at bad
    omega
  refine ⟨insert N S, subset_insert _ _, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem fresh, hc]
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact size
    · exact hs b hb
  · intro b hb c hd h
    rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hd with rfl | hdS
    · exact absurd rfl h
    · simpa using card_eq_one_iff_existsUnique.mp (cross c hdS)
    · have eq := cross b hbS
      rw [inter_comm] at eq
      simpa using card_eq_one_iff_existsUnique.mp eq
    · exact hm b hbS c hdS h

end Seed137Frame

-- Seed137Residual

namespace Seed137Frame
open Finset

/-- Frame projection bound from the two moments. z x is the product with
the residual, which vanishes on zero vectors and roots. -/
theorem residual_bound {ι : Type} [Fintype ι] (d : ι → ℕ) (z : ι → ℝ) (h : ℝ)
    (rangeD : ∀ i, d i ≤ 8 ∧ d i ≠ 1)
    (zero : ∀ i, d i ≤ 2 → z i = 0)
    (budget : ∑ i, (d i : ℝ) * (d i - 2 : ℝ) = 120)
    (mass : ∑ i, z i = 13*h)
    (moment : ∑ i, (d i : ℝ) * z i = 32*h)
    (tight : ∑ i, z i ^ 2 = 12*h+h^2) : 3*h ≤ 4 := by
  have point (i : ι) :
      12*h*((4:ℝ)*z i - d i*z i) ≤
        12*z i^2 + h^2*((d i : ℝ)*(d i-2:ℝ)) := by
    obtain ⟨hi, ne⟩ := rangeD i
    by_cases low : d i ≤ 2
    · rw [zero i low]
      rcases show d i = 0 ∨ d i = 2 by omega with hi0|hi2
      · norm_num [hi0]
      · norm_num [hi2]
    have lo : (3:ℝ) ≤ d i := by exact_mod_cast (show 3 ≤ d i by omega)
    have up : (d i : ℝ) ≤ 8 := by exact_mod_cast hi
    have good := mul_nonneg (sq_nonneg h) (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr up))
    nlinarith only [good, sq_nonneg (2*z i - h*(4-d i:ℝ))]
  have bound := sum_le_sum (s := univ) (fun i _ => point i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, mass, moment, sum_add_distrib,
      ← mul_sum, ← mul_sum, tight, budget] at bound
  nlinarith

end Seed137Frame

-- Seed137Rank
/- Adapted from the R3 two-distance argument (PR 101570).
   The entrywise square of the Gram matrix equals G + 2I. Thus the
   quadratic features alone are independent, saving k dimensions. -/
namespace Seed137Frame
open Finset
lemma two_distance_rank_ge_12
    (R : Finset (Fin 157)) (hR67 : 67 ≤ R.card)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1) :
    12 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) :=
    Submodule.span ℝ (u '' (R : Set (Fin 157)))
  let k := Module.finrank ℝ W
  by_contra hk
  push Not at hk
  let b : OrthonormalBasis (Fin k) ℝ W := stdOrthonormalBasis ℝ W
  let c : {r // r ∈ R} → Fin k → ℝ := fun r i =>
    inner ℝ (b i : EuclideanSpace ℝ (Fin 157)) (u r.1)
  have hc_dot : ∀ r s : {r // r ∈ R},
      ∑ i : Fin k, c r i * c s i = inner ℝ (u r.1) (u s.1) := by
    intro r s
    have hrW : u r.1 ∈ W := Submodule.subset_span ⟨r.1, r.2, rfl⟩
    have hsW : u s.1 ∈ W := Submodule.subset_span ⟨s.1, s.2, rfl⟩
    let vr : W := ⟨u r.1, hrW⟩
    let vs : W := ⟨u s.1, hsW⟩
    have h1 := b.sum_inner_mul_inner vr vs
    have h2 : ∀ i : Fin k, inner ℝ vr (b i) * inner ℝ (b i) vs = c r i * c s i := fun i => by
      simp only [c, vr, vs, Submodule.coe_inner, real_inner_comm (u r.1)]
    simp_rw [h2] at h1
    simpa [vr, vs, Submodule.coe_inner] using h1
  let Idx := {p : Fin k × Fin k // p.1 ≤ p.2}
  let Φ : {r // r ∈ R} → (Idx → ℝ) := fun r p => c r p.val.1 * c r p.val.2
  have hlin_ind : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have vanish (i j : Fin k) : ∑ r, g r * (c r i * c r j) = 0 := by
      have upper (a b : Fin k) (hab : a ≤ b) : ∑ r, g r * (c r a * c r b) = 0 := by
        have hi := congrFun hg (⟨(a,b),hab⟩ : Idx)
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Φ] using hi
      rcases le_total i j with h|h
      · exact upper i j h
      · simpa only [mul_comm (c _ j) (c _ i)] using upper j i h
    let v := ∑ r, g r • u r.val
    have eqn (t : {r // r ∈ R}) : inner ℝ v (u t.val) + 2*g t = 0 := by
      have zero : ∑ r, g r * inner ℝ (u r.val) (u t.val) ^ 2 = 0 := by
        simp_rw [← hc_dot, sq, sum_mul_sum, mul_sum]
        rw [sum_comm]
        apply sum_eq_zero
        intro i _
        rw [sum_comm]
        apply sum_eq_zero
        intro j _
        calc
          _ = (∑ r, g r * (c r i * c r j)) * (c t i * c t j) := by
            rw [sum_mul]
            exact sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [vanish, zero_mul]
      have hsq (r : {r // r ∈ R}) :
          g r * inner ℝ (u r.val) (u t.val) ^ 2 =
          g r * inner ℝ (u r.val) (u t.val) + if r = t then 2*g t else 0 := by
        by_cases hr : r = t
        · subst r
          rw [if_pos rfl, hdiag t.val t.property]
          ring
        · rw [if_neg hr]
          rcases hoff _ r.property _ t.property (fun h => hr (Subtype.ext h)) with h|h <;> simp [h]
      simp_rw [hsq, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at zero
      simpa only [v, sum_inner, real_inner_smul_left] using zero
    have total : inner ℝ v v + 2 * ∑ r, (g r)^2 = 0 := by
      conv => lhs; lhs; rhs; unfold v
      rw [inner_sum, mul_sum, ← sum_add_distrib]
      apply sum_eq_zero
      intro t _
      rw [real_inner_smul_right]
      nlinarith [congrArg (fun x : ℝ => g t * x) (eqn t)]
    have le : (g s)^2 ≤ ∑ r, (g r)^2 :=
      single_le_sum (f := fun r => (g r)^2) (fun _ _ => sq_nonneg _) (mem_univ s)
    nlinarith [real_inner_self_nonneg (x := v)]
  have hle_card : Fintype.card {r // r ∈ R} ≤ Fintype.card Idx := by
    have h := hlin_ind.fintype_card_le_finrank
    rwa [Module.finrank_pi] at h
  have hIdx_card : Fintype.card Idx ≤ 66 := by
    have hpair : Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} ≤ k * (k + 1) / 2 := by
      have h2 : 2 * Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} = k * (k + 1) := by
        have hlt_eq : (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card =
            (univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card := by
          apply Finset.card_bij (fun p _ => (p.2, p.1))
          · intro ⟨i, j⟩ hp; simpa using hp
          · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨i, j⟩ hp; exact ⟨(j, i), by simpa using hp, rfl⟩
        have heq_card : (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card = k := by
          have : univ.filter (fun p : Fin k × Fin k => p.1 = p.2) =
              univ.image (fun i : Fin k => (i, i)) := by
            ext ⟨i, j⟩; simp [eq_comm]
          rw [this, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ,
            Fintype.card_fin]
        have hle_eq : (univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2)).card =
            (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card +
            (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card := by
          rw [← card_union_of_disjoint]
          · congr 1; ext ⟨i, j⟩; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
          · exact disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
              simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
        have htot_prod : (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card +
            (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card +
            (univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card = k * k := by
          have hdisj1 : Disjoint (univ.filter (fun p : Fin k × Fin k => p.1 = p.2))
              (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) :=
            disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
              simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
          have hdisj2 : Disjoint ((univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) ∪
              (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)))
              (univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) :=
            disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
              simp only [mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
          have hunion : (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) ∪
              (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) ∪
              (univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) = univ := by
            ext ⟨i, j⟩; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
          have hc := congrArg Finset.card hunion
          rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_univ,
            Fintype.card_prod, Fintype.card_fin] at hc
          exact hc
        have hkk : k * (k + 1) = k * k + k := by ring
        rw [Fintype.card_subtype]
        omega
      omega
    change Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} ≤ 66
    have hk11 : k ≤ 11 := by
      change Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 11
      omega
    have hmul : k * (k + 1) ≤ 11 * 12 := Nat.mul_le_mul hk11 (by omega)
    omega
  rw [Fintype.card_coe] at hle_card
  omega

end Seed137Frame

-- Seed137Graph

/- Adapted from the root graph, unsigned edge model and assembly in
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
   R3Tree is the unchanged simple basis and tree classification section. -/
namespace Seed137Frame
open Finset
open scoped BigOperators

section RootGraphAndRank

lemma root_graph_connected
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (A B : Finset (Fin 157))
    (hR : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (hdisj : Disjoint A B)
    (horth : ∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  have hR' : A ∪ B = R := hR
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  let sA : EuclideanSpace ℝ (Fin 157) := ∑ a ∈ A, u a
  let sB : EuclideanSpace ℝ (Fin 157) := ∑ b ∈ B, u b
  have hsAV : sA ∈ V := V.sum_mem fun a _ => huV a
  have hsBV : sB ∈ V := V.sum_mem fun b _ => huV b
  have hsAsB : inner ℝ sA sB = 0 := by
    simp only [sA, sB]
    rw [sum_inner]
    exact sum_eq_zero fun a ha => by rw [inner_sum]; exact sum_eq_zero fun b hb => horth a ha b hb
  have hAv0 : inner ℝ sA v0 = 2 * (A.card : ℝ) := by
    simp only [sA, sum_inner]
    have h2 : ∀ a ∈ A, inner ℝ (u a) v0 = 2 := fun a ha => by
      have haR : a ∈ R := hR' ▸ mem_union_left B ha
      rw [real_inner_comm, hv0_u, (mem_filter.mp haR).2]; norm_num
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
  have hBv0 : inner ℝ sB v0 = 2 * (B.card : ℝ) := by
    simp only [sB, sum_inner]
    have h2 : ∀ b ∈ B, inner ℝ (u b) v0 = 2 := fun b hb => by
      have hbR : b ∈ R := hR' ▸ mem_union_right A hb
      rw [real_inner_comm, hv0_u, (mem_filter.mp hbR).2]; norm_num
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
  have hu_zero : ∀ x : Fin 157, (S.filter (x ∈ ·)).card = 13 → u x = 0 := fun x hx => by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [hdiag x, hx]; norm_num
  have hA_on_B : ∀ b ∈ B, inner ℝ sA (u b) = 0 := fun b hb => by
    simp only [sA, sum_inner]
    exact sum_eq_zero fun a ha => horth a ha b hb
  have hB_on_A : ∀ a ∈ A, inner ℝ sB (u a) = 0 := fun a ha => by
    simp only [sB, sum_inner]
    exact sum_eq_zero fun b hb => by rw [real_inner_comm]; exact horth a ha b hb
  -- Cross term: ∑ x ∈ X, ⟪sA, u x⟫ * ⟪sB, u x⟫ = 4 * |A| * |B|
  have hcross : ∑ x ∈ X, inner ℝ sA (u x) * inner ℝ sB (u x) = 4 * (A.card : ℝ) * (B.card : ℝ) := by
    have htot := htight sA hsAV sB hsBV
    rw [hsAsB, hAv0, hBv0] at htot
    have hsub : ∑ x : Fin 157, inner ℝ sA (u x) * inner ℝ sB (u x) =
        ∑ x ∈ X, inner ℝ sA (u x) * inner ℝ sB (u x) := by
      rw [← sum_subset (subset_univ X)]
      intro x _ hxX
      have hle := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet x
      have hne12 := hno12 x
      simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
      by_cases h13 : (S.filter (x ∈ ·)).card = 13
      · rw [hu_zero x h13, inner_zero_right, zero_mul]
      · have hxR : x ∈ R := by simp [R]; omega
        rw [← hR'] at hxR
        rcases mem_union.mp hxR with hxA | hxB
        · rw [hB_on_A x hxA, mul_zero]
        · rw [hA_on_B x hxB, zero_mul]
    rw [← hsub, htot]; ring
  -- Diagonal bound for A (and symmetrically for B)
  have hdiag_bound : ∀ (C D : Finset (Fin 157)),
      C ∪ D = R → Disjoint C D → (∀ c ∈ C, ∀ d ∈ D, inner ℝ (u c) (u d) = 0) →
      C.Nonempty →
      ∑ x ∈ X, inner ℝ (∑ c ∈ C, u c) (u x) ^ 2 < 4 * (C.card : ℝ) ^ 2 := by
    intro C D hCD hCDd hCDo hCne
    let sC : EuclideanSpace ℝ (Fin 157) := ∑ c ∈ C, u c
    have hsCV : sC ∈ V := V.sum_mem fun c _ => huV c
    have hCv0 : inner ℝ sC v0 = 2 * (C.card : ℝ) := by
      simp only [sC, sum_inner]
      have h2 : ∀ c ∈ C, inner ℝ (u c) v0 = 2 := fun c hc => by
        have hcR : c ∈ R := hCD ▸ mem_union_left D hc
        rw [real_inner_comm, hv0_u, (mem_filter.mp hcR).2]; norm_num
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
    have hC_on_D : ∀ d ∈ D, inner ℝ sC (u d) = 0 := fun d hd => by
      simp only [sC, sum_inner]
      exact sum_eq_zero fun c hc => hCDo c hc d hd
    have htot := htight sC hsCV sC hsCV
    rw [hCv0] at htot
    have hpart : ∑ x : Fin 157, inner ℝ sC (u x) * inner ℝ sC (u x) =
        (∑ c ∈ C, inner ℝ sC (u c) ^ 2) + ∑ x ∈ X, inner ℝ sC (u x) ^ 2 := by
      have hCX : Disjoint C X := disjoint_left.mpr fun c hc hcX => by
        have hcR : c ∈ R := hCD ▸ mem_union_left D hc
        have h11 : (S.filter (c ∈ ·)).card = 11 := (mem_filter.mp hcR).2
        have h3 : 3 ≤ 13 - (S.filter (c ∈ ·)).card := (mem_filter.mp hcX).2
        omega
      rw [← sum_union hCX, ← sum_subset (subset_univ (C ∪ X))]
      · exact sum_congr rfl fun _ _ => by ring
      · intro x _ hx
        have hle := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet x
        have hne12 := hno12 x
        simp only [mem_union, not_or] at hx
        have hxX : x ∉ X := hx.2
        simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
        by_cases h13 : (S.filter (x ∈ ·)).card = 13
        · rw [hu_zero x h13, inner_zero_right, zero_mul]
        · have hxR : x ∈ R := by simp [R]; omega
          rw [← hCD] at hxR
          have hxD : x ∈ D := (mem_union.mp hxR).resolve_left hx.1
          rw [hC_on_D x hxD, zero_mul]
    have hsC_sq : inner ℝ sC sC = ∑ c ∈ C, inner ℝ sC (u c) := by
      simp only [sC, inner_sum]
    have hge14 : ∀ c ∈ C, (14 : ℝ) ≤ inner ℝ sC (u c) := by
      intro c hc
      have hcR : c ∈ R := hCD ▸ mem_union_left D hc
      have hc11 : (S.filter (c ∈ ·)).card = 11 := (mem_filter.mp hcR).2
      have hdeg := root_deg_ge_12 S hcard hsize hmeet hno12 hc11
      have hnb_sub : univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ c ∧
          ∀ L ∈ S, c ∈ L → s ∉ L) ⊆ C.erase c := by
        intro s hs
        obtain ⟨hs11, hsc, hno⟩ := (mem_filter.mp hs).2
        have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ _, hs11⟩
        rw [← hCD] at hsR
        have hsC : s ∈ C := by
          rcases mem_union.mp hsR with hsC | hsD
          · exact hsC
          · exfalso
            have h0 := hCDo c hc s hsD
            rw [hoff c s hsc.symm, if_pos hno] at h0
            norm_num at h0
        exact mem_erase.mpr ⟨hsc, hsC⟩
      have hsum_c : inner ℝ sC (u c) = 2 + ∑ a ∈ C.erase c, inner ℝ (u a) (u c) := by
        simp only [sC, sum_inner]
        rw [← add_sum_erase C (fun a => inner ℝ (u a) (u c)) hc, hdiag c, hc11]
        norm_num
      rw [hsum_c]
      have h12 : (12 : ℝ) ≤ ∑ a ∈ C.erase c, inner ℝ (u a) (u c) := by
        have hnn : ∀ a ∈ C.erase c, (0 : ℝ) ≤ inner ℝ (u a) (u c) := fun a ha => by
          rw [hoff a c (mem_erase.mp ha).1]; split_ifs <;> norm_num
        have hones : ∀ a ∈ univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ c ∧
            ∀ L ∈ S, c ∈ L → s ∉ L), inner ℝ (u a) (u c) = 1 := fun a ha => by
          obtain ⟨_, hac, hno⟩ := (mem_filter.mp ha).2
          rw [real_inner_comm, hoff c a hac.symm, if_pos hno]
        calc (12 : ℝ) ≤ ((univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ c ∧
              ∀ L ∈ S, c ∈ L → s ∉ L)).card : ℝ) := by exact_mod_cast hdeg
          _ = ∑ a ∈ univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ c ∧
              ∀ L ∈ S, c ∈ L → s ∉ L), inner ℝ (u a) (u c) := by
              rw [sum_congr rfl hones, sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ a ∈ C.erase c, inner ℝ (u a) (u c) := sum_le_sum_of_subset_of_nonneg hnb_sub
              fun a ha _ => hnn a ha
      linarith
    have hdiff_pos : 0 < ∑ c ∈ C, (inner ℝ sC (u c) ^ 2 - 12 * inner ℝ sC (u c)) := by
      apply sum_pos (fun c hc => by have := hge14 c hc; nlinarith) hCne
    rw [sum_sub_distrib, ← mul_sum, ← hsC_sq] at hdiff_pos
    rw [hpart] at htot
    linarith
  have hA_lt := hdiag_bound A B hR' hdisj horth hAne
  have hB_lt := hdiag_bound B A (by rw [union_comm]; exact hR') hdisj.symm
    (fun b hb a ha => by rw [real_inner_comm]; exact horth a ha b hb) hBne
  have hCS : (∑ x ∈ X, inner ℝ sA (u x) * inner ℝ sB (u x)) ^ 2 ≤
      (∑ x ∈ X, inner ℝ sA (u x) ^ 2) * (∑ x ∈ X, inner ℝ sB (u x) ^ 2) :=
    sum_mul_sq_le_sq_mul_sq X (fun x => inner ℝ sA (u x)) (fun x => inner ℝ sB (u x))
  rw [hcross] at hCS
  have hA_nn : 0 ≤ ∑ x ∈ X, inner ℝ sA (u x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ x ∈ X, inner ℝ sB (u x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBne.card_pos
  nlinarith

end RootGraphAndRank
section UnsignedEdgeModel

lemma root_system_unsigned_edge_model
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False)
    (hrank_lo : 12 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))))
    (hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 20)
    (hdeg12 : ∀ r ∈ R, 12 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card)
    (hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
      (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4) :
    ∃ (m0 : ℕ) (_ : m0 ≤ 21) (a b : {r // r ∈ R} → Fin m0),
      (∀ r, a r ≠ b r) ∧
      (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m0)) ≠ {a s, b s}) ∧
      (∀ i : Fin m0, ∃ r, i = a r ∨ i = b r) ∧
      (∀ r s : {r // r ∈ R},
        inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨α, _, hα_diag, hα_off, hα_ind, hα_Z, hα_conn⟩ :=
    OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.exists_simple_root_basis R u hdiag hoff hconn
  obtain ⟨m, hm_le, β, hβ_gram⟩ :=
    OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.tree_classification_AD hrank_lo α hα_diag hα_off hα_ind hα_conn
  have hm21 : m ≤ 21 := by omega
  -- Transfer Gram matrix to z : {r // r ∈ R} → Fin m → ℤ
  choose c hc using fun r : {r // r ∈ R} => hα_Z r.1 r.2
  let z : {r // r ∈ R} → Fin m → ℤ := fun r t => ∑ i, c r i * β i t
  have hz_gram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) := by
    intro r s
    rw [hc r, hc s, sum_inner]
    have h1 : ∀ i, inner ℝ ((c r i : ℝ) • α i) (∑ j, (c s j : ℝ) • α j) =
        ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
      intro i
      rw [inner_sum]
      exact sum_congr rfl fun j _ => by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hβ_gram i j]; ring
    simp_rw [h1]
    have h2 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
      apply sum_congr rfl; intro t _
      simp only [z, Int.cast_sum, Int.cast_mul]
      rw [sum_mul]
      apply sum_congr rfl; intro i _
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      ring
    rw [h2]
    calc ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ)
        = ∑ i, ∑ j, ∑ t : Fin m, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [mul_sum]
      _ = ∑ i, ∑ t : Fin m, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          rw [sum_comm]
  -- Each z r has squared norm 2, so exact support size 2 with entries ±1!
  have hz_sq2 : ∀ r : {r // r ∈ R}, ∑ t : Fin m, z r t ^ 2 = 2 := by
    intro r
    have h := hz_gram r r
    rw [hdiag r.1 r.2] at h
    have hcast : ((∑ t : Fin m, z r t ^ 2 : ℤ) : ℝ) = 2 := by
      push_cast; simpa [sq] using h.symm
    exact_mod_cast hcast
  have hz_pm1 : ∀ r : {r // r ∈ R}, ∀ t : Fin m, z r t = 0 ∨ z r t = 1 ∨ z r t = -1 := by
    intro r t
    have hle : z r t ^ 2 ≤ 2 := by
      rw [← hz_sq2 r]
      exact single_le_sum (fun x _ => sq_nonneg (z r x)) (mem_univ t)
    have hlt2 : z r t < 2 := by nlinarith
    have hgt2 : -2 < z r t := by nlinarith
    omega
  have hz_supp2 : ∀ r : {r // r ∈ R}, (univ.filter (fun t : Fin m => z r t ≠ 0)).card = 2 := by
    intro r
    have hsum : ∑ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 2 := by
      rw [← hz_sq2 r]
      exact sum_subset (subset_univ _) fun t _ ht => by
        simp only [mem_filter, mem_univ, true_and, not_not] at ht; simp [ht]
    have h1 : ∀ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 1 := by
      intro t ht
      have hne : z r t ≠ 0 := (mem_filter.mp ht).2
      rcases hz_pm1 r t with h | h | h
      · exact absurd h hne
      · simp [h]
      · simp [h]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  -- No two distinct roots share the same 2-element support!
  have hsupp_inj : ∀ r1 r2 : {r // r ∈ R}, r1 ≠ r2 →
      univ.filter (fun t : Fin m => z r1 t ≠ 0) ≠ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by
    intro r1 r2 hr12 heq
    obtain ⟨i, j, hij, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
    have hsupp2 : univ.filter (fun t : Fin m => z r2 t ≠ 0) = {i, j} := heq.symm.trans hsupp1
    have hzero1 : ∀ t : Fin m, t ≠ i → t ≠ j → z r1 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hzero2 : ∀ t : Fin m, t ≠ i → t ≠ j → z r2 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hne1i : z r1 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne1j : z r1 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne2i : z r2 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hne2j : z r2 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hdot12 : ∑ t : Fin m, z r1 t * z r2 t = z r1 i * z r2 i + z r1 j * z r2 j := by
      rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht; rw [hzero1 t ht.1 ht.2, zero_mul]),
        sum_insert (by simp [hij]), sum_singleton]
    have hdot12_real : inner ℝ (u r1.1) (u r2.1) = ((z r1 i * z r2 i + z r1 j * z r2 j : ℤ) : ℝ) := by
      rw [hz_gram r1 r2, ← hdot12]; push_cast; rfl
    have hdot12_0 : inner ℝ (u r1.1) (u r2.1) = 0 ∧ z r1 i * z r2 i + z r1 j * z r2 j = 0 := by
      rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h0 | h1
      · refine ⟨h0, ?_⟩
        rw [h0] at hdot12_real; exact_mod_cast hdot12_real.symm
      · exfalso
        rw [h1] at hdot12_real
        have hz1 : z r1 i * z r2 i + z r1 j * z r2 j = 1 := by exact_mod_cast hdot12_real.symm
        have hp1 : z r1 i * z r2 i = 1 ∨ z r1 i * z r2 i = -1 := by
          rcases hz_pm1 r1 i with h|h|h <;> rcases hz_pm1 r2 i with h'|h'|h'
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h' hne2i
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2i
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        have hp2 : z r1 j * z r2 j = 1 ∨ z r1 j * z r2 j = -1 := by
          rcases hz_pm1 r1 j with h|h|h <;> rcases hz_pm1 r2 j with h'|h'|h'
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h' hne2j
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2j
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        omega
    -- Every neighbor s of r1 in R has inner (u r2) (u s) = 1!
    have hsub_nb : R.filter (fun s => inner ℝ (u r1.1) (u s) = 1) ⊆
        R.filter (fun s => inner ℝ (u r1.1) (u s) = 1 ∧ inner ℝ (u r2.1) (u s) = 1) := by
      intro s hs
      obtain ⟨hsR, hs1⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨hsR, hs1, ?_⟩
      let sr : {r // r ∈ R} := ⟨s, hsR⟩
      have hds1 : z r1 i * z sr i + z r1 j * z sr j = 1 := by
        have h := hz_gram r1 sr
        rw [hs1] at h
        have hsum : ∑ t : Fin m, (z r1 t : ℝ) * (z sr t : ℝ) =
            ((z r1 i * z sr i + z r1 j * z sr j : ℤ) : ℝ) := by
          rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
            simp only [mem_insert, mem_singleton, not_or] at ht
            rw [hzero1 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton]
          push_cast; ring
        rw [hsum] at h
        exact_mod_cast h.symm
      have hds2_eq : inner ℝ (u r2.1) (u s) = ((z r2 i * z sr i + z r2 j * z sr j : ℤ) : ℝ) := by
        have h := hz_gram r2 sr
        rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
          simp only [mem_insert, mem_singleton, not_or] at ht
          rw [hzero2 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton] at h
        push_cast; exact h
      have hs_ne2 : s ≠ r2.1 := by
        intro h; subst h; rw [hdot12_0.1] at hs1; norm_num at hs1
      have hds2_ge0 : (0 : ℝ) ≤ inner ℝ (u r2.1) (u s) := by
        rcases hoff r2.1 r2.2 s hsR hs_ne2.symm with h | h <;> linarith
      rw [hds2_eq] at hds2_ge0 ⊢
      have hz_ge0 : 0 ≤ z r2 i * z sr i + z r2 j * z sr j := by exact_mod_cast hds2_ge0
      have hz_eq1 : z r2 i * z sr i + z r2 j * z sr j = 1 := by
        have h1_pm : z r1 i = 1 ∨ z r1 i = -1 := (hz_pm1 r1 i).resolve_left hne1i
        have h1j_pm : z r1 j = 1 ∨ z r1 j = -1 := (hz_pm1 r1 j).resolve_left hne1j
        have h2_pm : z r2 i = 1 ∨ z r2 i = -1 := (hz_pm1 r2 i).resolve_left hne2i
        have h2j_pm : z r2 j = 1 ∨ z r2 j = -1 := (hz_pm1 r2 j).resolve_left hne2j
        have hxor : (z sr i = 0 ∧ (z sr j = 1 ∨ z sr j = -1)) ∨
            ((z sr i = 1 ∨ z sr i = -1) ∧ z sr j = 0) := by
          rcases hz_pm1 sr i with si|si|si <;> rcases hz_pm1 sr j with sj|sj|sj
          · rw [si, sj] at hds1; norm_num at hds1
          · left; exact ⟨si, Or.inl sj⟩
          · left; exact ⟨si, Or.inr sj⟩
          · right; exact ⟨Or.inl si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · right; exact ⟨Or.inr si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
        rcases hxor with ⟨si0, sj_pm⟩ | ⟨si_pm, sj0⟩
        · rw [si0, mul_zero, zero_add] at hz_ge0 ⊢
          rcases h2j_pm with a|a <;> rcases sj_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
        · rw [sj0, mul_zero, add_zero] at hz_ge0 ⊢
          rcases h2_pm with a|a <;> rcases si_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
      rw [hz_eq1]; norm_num
    have h12 := hdeg12 r1.1 r1.2
    have h4 := hcommon4 r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) hdot12_0.1
    have hle := card_le_card hsub_nb
    omega
  -- Consistent sign at every active coordinate!
  have hsign_eq : ∀ t : Fin m, ∀ r1 r2 : {r // r ∈ R},
      z r1 t ≠ 0 → z r2 t ≠ 0 → z r1 t = z r2 t := by
    intro t r1 r2 h1 h2
    by_cases hr12 : r1 = r2
    · rw [hr12]
    · obtain ⟨i1, j1, hij1, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
      obtain ⟨i2, j2, hij2, hsupp2⟩ := Finset.card_eq_two.mp (hz_supp2 r2)
      -- Intersection of the two supports is strictly {t}
      have ht1 : t ∈ ({i1, j1} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, h1⟩
      have ht2 : t ∈ ({i2, j2} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, h2⟩
      have hinter_eq : (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
          (univ.filter (fun x : Fin m => z r2 x ≠ 0)) = {t} := by
        apply eq_of_subset_of_card_le
        · have hne_supp := hsupp_inj r1 r2 hr12
          have hcard_lt : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card < 2 := by
            have hle := card_le_card (inter_subset_left (s₁ := univ.filter (fun x => z r1 x ≠ 0))
              (s₂ := univ.filter (fun x => z r2 x ≠ 0)))
            rw [hz_supp2 r1] at hle
            by_contra hge
            have heq2 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
                (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 2 := by omega
            have hsub1 := eq_of_subset_of_card_le inter_subset_left (by rw [hz_supp2 r1, heq2])
            have hsub2 := eq_of_subset_of_card_le inter_subset_right (by rw [hz_supp2 r2, heq2])
            exact hne_supp (hsub1.symm.trans hsub2)
          have ht_in : t ∈ (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0)) :=
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
          have hcard1 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 1 := by
            have := card_pos.mpr ⟨t, ht_in⟩; omega
          obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
          rw [hw] at ht_in ⊢
          have htw : t = w := mem_singleton.mp ht_in
          rw [htw]
        · rw [card_singleton]
          exact card_pos.mpr ⟨t, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩
      have hdot : inner ℝ (u r1.1) (u r2.1) = ((z r1 t * z r2 t : ℤ) : ℝ) := by
        rw [hz_gram r1 r2]
        rw [← sum_subset (subset_univ ({t} : Finset (Fin m))) (fun x _ hx => by
          have hxt : x ≠ t := by simpa using hx
          by_contra hne
          have h1' : z r1 x ≠ 0 := fun h => hne (by simp [h])
          have h2' : z r2 x ≠ 0 := fun h => hne (by simp [h])
          have hm : x ∈ ({t} : Finset (Fin m)) := hinter_eq ▸
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1'⟩, mem_filter.mpr ⟨mem_univ _, h2'⟩⟩
          exact hxt (mem_singleton.mp hm)), sum_singleton]
        push_cast; rfl
      have hge0 : (0 : ℝ) ≤ inner ℝ (u r1.1) (u r2.1) := by
        rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h | h <;> linarith
      rw [hdot] at hge0
      have hz_ge0 : 0 ≤ z r1 t * z r2 t := by exact_mod_cast hge0
      rcases (hz_pm1 r1 t).resolve_left h1 with ha|ha <;>
        rcases (hz_pm1 r2 t).resolve_left h2 with hb|hb
      · rw [ha, hb]
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb]
  -- Trim to active vertices V0 and flip signs!
  let V0 : Finset (Fin m) := univ.filter (fun t : Fin m => ∃ r : {r // r ∈ R}, z r t ≠ 0)
  let m0 : ℕ := V0.card
  have hm0_le : m0 ≤ 21 := by
    have : V0.card ≤ m := (card_le_card (subset_univ V0)).trans (by simp)
    omega
  let eV : Fin m0 ≃ {t : Fin m // t ∈ V0} := (Fintype.equivFinOfCardEq (by simp [m0])).symm
  let σ : Fin m → ℤ := fun t =>
    if h : ∃ r : {r // r ∈ R}, z r t ≠ 0 then z h.choose t else 1
  have hσ_sq : ∀ t : Fin m, σ t * σ t = 1 := by
    intro t
    by_cases h : ∃ r : {r // r ∈ R}, z r t ≠ 0
    · simp only [σ, dif_pos h]
      rcases hz_pm1 h.choose t with h0 | h1 | h1
      · exact absurd h0 h.choose_spec
      · simp [h1]
      · simp [h1]
    · simp only [σ, dif_neg h, mul_one]
  have hflip : ∀ (r : {r // r ∈ R}) (t : Fin m),
      σ t * z r t = if z r t ≠ 0 then 1 else 0 := by
    intro r t
    by_cases hne : z r t ≠ 0
    · have hex : ∃ s : {s // s ∈ R}, z s t ≠ 0 := ⟨r, hne⟩
      simp only [σ, dif_pos hex, if_pos hne]
      rw [hsign_eq t hex.choose r hex.choose_spec hne]
      rcases hz_pm1 r t with h0 | h1 | h1
      · exact absurd h0 hne
      · simp [h1]
      · simp [h1]
    · push Not at hne; simp [hne]
  -- Extract the 2 active endpoints (a r, b r) in Fin m0 for each root r
  have hsupp_V0 : ∀ r : {r // r ∈ R},
      (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card = 2 := by
    intro r
    have hcard_eq : (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card =
        (univ.filter (fun t : Fin m => z r t ≠ 0)).card := by
      apply Finset.card_bij (fun i _ => (eV i).1)
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact eV.injective (Subtype.ext h)
      · intro t ht
        have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r, (mem_filter.mp ht).2⟩
        refine ⟨eV.symm ⟨t, htV⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [Equiv.apply_symm_apply] using (mem_filter.mp ht).2
        · simp [Equiv.apply_symm_apply]
    rw [hcard_eq, hz_supp2 r]
  choose a b hab hsupp_ab using fun r : {r // r ∈ R} => Finset.card_eq_two.mp (hsupp_V0 r)
  refine ⟨m0, hm0_le, a, b, hab, ?_, ?_, ?_⟩
  · -- Distinct edges
    intro r1 r2 hr12 heq
    apply hsupp_inj r1 r2 hr12
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h1
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r1, h1⟩
      let i := eV.symm ⟨t, htV⟩
      have hi1 : i ∈ ({a r1, b r1} : Finset (Fin m0)) := by
        rw [← hsupp_ab r1]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h1⟩
      rw [heq, ← hsupp_ab r2] at hi1
      simpa [i] using (mem_filter.mp hi1).2
    · intro h2
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r2, h2⟩
      let i := eV.symm ⟨t, htV⟩
      have hi2 : i ∈ ({a r2, b r2} : Finset (Fin m0)) := by
        rw [← hsupp_ab r2]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h2⟩
      rw [← heq, ← hsupp_ab r1] at hi2
      simpa [i] using (mem_filter.mp hi2).2
  · -- Every vertex in Fin m0 is active
    intro i
    obtain ⟨r, hr⟩ := (mem_filter.mp (eV i).2).2
    have hi : i ∈ ({a r, b r} : Finset (Fin m0)) := by
      rw [← hsupp_ab r]; exact mem_filter.mpr ⟨mem_univ _, hr⟩
    exact ⟨r, by simpa using hi⟩
  · -- Exact Gram match
    intro r s
    rw [hz_gram r s]
    have hstep1 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t ∈ V0, ((σ t * z r t : ℤ) : ℝ) * ((σ t * z s t : ℤ) : ℝ) := by
      rw [← sum_subset (subset_univ V0) (fun t _ ht => by
        simp only [V0, mem_filter, mem_univ, true_and, not_exists, not_not] at ht
        rw [ht r]; simp)]
      apply sum_congr rfl; intro t _
      have hsq : ((σ t * σ t : ℤ) : ℝ) = 1 := by rw [hσ_sq t]; norm_num
      push_cast at hsq ⊢
      calc (z r t : ℝ) * (z s t : ℝ)
          = ((σ t : ℝ) * (σ t : ℝ)) * ((z r t : ℝ) * (z s t : ℝ)) := by rw [hsq, one_mul]
        _ = (σ t : ℝ) * (z r t : ℝ) * ((σ t : ℝ) * (z s t : ℝ)) := by ring
    rw [hstep1]
    apply Finset.sum_bij (fun t ht => eV.symm ⟨t, ht⟩)
    · intro _ _; exact mem_univ _
    · intro t1 h1 t2 h2 heq
      exact congrArg Subtype.val (eV.symm.injective heq)
    · intro i _; exact ⟨(eV i).1, (eV i).2, by simp⟩
    · intro t ht
      rw [hflip r t, hflip s t]
      have hm : ∀ (w : {r // r ∈ R}),
          (z w t ≠ 0) ↔ (eV.symm ⟨t, ht⟩ = a w ∨ eV.symm ⟨t, ht⟩ = b w) := by
        intro w
        have h1 : eV.symm ⟨t, ht⟩ ∈ ({a w, b w} : Finset (Fin m0)) ↔
            eV.symm ⟨t, ht⟩ ∈ univ.filter (fun i : Fin m0 => z w (eV i).1 ≠ 0) := by
          rw [hsupp_ab w]
        simpa [Equiv.apply_symm_apply] using h1.symm
      by_cases hr : z r t ≠ 0 <;> by_cases hs : z s t ≠ 0 <;>
        simp [hr, hs, (hm r).mp, (hm s).mp, mt (hm r).mpr, mt (hm s).mpr]

end UnsignedEdgeModel

theorem connected_model
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 20)
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    : let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∃ (m : ℕ) (_ : m ≤ 21) (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
        G.Connected := by
    classical
    let R : Finset (Fin 157) := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
    have hR70 : 70 ≤ R.card := card_roots_ge_70 S hcard hsize hmeet hdeg12
    have hRne : R.Nonempty := card_pos.mp (by omega)
    have hR_diag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2 := fun r hr => by
      rw [hdiag r, (mem_filter.mp hr).2]; norm_num
    have hR_off : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1 := by
      intro r _ s _ hrs
      rw [hoff r s hrs]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hR_conn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
        (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False :=
      fun A B hAB hABd hABo hAne hBne =>
        root_graph_connected S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u htight
          A B hAB hABd hABo hAne hBne
    have hrank_lo : 12 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) :=
      two_distance_rank_ge_12 R (by omega) u hR_diag hR_off
    have hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 20 := by
      have hle : Submodule.span ℝ (u '' (R : Set (Fin 157))) ≤ V :=
        Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
      have := Submodule.finrank_mono hle; omega
    have hdeg12 : ∀ r ∈ R, 12 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card := by
      intro r hr
      have h12 := root_deg_ge_12 S hcard hsize hmeet hdeg12 (mem_filter.mp hr).2
      have heq : R.filter (fun s => inner ℝ (u r) (u s) = 1) =
          univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
            ∀ L ∈ S, r ∈ L → s ∉ L) := by
        ext s
        simp only [R, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hs11, h1⟩
          have hsr : s ≠ r := by
            intro h; subst h; rw [hdiag s, hs11] at h1; norm_num at h1
          rw [hoff r s hsr.symm] at h1
          have hno : ∀ L ∈ S, r ∈ L → s ∉ L := by
            by_contra h; rw [if_neg h] at h1; norm_num at h1
          exact ⟨hs11, hsr, hno⟩
        · rintro ⟨hs11, hsr, hno⟩
          exact ⟨hs11, by rw [hoff r s hsr.symm, if_pos hno]⟩
      rw [heq]; exact h12
    have hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
        (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 :=
      fun r hr s hs _ h0 =>
        OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.card_common_holes_roots S V u v0 huV hdiag hoff hv0_u htight r s
          (mem_filter.mp hr).2 (mem_filter.mp hs).2 h0
    obtain ⟨m0, hm0_le, a, b, hab, hdist, hactive, hgram⟩ :=
      root_system_unsigned_edge_model R u hR_diag hR_off hR_conn hrank_lo hrank_hi hdeg12 hcommon4
    let G : SimpleGraph (Fin m0) :=
      { Adj := fun x y => ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)
        symm := ⟨fun x y ⟨r, h⟩ => ⟨r, h.symm⟩⟩
        loopless := ⟨fun x ⟨r, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab r (h1.trans h2.symm)⟩ }
    have hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x) :=
      fun _ _ => Iff.rfl
    have hG_conn : G.Connected := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_connected R hRne u hR_conn a b hactive hgram G hG
    exact ⟨m0, hm0_le, a, b, G, hab, hdist, hactive, hgram, hG, hG_conn⟩

end Seed137Frame

-- Seed137Projection
namespace Seed137Frame
open Finset

/-- Any vector in the frame orthogonal to the roots with the projection
identity satisfies the bound. This applies to v0 minus its root projection. -/
theorem frame_residual
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 20)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hw : w ∈ V)
    (proj : inner ℝ w v0 = inner ℝ w w)
    (orth : ∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) :
    3 * inner ℝ w w ≤ 4 := by
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have rangeD (x) : d x ≤ 8 ∧ d x ≠ 1 := by
    refine ⟨delta_le_8 S hcard hsize hmeet hno12 x, ?_⟩
    have := hno12 x
    unfold d
    omega
  apply residual_bound d (fun x => inner ℝ w (u x)) _ rangeD
  · intro x small
    have ne := (rangeD x).2
    by_cases hx : d x = 0
    · have he : inner ℝ (u x) (u x) = 0 := by
        rw [hdiag, show 13 - (S.filter (x ∈ ·)).card = 0 from hx]
        norm_num
      rw [inner_self_eq_zero.mp he, inner_zero_right]
    · apply orth
      unfold d at *
      omega
  · unfold d
    exact_mod_cast sum_delta_excess_eq S hcard hsize hmeet
  · rw [← inner_sum, total, inner_smul_right, proj]
  · have ht := htight v0 hv w hw
    rw [hv2, real_inner_comm w v0, proj] at ht
    simp_rw [hv0_u] at ht
    unfold d
    linarith
  · simp_rw [sq]
    rw [htight w hw w hw, proj]

end Seed137Frame

-- Seed137Axes
namespace Seed137Frame
open Finset

theorem axis_error
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 20) :
    ∃ y : Fin m0 → ℝ, 3 * (∑ i, (y i*y i - 2*y i + 1)) ≤ 3*(m0:ℝ)-56 ∧
      ∀ s : Fin m0 → ℝ, (∀ r, s (a r) + s (b r) = 0) → ∑ i, s i * y i = 0 := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let T : ({r // r ∈ R} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 157) :=
    { toFun := fun c => ∑ r, c r • u r.val
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [smul_sum, mul_smul] }
  let W := LinearMap.range T
  let p := W.starProjection v0
  have hp : p ∈ W := W.starProjection_apply_mem v0
  obtain ⟨c,hc⟩ := (show ∃ c, T c = p from hp)
  change ∑ r, c r • u r.val = p at hc
  have hpV : p ∈ V := by
    rw [← hc]
    exact V.sum_mem fun r _ => V.smul_mem _ (huV _)
  have perp := (Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal v0)
  have po : inner ℝ (v0-p) p = 0 := perp p hp
  have proj : inner ℝ (v0-p) v0 = inner ℝ (v0-p) (v0-p) := by
    rw [inner_sub_right, po, sub_zero]
  have ort (x : Fin 157) (hx : (S.filter (x ∈ ·)).card = 11) :
      inner ℝ (v0-p) (u x) = 0 := by
    apply perp
    let r : {r // r ∈ R} := ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    refine ⟨fun i => if i = r then 1 else 0, ?_⟩
    simp [T, ite_smul, r]
  have bound := frame_residual S hcard hsize hmeet hno12 V u v0 hdiag hv0_u htight hv hv2
    hsum_all _ (V.sub_mem hv hpV) proj ort
  let y : Fin m0 → ℝ := fun i => ∑ r, if i = a r ∨ i = b r then c r else 0
  have norm : inner ℝ p p = ∑ i, y i * y i := by
    rw [← hc]
    exact OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_gram_eq R u a b hgram c c
  have mass : ∑ i, y i = inner ℝ v0 p := by
    unfold y
    rw [sum_comm, ← hc, inner_sum]
    apply sum_congr rfl
    intro r _
    have hr := (mem_filter.mp r.property).2
    rw [inner_smul_right, hv0_u, hr]
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    rw [← sum_filter, he, sum_pair (hab r)]
    norm_num
    ring
  refine ⟨y, ?_, ?_⟩
  · rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← norm, mass, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inner_sub_left] at po
    rw [← proj, inner_sub_left, hv2, real_inner_comm v0 p] at bound
    linarith
  · intro s hs
    unfold y
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, he, sum_pair (hab r), ← add_mul, hs, zero_mul]

theorem axes_lower
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 20) : 19 ≤ m0 := by
  obtain ⟨y,h,_⟩ := axis_error S hcard hsize hmeet hno12 V u v0 huV hdiag hsum_all hv0_u htight a b hab hgram hv hv2
  have err : 0 ≤ ∑ i, (y i*y i - 2*y i + 1) :=
    sum_nonneg fun i _ => by nlinarith [sq_nonneg (y i - 1)]
  by_contra! small
  have : (m0 : ℝ) ≤ 18 := by exact_mod_cast (show m0 ≤ 18 by omega)
  linarith

theorem split_sizes
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 20)
    (hm : m0 = 19 ∨ m0 = 20)
    (A0 B0 : Finset (Fin m0))
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0)) :
    (A0.card = 9 ∧ B0.card = 10) ∨ (A0.card = 10 ∧ B0.card = 9) ∨
    (A0.card + B0.card = 20 ∧ 8 ≤ A0.card ∧ A0.card ≤ 12) := by
  classical
  obtain ⟨y,h,orth⟩ := axis_error S hcard hsize hmeet hno12 V u v0 huV hdiag hsum_all hv0_u htight a b hab hgram hv hv2
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  have hpq_sum : A0.card + B0.card = m0 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc; omega
  let p : ℤ := (A0.card : ℤ)
  let q : ℤ := (B0.card : ℤ)
  have hsum_sgn : ∑ i : Fin m0, sgn i = ((p - q : ℤ) : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A0, sgn i = (A0.card : ℝ) := by
      have h1 : ∀ i ∈ A0, sgn i = 1 := fun i hi => by simp [sgn, hi]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ B0, sgn i = -(B0.card : ℝ) := by
      have h1 : ∀ i ∈ B0, sgn i = -1 := fun i hi => by
        have hna : i ∉ A0 := fun h => disjoint_left.mp hdisj h hi; simp [sgn, hna]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; simp only [p, q]; push_cast; ring
  have hz := orth sgn hsgn_edge
  have test (t : ℝ) : 0 ≤ (∑ i, (y i*y i - 2*y i + 1)) -
      2*t*((p-q : ℤ):ℝ) + (m0:ℝ)*t^2 := by
    have nn : 0 ≤ ∑ i, ((y i*y i - 2*y i + 1) + 2*t*(sgn i*y i) -
        2*t*sgn i + t^2) := by
      apply sum_nonneg
      intro i _
      nlinarith [sq_nonneg (y i - 1 + t*sgn i),
        congrArg (fun x : ℝ => t^2*x) (hsgn_sq i)]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, hz,
        ← mul_sum, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at nn
    linarith
  rcases hm with hm|hm
  · have both : (-3:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 3 := by
      have hmR : (m0:ℝ) = 19 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-1/6)
      have r := test (1/6)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -3 < p-q ∧ p-q < 3 := by exact_mod_cast both
    unfold p q at this
    omega
  · have both : (-6:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 6 := by
      have hmR : (m0:ℝ) = 20 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-1/4)
      have r := test (1/4)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -6 < p-q ∧ p-q < 6 := by exact_mod_cast both
    unfold p q at this
    omega

end Seed137Frame

-- Seed137Upper
/- Upper bound adapted from R3 PR 101570, using dimension 20. -/
namespace Seed137Frame
open Finset
open scoped BigOperators
lemma bipartite_contradiction_21
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 20)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 20)
    {m0 : ℕ} (hm0 : m0 = 21)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (A0 B0 : Finset (Fin m0)) (i0 : Fin m0) (hi0 : i0 ∈ A0)
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0))
    (hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1) : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := Submodule.span ℝ (u '' (R : Set (Fin 157)))
  have hW_le_V : W ≤ V := Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  -- Build 20 linearly independent vectors in W corresponding to e_j - sgn j • e_i0 (j ≠ i0)!
  have hex_j : ∀ j : {j : Fin m0 // j ≠ i0}, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0) := by
    intro j
    apply OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn
    change ∑ t : Fin m0,
        ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t = 0
    have h1 : ∀ t : Fin m0,
        ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t =
        (if t = j.1 then sgn j.1 else 0) - (if t = i0 then sgn j.1 * sgn i0 else 0) := fun t => by
      by_cases h1 : t = j.1 <;> by_cases h2 : t = i0
      · exact absurd (h1.symm.trans h2) j.2
      · subst h1; simp [h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    simp_rw [h1, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    simp [sgn, hi0]
  choose cj hcj using hex_j
  let wj : {j : Fin m0 // j ≠ i0} → EuclideanSpace ℝ (Fin 157) := fun j =>
    ∑ r : {r // r ∈ R}, cj j r • u r.1
  have hwj_W : ∀ j, wj j ∈ W := fun j =>
    W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hwj_ind : LinearIndependent ℝ (fun j : {j : Fin m0 // j ≠ i0} => (⟨wj j, hwj_W j⟩ : W)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j0
    have hval : (∑ j : {j : Fin m0 // j ≠ i0}, g j • wj j) = 0 := by
      have := congrArg Subtype.val hg; simpa using this
    have hcomb : (∑ j : {j : Fin m0 // j ≠ i0}, g j • wj j) =
        ∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1 := by
      simp only [wj, smul_sum, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => by rw [Finset.sum_smul]
    have h0 : inner ℝ (∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1)
        (∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1) = 0 := by
      rw [← hcomb, hval, inner_zero_left]
    rw [OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_gram_eq R u a b hgram] at h0
    have hsq_nn : ∀ t ∈ (univ : Finset (Fin m0)), (0 : ℝ) ≤
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then ∑ j, g j * cj j r else 0) *
        (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then ∑ j, g j * cj j s else 0) :=
      fun _ _ => mul_self_nonneg _
    have ht0 := (sum_eq_zero_iff_of_nonneg hsq_nn).mp h0 j0.1 (mem_univ _)
    have hzero : (∑ r : {r // r ∈ R}, if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) = 0 :=
      mul_self_eq_zero.mp ht0
    have heval : (∑ r : {r // r ∈ R}, if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) =
        g j0 := by
      have h1 : ∀ r : {r // r ∈ R},
          (if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) =
          ∑ j : {j : Fin m0 // j ≠ i0}, g j * (if j0.1 = a r ∨ j0.1 = b r then cj j r else 0) :=
        fun r => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      have h2 : ∀ j : {j : Fin m0 // j ≠ i0},
          (∑ r : {r // r ∈ R}, g j * (if j0.1 = a r ∨ j0.1 = b r then cj j r else 0)) =
          if j = j0 then g j0 else 0 := fun j => by
        rw [← mul_sum, hcj j j0.1, if_neg j0.2, mul_zero, sub_zero]
        by_cases hjj : j = j0
        · subst hjj; simp
        · have hne : j0.1 ≠ j.1 := fun h => hjj (Subtype.ext h.symm)
          simp [hjj, hne]
      simp_rw [h2, sum_ite_eq', mem_univ, if_true]
    linarith
  have hW_eq_V : W = V := by
    have hcard_j : Fintype.card {j : Fin m0 // j ≠ i0} = 20 := by
      rw [Fintype.card_subtype]
      have heq : (univ.filter (fun j : Fin m0 => j ≠ i0)) = univ.erase i0 := by
        ext j; simp [mem_erase]
      rw [heq, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]; omega
    have h20 : 20 ≤ Module.finrank ℝ W := by
      have := hwj_ind.fintype_card_le_finrank; omega
    have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hW_le_V
    exact Submodule.eq_of_le_of_finrank_eq hW_le_V (by omega)
  -- Project 1_21 onto H: z1 t = 1 - ((p - q) / 21) * sgn t
  let p : ℤ := (A0.card : ℤ)
  let q : ℤ := (B0.card : ℤ)
  have hsum_sgn : ∑ i : Fin m0, sgn i = ((p - q : ℤ) : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A0, sgn i = (A0.card : ℝ) := by
      have h1 : ∀ i ∈ A0, sgn i = 1 := fun i hi => by simp [sgn, hi]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ B0, sgn i = -(B0.card : ℝ) := by
      have h1 : ∀ i ∈ B0, sgn i = -1 := fun i hi => by
        have hna : i ∉ A0 := fun h => disjoint_left.mp hdisj h hi
        simp [sgn, hna]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; simp only [p, q]; push_cast; ring
  let z1 : Fin m0 → ℝ := fun i => 1 - (((p - q : ℤ) : ℝ) / 21) * sgn i
  have hz1_orth : ∑ i : Fin m0, z1 i * sgn i = 0 := by
    have h1 : ∀ i : Fin m0, z1 i * sgn i = sgn i - ((p - q : ℤ) : ℝ) / 21 := fun i => by
      simp only [z1]
      calc (1 - ((p - q : ℤ) : ℝ) / 21 * sgn i) * sgn i
          = sgn i - ((p - q : ℤ) : ℝ) / 21 * (sgn i * sgn i) := by ring
        _ = sgn i - ((p - q : ℤ) : ℝ) / 21 := by rw [hsgn_sq i, mul_one]
    simp_rw [h1, sum_sub_distrib, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  obtain ⟨c1, hc1⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn z1 hz1_orth
  let w1 : EuclideanSpace ℝ (Fin 157) := ∑ r : {r // r ∈ R}, c1 r • u r.1
  have hw1_W : w1 ∈ W := W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hw1_eq_v0 : w1 = v0 := by
    have hdiff_W : w1 - v0 ∈ W := W.sub_mem hw1_W (hW_eq_V.symm ▸ hv0V)
    have horth_r : ∀ r : {r // r ∈ R}, inner ℝ (w1 - v0) (u r.1) = 0 := by
      intro r
      rw [inner_sub_left]
      have hw1_r : inner ℝ w1 (u r.1) = 2 := by
        have hur : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by simp
        rw [hur]
        simp only [w1]
        rw [OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_gram_eq R u a b hgram]
        have hterm : ∀ i : Fin m0,
            (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) *
            (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
            if i = a r ∨ i = b r then z1 i else 0 := fun i => by
          rw [hc1 i]
          have h2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
              if i = a r ∨ i = b r then 1 else 0 := by
            have h3 : ∀ s : {s // s ∈ R},
                (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
                if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
              by_cases hsr : s = r
              · subst hsr; simp
              · simp [hsr]
            simp_rw [h3, sum_ite_eq', mem_univ, if_true]
          rw [h2]; split_ifs <;> ring
        simp_rw [hterm]
        rw [← sum_subset (subset_univ ({a r, b r} : Finset (Fin m0))) (fun i _ hi => by
          simp only [mem_insert, mem_singleton, not_or] at hi; simp [hi.1, hi.2]),
          sum_insert (by simp [hab r]), sum_singleton]
        simp only [or_true, true_or, ↓reduceIte, z1]
        have h0 := hsgn_edge r
        linear_combination -(((p - q : ℤ) : ℝ) / 21) * h0
      have hv0_r : inner ℝ v0 (u r.1) = 2 := by rw [hv0_u, (mem_filter.mp r.2).2]; norm_num
      linarith
    have horth_W : ∀ z ∈ W, inner ℝ (w1 - v0) z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨r, hr, rfl⟩; exact horth_r ⟨r, hr⟩
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (horth_W (w1 - v0) hdiff_W))
  -- Squared norms give 20 = 21 - (p - q)^2 / 21 => (p - q)^2 = 21, impossible in ℤ!
  have hnorm_w1 : inner ℝ w1 w1 = 21 - ((p - q : ℤ) : ℝ) ^ 2 / 21 := by
    simp only [w1]
    rw [OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_gram_eq R u a b hgram]
    have h1 : ∀ i : Fin m0,
        (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
        (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) =
        1 - (2 * ((p - q : ℤ) : ℝ) / 21) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 441 := fun i => by
      rw [hc1 i]
      simp only [z1]
      have hsq := hsgn_sq i
      calc (1 - ((p - q : ℤ) : ℝ) / 21 * sgn i) * (1 - ((p - q : ℤ) : ℝ) / 21 * sgn i)
          = 1 - (2 * ((p - q : ℤ) : ℝ) / 21) * sgn i +
              ((p - q : ℤ) : ℝ) ^ 2 / 441 * (sgn i * sgn i) := by ring
        _ = 1 - (2 * ((p - q : ℤ) : ℝ) / 21) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 441 := by
            rw [hsq, mul_one]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_sgn, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  rw [hw1_eq_v0, hv0_sq] at hnorm_w1
  have h21r : (((p - q) ^ 2 : ℤ) : ℝ) = ((21 : ℤ) : ℝ) := by
    push_cast at hnorm_w1 ⊢; linarith
  have h21z : (p - q) ^ 2 = 21 := by exact_mod_cast h21r
  rcases le_or_gt (p - q) 4 with hle4 | hgt4
  · rcases le_or_gt (p - q) (-5) with hle5 | hgt5
    · nlinarith
    · nlinarith
  · nlinarith

theorem axes_upper
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 20)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 20)
    {m0 : ℕ} (hm0 : m0 = 21)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  by_cases odd : ∃ (i : Fin m0) (w : G.Walk i i), Odd w.length
  · obtain ⟨w0, w_odd, hodd⟩ := odd
    -- Step 1: Every standard basis vector e_i is in range S_map, giving orthonormal f_i ∈ V!
    have hS_basis : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ,
        ∀ t : Fin m0, (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
          if t = i then (1 : ℝ) else 0 := by
      obtain ⟨c0, hc0⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_in_range_S R a b hab G hG w_odd
      have hpow0 : (-1 : ℝ) ^ w_odd.length = -1 := hodd.neg_one_pow
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ci, hci⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_in_range_S R a b hab G hG wi
      let s : ℝ := (-1 : ℝ) ^ wi.length
      refine ⟨fun r => ci r + (s / 2) * c0 r, fun t => ?_⟩
      have hsp : ∀ r : {r // r ∈ R},
          (if t = a r ∨ t = b r then ci r + s / 2 * c0 r else 0) =
          (if t = a r ∨ t = b r then ci r else 0) +
            (s / 2) * (if t = a r ∨ t = b r then c0 r else 0) := fun r => by split_ifs <;> ring
      simp_rw [hsp, sum_add_distrib, ← mul_sum, hci t, hc0 t, hpow0]
      simp only [s]
      ring
    choose c_e hc_e using hS_basis
    let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i =>
      ∑ r : {r // r ∈ R}, c_e i r • u r.1
    have hfV : ∀ i : Fin m0, f i ∈ V := fun i =>
      V.sum_mem fun r _ => V.smul_mem _ (huV r.1)
    have hf_orth : ∀ i j : Fin m0, inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
      intro i j
      simp only [f]
      rw [OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_gram_eq R u a b hgram]
      have hterm : ∀ t : Fin m0,
          (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c_e i r else 0) *
          (∑ s : {r // r ∈ R}, if t = a s ∨ t = b s then c_e j s else 0) =
          if t = i then (if i = j then (1 : ℝ) else 0) else 0 := fun t => by
        rw [hc_e i t, hc_e j t]
        by_cases hti : t = i
        · subst hti; split_ifs <;> norm_num
        · simp [hti]
      simp_rw [hterm, sum_ite_eq', mem_univ, if_true]
    have hu_eq : ∀ r : {r // r ∈ R}, u r.1 = f (a r) + f (b r) := by
      intro r
      have hL : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by
        simp
      have hR : f (a r) + f (b r) = ∑ s : {s // s ∈ R}, (c_e (a r) s + c_e (b r) s) • u s.1 := by
        simp only [f, ← sum_add_distrib]
        exact sum_congr rfl fun s _ => (add_smul _ _ _).symm
      rw [hL, hR]
      apply OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_T_eq_of_S_eq R u a b hgram
      intro i
      have hsp1 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
          if i = a r ∨ i = b r then 1 else 0 := by
        have h1 : ∀ s : {s // s ∈ R},
            (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
            if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
          by_cases hsr : s = r
          · subst hsr; simp
          · simp [hsr]
        simp_rw [h1, sum_ite_eq', mem_univ, if_true]
      have hsp2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
          (if i = a r then (1 : ℝ) else 0) + (if i = b r then (1 : ℝ) else 0) := by
        have h1 : ∀ s : {s // s ∈ R},
            (if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
            (if i = a s ∨ i = b s then c_e (a r) s else 0) +
            (if i = a s ∨ i = b s then c_e (b r) s else 0) := fun s => by split_ifs <;> ring
        simp_rw [h1, sum_add_distrib, hc_e (a r) i, hc_e (b r) i]
      rw [hsp1, hsp2]
      by_cases ha' : i = a r <;> by_cases hb' : i = b r
      · exact absurd (ha'.symm.trans hb') (hab r)
      · simp [ha', hab r]
      · simp [hb', (hab r).symm]
      · simp [ha', hb']
    -- Step 2: 13 ≤ m0 ≤ 20
    have hm0_le_20 : m0 ≤ 20 := by
      have hlin : LinearIndependent ℝ (fun i : Fin m0 => (⟨f i, hfV i⟩ : V)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have h0 : inner ℝ (∑ i : Fin m0, g i • f i) (f j) = 0 := by
          have hval : (∑ i : Fin m0, g i • f i) = 0 := by
            have := congrArg Subtype.val hg
            simpa using this
          rw [hval, inner_zero_left]
        rw [sum_inner] at h0
        have hterm : ∀ i : Fin m0, inner ℝ (g i • f i) (f j) = if i = j then g j else 0 := fun i => by
          rw [inner_smul_left, conj_trivial, hf_orth i j]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        simp_rw [hterm, sum_ite_eq', mem_univ, if_true] at h0
        exact h0
      have hle := hlin.fintype_card_le_finrank
      rw [Fintype.card_fin, hdimV] at hle
      exact hle
    omega
  · push Not at odd
    let i0 : Fin m0 := ⟨0, by omega⟩
    obtain ⟨A,B,hi,hu,hd,hcross,hs⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.bipartite_partition_of_no_odd_walk G hG_conn i0 odd
    apply bipartite_contradiction_21 S V u v0 hdimV huV hv0V hv0_u hv0_sq hm0 a b hab hgram
      G hG hG_conn A B i0 hi hu hd _ hs
    intro r
    exact hcross _ _ ((hG _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)

end Seed137Frame

-- Seed137Narrow
namespace Seed137Frame
open Finset

/-- Every qualifying frame admits a connected edge model on 19 or 20 axes. -/
theorem narrow_model
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 20)
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 20)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    : let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∃ (m : ℕ) (_ : m = 19 ∨ m = 20) (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
        G.Connected := by
  obtain ⟨m,le,a,b,G,ab,dist,active,gram,adj,conn⟩ :=
    connected_model S hcard hsize hmeet hdeg12 V u v0 hdimV huV hdiag hoff hv0_u htight
  have lo := axes_lower S hcard hsize hmeet hdeg12 V u v0 huV hdiag total hv0_u htight
    a b ab gram hv hv2
  have ne : m ≠ 21 := fun eq =>
    axes_upper S V u v0 hdimV huV hv hv0_u hv2 eq a b ab gram G adj conn
  exact ⟨m,by omega,a,b,G,ab,dist,active,gram,adj,conn⟩

end Seed137Frame

-- Seed137Odd
/- Adapted from PR 101570, R3 nonbipartite argument. Only a single
   coordinate on points of deficit at most four needs to be checked. -/
namespace Seed137Frame
open Finset

theorem integral_of_small
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (g : Fin 157 → ℝ) (line : ∀ L ∈ S, ∑ x ∈ L, g x = 1)
    (small : ∀ x, 13 - (S.filter (x ∈ ·)).card ≤ 4 → ∃ k : ℤ, g x = (k : ℝ)) :
    ∀ x, ∃ k : ℤ, g x = (k : ℝ) := by
  classical
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  let bad := univ.filter (fun x => ¬ ∃ k : ℤ, g x = (k : ℝ))
  have empty : bad = ∅ := by
    by_contra hne
    have hHne := nonempty_iff_ne_empty.mpr hne
    have large (x) (hx : x ∈ bad) : 5 ≤ 13 - (S.filter (x ∈ ·)).card := by
      by_contra! h
      exact (mem_filter.mp hx).2 (small x (by omega))
    have hH_sub_X : bad ⊆ X := fun y hy =>
      mem_filter.mpr ⟨mem_univ _, by have := large y hy; omega⟩
    obtain ⟨x0, hx0H, hx0_min⟩ := exists_min_image bad
      (fun y => 13 - (S.filter (y ∈ ·)).card) hHne
    let t0 : ℕ := 13 - (S.filter (x0 ∈ ·)).card
    have ht0_ge5 : 5 ≤ t0 := large x0 hx0H
    have ht0_le8 : t0 ≤ 8 := delta_le_8 S hcard hsize hmeet hno12 x0
    have hex_other : ∀ L ∈ S.filter (x0 ∈ ·), ∃ y ∈ L, y ≠ x0 ∧ y ∈ bad := by
      intro L hL
      by_contra hnone
      push Not at hnone
      have hall_int : ∀ y ∈ L.erase x0, ∃ k : ℤ, g y = (k : ℝ) := by
        intro y hy
        have hyL : y ∈ L := (mem_erase.mp hy).2
        have hyne : y ≠ x0 := (mem_erase.mp hy).1
        have hnotH : y ∉ bad := hnone y hyL hyne
        simpa [bad] using hnotH
      choose ky hky using fun y : {y // y ∈ L.erase x0} => hall_int y.1 y.2
      have hsumL := line L (mem_filter.mp hL).1
      rw [← add_sum_erase L (fun y => g y) (mem_filter.mp hL).2] at hsumL
      have hsum_er : ∑ y ∈ L.erase x0, g y =
          ((∑ y : {y // y ∈ L.erase x0}, ky y : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        symm
        apply Finset.sum_bij (fun y _ => y.1)
        · intro y _; exact y.2
        · intro y1 _ y2 _ h; exact Subtype.ext h
        · intro y hy; exact ⟨⟨y, hy⟩, mem_univ _, rfl⟩
        · intro y _; exact (hky y).symm
      apply (mem_filter.mp hx0H).2
      refine ⟨1 - ∑ y : {y // y ∈ L.erase x0}, ky y, ?_⟩
      rw [hsum_er] at hsumL
      push_cast at hsumL ⊢
      linarith
    choose yL hyL_mem hyL_ne hyL_H using fun L : {L // L ∈ S.filter (x0 ∈ ·)} => hex_other L.1 L.2
    have hyL_inj : Function.Injective yL := by
      intro L1 L2 heq
      by_contra hneL
      have h1 := card_eq_one_iff_existsUnique.mp (hmeet L1.1 (mem_filter.mp L1.2).1
        L2.1 (mem_filter.mp L2.2).1 (fun h => hneL (Subtype.ext h)))
      have hy_in : yL L1 ∈ L1.1 ∩ L2.1 := mem_inter.mpr ⟨hyL_mem L1, heq ▸ hyL_mem L2⟩
      have hx_in : x0 ∈ L1.1 ∩ L2.1 := mem_inter.mpr ⟨(mem_filter.mp L1.2).2, (mem_filter.mp L2.2).2⟩
      exact hyL_ne L1 (h1.unique hy_in hx_in)
    have hH_card_ge : 14 - t0 ≤ bad.card := by
      have hsub : insert x0 (univ.image yL) ⊆ bad := by
        intro z hz
        rcases mem_insert.mp hz with rfl | himg
        · exact hx0H
        · rcases mem_image.mp himg with ⟨L, _, rfl⟩; exact hyL_H L
      have hx0_not : x0 ∉ univ.image yL := by
        intro h; rcases mem_image.mp h with ⟨L, _, hL⟩; exact hyL_ne L hL
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hx0_not, card_image_of_injective _ hyL_inj, card_univ,
        Fintype.card_coe] at hc
      have hle13 := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet x0
      omega
    have ht0_bound : (14 - t0 : ℤ) * (t0 : ℤ) * ((t0 : ℤ) - 2) ≤ 120 := by
      have hsumX : ∑ y ∈ X, ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
          (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) = 120 := by
        rw [← sum_delta_excess_eq S hcard hsize hmeet, ← sum_subset (subset_univ X)]
        intro y _ hyX
        have hle := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.deg_le_13 S hsize hmeet y
        have hne12 := hno12 y
        simp only [X, mem_filter, mem_univ, true_and, not_le] at hyX
        have h02 : 13 - (S.filter (y ∈ ·)).card = 0 ∨ 13 - (S.filter (y ∈ ·)).card = 2 := by omega
        rcases h02 with h | h <;> simp [h]
      have hnn : ∀ y ∈ X, (0 : ℤ) ≤ ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
          (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) := fun y hy => by
        have h3 : 3 ≤ 13 - (S.filter (y ∈ ·)).card := (mem_filter.mp hy).2
        nlinarith
      have hterm_ge : ∀ y ∈ bad, (t0 : ℤ) * ((t0 : ℤ) - 2) ≤
          ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
            (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) := fun y hy => by
        have hmin : t0 ≤ 13 - (S.filter (y ∈ ·)).card := hx0_min y hy
        have hminz : (t0 : ℤ) ≤ ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) := by exact_mod_cast hmin
        nlinarith
      have hc1 : ((14 - t0 : ℕ) : ℤ) ≤ (bad.card : ℤ) := by exact_mod_cast hH_card_ge
      have h14 : ((14 - t0 : ℕ) : ℤ) = 14 - (t0 : ℤ) := by omega
      have h0 : (0 : ℤ) ≤ (t0 : ℤ) * ((t0 : ℤ) - 2) := by nlinarith
      calc (14 - (t0 : ℤ)) * (t0 : ℤ) * ((t0 : ℤ) - 2)
          = (14 - (t0 : ℤ)) * ((t0 : ℤ) * ((t0 : ℤ) - 2)) := by ring
        _ ≤ (bad.card : ℤ) * ((t0 : ℤ) * ((t0 : ℤ) - 2)) := by nlinarith
        _ = ∑ _y ∈ bad, (t0 : ℤ) * ((t0 : ℤ) - 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ bad, ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
              (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) := sum_le_sum hterm_ge
        _ ≤ ∑ y ∈ X, ((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) *
              (((13 - (S.filter (y ∈ ·)).card : ℕ) : ℤ) - 2) :=
            sum_le_sum_of_subset_of_nonneg hH_sub_X fun y hy _ => hnn y hy
        _ = 120 := hsumX
    interval_cases t0 <;> norm_num at ht0_bound
  intro x
  by_contra hx
  have : x ∈ bad := mem_filter.mpr ⟨mem_univ _,hx⟩
  simp [empty] at this

theorem odd_direction
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    {m0 : ℕ} (hmin : 19 ≤ m0)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (w0 : Fin m0) (w_odd : G.Walk w0 w0) (hodd : Odd w_odd.length) :
    ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
      ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ) := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  -- Step 1: Every standard basis vector e_i is in range S_map, giving orthonormal f_i ∈ V!
  have hS_basis : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ,
      ∀ t : Fin m0, (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        if t = i then (1 : ℝ) else 0 := by
    obtain ⟨c0, hc0⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_in_range_S R a b hab G hG w_odd
    have hpow0 : (-1 : ℝ) ^ w_odd.length = -1 := hodd.neg_one_pow
    intro i
    obtain ⟨wi⟩ := hG_conn i w0
    obtain ⟨ci, hci⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_in_range_S R a b hab G hG wi
    let s : ℝ := (-1 : ℝ) ^ wi.length
    refine ⟨fun r => ci r + (s / 2) * c0 r, fun t => ?_⟩
    have hsp : ∀ r : {r // r ∈ R},
        (if t = a r ∨ t = b r then ci r + s / 2 * c0 r else 0) =
        (if t = a r ∨ t = b r then ci r else 0) +
          (s / 2) * (if t = a r ∨ t = b r then c0 r else 0) := fun r => by split_ifs <;> ring
    simp_rw [hsp, sum_add_distrib, ← mul_sum, hci t, hc0 t, hpow0]
    simp only [s]
    ring
  choose c_e hc_e using hS_basis
  let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i =>
    ∑ r : {r // r ∈ R}, c_e i r • u r.1
  have hfV : ∀ i : Fin m0, f i ∈ V := fun i =>
    V.sum_mem fun r _ => V.smul_mem _ (huV r.1)
  have hf_orth : ∀ i j : Fin m0, inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
    intro i j
    simp only [f]
    rw [OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_gram_eq R u a b hgram]
    have hterm : ∀ t : Fin m0,
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c_e i r else 0) *
        (∑ s : {r // r ∈ R}, if t = a s ∨ t = b s then c_e j s else 0) =
        if t = i then (if i = j then (1 : ℝ) else 0) else 0 := fun t => by
      rw [hc_e i t, hc_e j t]
      by_cases hti : t = i
      · subst hti; split_ifs <;> norm_num
      · simp [hti]
    simp_rw [hterm, sum_ite_eq', mem_univ, if_true]
  have hu_eq : ∀ r : {r // r ∈ R}, u r.1 = f (a r) + f (b r) := by
    intro r
    have hL : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by
      simp
    have hR : f (a r) + f (b r) = ∑ s : {s // s ∈ R}, (c_e (a r) s + c_e (b r) s) • u s.1 := by
      simp only [f, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => (add_smul _ _ _).symm
    rw [hL, hR]
    apply OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.edge_model_T_eq_of_S_eq R u a b hgram
    intro i
    have hsp1 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
        if i = a r ∨ i = b r then 1 else 0 := by
      have h1 : ∀ s : {s // s ∈ R},
          (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
          if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
        by_cases hsr : s = r
        · subst hsr; simp
        · simp [hsr]
      simp_rw [h1, sum_ite_eq', mem_univ, if_true]
    have hsp2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
        (if i = a r then (1 : ℝ) else 0) + (if i = b r then (1 : ℝ) else 0) := by
      have h1 : ∀ s : {s // s ∈ R},
          (if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
          (if i = a s ∨ i = b s then c_e (a r) s else 0) +
          (if i = a s ∨ i = b s then c_e (b r) s else 0) := fun s => by split_ifs <;> ring
      simp_rw [h1, sum_add_distrib, hc_e (a r) i, hc_e (b r) i]
    rw [hsp1, hsp2]
    by_cases ha' : i = a r <;> by_cases hb' : i = b r
    · exact absurd (ha'.symm.trans hb') (hab r)
    · simp [ha', hab r]
    · simp [hb', (hab r).symm]
    · simp [ha', hb']
  -- Step 3: ⟪f i, v0⟫ = 1 for all i : Fin m0
  have hf_v0 : ∀ i : Fin m0, inner ℝ (f i) v0 = 1 := by
    let g : Fin m0 → ℝ := fun i => inner ℝ (f i) v0 - 1
    have hg : ∀ r : {r // r ∈ R}, g (a r) + g (b r) = 0 := fun r => by
      simp only [g]
      have hsum : inner ℝ (f (a r)) v0 + inner ℝ (f (b r)) v0 = inner ℝ (u r.1) v0 := by
        rw [hu_eq r, inner_add_left]
      have hv2 : inner ℝ (u r.1) v0 = 2 := by
        rw [real_inner_comm, hv0_u, (mem_filter.mp r.2).2]; norm_num
      linarith
    have hw0_eq := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_zero R a b G hG g hg w_odd
    rw [hodd.neg_one_pow] at hw0_eq
    have hg0 : g w0 = 0 := by linarith
    intro i
    obtain ⟨wi⟩ := hG_conn i w0
    have hi_eq := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_zero R a b G hG g hg wi
    rw [hg0, mul_zero] at hi_eq
    linarith
  -- Step 4: Bessel's inequality for {f i}
  have hbessel : ∀ z : EuclideanSpace ℝ (Fin 157),
      ∑ i : Fin m0, inner ℝ (f i) z ^ 2 ≤ inner ℝ z z := by
    intro z
    let proj : EuclideanSpace ℝ (Fin 157) := ∑ i : Fin m0, inner ℝ (f i) z • f i
    have hnn : (0 : ℝ) ≤ inner ℝ (z - proj) (z - proj) := real_inner_self_nonneg
    have hzp : inner ℝ z proj = ∑ i : Fin m0, inner ℝ (f i) z ^ 2 := by
      simp only [proj, inner_sum]
      exact sum_congr rfl fun i _ => by rw [inner_smul_right, real_inner_comm z (f i)]; ring
    have hpz : inner ℝ proj z = ∑ i : Fin m0, inner ℝ (f i) z ^ 2 := by
      rw [real_inner_comm]; exact hzp
    have hpp : inner ℝ proj proj = ∑ i : Fin m0, inner ℝ (f i) z ^ 2 := by
      simp only [proj, sum_inner]
      apply sum_congr rfl; intro i _
      rw [inner_sum]
      have ht : ∀ j : Fin m0, inner ℝ (inner ℝ (f i) z • f i) (inner ℝ (f j) z • f j) =
          if j = i then inner ℝ (f i) z ^ 2 else 0 := fun j => by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hf_orth i j]
        by_cases hji : j = i
        · subst hji; simp; ring
        · simp [hji, Ne.symm hji]
      simp_rw [ht, sum_ite_eq', mem_univ, if_true]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hzp, hpz, hpp] at hnn
    linarith
  -- Step 5: All-integral vs all-half-integral dichotomy for every point x : Fin 157
  have hdich : ∀ x : Fin 157,
      (∀ i : Fin m0, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ)) ∨
      (∀ i : Fin m0, ∃ k : ℤ, 2 * inner ℝ (f i) (u x) = (2 * k + 1 : ℤ)) := by
    intro x
    let g : Fin m0 → ℝ := fun i => inner ℝ (f i) (u x)
    have hg : ∀ r : {r // r ∈ R}, ∃ k : ℤ, g (a r) + g (b r) = (k : ℝ) := fun r => by
      have hsum : g (a r) + g (b r) = inner ℝ (u r.1) (u x) := by
        simp only [g]; rw [← inner_add_left, ← hu_eq r]
      rw [hsum]
      by_cases hrx : r.1 = x
      · subst hrx; exact ⟨2, by rw [hdiag, (mem_filter.mp r.2).2]; norm_num⟩
      · rw [hoff r.1 x hrx]
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
    obtain ⟨k0, hk0⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_int R a b G hG g hg w_odd
    rw [hodd.neg_one_pow] at hk0
    have h2g0 : 2 * g w0 = (k0 : ℝ) := by linarith
    rcases Int.even_or_odd k0 with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      have hg0_int : g w0 = (m : ℝ) := by
        rw [hm] at h2g0; push_cast at h2g0; linarith
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ki, hki⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_int R a b G hG g hg wi
      rcases Nat.even_or_odd wi.length with hev | hod
      · rw [hev.neg_one_pow, one_mul, hg0_int] at hki
        exact ⟨ki + m, by push_cast; linarith⟩
      · rw [hod.neg_one_pow, hg0_int] at hki
        exact ⟨ki - m, by push_cast; linarith⟩
    · right
      have hg0_half : 2 * g w0 = ((2 * m + 1 : ℤ) : ℝ) := by
        rw [hm] at h2g0; exact h2g0
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ki, hki⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_int R a b G hG g hg wi
      rcases Nat.even_or_odd wi.length with hev | hod
      · rw [hev.neg_one_pow, one_mul] at hki
        refine ⟨m + ki, ?_⟩
        push_cast at hg0_half ⊢
        linarith
      · rw [hod.neg_one_pow] at hki
        refine ⟨ki - m - 1, ?_⟩
        push_cast at hg0_half ⊢
        linarith
  refine ⟨f w0, hfV w0, by rw [hf_orth w0 w0, if_pos rfl], hf_v0 w0, ?_⟩
  apply integral_of_small S hcard hsize hmeet hno12
  · intro L hL
    rw [← inner_sum, hsum_L L hL, hf_v0 w0]
  intro x low
  rcases hdich x with yes|half
  · exact yes w0
  have each (i : Fin m0) : (1 / 4 : ℝ) ≤ inner ℝ (f i) (u x) ^ 2 := by
    obtain ⟨k,hk⟩ := half i
    push_cast at hk
    rcases show k ≤ -1 ∨ 0 ≤ k by omega with h|h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith
    · have : (0 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  have bound := (sum_le_sum (s := univ) (fun i _ => each i)).trans (hbessel (u x))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hdiag] at bound
  have lo : (19 : ℝ) ≤ m0 := by exact_mod_cast hmin
  have hi : ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast low
  linarith

end Seed137Frame

-- Seed137Bipartite
namespace Seed137Frame
open Finset

/-- Residual target: a single direction integral on the small deficits
for bipartite edge models with the permitted part sizes. -/
def BipartiteSmall : Prop :=
  ∀ (S : Finset (Finset (Fin 157))), S.card = 137 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 20 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 20 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∀ (m : ℕ), (m = 19 ∨ m = 20) →
      ∀ (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) →
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) →
        (∀ i, ∃ r, i = a r ∨ i = b r) →
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) →
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) →
        G.Connected →
        ∀ (A B : Finset (Fin m)) (i : Fin m), i ∈ A → A ∪ B = univ → Disjoint A B →
        (∀ r, (a r ∈ A ∧ b r ∈ B) ∨ (a r ∈ B ∧ b r ∈ A)) →
        (∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1) →
        ((A.card = 9 ∧ B.card = 10) ∨ (A.card = 10 ∧ B.card = 9) ∨
          (A.card + B.card = 20 ∧ 8 ≤ A.card ∧ A.card ≤ 12)) →
        ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
          ∀ x, 13 - (S.filter (x ∈ ·)).card ≤ 4 → ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)

theorem reduce_bipartite (remaining : BipartiteSmall) : OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.H2 := by
  classical
  apply extend_of_direction
  intro S hc hs hm hn V u v F
  have bip := remaining S hc hs hm hn V u v F
  obtain ⟨dim,hu,hv,diag,off,lines,total,vu,vv,tight⟩ := F
  obtain ⟨m,sz,a,b,G,ab,dist,active,gram,adj,conn⟩ :=
    narrow_model S hc hs hm hn V u v dim hu diag off vu tight hv vv total
  by_cases odd : ∃ (i : Fin m) (w : G.Walk i i), Odd w.length
  · obtain ⟨i,w,ho⟩ := odd
    exact odd_direction S hc hs hm hn V u v hu diag off lines vu (by omega : 19 ≤ m)
      a b ab gram G adj conn i w ho
  push Not at odd
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨A,B,hi,cover,disj,cross,sign⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.bipartite_partition_of_no_odd_walk G conn i odd
  have edge := fun r => cross (a r) (b r) ((adj _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)
  have sizes := split_sizes S hc hs hm hn V u v hu diag total vu tight a b ab gram hv vv
    sz A B cover disj edge
  obtain ⟨w,hw,unit,one,small⟩ := bip m sz a b G ab dist active gram adj conn A B i hi
    cover disj edge sign sizes
  refine ⟨w,hw,unit,one,integral_of_small S hc hs hm hn (fun x => inner ℝ w (u x)) ?_ small⟩
  intro L hL
  rw [← inner_sum, lines L hL, one]

end Seed137Frame

-- Seed137Pad
namespace Seed137Frame
open Finset

abbrev Pad (m : ℕ) := Fin m ⊕ Fin (20-m)

def signs {m : ℕ} (A B : Finset (Fin m)) : Pad m → ℤ :=
  Sum.elim (fun i => if i ∈ A then 1 else -1) (fun _ => if A.card < B.card then 1 else -1)

theorem sign_count {m : ℕ} (A B : Finset (Fin m))
    (cover : A ∪ B = univ) (disj : Disjoint A B)
    (sizes : (A.card = 9 ∧ B.card = 10) ∨ (A.card = 10 ∧ B.card = 9) ∨
          (A.card + B.card = 20 ∧ 8 ≤ A.card ∧ A.card ≤ 12)) :
    (∑ i, signs A B i) = 0 ∨ |∑ i, signs A B i| = 2 ∨ |∑ i, signs A B i| = 4 := by
  have eq := congrArg Finset.card cover
  rw [card_union_of_disjoint disj, card_univ, Fintype.card_fin] at eq
  have left : ∑ i : Fin m, signs A B (.inl i) = (A.card : ℤ) - B.card := by
    rw [← cover, sum_union disj]
    have ha : ∀ i ∈ A, signs A B (.inl i) = 1 := fun i hi => by simp [signs,hi]
    have hb : ∀ i ∈ B, signs A B (.inl i) = -1 := fun i hi => by
      have hn : i ∉ A := fun h => disjoint_left.mp disj h hi
      simp [signs,hn]
    rw [sum_congr rfl ha, sum_congr rfl hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [Fintype.sum_sum_type, left]
  simp only [signs, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  split <;> simp only [mul_one, mul_neg, Int.abs_eq_natAbs] <;> omega

theorem residues {m : ℕ} (hm : m = 19 ∨ m = 20)
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m)
    (G : SimpleGraph (Fin m))
    (adj : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (conn : G.Connected) (A B : Finset (Fin m)) (i : Fin m)
    (walk : ∀ (x : Fin m) (w : G.Walk x i),
          (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1)
    (bal19 : m = 19 → (∑ j, signs A B j) = 0)
    (y : Pad m → ℝ) (d : ℕ) (mass : ∑ j, y j = d)
    (edge : ∀ r, ∃ k : ℤ, y (.inl (a r)) + y (.inl (b r)) = k) :
    ∃ (t : ℝ) (z : Pad m → ℤ), |t| ≤ 1/2 ∧ ∀ j, y j = (z j : ℝ) + t * signs A B j := by
  let t := y (.inl i) - (round (y (.inl i)) : ℝ)
  have left (j : Fin m) : ∃ k : ℤ, y (.inl j) - t * signs A B (.inl j) = k := by
    obtain ⟨w⟩ := conn j i
    obtain ⟨k,h⟩ := OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.walk_alt_int R a b G adj (fun l => y (.inl l)) edge w
    refine ⟨k + round (y (.inl i)) * signs A B (.inl j), ?_⟩
    rw [walk j w] at h
    simp only [signs, Sum.elim_inl,t]
    split_ifs at h ⊢ <;> push_cast <;> linarith
  choose k hk using left
  have all (j : Pad m) : ∃ n : ℤ, y j - t * signs A B j = n := by
    cases j with
    | inl l => exact ⟨_,hk l⟩
    | inr l =>
      have h19 : m = 19 := by have := l.isLt; omega
      have total : ∑ j, (y j - t * signs A B j) = (d : ℝ) := by
        rw [sum_sub_distrib, mass, ← mul_sum, ← Int.cast_sum, bal19 h19]
        simp
      rw [Fintype.sum_sum_type, sum_congr rfl (fun j _ => hk j)] at total
      have single : (univ : Finset (Fin (20-m))) = {l} := by
        ext x
        simp only [mem_univ, mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [single, sum_singleton] at total
      refine ⟨(d : ℤ) - ∑ j, k j, ?_⟩
      push_cast
      linarith
  choose z hz using all
  exact ⟨t,z,abs_sub_round _,fun j => by linarith [hz j]⟩
end Seed137Frame

-- Seed137Isometry

namespace Seed137Frame

/-- Families with equal real Gram matrices are carried into one another by an
ambient linear isometry when the ambient spaces have equal finite dimension.
The vectors can be dependent and neither family needs to span. -/
theorem match_gram {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type} [Fintype ι] (u : ι → E) (v : ι → F)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    (gram : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (v i) (v j)) :
    ∃ e : E ≃ₗᵢ[ℝ] F, ∀ i, e (u i) = v i := by
  classical
  let f : (ι → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c => ∑ i, c i • u i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  let g : (ι → ℝ) →ₗ[ℝ] F :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have norms (c : ι → ℝ) : ‖g c‖ = ‖f c‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      real_inner_smul_left, inner_smul_right, gram]
  obtain ⟨q,hq⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have right (x : LinearMap.range f) : f (q x) = x.val := by
    exact congrArg Subtype.val (LinearMap.congr_fun hq x)
  let t : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr.trans
    ((stdOrthonormalBasis ℝ F).reindex (finCongr dim.symm)).repr.symm
  let L : LinearMap.range f →ₗᵢ[ℝ] E :=
    { toLinearMap := t.symm.toLinearEquiv.toLinearMap.comp (g.comp q)
      norm_map' := by
        intro x
        change ‖t.symm (g (q x))‖ = ‖x‖
        rw [t.symm.norm_map, norms, right]
        rfl }
  refine ⟨(L.extend.toLinearIsometryEquiv rfl).trans t, ?_⟩
  intro i
  let c : ι → ℝ := fun j => if j = i then 1 else 0
  have hf : f c = u i := by simp [f, c, ite_smul]
  have hg : g c = v i := by simp [g, c, ite_smul]
  let x := f.rangeRestrict c
  have same : g (q x) = g c := by
    have zero := norms (q x - c)
    rw [map_sub, map_sub, right, show x.val = f c from rfl, sub_self,
      norm_zero, norm_eq_zero, sub_eq_zero] at zero
    exact zero
  change t (L.extend (u i)) = v i
  rw [← hf, show f c = x.val from rfl, L.extend_apply]
  change t (t.symm (g (q x))) = v i
  rw [t.apply_symm_apply, same, hg]

end Seed137Frame

-- Seed137Coords

namespace Seed137Frame
open Finset

/-- Match the roots and the distinguished vector simultaneously. Coordinates
in the second summand are zero on the roots and one on the distinguished vector. -/
theorem coords {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {ι : Type} [Fintype ι]
    (dim : Module.finrank ℝ E = 20) (hm : m = 19 ∨ m = 20)
    (v : E) (u : ι → E) (a b : ι → Fin m) (ab : ∀ r, a r ≠ b r)
    (vv : inner ℝ v v = 20) (vu : ∀ r, inner ℝ v (u r) = 2)
    (gram : ∀ r s, inner ℝ (u r) (u s) = ∑ i : Fin m,
      (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
      (if i = a s ∨ i = b s then (1 : ℝ) else 0)) :
    ∃ e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin (20-m)),
      (∀ i, e v i = 1) ∧ ∀ r x, inner ℝ (u r) x = e x (.inl (a r)) + e x (.inl (b r)) := by
  classical
  let I := Fin m ⊕ Fin (20-m)
  let one : EuclideanSpace ℝ I := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let root : ι → EuclideanSpace ℝ I := fun r => WithLp.toLp 2
    (Sum.elim (fun i => if i = a r ∨ i = b r then (1 : ℝ) else 0) (fun _ => 0))
  have count : Fintype.card I = 20 := by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    omega
  have evaluate (r : ι) (x : EuclideanSpace ℝ I) :
      inner ℝ (root r) x = x (.inl (a r)) + x (.inl (b r)) := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [root, Sum.elim_inl, Sum.elim_inr,
      sum_const_zero, add_zero, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero]
    have he : (univ.filter (fun i => i = a r ∨ i = b r)) = {a r,b r} := by ext; simp
    rw [← sum_filter, he, sum_pair (ab r)]
  let src : Option ι → E := fun i => Option.elim i v u
  let dst : Option ι → EuclideanSpace ℝ I := fun i => Option.elim i one root
  have dims : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ I) := by
    rw [dim, finrank_euclideanSpace, count]
  have equal (i j : Option ι) : inner ℝ (src i) (src j) = inner ℝ (dst i) (dst j) := by
    cases i <;> cases j
    · change inner ℝ v v = inner ℝ one one
      rw [vv, PiLp.inner_apply]
      simp [one, count]
    · rename_i r
      change inner ℝ v (u r) = inner ℝ one (root r)
      rw [vu, real_inner_comm (root r) one, evaluate]
      norm_num [one]
    · rename_i r
      change inner ℝ (u r) v = inner ℝ (root r) one
      rw [real_inner_comm v (u r), vu, evaluate]
      norm_num [one]
    · rename_i r s
      change inner ℝ (u r) (u s) = inner ℝ (root r) (root s)
      rw [gram, PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [root, Sum.elim_inl, Sum.elim_inr,
        sum_const_zero, add_zero, RCLike.inner_apply, conj_trivial, mul_zero]
      apply sum_congr rfl
      intro i _
      rw [mul_comm]
  obtain ⟨e, he⟩ := match_gram src dst dims equal
  refine ⟨e, ?_, ?_⟩
  · intro i
    rw [show e v = one from he none]
  · intro r x
    rw [← e.inner_map_map, show e (u r) = root r from he (some r), evaluate]

end Seed137Frame

-- Seed137Lattice

namespace Seed137Frame
open Finset

/-- Balanced signs in the padded frame. A low-deficit point is integral
or becomes integral upon reflecting across the alternating hyperplane. -/
theorem low_split {ι : Type} [Fintype ι] (s z : ι → ℤ) (a : ℝ) (d : ℕ)
    (card : Fintype.card ι = 20) (sign : ∀ i, s i = 1 ∨ s i = -1)
    (bal : ∑ i, s i = 0) (small : d ≤ 4) (half : |a| ≤ 1/2)
    (mass : ∑ i, ((z i : ℝ) + a * s i) = d)
    (norm : ∑ i, ((z i : ℝ) + a * s i)^2 = d) :
    let b := ∑ i, s i * z i
    |b| ≤ 4 ∧ (a = 0 ∨ 10 * a = -(b : ℝ)) := by
  classical
  let b := ∑ i, s i * z i
  let q := ∑ i, z i ^ 2
  have sz : ∑ i, z i = (d : ℤ) := by
    rw [sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum, bal] at mass
    simp only [Int.cast_zero, mul_zero, add_zero] at mass
    exact_mod_cast mass
  have bound : |b| ≤ q := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have h : |z i| ≤ z i ^ 2 := by
      rcases le_total (z i) 0 with h|h
      · rw [abs_of_nonpos h]
        rcases show z i = 0 ∨ z i ≤ -1 by omega with h0|h0
        · simp [h0]
        · nlinarith
      · rw [abs_of_nonneg h]
        rcases show z i = 0 ∨ 1 ≤ z i by omega with h0|h0
        · simp [h0]
        · nlinarith
    rcases sign i with hs|hs <;> simpa [hs] using h
  have expand (i : ι) :
      ((z i : ℝ) + a * s i)^2 = ((z i ^ 2 : ℤ) : ℝ) +
        2*a*((s i * z i : ℤ) : ℝ) + a^2 := by
    rcases sign i with hs|hs <;> rw [hs] <;> push_cast <;> ring
  simp_rw [expand] at norm
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum,
      sum_const, card_univ, card, nsmul_eq_mul] at norm
  change (q : ℝ) + 2*a*b + (↑(20 : ℕ) : ℝ)*a^2 = d at norm
  norm_num at norm
  have eq : q = (d : ℤ) := by
    by_contra ne
    have nz : ∃ i, z i ^ 2 ≠ z i := by
      by_contra! all
      apply ne
      unfold q
      simpa only [all] using sz
    obtain ⟨i, hi⟩ := nz
    have square (n : ℤ) : n ^ 2 = n ∨ 2 ≤ n ^ 2 - n := by
      rcases show n ≤ -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n by omega with h|h|h|h
      · right; nlinarith
      · simp [h]
      · simp [h]
      · right; nlinarith
    have gap : 2 ≤ q - (d : ℤ) := by
      rw [← sz]
      unfold q
      rw [← sum_sub_distrib]
      refine ((square _).resolve_left hi).trans (single_le_sum (f := fun j => z j ^ 2 - z j) ?_ (mem_univ i))
      intro j _
      rcases square (z j) with h|h <;> omega
    have gap' : (2 : ℝ) ≤ (q : ℝ) - d := by exact_mod_cast gap
    have sm : (d : ℝ) ≤ 4 := by exact_mod_cast small
    have bound' : |(b : ℝ)| ≤ q := by exact_mod_cast bound
    have lo : -(a * (b : ℝ)) ≤ |a| * q :=
      calc
        _ ≤ |a * (b : ℝ)| := neg_le_abs _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left bound' (abs_nonneg _)
    have aux := mul_nonneg (sub_nonneg.mpr gap') (sub_nonneg.mpr half)
    have aux' := mul_nonneg (sub_nonneg.mpr sm) (abs_nonneg a)
    nlinarith only [aux, aux', norm, lo, sq_nonneg (10*|a|-3), sq_abs a]
  refine ⟨by change |b| ≤ 4; omega, ?_⟩
  rw [eq, Int.cast_natCast] at norm
  have h : a * (10*a + (b : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl h
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

end Seed137Frame

-- Seed137Unbalanced

namespace Seed137Frame
open Finset

/-- On the unbalanced sides of size 8+12 or 9+11, the mass forces
a quarter-integral shift. The norm rules out both nonzero types. -/
theorem low_unbalanced {ι : Type} [Fintype ι] (s z : ι → ℤ) (a : ℝ) (d : ℕ)
    (card : Fintype.card ι = 20)
    (sign : ∀ i, s i = 1 ∨ s i = -1)
    (imb : |∑ i, s i| = 2 ∨ |∑ i, s i| = 4)
    (small : d ≤ 4) (half : |a| ≤ 1/2)
    (mass : ∑ i, ((z i : ℝ) + a * s i) = d)
    (norm : ∑ i, ((z i : ℝ) + a * s i)^2 = d) : a = 0 := by
  rw [sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum] at mass
  obtain ⟨k,hk⟩ : ∃ k : ℤ, 4*a = (k:ℝ) := by
    have cases : (∑ i, s i) = 2 ∨ (∑ i, s i) = -2 ∨
        (∑ i, s i) = 4 ∨ (∑ i, s i) = -4 := by
      rcases le_total 0 (∑ i, s i) with hn|hn
      · rw [abs_of_nonneg hn] at imb
        omega
      · rw [abs_of_nonpos hn] at imb
        omega
    rcases cases with h|h|h|h <;> rw [h] at mass <;> push_cast at mass
    · exact ⟨2*((d:ℤ)-∑ i, z i), by push_cast; linarith⟩
    · exact ⟨2*((∑ i, z i)-(d:ℤ)), by push_cast; linarith⟩
    · exact ⟨(d:ℤ)-∑ i, z i, by push_cast; linarith⟩
    · exact ⟨(∑ i, z i)-(d:ℤ), by push_cast; linarith⟩
  have bds : -2 ≤ k ∧ k ≤ 2 := by
    rcases abs_le.mp half with ⟨l,r⟩
    have : (-2:ℝ) ≤ k ∧ (k:ℝ) ≤ 2 := by constructor <;> linarith
    exact_mod_cast this
  have scaled : ∑ i, (4*z i + k*s i)^2 = 16*(d:ℤ) := by
    have eq : ∑ i, (4*(z i:ℝ) + (k:ℝ)*s i)^2 = 16*(d:ℝ) := by
      rw [← hk, ← norm, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    exact_mod_cast eq
  -- For an odd quarter, every scaled square is one modulo eight.
  have quarter (h : k = 1 ∨ k = -1) : False := by
    have term (i : ι) : (4*z i + k*s i)^2 =
        8*(2*z i^2 + k*s i*z i) + 1 := by
      rcases h with h|h <;> rcases sign i with e|e <;> rw [h,e] <;> ring
    simp_rw [term, sum_add_distrib, ← mul_sum, sum_const, card_univ, card,
      nsmul_eq_mul] at scaled
    omega
  -- For a half, every scaled coordinate has absolute value at least two.
  have halves (h : k = 2 ∨ k = -2) : False := by
    have term (i : ι) : 4 ≤ (4*z i + k*s i)^2 := by
      have gap : 4*z i + k*s i ≤ -2 ∨ 2 ≤ 4*z i + k*s i := by
        rcases h with h|h <;> rcases sign i with e|e <;> rw [h,e] <;> omega
      rcases gap with l|r <;> nlinarith
    have bound := sum_le_sum (s := univ) (fun i _ => term i)
    rw [scaled, sum_const, card_univ, card, nsmul_eq_mul] at bound
    omega
  have zero : k = 0 := by
    by_contra h
    by_cases one : k = 1 ∨ k = -1
    · exact quarter one
    · exact halves (by omega)
  rw [zero, Int.cast_zero] at hk
  linarith

end Seed137Frame

-- Seed137Orient

namespace Seed137Frame
open Finset

/-- Low points with nonzero signed sums must all have the same orientation.
Opposite orientations would make an integer Gram product differ from
an integer by a nonintegral multiple of a tenth. -/
theorem orient {ι X : Type} [Fintype ι] (s : ι → ℤ) (z : X → ι → ℤ)
    (t : X → ℝ) (low : X → Prop)
    (split : ∀ x, low x → (let b := ∑ i, s i * z x i
      |b| ≤ 4 ∧ (t x = 0 ∨ 10 * t x = -(b : ℝ))))
    (gram : ∀ x y, ∃ k : ℤ, (∑ i, ((z x i : ℝ) + t x * s i) *
      ((z y i : ℝ) + t y * s i)) = k) :
    (∀ x, low x → t x = 0) ∨
      (∀ x, low x → 10*t x = -((∑ i, s i * z x i : ℤ) : ℝ)) := by
  classical
  by_cases all : ∀ x, low x → t x = 0
  · exact Or.inl all
  push Not at all
  obtain ⟨x,hx,tx⟩ := all
  right
  intro y hy
  let b := fun p => ∑ i, s i * z p i
  have bx : |b x| ≤ 4 := (split x hx).1
  have by' : |b y| ≤ 4 := (split y hy).1
  have ex : 10*t x = -(b x : ℝ) := (split x hx).2.resolve_left tx
  have nx : b x ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at ex
    exact tx (by linarith)
  rcases (split y hy).2 with ty|ey
  · change 10*t y = -(b y : ℝ)
    by_cases zero : b y = 0
    · simp [zero,ty]
    obtain ⟨k,hk⟩ := gram x y
    have expand (i : ι) : ((z x i : ℝ) + t x * s i) * ((z y i : ℝ) + t y * s i) =
        ((z x i * z y i : ℤ) : ℝ) + t x * ((s i * z y i : ℤ) : ℝ) := by
      rw [ty]
      push_cast
      ring
    simp_rw [expand] at hk
    rw [sum_add_distrib, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum] at hk
    let c : ℤ := ∑ i, z x i * z y i
    change (c : ℝ) + t x * b y = (k : ℝ) at hk
    have eq : (b x : ℝ) * b y = 10 * ((c : ℝ) - k) := by
      linarith [congrArg (fun v : ℝ => v * (b y : ℝ)) ex]
    have eqZ : b x * b y = 10 * (c - k) := by exact_mod_cast eq
    have no : ∀ m n : ℤ, |m| ≤ 4 → |n| ≤ 4 → m ≠ 0 → n ≠ 0 →
        m * n ≠ 10 * (c - k) := by
      intro m n hm hn mn nn
      have hm' := abs_le.mp hm
      rcases hm' with ⟨hl,hu⟩
      obtain ⟨nl,nu⟩ := abs_le.mp hn
      interval_cases m <;> omega
    exact absurd eqZ (no _ _ bx by' nx zero)
  · exact ey

end Seed137Frame

-- Seed137Reflect

namespace Seed137Frame
open Finset

/-- Reflect the i-th unit vector in the hyperplane normal to the alternating
sign vector. The same direction extracts the integer z x i for every low x. -/
theorem reflect_dir {ι X : Type} [Fintype ι] (s : ι → ℤ) (z : X → ι → ℤ)
    (t : X → ℝ) (low : X → Prop) (i : ι) (card : Fintype.card ι = 20)
    (sign : ∀ j, s j = 1 ∨ s j = -1) (bal : ∑ j, s j = 0)
    (turn : ∀ x, low x → 10*t x = -((∑ j, s j * z x j : ℤ) : ℝ)) :
    ∃ w : ι → ℝ, (∑ j, w j * w j) = 1 ∧ (∑ j, w j) = 1 ∧
      ∀ x, low x → ∃ k : ℤ, (∑ j, w j * ((z x j : ℝ) + t x * s j)) = k := by
  classical
  let w := fun j : ι => (if j = i then (1:ℝ) else 0) - (s i:ℝ)/10 * s j
  have square (j : ι) : (s j:ℝ) * s j = 1 := by
    rcases sign j with h|h <;> norm_num [h]
  have sqsum : ∑ j, (s j:ℝ) * s j = 20 := by
    simp [square, card]
  have act (f : ι → ℝ) : ∑ j, w j * f j =
      f i - (s i:ℝ)/10 * (∑ j, (s j:ℝ) * f j) := by
    unfold w
    simp_rw [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    simp
  have sw : ∑ j, (s j:ℝ) * w j = -(s i:ℝ) := by
    simp_rw [mul_comm (s _ : ℝ) (w _)]
    rw [act (fun j => (s j:ℝ)), sqsum]
    ring
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [act w, sw]
    simp only [w, ↓reduceIte]
    ring
  · unfold w
    rw [sum_sub_distrib, ← mul_sum, ← Int.cast_sum, bal]
    simp
  · intro x hx
    refine ⟨z x i, ?_⟩
    have cross : (∑ j, (s j:ℝ) * ((z x j:ℝ) + t x * s j)) = 10 * t x := by
      have eq (j : ι) : (s j:ℝ) * (t x * s j) = t x * ((s j:ℝ) * s j) := by ring
      have h := turn x hx
      push_cast at h
      simp_rw [mul_add, eq, sum_add_distrib]
      rw [← mul_sum, sqsum]
      linarith
    rw [act (fun j => (z x j:ℝ) + t x * s j), cross]
    ring

end Seed137Frame

-- Seed137Solved

namespace Seed137Frame
open Finset

private theorem dot_real {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem bipartite_small : BipartiteSmall := by
  classical
  intro S hc hs hm hn V u v F R m sz a b G ab _dist _active gram adj conn
    A B i hi cover disj _cross walk sizes
  obtain ⟨dim,hu,hv,diag,off,_lines,_total,vu,vv,_tight⟩ := F
  let U : Fin 157 → V := fun x => ⟨u x, hu x⟩
  let v' : V := ⟨v,hv⟩
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have root (r : {r // r ∈ R}) : inner ℝ v' (U r.val) = 2 := by
    change inner ℝ v (u r.val) = 2
    rw [vu, (mem_filter.mp r.property).2]
    norm_num
  obtain ⟨e,ev,edge⟩ := coords dim sz v' (fun r : {r // r ∈ R} => U r.val) a b ab vv root gram
  let Y : Fin 157 → Pad m → ℝ := fun x j => e (U x) j
  have pair (x y : Fin 157) : (∑ j, Y x j * Y y j) = inner ℝ (u x) (u y) := by
    exact (dot_real (e (U x)) (e (U y))).symm.trans (e.inner_map_map (U x) (U y))
  have intG (x y : Fin 157) : ∃ k : ℤ, inner ℝ (u x) (u y) = k := by
    by_cases h : x = y
    · subst y
      exact ⟨(d x : ℤ),by rw [diag]; simp [d]⟩
    rw [off x y h]
    split
    · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  have mass (x : Fin 157) : ∑ j, Y x j = (d x : ℝ) := by
    have h := e.inner_map_map v' (U x)
    rw [dot_real] at h
    simp_rw [ev, one_mul] at h
    exact h.trans (vu x)
  have norm (x : Fin 157) : ∑ j, (Y x j)^2 = (d x : ℝ) := by
    simp_rw [sq]
    exact (pair x x).trans (diag x)
  have edges (x : Fin 157) (r : {r // r ∈ R}) :
      ∃ k : ℤ, Y x (.inl (a r)) + Y x (.inl (b r)) = k := by
    obtain ⟨k,hk⟩ := intG r.val x
    exact ⟨k,(edge r (U x)).symm.trans hk⟩
  let s := signs A B
  have sign (j : Pad m) : s j = 1 ∨ s j = -1 := by
    cases j <;> simp only [s,signs,Sum.elim_inl,Sum.elim_inr] <;> split <;> simp
  have count := sign_count A B cover disj sizes
  have sumAB := congrArg Finset.card cover
  rw [card_union_of_disjoint disj, card_univ, Fintype.card_fin] at sumAB
  have bal19 (h : m = 19) : (∑ j, signs A B j) = 0 := by
    have l : ∑ j : Fin m, signs A B (.inl j) = (A.card : ℤ) - B.card := by
      rw [← cover, sum_union disj]
      have ha : ∀ j ∈ A, signs A B (.inl j) = 1 := fun j hj => by simp [signs,hj]
      have hb : ∀ j ∈ B, signs A B (.inl j) = -1 := fun j hj => by
        have no : j ∉ A := fun ha => disjoint_left.mp disj ha hj
        simp [signs,no]
      rw [sum_congr rfl ha, sum_congr rfl hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [Fintype.sum_sum_type, l]
    simp only [signs, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    split <;> simp only [mul_one, mul_neg] <;> omega
  choose t z half shift using fun x => residues sz R a b G adj conn A B i walk bal19
    (Y x) (d x) (mass x) (edges x)
  have card : Fintype.card (Pad m) = 20 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have zm (x) : ∑ j, ((z x j : ℝ) + t x * s j) = d x := by
    simpa only [shift, s] using mass x
  have zn (x) : ∑ j, ((z x j : ℝ) + t x * s j)^2 = d x := by
    simpa only [shift, s] using norm x
  let low := fun x => d x ≤ 4
  have plain (zero : ∀ x, low x → t x = 0) :
      ∃ w : Pad m → ℝ, (∑ j, w j * w j) = 1 ∧ (∑ j, w j) = 1 ∧
        ∀ x, low x → ∃ k : ℤ, (∑ j, w j * Y x j) = k := by
    refine ⟨fun j => if j = .inl i then 1 else 0, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro x hx
      refine ⟨z x (.inl i), ?_⟩
      simp [ite_mul, shift, zero x hx]
  have direction : ∃ w : Pad m → ℝ, (∑ j, w j * w j) = 1 ∧ (∑ j, w j) = 1 ∧
      ∀ x, low x → ∃ k : ℤ, (∑ j, w j * Y x j) = k := by
    rcases count with bal|imb
    · have whole (x y) : ∃ k : ℤ,
          (∑ j, ((z x j : ℝ) + t x * s j) * ((z y j : ℝ) + t y * s j)) = k := by
        obtain ⟨k,hk⟩ := intG x y
        exact ⟨k, by simpa only [shift,s] using (pair x y).trans hk⟩
      rcases orient s z t low (fun x hx => low_split s (z x) (t x) (d x) card sign bal hx
        (half x) (zm x) (zn x)) whole with zero|turn
      · exact plain zero
      · obtain ⟨w,ww,wv,wi⟩ := reflect_dir s z t low (.inl i) card sign bal turn
        exact ⟨w,ww,wv,fun x hx => by simpa only [shift,s] using wi x hx⟩
    · exact plain fun x hx => low_unbalanced s (z x) (t x) (d x) card sign imb hx
        (half x) (zm x) (zn x)
  obtain ⟨w,ww,wv,wi⟩ := direction
  let W : EuclideanSpace ℝ (Pad m) := WithLp.toLp 2 w
  let q := e.symm W
  have eq : e q = W := e.apply_symm_apply W
  refine ⟨q.val,q.property,?_,?_,?_⟩
  · change inner ℝ q q = 1
    rw [← e.inner_map_map, eq, dot_real]
    exact ww
  · change inner ℝ q v' = 1
    rw [← e.inner_map_map, eq, dot_real]
    simp_rw [ev,mul_one]
    exact wv
  · intro x hx
    change ∃ k : ℤ, inner ℝ q (U x) = (k:ℝ)
    rw [← e.inner_map_map, eq, dot_real]
    exact wi x hx

theorem solved : OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.H2 := reduce_bipartite bipartite_small

end Seed137Frame

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3.H2 := Seed137Frame.solved
