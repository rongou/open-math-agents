import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R4
open Finset

/-!
# No dense third or residue class forces every one to be nearly as dense

Step H1 of reduction R1.H2.R3.H1.R4.H1.R3.H2.R4 of Erdős 142 (reduction by @drdedge): for S ⊆ [1, N],
N ≥ 150, with density δ = |S|/N, if none of the three thirds of [1, 3⌊N/3⌋] and none of the
three residue classes modulo 3 contains more than (1 + c0) δ times its length of S, then each
third contains at least (1 - 2 c0) δ ⌊N/3⌋ - 2 and each class at least
(1 - 3 c0) δ ⌊(N - r)/3⌋ - 2 elements of S. Elementary bookkeeping.

Proof. The three thirds cover [1, N] up to at most two points, and so do the three classes
r + 3j, j ≥ 1 (missing only 1 and 2), so |S| is at most the sum of the three counts plus 2
(`cov`). Subtracting the upper bounds for the other two counts from δ N = |S| gives the lower
bound; for the classes one uses that the three lengths sum to at most N and that three times
any one of them is at least the sum of the other two.
-/

namespace OMAThirds

/-- If every x in S is f_i j for some j in U_i, or lies in E, then |S| is at most the sum of the
three fibre counts plus |E|. -/
theorem cov (S U0 U1 U2 E : Finset ℕ) (f0 f1 f2 : ℕ → ℕ)
    (h : ∀ x ∈ S, (∃ j ∈ U0, f0 j = x) ∨ (∃ j ∈ U1, f1 j = x) ∨ (∃ j ∈ U2, f2 j = x) ∨ x ∈ E) :
    S.card ≤ (U0.filter (fun j => f0 j ∈ S)).card + (U1.filter (fun j => f1 j ∈ S)).card
      + (U2.filter (fun j => f2 j ∈ S)).card + E.card := by
  classical
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = U0.filter (fun j => f0 j ∈ S) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = U1.filter (fun j => f1 j ∈ S) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2, F2 = U2.filter (fun j => f2 j ∈ S) := ⟨_, rfl⟩
  rw [← hF0, ← hF1, ← hF2]
  have hsub : S ⊆ F0.image f0 ∪ F1.image f1 ∪ F2.image f2 ∪ E := by
    intro x hx
    rcases h x hx with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | hE
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨j, ?_, e⟩)))
      rw [hF0]
      exact mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨j, ?_, e⟩)))
      rw [hF1]
      exact mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · refine mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨j, ?_, e⟩))
      rw [hF2]
      exact mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · exact mem_union_right _ hE
  have a0 : (F0.image f0).card ≤ F0.card := card_image_le
  have a1 : (F1.image f1).card ≤ F1.card := card_image_le
  have a2 : (F2.image f2).card ≤ F2.card := card_image_le
  have b1 := card_le_card hsub
  have b2 := card_union_le (F0.image f0 ∪ F1.image f1 ∪ F2.image f2) E
  have b3 := card_union_le (F0.image f0 ∪ F1.image f1) (F2.image f2)
  have b4 := card_union_le (F0.image f0) (F1.image f1)
  omega

/-- If none of the three thirds and none of the three residue classes modulo 3 is denser than
(1 + c0) times the density of S, then each of them is nearly as dense as S. -/
theorem main (N : ℕ) (S : Finset ℕ) (c0 : ℝ) (hN : 150 ≤ N) (hS : S ⊆ Icc 1 N)
    (hc : 0 < c0)
    (hT : ∀ t < 3, (((Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ))
    (hR : ∀ r < 3, (((Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ)) :
    (∀ t < 3, (1 - 2 * c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) - 2 ≤
      (((Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)) ∧
    (∀ r < 3, (1 - 3 * c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) - 2 ≤
      (((Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ)) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (S.card : ℝ) / N := ⟨_, rfl⟩
  rw [← hδ] at hT hR ⊢
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    positivity
  have hδN : δ * (N : ℝ) = (S.card : ℝ) := by
    rw [hδ]
    field_simp
  constructor
  · have hcov : S.card ≤ ((Icc 1 (N / 3)).filter (fun j => 0 * (N / 3) + j ∈ S)).card
        + ((Icc 1 (N / 3)).filter (fun j => 1 * (N / 3) + j ∈ S)).card
        + ((Icc 1 (N / 3)).filter (fun j => 2 * (N / 3) + j ∈ S)).card
        + (Icc (3 * (N / 3) + 1) N).card :=
      cov S (Icc 1 (N / 3)) (Icc 1 (N / 3)) (Icc 1 (N / 3))
        (Icc (3 * (N / 3) + 1) N) (fun j => 0 * (N / 3) + j) (fun j => 1 * (N / 3) + j)
        (fun j => 2 * (N / 3) + j) (by
          intro x hx
          have hx' := mem_Icc.mp (hS hx)
          by_cases h1 : x ≤ N / 3
          · left
            refine ⟨x, mem_Icc.mpr ⟨hx'.1, h1⟩, ?_⟩
            show 0 * (N / 3) + x = x
            omega
          by_cases h2 : x ≤ 2 * (N / 3)
          · right; left
            refine ⟨x - N / 3, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            show 1 * (N / 3) + (x - N / 3) = x
            omega
          by_cases h3 : x ≤ 3 * (N / 3)
          · right; right; left
            refine ⟨x - 2 * (N / 3), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            show 2 * (N / 3) + (x - 2 * (N / 3)) = x
            omega
          · right; right; right
            exact mem_Icc.mpr ⟨by omega, hx'.2⟩)
    have hE : (Icc (3 * (N / 3) + 1) N).card ≤ 2 := by
      rw [Nat.card_Icc]
      omega
    have hcov2 := hcov.trans (Nat.add_le_add_left hE _)
    have hcovR : (S.card : ℝ)
        ≤ (((Icc 1 (N / 3)).filter (fun j => 0 * (N / 3) + j ∈ S)).card : ℝ)
        + (((Icc 1 (N / 3)).filter (fun j => 1 * (N / 3) + j ∈ S)).card : ℝ)
        + (((Icc 1 (N / 3)).filter (fun j => 2 * (N / 3) + j ∈ S)).card : ℝ) + 2 := by
      exact_mod_cast hcov2
    have h0 := hT 0 (by norm_num)
    have h1 := hT 1 (by norm_num)
    have h2 := hT 2 (by norm_num)
    have hm : 3 * ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show 3 * (N / 3) ≤ N by omega)
    have hd := mul_nonneg hδ0 (sub_nonneg.mpr hm)
    intro t ht
    interval_cases t <;> linarith
  · have hcov : S.card
        ≤ ((Icc 1 ((N - 0) / 3)).filter (fun j => 0 + 3 * j ∈ S)).card
        + ((Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card
        + ((Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card
        + (Icc 1 2).card :=
      cov S (Icc 1 ((N - 0) / 3)) (Icc 1 ((N - 1) / 3))
        (Icc 1 ((N - 2) / 3)) (Icc 1 2) (fun j => 0 + 3 * j) (fun j => 1 + 3 * j)
        (fun j => 2 + 3 * j) (by
          intro x hx
          have hx' := mem_Icc.mp (hS hx)
          by_cases h1 : x ≤ 2
          · right; right; right
            exact mem_Icc.mpr ⟨hx'.1, h1⟩
          have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
          rcases h3 with h3 | h3 | h3
          · left
            refine ⟨x / 3, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            show 0 + 3 * (x / 3) = x
            omega
          · right; left
            refine ⟨(x - 1) / 3, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            show 1 + 3 * ((x - 1) / 3) = x
            omega
          · right; right; left
            refine ⟨(x - 2) / 3, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            show 2 + 3 * ((x - 2) / 3) = x
            omega)
    have hE : (Icc 1 2).card = 2 := by simp
    rw [hE] at hcov
    have hcovR : (S.card : ℝ)
        ≤ (((Icc 1 ((N - 0) / 3)).filter (fun j => 0 + 3 * j ∈ S)).card : ℝ)
        + (((Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card : ℝ)
        + (((Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card : ℝ) + 2 := by
      exact_mod_cast hcov
    have h0 := hR 0 (by norm_num)
    have h1 := hR 1 (by norm_num)
    have h2 := hR 2 (by norm_num)
    have hsum : (((N - 0) / 3 : ℕ) : ℝ) + (((N - 1) / 3 : ℕ) : ℝ) + (((N - 2) / 3 : ℕ) : ℝ)
        ≤ (N : ℝ) := by
      exact_mod_cast (show (N - 0) / 3 + (N - 1) / 3 + (N - 2) / 3 ≤ N by omega)
    have g0 : (((N - 1) / 3 : ℕ) : ℝ) + (((N - 2) / 3 : ℕ) : ℝ) ≤ 3 * (((N - 0) / 3 : ℕ) : ℝ) := by
      exact_mod_cast (show (N - 1) / 3 + (N - 2) / 3 ≤ 3 * ((N - 0) / 3) by omega)
    have g1 : (((N - 0) / 3 : ℕ) : ℝ) + (((N - 2) / 3 : ℕ) : ℝ) ≤ 3 * (((N - 1) / 3 : ℕ) : ℝ) := by
      exact_mod_cast (show (N - 0) / 3 + (N - 2) / 3 ≤ 3 * ((N - 1) / 3) by omega)
    have g2 : (((N - 0) / 3 : ℕ) : ℝ) + (((N - 1) / 3 : ℕ) : ℝ) ≤ 3 * (((N - 2) / 3 : ℕ) : ℝ) := by
      exact_mod_cast (show (N - 0) / 3 + (N - 1) / 3 ≤ 3 * ((N - 2) / 3) by omega)
    have hd := mul_nonneg hδ0 (sub_nonneg.mpr hsum)
    have hδc : 0 ≤ δ * c0 := mul_nonneg hδ0 hc.le
    have k0 := mul_nonneg hδc (sub_nonneg.mpr g0)
    have k1 := mul_nonneg hδc (sub_nonneg.mpr g1)
    have k2 := mul_nonneg hδc (sub_nonneg.mpr g2)
    intro r hr
    interval_cases r <;> linarith

end OMAThirds

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R4.H1 :=
  fun N S c0 hN hS hc hT hR => OMAThirds.main N S c0 hN hS hc hT hR
