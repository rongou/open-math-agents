import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H2_R1

open EuclideanGeometry MvPolynomial
open OMA.R_Erdos101_erdos_101_R1 (four_lines_finite four_points)
open scoped Classical BigOperators

/-- Capture marked points when the common rank is an endpoint. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
    ∀ k : Fin 4, (k.val = 0 ∨ k.val = 3) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ B.card →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃! p : ℝ², p ∈ W ∧ p ∈ L ∧
        (S.filter (fun q => q ∈ L ∧ q 0 + t * q 1 < p 0 + t * p 1)).card = k.val) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Capture marked points when the common rank is an interior point. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
    ∀ k : Fin 4, (k.val = 1 ∨ k.val = 2) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ B.card →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃! p : ℝ², p ∈ W ∧ p ∈ L ∧
        (S.filter (fun q => q ∈ L ∧ q 0 + t * q 1 < p 0 + t * p 1)).card = k.val) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

set_option maxHeartbeats 1000000 in
theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1.H2
  intro η hη _hηlt
  let δ : ℝ := η ^ 2 / 16
  have hδ : 0 < δ := div_pos (pow_pos hη 2) (by norm_num)
  obtain ⟨d1, c1, hc1, N1, hEnd⟩ := h1 δ hδ
  obtain ⟨d2, c2, hc2, N2, hInt⟩ := h2 δ hδ
  refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
  intro S W hN hWS hNC hWlarge _hWupper q1 q2 q3 _hq1 _hq2 _hq3 _htri _hW hdeg
  dsimp only
  intro _hd12 _hd23 _hd31 _hP1 _hP2 _hP3 _h3P1 _h3P2 _h3P3
    _hW12 _hW23 _hW31 _hW2P1 _hsat A0 _hA0 _hA0card t ht

  let n : ℝ := S.card
  let f (p : ℝ²) : ℝ := p 0 + t * p 1
  let A := (four_lines_finite S).toFinset.filter (fun L => ∃ p ∈ W, p ∈ L)
  have hrich {L : AffineSubspace ℝ ℝ²} (hL : L ∈ A) :
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1

  have hpencil (p : ℝ²) (hp : p ∈ W) :
      η * n ≤ ((A.filter (fun L => p ∈ L)).card : ℝ) := by
    obtain ⟨C, hC, hCmem⟩ := hdeg p hp
    have hsub : C ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hpL, hLrich⟩ := hCmem L hL
      have hLA : L ∈ A := Finset.mem_filter.mpr
        ⟨(four_lines_finite S).mem_toFinset.mpr hLrich, ⟨p, hp, hpL⟩⟩
      exact Finset.mem_filter.mpr ⟨hLA, hpL⟩
    exact hC.trans (by exact_mod_cast Finset.card_le_card hsub)

  have hcount :
      (∑ L ∈ A, ((W.filter (fun p => p ∈ L)).card : ℝ)) =
      ∑ p ∈ W, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
    have hnat : (∑ L ∈ A, (W.filter (fun p => p ∈ L)).card) =
        ∑ p ∈ W, (A.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    exact_mod_cast hnat

  have hinc : (η * n) * (η * n) ≤ (A.card : ℝ) * 4 := by
    calc
      (η * n) * (η * n) ≤ (W.card : ℝ) * (η * n) :=
        mul_le_mul_of_nonneg_right hWlarge
          (mul_nonneg hη.le (Nat.cast_nonneg S.card))
      _ = ∑ _p ∈ W, η * n := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ W, ((A.filter (fun L => p ∈ L)).card : ℝ) :=
        Finset.sum_le_sum hpencil
      _ = ∑ L ∈ A, ((W.filter (fun p => p ∈ L)).card : ℝ) := hcount.symm
      _ ≤ ∑ _L ∈ A, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro L hL
        have hsub : W.filter (fun p => p ∈ L) ⊆ S.filter (fun p => p ∈ L) := by
          intro p hp
          obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hWS hpW, hpL⟩
        have hcard := Finset.card_le_card hsub
        rw [four_points (hrich hL)] at hcard
        exact_mod_cast hcard
      _ = (A.card : ℝ) * 4 := by simp [nsmul_eq_mul]

  have hA : 4 * (δ * n ^ 2) ≤ (A.card : ℝ) := by
    calc
      4 * (δ * n ^ 2) = (η * n) * (η * n) / 4 := by
        dsimp only [δ]
        ring
      _ ≤ (A.card : ℝ) := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 hinc

  let rank (p : ℝ²) (L : AffineSubspace ℝ ℝ²) : ℕ :=
    (S.filter (fun q => q ∈ L ∧ f q < f p)).card
  have hrank_bound {L : AffineSubspace ℝ ℝ²} (hL : L ∈ A)
      {p : ℝ²} (hp : p ∈ W) (hpL : p ∈ L) : rank p L < 4 := by
    have hpmem : p ∈ S.filter (fun q => q ∈ L) :=
      Finset.mem_filter.mpr ⟨hWS hp, hpL⟩
    have herase : ((S.filter (fun q => q ∈ L)).erase p).card = 3 := by
      rw [Finset.card_erase_of_mem hpmem, four_points (hrich hL)]
    have hsub : S.filter (fun q => q ∈ L ∧ f q < f p) ⊆
        (S.filter (fun q => q ∈ L)).erase p := by
      intro q hq
      obtain ⟨hqS, hqL, hqp⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_erase.mpr
        ⟨fun he => (ne_of_lt hqp) (congrArg f he), Finset.mem_filter.mpr ⟨hqS, hqL⟩⟩
    have hcard : rank p L ≤ ((S.filter (fun q => q ∈ L)).erase p).card :=
      Finset.card_le_card hsub
    omega

  let B (k : Fin 4) := A.filter (fun L => ∃ p ∈ W, p ∈ L ∧ rank p L = k.val)
  have hcover : A ⊆ (Finset.univ : Finset (Fin 4)).biUnion B := by
    intro L hL
    obtain ⟨p, hp, hpL⟩ := (Finset.mem_filter.mp hL).2
    let k : Fin 4 := ⟨rank p L, hrank_bound hL hp hpL⟩
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hL, p, hp, hpL, rfl⟩⟩

  have hsum : (A.card : ℝ) ≤ ∑ k : Fin 4, ((B k).card : ℝ) := by
    have hnat : A.card ≤ ∑ k : Fin 4, (B k).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, δ * n ^ 2 ≤ ((B k).card : ℝ) := by
    by_contra h
    have hlt (i : Fin 4) : ((B i).card : ℝ) < δ * n ^ 2 :=
      lt_of_not_ge (fun hi => h ⟨i, hi⟩)
    have hs : (∑ i : Fin 4, ((B i).card : ℝ)) < ∑ _i : Fin 4, δ * n ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
    have hfour : (∑ _i : Fin 4, δ * n ^ 2) = 4 * (δ * n ^ 2) := by
      simp [nsmul_eq_mul]
    rw [hfour] at hs
    exact (not_lt_of_ge (hA.trans hsum)) hs

  have hrank_lt {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
      (hp : p ∈ S) (hpL : p ∈ L) (hpq : f p < f q) :
      rank p L < rank q L := by
    change (S.filter (fun a => a ∈ L ∧ f a < f p)).card <
      (S.filter (fun a => a ∈ L ∧ f a < f q)).card
    apply Finset.card_lt_card
    apply lt_of_le_of_ne
    · intro a ha
      obtain ⟨haS, haL, hap⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haS, haL, hap.trans hpq⟩
    · intro he
      have hpmem : p ∈ S.filter (fun a => a ∈ L ∧ f a < f q) :=
        Finset.mem_filter.mpr ⟨hp, hpL, hpq⟩
      rw [← he] at hpmem
      exact (lt_irrefl (f p)) (Finset.mem_filter.mp hpmem).2.2

  have hB (L : AffineSubspace ℝ ℝ²) (hL : L ∈ B k) :
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∃! p : ℝ², p ∈ W ∧ p ∈ L ∧ rank p L = k.val := by
    obtain ⟨hLA, p, hpW, hpL, hpk⟩ := Finset.mem_filter.mp hL
    refine ⟨hrich hLA, p, ⟨hpW, hpL, hpk⟩, ?_⟩
    intro q hq
    rcases lt_trichotomy (f q) (f p) with hqp | he | hpq
    · have hlt := hrank_lt (q := p) (hWS hq.1) hq.2.1 hqp
      rw [hq.2.2, hpk] at hlt
      exact ((lt_irrefl k.val) hlt).elim
    · exact ht q (hWS hq.1) p (hWS hpW) he
    · have hlt := hrank_lt (q := q) (hWS hpW) hpL hpq
      rw [hpk, hq.2.2] at hlt
      exact ((lt_irrefl k.val) hlt).elim

  have finish {d : ℕ} {c : ℝ} (hd : d ≤ max d1 d2) (hc : min c1 c2 ≤ c)
      (h : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card) :
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ max d1 d2 ∧
        min c1 c2 * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card := by
    obtain ⟨F, hF, hFd, hFc⟩ := h
    exact ⟨F, hF, hFd.trans hd,
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg S.card)).trans hFc⟩

  by_cases hEndpoint : k.val = 0 ∨ k.val = 3
  · exact finish (le_max_left d1 d2) (min_le_left c1 c2)
      (hEnd S W ((le_max_left N1 N2).trans hN) hWS hNC t ht k hEndpoint (B k) hk hB)
  · have hInterior : k.val = 1 ∨ k.val = 2 := by
      have hlt := k.isLt
      omega
    exact finish (le_max_right d1 d2) (min_le_right c1 c2)
      (hInt S W ((le_max_right N1 N2).trans hN) hWS hNC t ht k hInterior (B k) hk hB)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H2_R1
