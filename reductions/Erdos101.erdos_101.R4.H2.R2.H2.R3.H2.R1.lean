import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Factor the third locus, discarding components contained in the cubic. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ F G : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
      (∀ Q ∈ C, Irreducible Q ∧ Q.totalDegree ≤ d ∧ ¬ Q ∣ G) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → eval (fun i => p i) G ≠ 0 →
        ∃ Q ∈ C, eval (fun i => p i) Q = 0

/-- The two-component triple-line estimate. Two marks come from the cubic,
and a distinct third mark comes from the other irreducible component. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ G Q : MvPolynomial (Fin 2) ℝ, Irreducible G → G.totalDegree = 3 →
    Irreducible Q → Q.totalDegree ≤ d → (¬ Q ∣ G) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ B, (∃ a b : ℝ², a ≠ b ∧ line[ℝ,a,b] = L) ∧
      2 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) G = 0)).card ∧
      ∃ p ∈ S, p ∈ L ∧ eval (fun i => p i) G ≠ 0 ∧ eval (fun i => p i) Q = 0) →
    (B.card : ℝ) ≤ η * (S.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3.H2 := by
  classical
  intro cover estimate d ε hε
  let η := ε / ((d : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨N, bound⟩ := estimate d η hη
  refine ⟨N, ?_⟩
  intro S hN hnc F G hF hd hG hdeg A hA
  obtain ⟨C, hc, hprops, hcover⟩ := cover d F G hF hd
  let B := fun Q : MvPolynomial (Fin 2) ℝ => A.filter (fun L =>
    ∃ p ∈ S, p ∈ L ∧ eval (fun i => p i) G ≠ 0 ∧ eval (fun i => p i) Q = 0)
  have hsub : A ⊆ C.biUnion B := by
    intro L hL
    obtain ⟨p, hp, hl, hg, hf⟩ := (hA L hL).2.2
    obtain ⟨Q, hQ, hq⟩ := hcover p hf hg
    exact Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_filter.mpr ⟨hL, p, hp, hl, hg, hq⟩⟩
  have hsingle Q (hQ : Q ∈ C) : ((B Q).card : ℝ) ≤ η * (S.card : ℝ)^2 := by
    obtain ⟨hirr, hqd, hnd⟩ := hprops Q hQ
    apply bound S hN hnc G Q hG hdeg hirr hqd hnd
    intro L hL
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hL
    exact ⟨(hA L ha).1, (hA L ha).2.1, hp⟩
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  calc
    (A.card : ℝ) ≤ ∑ Q ∈ C, ((B Q).card : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ _Q ∈ C, η * (S.card : ℝ)^2 := Finset.sum_le_sum hsingle
    _ = (C.card : ℝ) * (η * (S.card : ℝ)^2) := by simp
    _ ≤ ((d : ℝ) + 1) * (η * (S.card : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (C.card : ℝ) ≤ d := by exact_mod_cast hc
      linarith
    _ = ε * (S.card : ℝ)^2 := by
      dsimp [η]
      field_simp

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H2_R1
