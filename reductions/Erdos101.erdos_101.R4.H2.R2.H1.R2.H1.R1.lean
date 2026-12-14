import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

/-- In a dense family of four-point lines, select one incident point per line.
Some bounded-degree curve captures a positive fraction of the selections,
counted with their line multiplicities. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N ≤ V.card →
    NonCollinearFor 5 (V : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ε * (V.card : ℝ) ^ 2 ≤ A.card → ∀ f : AffineSubspace ℝ ℝ² → ℝ²,
    (∀ L ∈ A, f L ∈ V ∧ f L ∈ L) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * A.card ≤ (A.filter (fun L => eval (fun j => f L j) F = 0)).card

/-- Iterated restriction for a hereditary family of labels with four choices.
After capturing one choice, restrict the labels and capture the next choice.
Multiplying the four resulting polynomials covers each surviving fiber. -/
def H2 : Prop :=
  ∀ (α : Type) (G : Finset ℝ² → Finset α → Prop) (S : Finset ℝ² → α → Finset ℝ²),
    (∀ V A B, G V A → B ⊆ A → G V B) →
    (∀ V A, G V A → ∀ a ∈ A, (S V a).card = 4) →
    (∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ V A, N ≤ V.card → G V A → ε * (V.card : ℝ) ^ 2 ≤ A.card →
      ∀ f : α → ℝ², (∀ a ∈ A, f a ∈ S V a) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * A.card ≤ (A.filter (fun a => eval (fun j => f a j) F = 0)).card) →
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ V A, N ≤ V.card → G V A → ε * (V.card : ℝ) ^ 2 ≤ A.card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * A.card ≤ (A.filter (fun a => ∀ p ∈ S V a, eval (fun j => p j) F = 0)).card

/-- Sampling entirely from covered fibers gives a product lower bound.
The polynomial supplies a common nonzero monomial coefficient vector
annihilating the evaluation rows of every transversal. -/
def H3 : Prop :=
  ∀ (α : Type) (A : Finset α) (S : α → Finset ℝ²) (d : ℕ) (c : ℝ),
    0 < c → ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    c * A.card ≤ (A.filter (fun a => ∀ p ∈ S a, eval (fun j => p j) F = 0)).card →
    let k := d + 2
    let I := Fin k × Fin k
    c ^ (k * k) * (A.card : ℝ) ^ (k * k) ≤
      (Finset.univ.filter (fun t : I → ↥A =>
        ∀ p : I → ℝ², (∀ i, p i ∈ S (t i).val) →
          ¬ LinearIndependent ℝ (fun i (j : I) =>
            (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2.H1 := by
  classical
  intro hsel hiter hsample η hη
  let G (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) :=
    NonCollinearFor 5 (V : Set ℝ²) ∧ ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)
  let S (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := V.filter (fun p => p ∈ L)
  obtain ⟨d, c, hc, N, hcover⟩ := hiter _ G S
    (fun _ _ _ h hsub => ⟨h.1, fun L hL => h.2 L (hsub hL)⟩)
    (fun _ _ h L hL => OMA.R_Erdos101_erdos_101_R4.four_points (h.2 L hL))
    (by
      intro ε hε
      obtain ⟨d, c, hc, N, hs⟩ := hsel ε hε
      refine ⟨d, c, hc, N, ?_⟩
      intro V A hN hG hdens f hf
      exact hs V A hN hG.1 hG.2 hdens f (fun L hL => Finset.mem_filter.mp (hf L hL)))
    η hη
  let k := d + 2
  refine ⟨k, by dsimp [k]; omega, c ^ (k * k), pow_pos hc _, N, ?_⟩
  intro V V0 V1 V2 V3 W hN hnc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A hdens hrain _ _
  obtain ⟨F, hF, hd, hmass⟩ := hcover V A hN ⟨hnc, fun L hL => (hrain L hL).1⟩ hdens
  simpa only [S, Finset.mem_filter] using hsample _ A (S V) d c hc F hF hd hmass

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1
