import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1.H2 states the same proposition as OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2.H2,
-- solved in proofs/Erdos101.erdos_101.R4.H2.R2.H1.R2.H1.R2.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos101.erdos_101.R4.H2.R2.H1.R2.H1.R2.H2.lean (via LTS Wiki)

/-!
The iterated restriction in bennybuoy's Erdős 101 reducer
`Erdos101.erdos_101.R4.H2.R2.H1.R2.H1.R2` (`23f28b4aff3f82fe5ab5b6cc01a18ab12873aa9a`).
-/

open EuclideanGeometry MvPolynomial
open scoped Classical

namespace Erdos101FiberCaptureIteration

private noncomputable def fiberPoint (B : Finset ℝ²) (i : Fin 4) : ℝ² :=
  if h : B.card = 4 then ((B.equivFinOfCardEq h).symm i).val else 0

private theorem fiberPoint_mem {B : Finset ℝ²} (h : B.card = 4) (i : Fin 4) :
    fiberPoint B i ∈ B := by
  rw [fiberPoint, dif_pos h]
  exact ((B.equivFinOfCardEq h).symm i).property

private theorem fiberPoint_covers {B : Finset ℝ²} (h : B.card = 4) {p : ℝ²} (hp : p ∈ B) :
    ∃ i, fiberPoint B i = p := by
  refine ⟨B.equivFinOfCardEq h ⟨p, hp⟩, ?_⟩
  simp [fiberPoint, h]

private theorem capture_selectors {α : Type} {G : Finset ℝ² → Finset α → Prop}
    {S : Finset ℝ² → α → Finset ℝ²}
    (hhered : ∀ V A B, G V A → B ⊆ A → G V B)
    (oracle : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ V A, N ≤ V.card → G V A → ε * (V.card : ℝ) ^ 2 ≤ A.card →
      ∀ f : α → ℝ², (∀ a ∈ A, f a ∈ S V a) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * A.card ≤ (A.filter (fun a => eval (fun j => f a j) F = 0)).card)
    (selectors : List (Finset ℝ² → α → ℝ²)) :
    (∀ f ∈ selectors, ∀ V A, G V A → ∀ a ∈ A, f V a ∈ S V a) →
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ V A, N ≤ V.card → G V A → ε * (V.card : ℝ) ^ 2 ≤ A.card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * A.card ≤ (A.filter (fun a => ∀ f ∈ selectors, eval (fun j => f V a j) F = 0)).card := by
  induction selectors with
  | nil =>
    intro _ ε _
    refine ⟨0, 1, zero_lt_one, 0, ?_⟩
    intro V A _ _ _
    exact ⟨1, one_ne_zero, by simp, by simp⟩
  | cons f rest ih =>
    intro hvalid ε hε
    obtain ⟨d₁, c₁, hc₁, N₁, first⟩ := oracle ε hε
    -- Set the uniform parameters for the remaining passes before choosing V and A.
    obtain ⟨d₂, c₂, hc₂, N₂, tail⟩ :=
      ih (fun g hg => hvalid g (List.mem_cons_of_mem f hg)) (c₁ * ε) (mul_pos hc₁ hε)
    refine ⟨d₁ + d₂, c₂ * c₁, mul_pos hc₂ hc₁, max N₁ N₂, ?_⟩
    intro V A hN hG hdense
    obtain ⟨P, hP, hdP, hmassP⟩ :=
      first V A ((le_max_left N₁ N₂).trans hN) hG hdense (f V) (hvalid f (by simp) V A hG)
    let B := A.filter (fun a => eval (fun j => f V a j) P = 0)
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hBdense : (c₁ * ε) * (V.card : ℝ) ^ 2 ≤ B.card := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hdense hc₁.le).trans hmassP
    obtain ⟨Q, hQ, hdQ, hmassQ⟩ :=
      tail V B ((le_max_right N₁ N₂).trans hN) (hhered V A B hG hBA) hBdense
    refine ⟨P * Q, mul_ne_zero hP hQ, (totalDegree_mul P Q).trans (Nat.add_le_add hdP hdQ), ?_⟩
    have hcovered : B.filter (fun a => ∀ g ∈ rest, eval (fun j => g V a j) Q = 0) ⊆
        A.filter (fun a => ∀ g ∈ f :: rest, eval (fun j => g V a j) (P * Q) = 0) := by
      intro a ha
      obtain ⟨haB, hzeros⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hBA haB, ?_⟩
      intro g hg
      rw [map_mul]
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [(Finset.mem_filter.mp haB).2, zero_mul]
      · rw [hzeros g hg, mul_zero]
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hmassP hc₂.le).trans (hmassQ.trans ?_)
    exact_mod_cast Finset.card_le_card hcovered

end Erdos101FiberCaptureIteration

open Erdos101FiberCaptureIteration in
/-- One-point capture yields full-fiber capture by four successive restrictions. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1.H2 := by
  intro α G S hhered hfour oracle ε hε
  let choices (i : Fin 4) (V : Finset ℝ²) (a : α) := fiberPoint (S V a) i
  let selectors := List.ofFn choices
  have hselect : ∀ f ∈ selectors, ∀ V A, G V A → ∀ a ∈ A, f V a ∈ S V a := by
    intro f hf V A hG a ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' choices f).mp hf
    exact fiberPoint_mem (hfour V A hG a ha) i
  obtain ⟨d, c, hc, N, cover⟩ := capture_selectors hhered oracle selectors hselect ε hε
  refine ⟨d, c, hc, N, ?_⟩
  intro V A hN hG hdense
  obtain ⟨F, hF, hdeg, hmass⟩ := cover V A hN hG hdense
  have hcovered : A.filter (fun a => ∀ f ∈ selectors, eval (fun j => f V a j) F = 0) ⊆
      A.filter (fun a => ∀ p ∈ S V a, eval (fun j => p j) F = 0) := by
    intro a ha
    obtain ⟨haA, hzeros⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haA, ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := fiberPoint_covers (hfour V A hG a haA) hp
    have hchoice : choices i ∈ selectors := (List.mem_ofFn' choices _).mpr ⟨i, rfl⟩
    have hz := hzeros (choices i) hchoice
    change eval (fun j => fiberPoint (S V a) i j) F = 0 at hz
    rwa [hi] at hz
  refine ⟨F, hF, hdeg, hmass.trans ?_⟩
  exact_mod_cast Finset.card_le_card hcovered
