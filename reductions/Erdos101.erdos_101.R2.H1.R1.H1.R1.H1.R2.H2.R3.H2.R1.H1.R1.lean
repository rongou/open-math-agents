import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1
import Mathlib

/-!
# Recovering a potential from balanced rectangles

Use the first and last coordinates as the two vertex classes. The geometric problem
is to extract a dense family on which opposite products agree in each rectangle.
An unweighted supersaturation statement then supplies a fixed corner opposite many
edges. The two stars through that corner determine the potential on those edges.
-/

-- Source: reductions/Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H2.R1.lean

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1

open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Extract a dense family with the local multiplicative rectangle identity. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → 12 * μ < 1 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        12 * T₁.card ≤ S.card * (S.card - 1) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      μ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁, 0 < (a e : ℝ)) →
      (∀ e ∈ T₁, (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
      ∃ T ⊆ T₁, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∀ d ∈ T, ∀ e ∈ T, ∀ f ∈ T, ∀ g ∈ T,
          f.1 = e.1 → f.2.2 = d.2.2 → g.1 = d.1 → g.2.2 = e.2.2 →
          (a e : ℝ) * (a d : ℝ) = (a f : ℝ) * (a g : ℝ)

/-- A dense simple bipartite graph has a corner opposite quadratically many edges.
The two functions select the edges of its incident stars wherever needed. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (α : Type) [Fintype α] (U : Finset (α × α × α)),
      0 < Fintype.card α → ExplicitDisjoint U →
      δ * (Fintype.card α : ℝ) ^ 2 ≤ U.card →
      ∃ d ∈ U, ∃ T ⊆ U, ρ * (Fintype.card α : ℝ) ^ 2 ≤ T.card ∧
        ∃ f g : α → α × α × α, ∀ e ∈ T,
          f e.1 ∈ U ∧ g e.2.2 ∈ U ∧
          (f e.1).1 = e.1 ∧ (f e.1).2.2 = d.2.2 ∧
          (g e.2.2).1 = d.1 ∧ (g e.2.2).2.2 = e.2.2

theorem main : H1 → H2 →
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1.H1 := by
  intro h₁ h₂ μ hμ hsmall
  obtain ⟨δ, hδ, N, hN⟩ := h₁ μ hμ hsmall
  obtain ⟨ρ, hρ, hanchor⟩ := h₂ δ hδ
  refine ⟨ρ, hρ, max N 1, ?_⟩
  intro S hS hcap U a b hs hd hp hdeg
  obtain ⟨V, hVU, hV, hrect⟩ :=
    hN S (le_trans (le_max_left _ _) hS) hcap U a b hs hd hp hdeg
  have hdis : ExplicitDisjoint V := by
    haveI : ExplicitDisjoint U := hs.1
    constructor
    · intro x y z w h k
      exact ExplicitDisjoint.inj₀ (hVU h) (hVU k)
    · intro x y z w h k
      exact ExplicitDisjoint.inj₁ (hVU h) (hVU k)
    · intro x y z w h k
      exact ExplicitDisjoint.inj₂ (hVU h) (hVU k)
  have hpos : 0 < S.card := by omega
  have ha := hanchor S V
  rw [Fintype.card_coe] at ha
  obtain ⟨d, hdV, T, hTV, hT, f, g, hstar⟩ := ha hpos hdis hV
  obtain ⟨c, hc⟩ := hs.2.2.2.2.1
  let ψ (x : ℝ²) : ℝ :=
    if hx : x ∈ S then
      if c x = 0 then Real.log (a (f ⟨x, hx⟩) : ℝ)
      else Real.log (a d : ℝ) - Real.log (a (g ⟨x, hx⟩) : ℝ)
    else 0
  refine ⟨T, hTV.trans hVU, hT, ψ, ?_⟩
  intro e he
  obtain ⟨hf, hg, hf₁, hf₂, hg₁, hg₂⟩ := hstar e he
  have hm := hrect d hdV e (hTV he) _ hf _ hg hf₁ hf₂ hg₁ hg₂
  have hl := congrArg Real.log hm
  have hn : ∀ t ∈ V, (a t : ℝ) ≠ 0 := fun t ht => (hp t (hVU ht)).ne'
  rw [Real.log_mul (hn e (hTV he)) (hn d hdV),
    Real.log_mul (hn _ hf) (hn _ hg)] at hl
  obtain ⟨hx, _, hz⟩ := hc e (hVU (hTV he))
  have hz' : c e.2.2 ≠ 0 := by rw [hz]; decide
  simp only [ψ, dif_pos e.1.property, dif_pos e.2.2.property, if_pos hx, if_neg hz']
  linarith only [hl]

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1
