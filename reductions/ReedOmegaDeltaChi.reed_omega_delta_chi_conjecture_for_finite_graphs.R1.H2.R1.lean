import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1
import Mathlib

/-! A partial coloring of U with t colors leaves pairs of nonadjacent vertices
and a clique to color. A counterexample must therefore satisfy
|U| + Δ + 2 < |V| + 2t for every such partial coloring. For example,
taking a union of j disjoint independent triples uses t = j and |U| = 3j.
The remaining tasks are the triangle-free case and the case containing a triangle. -/

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R1.H2.R1 of step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R1.H2
-- Credit: @mariebks

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1_H2_R1

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Color a covered vertex set with two disjoint sets of colors. -/
theorem color_cover {s a b : Set V} {i j : ℕ} (cover : s ⊆ a ∪ b)
    (ha : (G.induce a).Colorable i) (hb : (G.induce b).Colorable j) :
    (G.induce s).Colorable (i + j) := by
  classical
  obtain ⟨ca⟩ := ha
  obtain ⟨cb⟩ := hb
  let color (v : s) : Fin i ⊕ Fin j :=
    if h : v.val ∈ a then .inl (ca ⟨v.val, h⟩)
    else .inr (cb ⟨v.val, (cover v.property).resolve_left h⟩)
  have C : (G.induce s).Coloring (Fin i ⊕ Fin j) := Coloring.mk color (by
    intro u v huv
    by_cases hu : u.val ∈ a <;> by_cases hv : v.val ∈ a
    · simpa [color, hu, hv] using (ca.valid (show (G.induce a).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ from huv))
    · simp [color, hu, hv]
    · simp [color, hu, hv]
    · simpa [color, hu, hv] using (cb.valid (show (G.induce b).Adj
        ⟨u.val, (cover u.property).resolve_left hu⟩ ⟨v.val, (cover v.property).resolve_left hv⟩ from huv)))
  simpa using C.colorable

variable [Fintype V] [DecidableEq V]

/-- Repeatedly remove two nonadjacent vertices of one color. The remaining clique
accounts for the singleton colors. -/
theorem pair_bound (s : Finset V) :
    ∃ c : ℕ, (G.induce (s : Set V)).Colorable c ∧ 2 * c ≤ s.card + G.cliqueNum := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : G.IsClique (s : Set V)
    · refine ⟨s.card, ?_, by have := hs.card_le_cliqueNum; omega⟩
      simpa using ((G.induce (s : Set V)).selfColoring).colorable
    · unfold SimpleGraph.IsClique Set.Pairwise at hs
      push Not at hs
      obtain ⟨u, hu, v, hv, huv, hnot⟩ := hs
      let rest := (s.erase u).erase v
      have hv' : v ∈ s.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
      have hcard : rest.card + 2 = s.card := by
        dsimp [rest]
        have h₁ := Finset.card_erase_add_one hu
        have h₂ := Finset.card_erase_add_one hv'
        omega
      have hsub : rest ⊆ s := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
      have hlt : rest ⊂ s := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun h => by have := congrArg Finset.card h; omega⟩
      obtain ⟨c, hc, hb⟩ := ih rest hlt
      have hpair : (G.induce ({u,v} : Set V)).Colorable 1 := by
        refine ⟨Coloring.mk (fun _ => 0) ?_⟩
        intro x y hxy
        change G.Adj x.val y.val at hxy
        have hx : x.val = u ∨ x.val = v := x.property
        have hy : y.val = u ∨ y.val = v := y.property
        rcases hx with h | h <;> rcases hy with k | k <;>
          simp_all [G.adj_comm]
      refine ⟨c + 1, color_cover G (a := (rest : Set V)) (b := {u,v}) ?_ hc hpair, by omega⟩
      intro x hx
      by_cases h : x = u ∨ x = v
      · exact Or.inr h
      · exact Or.inl (by simp [rest, not_or.mp h, hx])

/-- A partial coloring can certify Reed's inequality using the number of vertices
it covers and the number of colors it spends. -/
theorem reed_of_partial_coloring [DecidableRel G.Adj] (u : Finset V) {t : ℕ}
    (hu : (G.induce (u : Set V)).Colorable t)
    (hs : Fintype.card V + 2*t ≤ u.card + G.maxDegree + 2) :
    2 * G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) + (G.maxDegree : ℕ∞) + 2 := by
  classical
  let r := Finset.univ \ u
  have hcard : r.card + u.card = Fintype.card V := by
    simpa [r] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ u)
  obtain ⟨c, hc, hb⟩ := pair_bound G r
  have hcover : (Set.univ : Set V) ⊆ (u : Set V) ∪ (r : Set V) := by
    intro x _
    by_cases h : x ∈ u
    · exact Or.inl h
    · exact Or.inr (by simp [r, h])
  obtain ⟨C⟩ := color_cover G hcover hu hc
  have hG : G.Colorable (t+c) := by
    refine ⟨Coloring.mk (fun v => C ⟨v, Set.mem_univ v⟩) ?_⟩
    intro v w h
    exact C.valid (show (G.induce Set.univ).Adj
      ⟨v, Set.mem_univ v⟩ ⟨w, Set.mem_univ w⟩ from h)
  have hnat : 2*(t+c) ≤ G.cliqueNum + G.maxDegree + 2 := by omega
  calc
    2 * G.chromaticNumber ≤ 2 * ((t+c : ℕ) : ℕ∞) := by
      gcongr
      exact hG.chromaticNumber_le
    _ ≤ (G.cliqueNum : ℕ∞) + (G.maxDegree : ℕ∞) + 2 := by exact_mod_cast hnat

def H1 : Prop :=
    ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    G.cliqueNum < G.maxDegree → G.cliqueNum ≤ 2 →
    (∀ (u : Finset W) (t : ℕ), (G.induce (u : Set W)).Colorable t →
      u.card + G.maxDegree + 2 < Fintype.card W + 2*t) →
    G.Colorable ((G.cliqueNum + G.maxDegree + 2) / 2)

def H2 : Prop :=
    ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    G.cliqueNum < G.maxDegree → 3 ≤ G.cliqueNum →
    (∀ (u : Finset W) (t : ℕ), (G.induce (u : Set W)).Colorable t →
      u.card + G.maxDegree + 2 < Fintype.card W + 2*t) →
    G.Colorable ((G.cliqueNum + G.maxDegree + 2) / 2)

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1.H2 := by
  intro h₁ h₂ W _ _ G _ hω
  classical
  by_cases h : ∃ (u : Finset W) (t : ℕ), (G.induce (u : Set W)).Colorable t ∧
      Fintype.card W + 2*t ≤ u.card + G.maxDegree + 2
  · obtain ⟨u, t, hu, hs⟩ := h
    exact reed_of_partial_coloring G u hu hs
  · have hrest : ∀ (u : Finset W) (t : ℕ), (G.induce (u : Set W)).Colorable t →
        u.card + G.maxDegree + 2 < Fintype.card W + 2*t := by
      intro u t hu
      exact lt_of_not_ge (fun hs => h ⟨u,t,hu,hs⟩)
    have hc : G.Colorable ((G.cliqueNum + G.maxDegree + 2) / 2) := by
      by_cases ht : G.cliqueNum ≤ 2
      · exact h₁ G hω ht hrest
      · exact h₂ G hω (by omega) hrest
    have hbound : 2 * ((G.cliqueNum + G.maxDegree + 2) / 2) ≤
        G.cliqueNum + G.maxDegree + 2 := by omega
    calc
      2 * G.chromaticNumber ≤ 2 * (((G.cliqueNum + G.maxDegree + 2) / 2 : ℕ) : ℕ∞) := by
        gcongr
        exact hc.chromaticNumber_le
      _ ≤ (G.cliqueNum : ℕ∞) + (G.maxDegree : ℕ∞) + 2 := by exact_mod_cast hbound

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1_H2_R1
