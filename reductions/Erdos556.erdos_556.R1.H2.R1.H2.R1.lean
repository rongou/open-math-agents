import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1

open private OMA.R_Erdos556_erdos_556_R1_H2_R1.no_c6_free_fin21_ge_140
  from OMAReductions.R_Erdos556_erdos_556_R1_H2_R1

namespace OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R1

open SimpleGraph
open scoped SimpleGraph

-- Source: reductions/Erdos556.erdos_556.R1.H2.R1.lean
-- Adapt the degree count of ramsey_c6_21 to arbitrary edge covers.
private theorem six (c : Fin 3 → SimpleGraph (Fin 21))
    (cover : ∀ v u, v ≠ u → ∃ i, (c i).Adj v u) :
    ∃ i, cycleGraph 6 ⊑ c i := by
  classical
  by_contra hno
  have hno' : ∀ i : Fin 3, ¬ cycleGraph 6 ⊑ c i := fun i hi => hno ⟨i, hi⟩
  have hcover : ∀ v : Fin 21, 20 ≤ ∑ i : Fin 3, (c i).degree v := by
    intro v
    have hsub : (Finset.univ.erase v : Finset (Fin 21)) ⊆
        Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v) := by
      intro u hu
      have hne : v ≠ u := (Finset.ne_of_mem_erase hu).symm
      have hadj := cover v u hne
      rcases hadj with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (SimpleGraph.mem_neighborFinset (c i) v u).mpr hi⟩
    have hcard : 20 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := by
      have h20 : (Finset.univ.erase v : Finset (Fin 21)).card = 20 := by simp
      rw [← h20]
      exact Finset.card_le_card hsub
    calc 20 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := hcard
      _ ≤ ∑ i : Fin 3, ((c i).neighborFinset v).card := Finset.card_biUnion_le
      _ = ∑ i : Fin 3, (c i).degree v :=
            Finset.sum_congr rfl fun i _ => SimpleGraph.card_neighborFinset_eq_degree _ _
  have htot : 420 ≤ ∑ i : Fin 3, ∑ v : Fin 21, (c i).degree v := by
    rw [Finset.sum_comm]
    calc 420 = ∑ _v : Fin 21, 20 := by decide
      _ ≤ ∑ v : Fin 21, ∑ i : Fin 3, (c i).degree v := Finset.sum_le_sum fun v _ => hcover v
  have hex : ∃ i : Fin 3, 140 ≤ ∑ v : Fin 21, (c i).degree v := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin 3, ∑ v : Fin 21, (c i).degree v ≤ ∑ _i : Fin 3, 139 :=
      Finset.sum_le_sum fun i _ => by have := hall i; omega
    have h417 : ∑ _i : Fin 3, 139 = 417 := by decide
    omega
  rcases hex with ⟨i, hi⟩
  exact OMA.R_Erdos556_erdos_556_R1_H2_R1.no_c6_free_fin21_ge_140 (c i) hi (hno' i)


/-- A two-colour Ramsey bound on a thirteen-vertex subset. -/
def H1 : Prop :=
  ∀ (G H : SimpleGraph (Fin 25)) (S : Finset (Fin 25)), S.card = 13 →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y) →
    cycleGraph 7 ⊑ G ∨ cycleGraph 7 ⊑ H

/-- The remaining structural case. Every thirteen-set sees all three colours,
and every induced twenty-one-set already has a monochromatic six-cycle. -/
def H2 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 25),
    (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c →
    (∀ i : Fin 3, ∀ S : Finset (Fin 25), S.card = 13 →
      ∃ x ∈ S, ∃ y ∈ S, (c i).Adj x y) →
    (∀ f : Fin 21 → Fin 25, Function.Injective f →
      ∃ i, cycleGraph 6 ⊑ (c i).comap f) →
    ∃ i, cycleGraph 7 ⊑ c i

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H2_R1.H2 := by
  classical
  intro two hard c hc
  have cover (v u : Fin 25) (hne : v ≠ u) : ∃ i, (c i).Adj v u := by
    apply SimpleGraph.iSup_adj.mp
    rw [← hc.1]
    exact (SimpleGraph.top_adj v u).mpr hne
  by_cases hall : ∀ i : Fin 3, ∀ S : Finset (Fin 25), S.card = 13 →
      ∃ x ∈ S, ∃ y ∈ S, (c i).Adj x y
  · apply hard c hc hall
    intro f hf
    apply six (fun i => (c i).comap f)
    intro v u hne
    exact cover (f v) (f u) (hf.ne hne)
  push Not at hall
  obtain ⟨i, S, hs, missing⟩ := hall
  have colours : ∀ a : Fin 3, ∃ b d : Fin 3, ∀ e : Fin 3, e = a ∨ e = b ∨ e = d := by
    decide
  obtain ⟨b, d, split⟩ := colours i
  have hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (c b).Adj x y ∨ (c d).Adj x y := by
    intro x hx y hy hne
    obtain ⟨e, he⟩ := cover x y hne
    rcases split e with h | h | h
    · rw [h] at he
      exact (missing x hx y hy he).elim
    · exact Or.inl (h ▸ he)
    · exact Or.inr (h ▸ he)
  rcases two (c b) (c d) S hs hpair with hb | hd
  · exact ⟨b, hb⟩
  · exact ⟨d, hd⟩

end OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R1
