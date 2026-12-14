import OMAReductions.R_opg_forcing_a_k_6_minor_R1_H1_R1

/-!
Split the triangular regular core along clique separators. On the side
without a small clique cut, distinguish a dense neighborhood from the case
in which every center has a neighbor missing at least three other neighbors.
-/

namespace OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1

open SimpleGraph Finset OMA.S_opg_forcing_a_k_6_minor
open scoped Classical

private def NoSmallCliqueCut {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.card < 4 → G.IsClique (S : Set V) →
    (G.induce ((S : Set V)ᶜ)).Connected

private def DenseAt {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ e : Fin 7 ≃ G.neighborSet v,
    ∀ i, (((G.comap (fun j : Fin 7 => (e j).val))ᶜ).neighborSet i).ncard ≤ 2

/-- A clique separator on at most three vertices, including disconnected graphs. -/
def H1 : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj],
    (∀ w, J.degree w = 7) →
    (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w) →
    (∃ S : Finset T, S.card < 4 ∧ J.IsClique (S : Set T) ∧
      ¬ (J.induce ((S : Set T)ᶜ)).Connected) →
    HasCompleteMinor J 6

/-- Dense neighborhood lemma. This case does not require triangularity. -/
def H2 : Prop :=
  ∀ (T : Type) [Fintype T] (J : SimpleGraph T) [DecidableRel J.Adj],
    (∀ w, J.degree w = 7) → NoSmallCliqueCut J →
    ∀ v, DenseAt J v → HasCompleteMinor J 6

/-- No small clique separator and no dense center. -/
def H3 : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj],
    (∀ w, J.degree w = 7) →
    (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w) →
    NoSmallCliqueCut J → (∀ v, ¬ DenseAt J v) → HasCompleteMinor J 6

theorem main : H1 → H2 → H3 → OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1.H1 := by
  intro sep dense sparse T _ _ J _ reg tri
  by_cases hc : NoSmallCliqueCut J
  · by_cases hd : ∃ v, DenseAt J v
    · obtain ⟨v, hv⟩ := hd
      exact dense T J reg hc v hv
    · exact sparse T J reg tri hc (fun v hv => hd ⟨v, hv⟩)
  · apply sep T J reg tri
    by_contra hn
    apply hc
    intro S hS hcl
    by_contra hdisc
    exact hn ⟨S, hS, hcl, hdisc⟩

end OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1
