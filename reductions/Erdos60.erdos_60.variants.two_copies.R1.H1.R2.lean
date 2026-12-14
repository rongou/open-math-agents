import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1
import Mathlib

/-!
# Two-step neighborhoods of an extremal four-cycle-free graph

Fix a missing edge uv. Write D(v) for the vertices other than v with no
two-step walk to v. In a square-free graph, each neighbor of u outside D(v)
starts exactly one three-edge path to v. Also, the two-step branches at v
are disjoint away from v, which gives the cardinality of D(v) from degrees.
Together these remove a nonedge from consideration as soon as either
oriented degree sum exceeds n. The remaining extremal question compares
the neighbors of u in D(v) with the degree of u, only for low sums in both
orientations.

On the complete ANU catalogue at orders 4–37, the degree test alone covers
31,312 of 38,415 nonedges. All 269 one-path cases lie in the remaining class.
-/
namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R2
open SimpleGraph Finset Filter

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem paths_swap (u v : V) : ((Finset.univ.filter fun p : V × V => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v)).card = ((Finset.univ.filter fun p : V × V => G.Adj v p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 u)).card := by
  let e := Equiv.prodComm V V
  have h : ((Finset.univ.filter fun p : V × V => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v)).map e.toEmbedding = (Finset.univ.filter fun p : V × V => G.Adj v p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 u) := by
    ext ⟨a,b⟩
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨x,y,⟨hx,hy,hv⟩,he⟩
      change (y,x) = (a,b) at he
      cases he
      exact ⟨hv.symm,hy.symm,hx.symm⟩
    · rintro ⟨ha,hab,hb⟩
      exact ⟨b,a,⟨hb.symm,hab.symm,ha.symm⟩,rfl⟩
  rw [← h, card_map]

/-- Exact partition of a missing endpoint's neighbors. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → ∀ u v, ¬F.Adj u v →
      let P := Finset.univ.filter fun p : Fin n × Fin n => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v
      let D := Finset.univ.filter fun x : Fin n => x ≠ v ∧ ¬ ∃ y, F.Adj x y ∧ F.Adj y v
      P.card + (F.neighborFinset u ∩ D).card = F.degree u

/-- Size of the second neighborhood, excluding the starting vertex. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → ∀ v,
      let D := Finset.univ.filter fun x : Fin n => x ≠ v ∧ ¬ ∃ y, F.Adj x y ∧ F.Adj y v
      D.card + 1 + (∑ w ∈ F.neighborFinset v, (F.degree w - 1)) = n

/-- Local intersection bound for extremal graphs in the residual range. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
    ∀ u v, u ≠ v → ¬F.Adj u v →
      F.degree u + (∑ w ∈ F.neighborFinset v, (F.degree w - 1)) ≤ n →
      F.degree v + (∑ w ∈ F.neighborFinset u, (F.degree w - 1)) ≤ n →
      (F.neighborFinset u ∩ (Finset.univ.filter fun x : Fin n => x ≠ v ∧ ¬ ∃ y, F.Adj x y ∧ F.Adj y v)).card + 2 ≤ F.degree u

theorem main : H1 → H2 → H3 → OMA.R_Erdos60_erdos_60_variants_two_copies_R1.H1 := by
  intro partition shell remaining
  filter_upwards [remaining] with n localBound
  intro F inst free extremal u v ne hn

  have large (a b : Fin n) (hab : ¬F.Adj a b) (h : n < F.degree a + (∑ w ∈ F.neighborFinset b, (F.degree w - 1))) :
      2 ≤ ((Finset.univ.filter fun p : Fin n × Fin n => F.Adj a p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 b)).card := by
    have hp := partition n F free a b hab
    have hs := shell n F free b
    have hi : (F.neighborFinset a ∩ (Finset.univ.filter fun x : Fin n => x ≠ b ∧ ¬ ∃ y, F.Adj x y ∧ F.Adj y b)).card ≤ ((Finset.univ.filter fun x : Fin n => x ≠ b ∧ ¬ ∃ y, F.Adj x y ∧ F.Adj y b)).card :=
      Finset.card_le_card Finset.inter_subset_right
    dsimp only at hp hs
    omega
  by_cases huv : F.degree u + (∑ w ∈ F.neighborFinset v, (F.degree w - 1)) ≤ n
  · by_cases hvu : F.degree v + (∑ w ∈ F.neighborFinset u, (F.degree w - 1)) ≤ n
    · have h := localBound F free extremal u v ne hn huv hvu
      have hp := partition n F free u v hn
      dsimp only at hp
      omega
    · rw [paths_swap F u v]
      exact large v u (fun h => hn h.symm) (by omega)
  · exact large u v hn (by omega)

end OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R2
