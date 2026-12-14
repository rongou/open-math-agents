import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1
import Mathlib

/-! Recover the number of new neighbors in each degree class of a deleted card.
If all attachments consistent with those counts lie in one automorphism orbit,
the card determines the graph. The second hypothesis isolates the remaining
case, where every card has competing orbits. -/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R2
open SimpleGraph ReconstructionConjecture Finset Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1 (iso_degree induce_degree deg_hyp)

def H1 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W],
  3 ≤ Fintype.card V → ∀ (G : SimpleGraph V) (H : SimpleGraph W),
  Hypomorphic G H → ∀ v : V,
  (∀ q : ({v}ᶜ : Set V) → Prop,
      (∀ t : ℕ,
        (univ.filter fun u : ({v}ᶜ : Set V) =>
          (G.induce {v}ᶜ).degree u = t ∧ G.Adj u v).card =
        (univ.filter fun u : ({v}ᶜ : Set V) =>
          (G.induce {v}ᶜ).degree u = t ∧ q u).card) →
      ∃ ψ : (G.induce {v}ᶜ) ≃g (G.induce {v}ᶜ), ∀ u : ({v}ᶜ : Set V), G.Adj u v ↔ q (ψ u)) → Nonempty (G ≃g H)

def H2 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W],
  3 ≤ Fintype.card V → ∀ (G : SimpleGraph V) (H : SimpleGraph W),
  ¬ (∃ l r : V → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : V → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, Gᶜ.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : W → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, H.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : W → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, Hᶜ.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  (∀ v, ∃ a b : V, a ≠ v ∧ b ≠ v ∧ G.degree a + 1 = G.degree b) →
  G.Connected → Gᶜ.Connected → Hypomorphic G H →
  (∀ v : V, ¬ (∀ q : ({v}ᶜ : Set V) → Prop,
      (∀ t : ℕ,
        (univ.filter fun u : ({v}ᶜ : Set V) =>
          (G.induce {v}ᶜ).degree u = t ∧ G.Adj u v).card =
        (univ.filter fun u : ({v}ᶜ : Set V) =>
          (G.induce {v}ᶜ).degree u = t ∧ q u).card) →
      ∃ ψ : (G.induce {v}ᶜ) ≃g (G.induce {v}ᶜ), ∀ u : ({v}ᶜ : Set V), G.Adj u v ↔ q (ψ u))) → Nonempty (G ≃g H)

private theorem filter_card_of_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (p : X → Prop) (q : Y → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q (f x)) :
    (univ.filter p).card = (univ.filter q).card := by
  rw [← Fintype.card_subtype p, ← Fintype.card_subtype q]
  exact Fintype.card_congr (Equiv.subtypeEquiv f h)

/-- New vertices above level `t` are exactly the old vertices above level
`t` and those that started at level `t` and gained a unit. -/
theorem threshold_count {X : Type*} [Fintype X] (d : X → ℕ) (p : X → Prop) (t : ℕ) :
    (univ.filter fun x => t < d x + (if p x then 1 else 0)).card =
      (univ.filter fun x => t < d x).card +
        (univ.filter fun x => d x = t ∧ p x).card := by
  let above := univ.filter fun x => t < d x
  let crossing := univ.filter fun x => d x = t ∧ p x
  have hset : (univ.filter fun x => t < d x + (if p x then 1 else 0)) = above ∪ crossing := by
    ext x
    by_cases hx : p x
    · simp [above, crossing, hx]
      omega
    · simp [above, crossing, hx]
  have hdisjoint : Disjoint above crossing := by
    refine disjoint_left.mpr fun x ha hc => ?_
    have hlt : t < d x := (mem_filter.mp ha).2
    have heq : d x = t := (mem_filter.mp hc).2.1
    omega
  rw [hset, card_union_of_disjoint hdisjoint]


/-- Corresponding cards have the same frequency of new neighbors in each degree
class, independent of the choice of isomorphism between the cards. -/
theorem class_counts_of_card_iso {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V ≃ W) (hc : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (v : V) (φ : G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ) (t : ℕ) :
    (univ.filter fun u : ({v}ᶜ : Set V) =>
      (G.induce {v}ᶜ).degree u = t ∧ G.Adj u v).card =
    (univ.filter fun u : ({v}ᶜ : Set V) =>
      (G.induce {v}ᶜ).degree u = t ∧ H.Adj (φ u) (σ v)).card := by
  let C := ({v}ᶜ : Set V)
  let D := ({σ v}ᶜ : Set W)
  let restrictσ : C ≃ D := Equiv.subtypeEquiv σ (by intro x; simp [C, D])
  let compare : C ≃ C := restrictσ.trans φ.toEquiv.symm
  let d (u : C) := (G.induce {v}ᶜ).degree u
  let p (u : C) := G.Adj u v
  let q (u : C) := H.Adj (φ u) (σ v)
  have hG (u : C) : d u + (if p u then 1 else 0) = G.degree u :=
    induce_degree G v u
  have hH (u : C) : d u + (if q u then 1 else 0) = H.degree (φ u) := by
    have hdeg := induce_degree H (σ v) (φ u)
    have hφ := iso_degree φ u
    change (H.induce {σ v}ᶜ).degree (φ u) = d u at hφ
    change (H.induce {σ v}ᶜ).degree (φ u) + (if q u then 1 else 0) = H.degree (φ u) at hdeg
    omega
  have hcounts (t : ℕ) :
      (univ.filter fun u : C => t < d u + (if p u then 1 else 0)).card =
      (univ.filter fun u : C => t < d u + (if q u then 1 else 0)).card := by
    refine filter_card_of_equiv compare
      (fun u => t < d u + (if p u then 1 else 0))
      (fun u => t < d u + (if q u then 1 else 0)) ?_
    intro u
    have hcomp : φ (compare u) = restrictσ u := φ.toEquiv.apply_symm_apply _
    rw [hG, hH, hcomp]
    change t < G.degree u ↔ t < H.degree (σ u)
    rw [deg_hyp hV G H σ hc u]

  have he := hcounts t
  rw [threshold_count, threshold_count, Nat.add_left_cancel_iff] at he
  exact he

theorem orbit_case : H1 := by
  intro V W _ _ hV G H h v horbit
  obtain ⟨σ, hc⟩ := h
  obtain ⟨φ⟩ := hc v
  let q (u : ({v}ᶜ : Set V)) := H.Adj (φ u) (σ v)
  obtain ⟨ψ, hψ⟩ := horbit q (class_counts_of_card_iso hV G H σ hc v φ)
  let liftCard := ψ.trans φ
  have key (u : ({v}ᶜ : Set V)) : G.Adj u v ↔ H.Adj (liftCard u) (σ v) := hψ u
  let cardEquiv : {u // u ≠ v} ≃ {u // u ≠ σ v} := liftCard.toEquiv
  let f : V ≃ W := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr cardEquiv).trans (Equiv.optionSubtypeNe (σ v)))
  have fv : f v = σ v := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self]
    rfl
  have fu (u : V) (hu : u ≠ v) : f u = (liftCard ⟨u, hu⟩ : W) := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne hu]
    rfl
  refine ⟨⟨f, ?_⟩⟩
  intro a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · rw [ha, hb, fv]
    exact iff_of_false H.irrefl G.irrefl
  · rw [ha, fv, fu b hb, H.adj_comm, G.adj_comm]
    exact (key ⟨b, hb⟩).symm
  · rw [hb, fv, fu a ha]
    exact (key ⟨a, ha⟩).symm
  · rw [fu a ha, fu b hb]
    exact liftCard.map_rel_iff


theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1.H2 := by
  intro covered residual V W _ _ hn G H iG icG iH icH deck hc hcc hyp
  by_cases horbit : ∃ v : V, ∀ q : ({v}ᶜ : Set V) → Prop,
      (∀ t : ℕ,
        (univ.filter fun u : ({v}ᶜ : Set V) =>
          (G.induce {v}ᶜ).degree u = t ∧ G.Adj u v).card =
        (univ.filter fun u : ({v}ᶜ : Set V) =>
          (G.induce {v}ᶜ).degree u = t ∧ q u).card) →
      ∃ ψ : (G.induce {v}ᶜ) ≃g (G.induce {v}ᶜ), ∀ u : ({v}ᶜ : Set V), G.Adj u v ↔ q (ψ u)
  · obtain ⟨v, hv⟩ := horbit
    exact covered hn G H hyp v hv
  · exact residual hn G H iG icG iH icH deck hc hcc hyp (fun v hv => horbit ⟨v, hv⟩)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R2
