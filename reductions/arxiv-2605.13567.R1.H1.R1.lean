import OMAReductions.R_arxiv_2605_13567_R1

namespace OMA.R_arxiv_2605_13567_R1_H1_R1

open Finset

/-- An uncoloured twofold triple system. Small vertex sets induce few
triples, and following shared pairs cannot return with reversed parity. -/
def H1 : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∃ t : ℕ, 5 ≤ t ∧ ∃ D : Finset (Finset (Fin t)),
    (∀ e ∈ D, e.card = 3) ∧
    (∀ u v : Fin t, u ≠ v → (D.filter (fun e => u ∈ e ∧ v ∈ e)).card = 2) ∧
    (∀ W : Finset (Fin t), W.card ≤ g → (D.filter (fun e => e ⊆ W)).card ≤ W.card - 2) ∧
    let R := fun e f : Finset (Fin t) => e ≠ f ∧
      ∃ u v : Fin t, u ≠ v ∧ e ∈ D ∧ u ∈ e ∧ v ∈ e ∧ f ∈ D ∧ u ∈ f ∧ v ∈ f
    ∀ e, ¬ Relation.ReflTransGen
      (fun x y : Finset (Fin t) × Bool => R x.1 y.1 ∧ x.2 ≠ y.2) (e, false) (e, true)

/-- A graph colouring lemma, independent of the design parameters. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (R : V → V → Prop), (∀ x y, R x y → R y x) →
    (∀ e, ¬ Relation.ReflTransGen
      (fun x y : V × Bool => R x.1 y.1 ∧ x.2 ≠ y.2) (e, false) (e, true)) →
    ∃ c : V → Bool, ∀ x y, R x y → c x ≠ c y

theorem main : H1 → H2 → OMA.R_arxiv_2605_13567_R1.H1 := by
  classical
  intro design colour g hg
  obtain ⟨t, ht, D, triples, pairs, sparse, walks⟩ := design g hg
  let R := fun e f : Finset (Fin t) => e ≠ f ∧
    ∃ u v : Fin t, u ≠ v ∧ e ∈ D ∧ u ∈ e ∧ v ∈ e ∧ f ∈ D ∧ u ∈ f ∧ v ∈ f
  have symmR : ∀ x y, R x y → R y x := by
    rintro x y ⟨h, u, v, huv, hx, hux, hvx, hy, huy, hvy⟩
    exact ⟨h.symm, u, v, huv, hy, huy, hvy, hx, hux, hvx⟩
  obtain ⟨c, hc⟩ := colour _ R symmR walks
  let S := fun b : Bool => D.filter fun e => c e = b
  have sub (b) : S b ⊆ D := filter_subset _ _
  have one (b : Bool) (u v : Fin t) (huv : u ≠ v) :
      ((S b).filter (fun e => u ∈ e ∧ v ∈ e)).card = 1 := by
    obtain ⟨x, y, hxy, hp⟩ := card_eq_two.mp (pairs u v huv)
    have hx := mem_filter.mp (show x ∈ D.filter (fun e => u ∈ e ∧ v ∈ e) by rw [hp]; simp)
    have hy := mem_filter.mp (show y ∈ D.filter (fun e => u ∈ e ∧ v ∈ e) by rw [hp]; simp)
    have hne := hc x y ⟨hxy, u, v, huv, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2⟩
    have he : (S b).filter (fun e => u ∈ e ∧ v ∈ e) =
        (D.filter (fun e => u ∈ e ∧ v ∈ e)).filter (fun e => c e = b) := by
      ext e
      simp only [S, mem_filter]
      tauto
    rw [he, hp]
    cases b <;> cases hx' : c x <;> cases hy' : c y <;>
      simp [hx', hy', Finset.filter_insert, Finset.filter_singleton] at hne ⊢
  have hd : Disjoint (S false) (S true) := by
    apply disjoint_left.mpr
    intro e he hf
    exact Bool.false_ne_true ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2)
  refine ⟨t, ht, S false, S true, hd, fun e he => triples e (sub false he), one false,
    fun e he => triples e (sub true he), one true, ?_⟩
  intro F hF h2 hlt
  let W := F.biUnion id
  by_contra! hbad
  have hw : W.card ≤ g := by unfold W; omega
  have incl : F ⊆ D.filter (fun e => e ⊆ W) := by
    intro e he
    refine mem_filter.mpr ⟨(union_subset (sub false) (sub true)) (hF he), ?_⟩
    intro x hx
    exact mem_biUnion.mpr ⟨e, he, hx⟩
  have bound := (card_le_card incl).trans (sparse W hw)
  change F.card ≤ (F.biUnion id).card - 2 at bound
  omega

end OMA.R_arxiv_2605_13567_R1_H1_R1
