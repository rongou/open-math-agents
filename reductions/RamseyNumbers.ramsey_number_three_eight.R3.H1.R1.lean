import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3
import Mathlib

/-!
# Degree-Split Reduction for the Singleton-Support Extension Problem in R(3,8)

Reduces `OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H1` (the `D.card = 1` 20-vertex extension
problem for `R(3,8) = 28`) to four independent hypotheses:

* `H1`: `IsGraphRamsey 23 3 7` (`R(3,7) ≤ 23`), which discharges all `B.card ≤ 3` cases via an
  explicit 23-vertex triangle-free bipartite-extension graph on `(Fin 20 \ B) ⊕ (Fin 7 \ D)`.
* `H2`, `H3`, `H4`: the three remaining cardinality cases `B.card = 4`, `B.card = 5`, `B.card = 6`
  (corresponding to 22-, 21-, and 20-vertex `(3,7)`-graphs).

Inside this file we prove unconditionally:
1. `B.card ≥ 7` is impossible without a Hall violation (`B.biUnion A ⊆ Fin 7 \ D` has card `≤ 6`).
2. For `B.card ≤ 3`, the bipartite-extension graph `G₀` on `Fin 20 ⊕ Fin 7` is triangle-free and
   contains `(20 - B.card) + 6 ≥ 23` vertices outside `B ⊕ D`; applying `H1` extracts an
   independent 7-set whose `Fin 20`-projection `J` is disjoint from `B` and satisfies
   `((J.biUnion A) ∪ D).card < J.card + 1`.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1

open SimpleGraph RamseyNumbers Finset
open scoped Classical

/-- The classical Ramsey upper bound `R(3, 7) ≤ 23`. -/
def H1 : Prop := IsGraphRamsey 23 3 7

/-- The `B.card = 4` case (22-vertex `(3,7)` extension). -/
def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    B.card = 4 → D.card = 1 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 1 ≤ (A i).card) →
    D.card + (∑ i, (A i).card) ≤ 49 →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card + 1))

/-- The `B.card = 5` case (21-vertex `(3,7)` extension). -/
def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    B.card = 5 → D.card = 1 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 1 ≤ (A i).card) →
    D.card + (∑ i, (A i).card) ≤ 49 →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card + 1))

/-- The `B.card = 6` case (20-vertex `(3,7)` extension). -/
def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    B.card = 6 → D.card = 1 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 1 ≤ (A i).card) →
    D.card + (∑ i, (A i).card) ≤ 49 →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card + 1))

section Proofs

private lemma large_B
    (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7))
    (hD : D.card = 1) (hBcl : Fᶜ.IsClique B)
    (hBD : ∀ i ∈ B, Disjoint (A i) D) (hB7 : 7 ≤ B.card) :
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card + 1)) := by
  have hsub : B.biUnion A ⊆ univ \ D := by
    intro y hy
    obtain ⟨i, hiB, hyi⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, Finset.disjoint_left.mp (hBD i hiB) hyi⟩
  have hcard : (B.biUnion A).card ≤ 6 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin, hD] at h1
    omega
  exact ⟨B, hBcl, Or.inl (by omega)⟩

private def extGraph (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) :
    SimpleGraph (Fin 20 ⊕ Fin 7) where
  Adj a b := match a, b with
    | Sum.inl u₁, Sum.inl u₂ => F.Adj u₁ u₂
    | Sum.inl u, Sum.inr y => y ∈ A u
    | Sum.inr y, Sum.inl u => y ∈ A u
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact F.symm.symm _ _ h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact F.loopless.irrefl _ h
    · exact h⟩

private lemma extGraph_cliqueFree_three
    (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (hF : F.CliqueFree 3) (hdisj : ∀ i j, F.Adj i j → Disjoint (A i) (A j)) :
    (extGraph F A).CliqueFree 3 := by
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT.2
  have hadj_ab : (extGraph F A).Adj a b := hT.1 (by simp) (by simp) hab
  have hadj_ac : (extGraph F A).Adj a c := hT.1 (by simp) (by simp) hac
  have hadj_bc : (extGraph F A).Adj b c := hT.1 (by simp) (by simp) hbc
  cases a with
  | inl u₁ =>
    cases b with
    | inl u₂ =>
      cases c with
      | inl u₃ =>
        have h12 : u₁ ≠ u₂ := fun h => hab (congrArg Sum.inl h)
        have h13 : u₁ ≠ u₃ := fun h => hac (congrArg Sum.inl h)
        have h23 : u₂ ≠ u₃ := fun h => hbc (congrArg Sum.inl h)
        apply hF {u₁, u₂, u₃}
        refine ⟨?_, Finset.card_eq_three.mpr ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩⟩
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hadj_ab
        · exact hadj_ac
        · exact F.symm.symm _ _ hadj_ab
        · exact absurd rfl hxy
        · exact hadj_bc
        · exact F.symm.symm _ _ hadj_ac
        · exact F.symm.symm _ _ hadj_bc
        · exact absurd rfl hxy
      | inr y =>
        exact Finset.disjoint_left.mp (hdisj u₁ u₂ hadj_ab) hadj_ac hadj_bc
    | inr y =>
      cases c with
      | inl u₃ =>
        exact Finset.disjoint_left.mp (hdisj u₁ u₃ hadj_ac) hadj_ab hadj_bc
      | inr z =>
        exact hadj_bc
  | inr y =>
    cases b with
    | inl u₂ =>
      cases c with
      | inl u₃ =>
        exact Finset.disjoint_left.mp (hdisj u₂ u₃ hadj_bc) hadj_ab hadj_ac
      | inr z =>
        exact hadj_ac
    | inr z =>
      exact hadj_ab

private lemma small_B
    (hR37 : IsGraphRamsey 23 3 7)
    (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7))
    (hD : D.card = 1) (hF : F.CliqueFree 3)
    (hdisj : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hB3 : B.card ≤ 3) :
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card + 1)) := by
  let W : Finset (Fin 20 ⊕ Fin 7) :=
    ((univ \ B).map Function.Embedding.inl) ∪ ((univ \ D).map Function.Embedding.inr)
  have hW_disj : Disjoint ((univ \ B).map Function.Embedding.inl)
      ((univ \ D).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₂
    exact (by cases h)
  have hW_card : 23 ≤ W.card := by
    rw [Finset.card_union_of_disjoint hW_disj, Finset.card_map, Finset.card_map,
      Finset.card_sdiff_of_subset (Finset.subset_univ B),
      Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hD]
    omega
  obtain ⟨emb, hemb⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 23) (s := W) (by simpa only [Fintype.card_fin] using hW_card)
  let G₀ := extGraph F A
  let G : SimpleGraph (Fin 23) := G₀.comap emb
  have e : G ↪g G₀ := SimpleGraph.Embedding.comap emb G₀
  have hG_cf : G.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap e.isContained (extGraph_cliqueFree_three F A hF hdisj)
  have hGc_not : ¬ Gᶜ.CliqueFree 7 := fun h => hR37 G ⟨hG_cf, h⟩
  have hex : ∃ S : Finset (Fin 23), Gᶜ.IsNClique 7 S := by
    by_contra hno
    apply hGc_not
    intro S hS
    exact hno ⟨S, hS⟩
  obtain ⟨S, hS⟩ := hex
  let S' : Finset (Fin 20 ⊕ Fin 7) := S.map emb
  have hS'_card : S'.card = 7 := (Finset.card_map emb).trans hS.2
  have hS'_sub : S' ⊆ W := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
    exact hemb ⟨k, rfl⟩
  have hS'_indep : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → ¬ G₀.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg emb h)
    have hadj : Gᶜ.Adj i j := hS.1 hi hj hij
    exact hadj.2
  let J : Finset (Fin 20) := univ.filter (fun u => Sum.inl u ∈ S')
  let Y : Finset (Fin 7) := univ.filter (fun y => Sum.inr y ∈ S')
  have hS'_eq : S' = (J.map Function.Embedding.inl) ∪ (Y.map Function.Embedding.inr) := by
    ext x
    cases x with
    | inl u =>
      simp [J, Y]
    | inr y =>
      simp [J, Y]
  have hJY_disj : Disjoint (J.map Function.Embedding.inl) (Y.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₂
    exact (by cases h)
  have hJY_card : J.card + Y.card = 7 := by
    have h := congrArg Finset.card hS'_eq
    rw [hS'_card, Finset.card_union_of_disjoint hJY_disj, Finset.card_map, Finset.card_map] at h
    omega
  have hJB : Disjoint J B := by
    rw [Finset.disjoint_left]
    intro u huJ huB
    have huW : Sum.inl u ∈ W := hS'_sub (Finset.mem_filter.mp huJ).2
    rcases Finset.mem_union.mp huW with h1 | h2
    · obtain ⟨u', hu', heq⟩ := Finset.mem_map.mp h1
      have : u' = u := Sum.inl.inj heq
      subst this
      exact (Finset.mem_sdiff.mp hu').2 huB
    · obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact (by cases heq)
  have hYD : Disjoint Y D := by
    rw [Finset.disjoint_left]
    intro y hyY hyD
    have hyW : Sum.inr y ∈ W := hS'_sub (Finset.mem_filter.mp hyY).2
    rcases Finset.mem_union.mp hyW with h1 | h2
    · obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h1
      exact (by cases heq)
    · obtain ⟨y', hy', heq⟩ := Finset.mem_map.mp h2
      have : y' = y := Sum.inr.inj heq
      subst this
      exact (Finset.mem_sdiff.mp hy').2 hyD
  have hJcl : Fᶜ.IsClique J := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 : Sum.inl u₁ ∈ S' := (Finset.mem_filter.mp hu₁).2
    have h2 : Sum.inl u₂ ∈ S' := (Finset.mem_filter.mp hu₂).2
    have hna : ¬ G₀.Adj (Sum.inl u₁) (Sum.inl u₂) :=
      hS'_indep _ h1 _ h2 (fun h => hne (Sum.inl.inj h))
    exact ⟨hne, hna⟩
  have hYA : Disjoint Y (J.biUnion A) := by
    rw [Finset.disjoint_left]
    intro y hyY hyA
    obtain ⟨u, huJ, hyu⟩ := Finset.mem_biUnion.mp hyA
    have h1 : Sum.inl u ∈ S' := (Finset.mem_filter.mp huJ).2
    have h2 : Sum.inr y ∈ S' := (Finset.mem_filter.mp hyY).2
    have hna : ¬ G₀.Adj (Sum.inl u) (Sum.inr y) :=
      hS'_indep _ h1 _ h2 (fun h => by cases h)
    exact hna hyu
  have hDisjAll : Disjoint ((J.biUnion A) ∪ D) Y :=
    Finset.disjoint_union_left.mpr ⟨hYA.symm, hYD.symm⟩
  have hle7 : ((J.biUnion A) ∪ D).card + Y.card ≤ 7 := by
    rw [← Finset.card_union_of_disjoint hDisjAll]
    calc
      (((J.biUnion A) ∪ D) ∪ Y).card ≤ (univ : Finset (Fin 7)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 7 := by simp
  exact ⟨J, hJcl, Or.inr ⟨hJB, by omega⟩⟩

end Proofs

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H1 := by
  intro h1 h2 h3 h4 F A B D hD hF hBcl hdisj hBD hA1 hsum
  by_cases hB3 : B.card ≤ 3
  · exact small_B h1 F A B D hD hF hdisj hB3
  · by_cases hB4 : B.card = 4
    · exact h2 F A B D hB4 hD hF hBcl hdisj hBD hA1 hsum
    · by_cases hB5 : B.card = 5
      · exact h3 F A B D hB5 hD hF hBcl hdisj hBD hA1 hsum
      · by_cases hB6 : B.card = 6
        · exact h4 F A B D hB6 hD hF hBcl hdisj hBD hA1 hsum
        · exact large_B F A B D hD hBcl hBD (by omega)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1
