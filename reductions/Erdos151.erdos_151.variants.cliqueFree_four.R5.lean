import FormalConjectures.ErdosProblems.«151»
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Finite

/-!
# Erdős 151, K₄-free variant

Reduce to the published coloring theorem for triangle-free 3-configurations
and the comparison for graphs with a critical core containing a vertex of
degree at least nine. Credits for the neighborhood comparison and the
triangle-coloring transfer go to the first accepted reduction. The
hyperforest argument adapts the existing Erdős 151 peeling notes.
-/

/-! The triangle hypergraph of a K₄-free graph is linear and has no Berge triangle. -/

open Finset SimpleGraph
open scoped Classical


namespace Erdos151Peeling

theorem mem_triangleEdges_iff :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {t : Finset (Sym2 (Fin n))},
    t ∈ triangleEdges G ↔ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        t = {s(a,b),s(a,c),s(b,c)} := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  have helper {n : ℕ} {G : SimpleGraph (Fin n)} {t : Finset (Sym2 (Fin n))} : t ∈ triangleEdges G ↔ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      t = {s(a,b),s(a,c),s(b,c)} :=
    mem_filter.trans (and_iff_right (mem_univ _))
  exact @helper

lemma triangleEdges_card :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {t}
      (ht : t ∈ triangleEdges G),
    t.card = 3 := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  have helper {n : ℕ} (G : SimpleGraph (Fin n)) {t}
    (ht : t ∈ triangleEdges G) : t.card = 3 := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := (mem_filter.mp ht).2
    have n₁ : s(x, y) ≠ s(x, z) := by
      rw [ne_eq, Sym2.eq_iff]
      exact fun h => h.elim (fun h => hyz.ne h.2) (fun h => hxz.ne h.1)
    have n₂ : s(x, y) ≠ s(y, z) := by
      rw [ne_eq, Sym2.eq_iff]
      exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
    have n₃ : s(x, z) ≠ s(y, z) := by
      rw [ne_eq, Sym2.eq_iff]
      exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
    rw [card_insert_of_notMem (by simp [n₁, n₂]), card_insert_of_notMem (by simp [n₃]),
      card_singleton]
  exact @helper

theorem reindex_at_edge :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      {t : Finset (Sym2 (Fin n))} (ht : t ∈ triangleEdges G)
      {a b : Fin n} (hab : s(a, b) ∈ t),
    ∃ c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        t = {s(a,b), s(a,c), s(b,c)} := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  have helper {n : ℕ} {G : SimpleGraph (Fin n)}
    {t : Finset (Sym2 (Fin n))} (ht : t ∈ triangleEdges G)
    {a b : Fin n} (hab : s(a, b) ∈ t) : ∃ c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      t = {s(a,b), s(a,c), s(b,c)} := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := (mem_filter.mp ht).2
    simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hab
    rcases hab with (⟨ha, hb⟩ | ⟨ha, hb⟩) |
      (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩)
    all_goals subst a; subst b
    · exact ⟨z, hxy, hxz, hyz, rfl⟩
    · refine ⟨z, hxy.symm, hyz, hxz, ?_⟩
      rw [Sym2.eq_swap (a := y) (b := x)]
      ext e
      simp only [mem_insert, mem_singleton]
      tauto
    · refine ⟨y, hxz, hxy, hyz.symm, ?_⟩
      rw [Sym2.eq_swap (a := z) (b := y)]
      ext e
      simp only [mem_insert, mem_singleton]
      tauto
    · refine ⟨y, hxz.symm, hyz.symm, hxy, ?_⟩
      rw [Sym2.eq_swap (a := z) (b := x), Sym2.eq_swap (a := z) (b := y)]
      ext e
      simp only [mem_insert, mem_singleton]
      tauto
    · refine ⟨x, hyz, hxy.symm, hxz.symm, ?_⟩
      rw [Sym2.eq_swap (a := y) (b := x), Sym2.eq_swap (a := z) (b := x)]
      ext e
      simp only [mem_insert, mem_singleton]
      tauto
    · refine ⟨x, hyz.symm, hxz.symm, hxy.symm, ?_⟩
      rw [Sym2.eq_swap (a := z) (b := y), Sym2.eq_swap (a := z) (b := x), Sym2.eq_swap (a := y) (b := x)]
      ext e
      simp only [mem_insert, mem_singleton]
      tauto
  exact @helper

private theorem endpoint_adj :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      {t : Finset (Sym2 (Fin n))} (ht : t ∈ triangleEdges G)
      {e f : Sym2 (Fin n)} (he : e ∈ t) (hf : f ∈ t)
      {a b : Fin n} (ha : a ∈ e) (hb : b ∈ f) (hne : a ≠ b),
    G.Adj a b := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  have helper {n : ℕ} {G : SimpleGraph (Fin n)}
    {t : Finset (Sym2 (Fin n))} (ht : t ∈ triangleEdges G)
    {e f : Sym2 (Fin n)} (he : e ∈ t) (hf : f ∈ t)
    {a b : Fin n} (ha : a ∈ e) (hb : b ∈ f) (hne : a ≠ b) : G.Adj a b := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := (mem_filter.mp ht).2
    have h1 : a = x ∨ a = y ∨ a = z := by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rw [Sym2.mem_iff] at ha <;> tauto
    have h2 : b = x ∨ b = y ∨ b = z := by
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hb <;> tauto
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | assumption | exact hxy.symm |
      exact hxz.symm | exact hyz.symm
  exact @helper

/-- Two different graph triangles cannot share two edges. -/
theorem triangle_edges_linear :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      {s t : Finset (Sym2 (Fin n))} (hs : s ∈ triangleEdges G) (ht : t ∈ triangleEdges G)
      (hst : s ≠ t) {e f : Sym2 (Fin n)} (heS : e ∈ s) (heT : e ∈ t)
      (hfS : f ∈ s) (hfT : f ∈ t),
    e = f := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  have helper {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Finset (Sym2 (Fin n))} (hs : s ∈ triangleEdges G) (ht : t ∈ triangleEdges G)
    (hst : s ≠ t) {e f : Sym2 (Fin n)} (heS : e ∈ s) (heT : e ∈ t)
    (hfS : f ∈ s) (hfT : f ∈ t) : e = f := by
    classical
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨c, hab, hac, hbc, rfl⟩ := reindex_at_edge hs heS
      obtain ⟨d, -, had, hbd, rfl⟩ := reindex_at_edge ht heT
      have hcd : c ≠ d := by
        intro h
        subst d
        exact hst rfl
      by_contra h
      simp only [mem_insert, mem_singleton] at hfS hfT
      rcases hfS.resolve_left (Ne.symm h) with rfl | rfl
      all_goals
        have heq := hfT.resolve_left (Ne.symm h)
        simp only [Sym2.eq_iff] at heq
        rcases heq with (⟨hu, hv⟩ | ⟨hu, hv⟩) | (⟨hu, hv⟩ | ⟨hu, hv⟩)
        all_goals first | exact hcd hv | exact hab.ne hu | exact hab.ne hu.symm |
          exact hac.ne hv.symm | exact hbc.ne hv.symm
  exact @helper

/-- A Berge triangle in the triangle hypergraph of a graph forces a K₄. -/
theorem triangle_edges_no_berge_three :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      (hG : G.CliqueFree 4) {s t u : Finset (Sym2 (Fin n))}
      (hs : s ∈ triangleEdges G) (ht : t ∈ triangleEdges G) (hu : u ∈ triangleEdges G)
      (hst : s ≠ t) {e f g : Sym2 (Fin n)}
      (heS : e ∈ s) (heT : e ∈ t) (hfS : f ∈ s) (hfU : f ∈ u)
      (hgT : g ∈ t) (hgU : g ∈ u) (hef : e ≠ f) (heg : e ≠ g),
    False := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  have helper {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) {s t u : Finset (Sym2 (Fin n))}
    (hs : s ∈ triangleEdges G) (ht : t ∈ triangleEdges G) (hu : u ∈ triangleEdges G)
    (hst : s ≠ t) {e f g : Sym2 (Fin n)}
    (heS : e ∈ s) (heT : e ∈ t) (hfS : f ∈ s) (hfU : f ∈ u)
    (hgT : g ∈ t) (hgU : g ∈ u) (hef : e ≠ f) (heg : e ≠ g) : False := by
    classical
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨c, hab, hac, hbc, rfl⟩ := reindex_at_edge hs heS
      obtain ⟨d, -, had, hbd, rfl⟩ := reindex_at_edge ht heT
      have hne : c ≠ d := by
        intro h
        subst d
        exact hst rfl
      have hcf : c ∈ f := by
        simp only [mem_insert, mem_singleton] at hfS
        rcases hfS.resolve_left (Ne.symm hef) with rfl | rfl <;> simp [Sym2.mem_iff]
      have hdg : d ∈ g := by
        simp only [mem_insert, mem_singleton] at hgT
        rcases hgT.resolve_left (Ne.symm heg) with rfl | rfl <;> simp [Sym2.mem_iff]
      have hcd := endpoint_adj hu hfU hgU hcf hdg hne
      refine hG {a,b,c,d} ⟨?_, by simp [hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hne]⟩
      intro i hi j hj hij
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
      all_goals first | exact (hij rfl).elim | assumption | exact hab.symm |
        exact hac.symm | exact hbc.symm | exact had.symm | exact hbd.symm | exact hcd.symm
  exact @helper

end Erdos151Peeling

/-! Worker 1's checked hyperforest and regular-core lemmas from 8 December. -/

open Finset
open scoped Classical

namespace Erdos151Slack

variable {E : Type} [DecidableEq E]

lemma support_mono :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ {label : E → E} {S T : Finset (Finset E)} (h : S ⊆ T),
    support label S ⊆ support label T := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  have helper {label : E → E} {S T : Finset (Finset E)} (h : S ⊆ T) : support label S ⊆ support label T := by
    intro x hx
    obtain ⟨u, hu, hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨u, h hu, hx⟩
  exact @helper

lemma support_union :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ (label : E → E) (S T : Finset (Finset E)),
    support label (S ∪ T) = support label S ∪ support label T := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  have helper (label : E → E) (S T : Finset (Finset E)) : support label (S ∪ T) = support label S ∪ support label T := by
    ext x
    simp only [support, mem_biUnion, mem_union]
    constructor
    · rintro ⟨u, hu | hu, hx⟩
      · exact Or.inl ⟨u, hu, hx⟩
      · exact Or.inr ⟨u, hu, hx⟩
    · rintro (⟨u, hu, hx⟩ | ⟨u, hu, hx⟩)
      · exact ⟨u, Or.inl hu, hx⟩
      · exact ⟨u, Or.inr hu, hx⟩
  exact @helper

lemma support_insert :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ (label : E → E) (t : Finset E) (S : Finset (Finset E)),
    support label (insert t S) = t.image label ∪ support label S := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  have helper (label : E → E) (t : Finset E) (S : Finset (Finset E)) : support label (insert t S) = t.image label ∪ support label S := by
    exact biUnion_insert
  exact @helper

lemma tight_union :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  ∀ {label : E → E} {U S T : Finset (Finset E)}
      (slack : Slack label U) (hS : S ⊆ U) (hT : T ⊆ U)
      (hs : (support label S).card = S.card + 1)
      (ht : (support label T).card = T.card + 1)
      {a : E} (haS : a ∈ support label S) (haT : a ∈ support label T),
    (support label (S ∪ T)).card = (S ∪ T).card + 1 := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  have helper {label : E → E} {U S T : Finset (Finset E)}
    (slack : Slack label U) (hS : S ⊆ U) (hT : T ⊆ U)
    (hs : (support label S).card = S.card + 1)
    (ht : (support label T).card = T.card + 1)
    {a : E} (haS : a ∈ support label S) (haT : a ∈ support label T) : (support label (S ∪ T)).card = (S ∪ T).card + 1 := by
    have hSnon : S.Nonempty := by
      obtain ⟨u, hu, _⟩ := mem_biUnion.mp haS
      exact ⟨u, hu⟩
    have hUnion := slack (S ∪ T) (union_subset hS hT) (hSnon.mono subset_union_left)
    have hInter : (S ∩ T).card + 1 ≤ (support label S ∩ support label T).card := by
      by_cases hn : (S ∩ T).Nonempty
      · have h₁ := slack (S ∩ T) (inter_subset_left.trans hS) hn
        have h₂ : (support label (S ∩ T)).card ≤ (support label S ∩ support label T).card :=
          card_le_card (subset_inter (support_mono inter_subset_left) (support_mono inter_subset_right))
        omega
      · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, zero_add]
        exact card_pos.mpr ⟨a, mem_inter.mpr ⟨haS, haT⟩⟩
    have h₁ := card_union_add_card_inter S T
    have h₂ := card_union_add_card_inter (support label S) (support label T)
    have heq : support label (S ∪ T) = support label S ∪ support label T :=
      support_union label S T
    rw [heq] at hUnion ⊢
    omega
  exact @helper

lemma tight_cannot_cover :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  ∀ {label : E → E} {U S : Finset (Finset E)} {t : Finset E}
      (ht : t ∉ U) (slack : Slack label (insert t U)) (hS : S ⊆ U)
      (hs : (support label S).card = S.card + 1),
    ¬ t.image label ⊆ support label S := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  have helper {label : E → E} {U S : Finset (Finset E)} {t : Finset E}
    (ht : t ∉ U) (slack : Slack label (insert t U)) (hS : S ⊆ U)
    (hs : (support label S).card = S.card + 1) : ¬ t.image label ⊆ support label S := by
    intro cover
    have hsub : insert t S ⊆ insert t U :=
      insert_subset_insert t hS
    have h := slack (insert t S) hsub ⟨t, mem_insert_self t S⟩
    have heq : support label (insert t S) = t.image label ∪ support label S :=
      support_insert label t S
    rw [card_insert_of_notMem (fun hm => ht (hS hm)), heq,
      union_eq_right.mpr cover, hs] at h
    exact (Nat.lt_irrefl _) h
  exact @helper

lemma find_pair :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  ∀ {label : E → E} {U : Finset (Finset E)} {t : Finset E}
      (ht : t ∉ U) (hsize : t.card = 3) (slack : Slack label (insert t U)),
    ∃ e ∈ t, ∃ f ∈ t, label e ≠ label f ∧
        ∀ S ⊆ U, (support label S).card = S.card + 1 →
          ¬ (label e ∈ support label S ∧ label f ∈ support label S) := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  have helper {label : E → E} {U : Finset (Finset E)} {t : Finset E}
    (ht : t ∉ U) (hsize : t.card = 3) (slack : Slack label (insert t U)) : ∃ e ∈ t, ∃ f ∈ t, label e ≠ label f ∧
      ∀ S ⊆ U, (support label S).card = S.card + 1 →
        ¬ (label e ∈ support label S ∧ label f ∈ support label S) := by
    have hslack : Slack label U := fun S hS => slack S (hS.trans (subset_insert _ _))
    have hinter : 1 < (t.image label).card := by
      have h := slack {t} (singleton_subset_iff.mpr (mem_insert_self t U))
        ⟨t, mem_singleton_self t⟩
      simpa [support] using h
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp hinter
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
    by_contra! bad
    obtain ⟨S, hS, hs, heS, hfS⟩ := bad e he f hf hab
    have hgap := tight_cannot_cover ht slack hS hs
    obtain ⟨z, hz, hzS⟩ : ∃ z ∈ t.image label, z ∉ support label S := by
      by_contra! hc
      exact hgap hc
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
    have heg : label e ≠ label g := fun eq => hzS (eq ▸ heS)
    have hfg : label f ≠ label g := fun eq => hzS (eq ▸ hfS)
    obtain ⟨T, hT, hcT, heT, hgT⟩ := bad e he g hg heg
    have hu := tight_union hslack hS hT hs hcT heS heT
    apply tight_cannot_cover ht slack (union_subset hS hT) hu
    have hef' : e ≠ f := fun h => hab (congrArg label h)
    have heg' : e ≠ g := fun h => heg (congrArg label h)
    have hfg' : f ≠ g := fun h => hfg (congrArg label h)
    have ht' : ({e, f, g} : Finset E) = t := by
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact he
        · exact hf
        · exact hg
      · rw [hsize, card_insert_of_notMem (by simp [hef', heg']),
          card_insert_of_notMem (by simp [hfg']), card_singleton]
    have heq : support label (S ∪ T) = support label S ∪ support label T :=
      support_union label S T
    change t.image label ⊆ support label (S ∪ T)
    rw [← ht', heq]
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_union_left _ heS
    · exact mem_union_left _ hfS
    · exact mem_union_right _ hgT
  exact @helper

lemma merge_support :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let merge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  ∀ (a b : E) (label : E → E) (S : Finset (Finset E)),
    support (merge a b ∘ label) S = (support label S).image (merge a b) := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let merge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  have helper (a b : E) (label : E → E) (S : Finset (Finset E)) : support (merge a b ∘ label) S = (support label S).image (merge a b) := by
    ext x
    simp only [support, mem_biUnion, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      exact ⟨label y, ⟨t, ht, y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, y, hy, rfl⟩, rfl⟩
      exact ⟨t, ht, y, hy, rfl⟩
  exact @helper

lemma card_merge_ge :
  let merge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  ∀ (a b : E) (X : Finset E),
    X.card ≤ (X.image (merge a b)).card + 1 := by
  let merge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  have helper (a b : E) (X : Finset E) : X.card ≤ (X.image (merge a b)).card + 1 := by
    have hs : X.erase b ⊆ X.image (merge a b) := by
      intro x hx
      obtain ⟨hxb, hx⟩ := mem_erase.mp hx
      exact mem_image.mpr ⟨x, hx, by simp [merge, hxb]⟩
    have hm := card_le_card hs
    by_cases hb : b ∈ X
    · have he := card_erase_add_one hb
      omega
    · rw [erase_eq_of_notMem hb] at hm
      omega
  exact @helper

lemma card_merge_eq :
  let merge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  ∀ {a b : E} {X : Finset E} (h : ¬ (a ∈ X ∧ b ∈ X)),
    (X.image (merge a b)).card = X.card := by
  let merge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  have helper {a b : E} {X : Finset E} (h : ¬ (a ∈ X ∧ b ∈ X)) : (X.image (merge a b)).card = X.card := by
    apply card_image_of_injOn
    intro u hu v hv huv
    change u ∈ X at hu
    change v ∈ X at hv
    by_cases hub : u = b <;> by_cases hvb : v = b
    · exact hub.trans hvb.symm
    · have hva : a = v := by simpa [merge, hub, hvb] using huv
      exact (h ⟨hva.symm ▸ hv, hub ▸ hu⟩).elim
    · have hua : u = a := by simpa [merge, hub, hvb] using huv
      exact (h ⟨hua ▸ hu, hvb ▸ hv⟩).elim
    · simpa [merge, hub, hvb] using huv
  exact @helper

theorem extend_coloring :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  let merge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  ∀ (U : Finset (Finset E)),
    ∀ D : Finset (Finset E), ∀ label : E → E, ∀ c : E → Bool,
      Slack label U → (∀ t ∈ U, t.card = 3) →
      (∀ t ∈ D, ∃ e ∈ t, ∃ f ∈ t, label e = label f ∧ c e ≠ c f) →
      ∃ c' : E → Bool, ∀ t ∈ D ∪ U, ∃ e ∈ t, ∃ f ∈ t, c' e ≠ c' f := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  let merge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  have helper (U : Finset (Finset E)) : ∀ D : Finset (Finset E), ∀ label : E → E, ∀ c : E → Bool,
    Slack label U → (∀ t ∈ U, t.card = 3) →
    (∀ t ∈ D, ∃ e ∈ t, ∃ f ∈ t, label e = label f ∧ c e ≠ c f) →
    ∃ c' : E → Bool, ∀ t ∈ D ∪ U, ∃ e ∈ t, ∃ f ∈ t, c' e ≠ c' f := by
    induction U using Finset.induction_on with
    | empty =>
      intro D label c _ _ done
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨e, he, f, hf, _, h⟩ := done t (by simpa using ht)
      exact ⟨e, he, f, hf, h⟩
    | @insert t U ht ih =>
      intro D label c slack size done
      obtain ⟨e, he, f, hf, hef, hpair⟩ :=
        find_pair ht (size t (mem_insert_self t U)) slack
      let newLabel := merge (label e) (label f) ∘ label
      let newColor (x : E) :=
        if label x = label f ∧ c e = c f then !c x else c x
      have newSlack : Slack newLabel U := by
        intro S hS hn
        have hold := slack S (hS.trans (subset_insert _ _)) hn
        change S.card < (support (merge (label e) (label f) ∘ label) S).card
        have heq : support (merge (label e) (label f) ∘ label) S =
            (support label S).image (merge (label e) (label f)) := merge_support (label e) (label f) label S
        rw [heq]
        by_cases heq : (support label S).card = S.card + 1
        · rw [card_merge_eq (hpair S hS heq)]
          exact hold
        · have hm : (support label S).card ≤
              ((support label S).image (merge (label e) (label f))).card + 1 :=
            card_merge_ge (label e) (label f) (support label S)
          omega
      have newDone (u : Finset E) (hu : u ∈ insert t D) :
          ∃ x ∈ u, ∃ y ∈ u, newLabel x = newLabel y ∧ newColor x ≠ newColor y := by
        rcases mem_insert.mp hu with rfl | hu
        · refine ⟨e, he, f, hf, ?_, ?_⟩
          · simp [newLabel, merge, hef]
          · simp only [newColor, hef, false_and, if_false, true_and]
            cases c e <;> cases c f <;> decide
        · obtain ⟨x, hx, y, hy, hxy, hcolor⟩ := done u hu
          refine ⟨x, hx, y, hy, by simp [newLabel, hxy], ?_⟩
          by_cases hflip : label y = label f ∧ c e = c f <;>
            simpa [newColor, hxy, hflip] using hcolor
      obtain ⟨c', hc'⟩ := ih (insert t D) newLabel newColor newSlack
        (fun u hu => size u (mem_insert_of_mem hu)) newDone
      refine ⟨c', fun u hu => hc' u ?_⟩
      simpa only [mem_union, mem_insert, or_left_comm, or_assoc, or_comm] using hu
  exact @helper

theorem color_slack :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  ∀ (A : Finset (Finset E)) (hsize : ∀ t ∈ A, t.card = 3)
      (hslack : Slack id A),
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  have helper (A : Finset (Finset E)) (hsize : ∀ t ∈ A, t.card = 3)
    (hslack : Slack id A) : ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f := by
    obtain ⟨c, hc⟩ := extend_coloring A ∅ id (fun _ => false) hslack hsize (by simp)
    exact ⟨c, by simpa using hc⟩
  exact @helper

/-- A coloring of a largest family with no more variables than clauses
extends across the rest of a family of three-element clauses. -/
theorem colorable_of_dense_core :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ {A D : Finset (Finset E)} (a : E)
      (size : ∀ t ∈ A, t.card = 3) (hDA : D ⊆ A)
      (hD : (support id D).card ≤ D.card)
      (largest : ∀ B ⊆ A, (support id B).card ≤ B.card → B.card ≤ D.card)
      (colored : Colorable D),
    Colorable A := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Slack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (support label S).card
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  have helper {A D : Finset (Finset E)} (a : E)
    (size : ∀ t ∈ A, t.card = 3) (hDA : D ⊆ A)
    (hD : (support id D).card ≤ D.card)
    (largest : ∀ B ⊆ A, (support id B).card ≤ B.card → B.card ≤ D.card)
    (colored : Colorable D) : Colorable A := by
    obtain ⟨c, hc⟩ := colored
    let label (x : E) := if x ∈ support id D then a else x
    have fixes (x) (hx : x ∉ support id D) : label x = x := by simp [label, hx]
    have hdone (t : Finset E) (ht : t ∈ D) :
        ∃ x ∈ t, ∃ y ∈ t, label x = label y ∧ c x ≠ c y := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hc t ht
      have hin (z) (hz : z ∈ t) : z ∈ support id D :=
        mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨z, hz, rfl⟩⟩
      exact ⟨x, hx, y, hy, by simp [label, hin x hx, hin y hy], hxy⟩
    have hslack : Slack label (A \ D) := by
      intro S hS hne
      by_contra! hbound
      have hdisj : Disjoint D S := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hS hy)).2 hx
      have hsum : (D ∪ S).card = D.card + S.card := card_union_of_disjoint hdisj
      have hsub : D ∪ S ⊆ A := union_subset hDA (hS.trans sdiff_subset)
      have hpos := card_pos.mpr hne
      have hmap : support id S \ support id D ⊆ support label S := by
        intro x hx
        obtain ⟨hin, hout⟩ := mem_sdiff.mp hx
        obtain ⟨t, ht, hx⟩ := mem_biUnion.mp hin
        obtain ⟨y, hy, hxy⟩ := mem_image.mp hx
        change y = x at hxy
        subst x
        exact mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨y, hy, fixes y hout⟩⟩
      have hunion := card_sdiff_add_card (support id S) (support id D)
      have hmap' := card_le_card hmap
      have hdense : (support id (D ∪ S)).card ≤ (D ∪ S).card := by
        have heq : support id (D ∪ S) = support id D ∪ support id S :=
          support_union id D S
        rw [heq, union_comm (support id D), ← hunion, hsum]
        omega
      have hmax := largest (D ∪ S) hsub hdense
      omega
    obtain ⟨c', hc'⟩ := extend_coloring (A \ D) D label c hslack
      (fun t ht => size t (mem_sdiff.mp ht).1) hdone
    exact ⟨c', by simpa only [union_sdiff_of_subset hDA] using hc'⟩
  exact @helper

theorem exists_minimal_dense_obstruction :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ (A : Finset (Finset E))
      (size : ∀ t ∈ A, t.card = 3) (uncolored : ¬ Colorable A),
    ∃ D ⊆ A, D.Nonempty ∧ ¬ Colorable D ∧ (support id D).card ≤ D.card ∧
        ∀ B ⊂ D, Colorable B := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  have helper (A : Finset (Finset E))
    (size : ∀ t ∈ A, t.card = 3) (uncolored : ¬ Colorable A) : ∃ D ⊆ A, D.Nonempty ∧ ¬ Colorable D ∧ (support id D).card ≤ D.card ∧
      ∀ B ⊂ D, Colorable B := by
    classical
    let bad := A.powerset.filter (fun B => ¬ Colorable B)
    have hA : A ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, uncolored⟩
    obtain ⟨D, hD, hmin⟩ := exists_min_image bad Finset.card ⟨A, hA⟩
    obtain ⟨hDA, hDun⟩ := mem_filter.mp hD
    have hDA := mem_powerset.mp hDA
    have hDne : D.Nonempty := by
      by_contra! emp
      exact hDun ⟨fun _ => false, by simp [emp]⟩
    have minimal (B : Finset (Finset E)) (hB : B ⊂ D) : Colorable B := by
      by_contra hc
      have hel : B ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (hB.subset.trans hDA), hc⟩
      exact ((card_lt_card hB).not_ge (hmin B hel))
    let dense := D.powerset.filter fun B => (support id B).card ≤ B.card
    have hempty : ∅ ∈ dense := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset D), by simp [support]⟩
    obtain ⟨C, hC, hmax⟩ := exists_max_image dense Finset.card ⟨∅, hempty⟩
    obtain ⟨hCD, hCdense⟩ := mem_filter.mp hC
    have hCD := mem_powerset.mp hCD
    have hEq : C = D := by
      by_contra hne
      have hproper : C ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hCD, hne⟩
      obtain ⟨t, ht⟩ := hDne
      have htcard := size t (hDA ht)
      obtain ⟨a, _⟩ := card_pos.mp (by omega : 0 < t.card)
      apply hDun
      exact colorable_of_dense_core a (fun t ht => size t (hDA ht)) hCD hCdense
        (fun B hBD hBd => hmax B (mem_filter.mpr ⟨mem_powerset.mpr hBD, hBd⟩))
        (minimal C hproper)
    exact ⟨D, hDA, hDne, hDun, hEq ▸ hCdense, minimal⟩
  exact @helper

lemma member_support_id :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ {D : Finset (Finset E)} {t : Finset E} (ht : t ∈ D),
    t ⊆ support id D := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  have helper {D : Finset (Finset E)} {t : Finset E} (ht : t ∈ D) : t ⊆ support id D := by
    intro x hx
    exact mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨x, hx, rfl⟩⟩
  exact @helper

theorem regular_of_dense_and_cap_three :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ {D : Finset (Finset E)}
      (size : ∀ t ∈ D, t.card = 3) (dense : (support id D).card ≤ D.card)
      (cap : ∀ e, (D.filter fun t => e ∈ t).card ≤ 3),
    ∀ e ∈ support id D, (D.filter fun t => e ∈ t).card = 3 := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  have helper {D : Finset (Finset E)}
    (size : ∀ t ∈ D, t.card = 3) (dense : (support id D).card ≤ D.card)
    (cap : ∀ e, (D.filter fun t => e ∈ t).card ≤ 3) : ∀ e ∈ support id D, (D.filter fun t => e ∈ t).card = 3 := by
    let S := support id D
    let deg (e : E) := (D.filter fun t => e ∈ t).card
    have hsum : (∑ e ∈ S, deg e) = 3 * D.card := by
      calc
        (∑ e ∈ S, deg e) = ∑ e ∈ S, ∑ t ∈ D, if e ∈ t then 1 else 0 := by
          apply sum_congr rfl
          intro e _
          exact (sum_boole (R := ℕ) (fun t => e ∈ t) D).symm
        _ = ∑ t ∈ D, ∑ e ∈ S, if e ∈ t then 1 else 0 := sum_comm
        _ = ∑ t ∈ D, 3 := by
          apply sum_congr rfl
          intro t ht
          rw [← card_eq_sum_ite (member_support_id ht), size t ht]
        _ = 3 * D.card := by simp [Nat.mul_comm]
    intro e he
    by_contra hne
    have hlt : deg e < 3 := lt_of_le_of_ne (cap e) hne
    have hstrict : (∑ e ∈ S, deg e) < ∑ _e ∈ S, 3 :=
      sum_lt_sum (fun x _ => cap x) ⟨e, he, hlt⟩
    have hc : (∑ _e ∈ S, 3) = 3 * S.card := by simp [Nat.mul_comm]
    rw [hsum, hc] at hstrict
    change S.card ≤ D.card at dense
    omega
  exact @helper

end Erdos151Slack

/-! The three-page reduction using Choi–Kwon–Park's configuration-coloring theorem. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Peeling

/- Choi–Kwon–Park, Corollary 6.2, in this finite-family representation. -/
/-- A three-page graph's triangles are two-colorable from the published blocking-set theorem. -/
theorem colorable_of_cap_three :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let BlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ support id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      Colorable D
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (hblocking : BlockingSetForTriangleFreeConfigurations (Sym2 (Fin n)))
      (cap : ∀ e, ((triangleEdges G).filter fun t => e ∈ t).card ≤ 3),
    Colorable (triangleEdges G) := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let BlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ support id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      Colorable D
  have helper {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hblocking : BlockingSetForTriangleFreeConfigurations (Sym2 (Fin n)))
    (cap : ∀ e, ((triangleEdges G).filter fun t => e ∈ t).card ≤ 3) : Colorable (triangleEdges G) := by
    by_contra uncolored
    obtain ⟨D, hDG, hne, hno, hd, _⟩ := Erdos151Slack.exists_minimal_dense_obstruction
      (triangleEdges G) (fun _ ht => triangleEdges_card G ht) uncolored
    have htri {t : Finset (Sym2 (Fin n))} (ht : t ∈ D) := triangleEdges_card G (hDG ht)
    have hcap (e : Sym2 (Fin n)) : (D.filter fun t => e ∈ t).card ≤ 3 :=
      (card_le_card (filter_subset_filter _ hDG)).trans (cap e)
    have hreg := Erdos151Slack.regular_of_dense_and_cap_three (fun _ h => htri h) hd hcap
    apply hno (hblocking D hne (fun _ ht => htri ht) hreg ?_ ?_)
    · intro x hx y hy hxy e heX heY f hfX hfY
      exact triangle_edges_linear (hDG hx) (hDG hy) hxy heX heY hfX hfY
    · intro x hx y hy z hz hxy _ _ e heX heY f hfX hfZ g hgY hgZ hef heg _
      exact triangle_edges_no_berge_three hG (hDG hx) (hDG hy) (hDG hz) hxy
        heX heY hfX hfZ hgY hgZ hef heg
  exact @helper

end Erdos151Peeling

/-! Eight-vertex triangle-free links whose edge signs can obstruct an extension. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151DegreeEight

theorem extension_of_near :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} {L : SimpleGraph V}
      (h : NearBipartite L) (c : V → V → Bool) (hc : ∀ x y, c x y = c y x),
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have helper {V : Type} {L : SimpleGraph V}
    (h : NearBipartite L) (c : V → V → Bool) (hc : ∀ x y, c x y = c y x) : ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
    obtain ⟨side,a,b,hs⟩ := h
    let d (x : V) := if side x = side a then !(c a b) else c a b
    refine ⟨d, ?_⟩
    intro x y hxy ⟨hx,hy⟩
    have hinj (i j r k : Bool) :
        (if i = r then !k else k) = (if j = r then !k else k) → i = j := by
      cases i <;> cases j <;> cases r <;> cases k <;> decide
    have he := hinj (side x) (side y) (side a) (c a b) (hx.trans hy.symm)
    have flip (k : Bool) : (!k) ≠ k := by cases k <;> decide
    rcases hs x y hxy he with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
    · rw [show d x = !(c a b) by simp [d,hxa],hxa,hyb] at hx
      exact flip _ hx
    · rw [show d y = !(c a b) by simp [d,hya],hxb,hya,hc b a] at hy
      exact flip _ hy
  exact @helper

theorem triangle_false {V : Type} {L : SimpleGraph V} (hL : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hbc : L.Adj b c) (hac : L.Adj a c) : False := by
  classical
  exact hL {a,b,c} (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)

section Finite

variable {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj]

private theorem same_side_in_complement (hL : L.CliqueFree 3) (v : V) {x y : V}
    (hxy : L.Adj x y) (hs : L.Adj v x ↔ L.Adj v y) :
    x ∈ (insert v (L.neighborFinset v))ᶜ ∧ y ∈ (insert v (L.neighborFinset v))ᶜ := by
  classical
  have hnx : ¬ L.Adj v x := fun h => triangle_false hL h hxy (hs.mp h)
  have hny : ¬ L.Adj v y := fun h => hnx (hs.mpr h)
  have hxv : x ≠ v := fun h => hny (h ▸ hxy)
  have hyv : y ≠ v := fun h => hnx (h ▸ hxy.symm)
  simpa only [mem_compl, mem_insert, mem_neighborFinset, not_or] using
    And.intro (And.intro hxv hnx) (And.intro hyv hny)

private theorem near_of_single_complement_edge :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hL : L.CliqueFree 3) (v a b : V)
      (h : ∀ x ∈ (insert v (L.neighborFinset v))ᶜ,
             ∀ y ∈ (insert v (L.neighborFinset v))ᶜ, L.Adj x y →
              (x = a ∧ y = b) ∨ (x = b ∧ y = a)),
    NearBipartite L := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have helper (hL : L.CliqueFree 3) (v a b : V)
    (h : ∀ x ∈ (insert v (L.neighborFinset v))ᶜ,
           ∀ y ∈ (insert v (L.neighborFinset v))ᶜ, L.Adj x y →
            (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : NearBipartite L := by
    classical
    refine ⟨fun x => decide (L.Adj v x), a, b, ?_⟩
    intro x y hxy hs
    have he : L.Adj v x ↔ L.Adj v y := by simpa using congrArg (fun q : Bool => q = true) hs
    obtain ⟨hx,hy⟩ := same_side_in_complement L hL v hxy he
    exact h x hx y hy hxy
  exact @helper

theorem near_of_two_nonneighbors :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hL : L.CliqueFree 3) (v : V)
      (hB : ((insert v (L.neighborFinset v))ᶜ : Finset V).card ≤ 2),
    NearBipartite L := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have helper (hL : L.CliqueFree 3) (v : V)
    (hB : ((insert v (L.neighborFinset v))ᶜ : Finset V).card ≤ 2) : NearBipartite L := by
    classical
    let B := (insert v (L.neighborFinset v))ᶜ
    change B.card ≤ 2 at hB
    by_cases edge : ∃ a ∈ B, ∃ b ∈ B, L.Adj a b
    · obtain ⟨a,ha,b,hb,hab⟩ := edge
      have eq : ({a,b} : Finset V) = B := by
        apply eq_of_subset_of_card_le
        · simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha,hb⟩
        · simpa [hab.ne] using hB
      apply near_of_single_complement_edge L hL v a b
      intro x hx y hy hxy
      change x ∈ B at hx
      change y ∈ B at hy
      rw [← eq] at hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      all_goals first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exact (L.irrefl hxy).elim
    · apply near_of_single_complement_edge L hL v v v
      exact fun x hx y hy hxy => (edge ⟨x,hx,y,hy,hxy⟩).elim
  exact @helper

private theorem max_degree_four :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hV : Fintype.card V = 8)
      (hL : L.CliqueFree 3) (hbad : ¬ NearBipartite L) (v : V),
    L.degree v ≤ 4 := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have helper (hV : Fintype.card V = 8)
    (hL : L.CliqueFree 3) (hbad : ¬ NearBipartite L) (v : V) : L.degree v ≤ 4 := by
    classical
    by_contra! deg
    apply hbad (near_of_two_nonneighbors L hL v ?_)
    rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree,hV]
    omega
  exact @helper

theorem complement_path :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hL : L.CliqueFree 3) (hbad : ¬ NearBipartite L)
      (v : V) (hB : ((insert v (L.neighborFinset v))ᶜ : Finset V).card = 3),
    ∃ b c d : V, (insert v (L.neighborFinset v))ᶜ = ({b,c,d} : Finset V) ∧
        L.Adj b c ∧ L.Adj c d ∧ b ≠ d := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have helper (hL : L.CliqueFree 3) (hbad : ¬ NearBipartite L)
    (v : V) (hB : ((insert v (L.neighborFinset v))ᶜ : Finset V).card = 3) : ∃ b c d : V, (insert v (L.neighborFinset v))ᶜ = ({b,c,d} : Finset V) ∧
      L.Adj b c ∧ L.Adj c d ∧ b ≠ d := by
    classical
    let B := (insert v (L.neighborFinset v))ᶜ
    have hasEdge : ∃ a ∈ B, ∃ b ∈ B, L.Adj a b := by
      by_contra! h
      exact hbad (near_of_single_complement_edge L hL v v v (fun x hx y hy hadj =>
        (h x hx y hy hadj).elim))
    obtain ⟨u,hu,w,hw,huw⟩ := hasEdge
    have eqsize : ((B.erase u).erase w).card = 1 := by
      have hu' : (B.erase u).card + 1 = B.card := card_erase_add_one hu
      have hw' : ((B.erase u).erase w).card + 1 = (B.erase u).card :=
        card_erase_add_one (mem_erase.mpr ⟨huw.ne.symm,hw⟩)
      change B.card = 3 at hB
      omega
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((B.erase u).erase w).card by simp [eqsize])
    have hzw := ne_of_mem_erase hz
    have hzu := ne_of_mem_erase (mem_of_mem_erase hz)
    have hzB := mem_of_mem_erase (mem_of_mem_erase hz)
    have eq : B = {u,w,z} := by
      symm
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hu,hw,hzB⟩
      · change B.card = 3 at hB
        simpa [huw.ne,hzw.symm,hzu.symm] using hB.le
    by_cases huz : L.Adj u z
    · refine ⟨w,u,z,?_,huw.symm,huz,hzw.symm⟩
      change B = _
      rw [eq]
      ext x
      simp only [mem_insert,mem_singleton]
      tauto
    by_cases hwz : L.Adj w z
    · exact ⟨u,w,z,eq,huw,hwz,hzu.symm⟩
    exfalso
    apply hbad
    apply near_of_single_complement_edge L hL v u w
    intro a ha b hb hab
    change a ∈ B at ha
    change b ∈ B at hb
    rw [eq] at ha hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact Or.inl ⟨rfl,rfl⟩
      | exact Or.inr ⟨rfl,rfl⟩
      | exact (L.irrefl hab).elim
      | exact (huz hab).elim
      | exact (huz hab.symm).elim
      | exact (hwz hab).elim
      | exact (hwz hab.symm).elim
  exact @helper

theorem near_of_small_path_center :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hL : L.CliqueFree 3) (v b c d : V)
      (eqB : (insert v (L.neighborFinset v))ᶜ = ({b,c,d} : Finset V))
      (hbc : L.Adj b c) (hcd : L.Adj c d)
      (hp : ((L.neighborFinset v).filter (L.Adj c)).card ≤ 1),
    NearBipartite L := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have helper (hL : L.CliqueFree 3) (v b c d : V)
    (eqB : (insert v (L.neighborFinset v))ᶜ = ({b,c,d} : Finset V))
    (hbc : L.Adj b c) (hcd : L.Adj c d)
    (hp : ((L.neighborFinset v).filter (L.Adj c)).card ≤ 1) : NearBipartite L := by
    classical
    let A := L.neighborFinset v
    let B := (insert v A)ᶜ
    change B = {b,c,d} at eqB
    have bB : b ∈ B := by rw [eqB]; simp
    have cB : c ∈ B := by rw [eqB]; simp
    have dB : d ∈ B := by rw [eqB]; simp
    have not_v_of_B (x : V) (hx : x ∈ B) : x ≠ v ∧ x ∉ A := by
      have h' := mem_compl.mp hx
      exact ⟨fun e => h' (mem_insert.mpr (Or.inl e)), fun h => h' (mem_insert_of_mem h)⟩
    have bv := (not_v_of_B _ bB).1
    have cv := (not_v_of_B _ cB).1
    have dv := (not_v_of_B _ dB).1
    have bA := (not_v_of_B _ bB).2
    have cA := (not_v_of_B _ cB).2
    have dA := (not_v_of_B _ dB).2
    have no_bd : ¬ L.Adj b d := triangle_false hL hbc hcd
    have no_vb : ¬ L.Adj v b := fun h => bA (L.mem_neighborFinset _ _ |>.mpr h)
    have no_vc : ¬ L.Adj v c := fun h => cA (L.mem_neighborFinset _ _ |>.mpr h)
    have no_vd : ¬ L.Adj v d := fun h => dA (L.mem_neighborFinset _ _ |>.mpr h)
    have no_AA {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ L.Adj x y :=
      fun h => triangle_false hL ((L.mem_neighborFinset _ _).mp hx) h ((L.mem_neighborFinset _ _).mp hy)
    have split (x : V) : x = v ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ A := by
      by_cases hx : x ∈ B
      · rw [eqB] at hx
        simp only [mem_insert,mem_singleton] at hx
        tauto
      · have hmem : x ∈ insert v A :=
          not_not.mp (fun h => hx (mem_compl.mpr h))
        exact (mem_insert.mp hmem).elim Or.inl
          (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))
    let P := A.filter (L.Adj c)
    change P.card ≤ 1 at hp
    have existsPoint : ∃ a, ∀ x ∈ P, x = a := by
      by_cases hn : P.Nonempty
      · obtain ⟨a,ha⟩ := hn
        exact ⟨a,fun x hx => card_le_one.mp hp x hx a ha⟩
      · exact ⟨v,fun x hx => (hn ⟨x,hx⟩).elim⟩
    obtain ⟨a,ha⟩ := existsPoint
    refine ⟨fun x => decide (x = c ∨ x ∈ A), c,a, ?_⟩
    intro x y hxy hs
    have he : (x = c ∨ x ∈ A) ↔ (y = c ∨ y ∈ A) := by
      simpa using congrArg (fun q : Bool => q = true) hs
    by_cases hx : x = c ∨ x ∈ A
    · have hy := he.mp hx
      rcases hx with ex | hx
      · subst x
        rcases hy with ey | hy
        · subst y
          exact (L.irrefl hxy).elim
        · exact Or.inl ⟨rfl,ha _ (mem_filter.mpr ⟨hy,hxy⟩)⟩
      · rcases hy with ey | hy
        · subst y
          exact Or.inr ⟨ha _ (mem_filter.mpr ⟨hx,hxy.symm⟩), rfl⟩
        · exact (no_AA hx hy hxy).elim
    · have hy : ¬ (y = c ∨ y ∈ A) := fun p => hx (he.mpr p)
      have outside (z : V) (hz : ¬ (z = c ∨ z ∈ A)) :
          z = v ∨ z = b ∨ z = d := by
        rcases split z with ev | eb | ec | ed | ea
        · exact Or.inl ev
        · exact Or.inr (Or.inl eb)
        · exact (hz (Or.inl ec)).elim
        · exact Or.inr (Or.inr ed)
        · exact (hz (Or.inr ea)).elim
      have x' := outside x hx
      have y' := outside y hy
      rcases x' with rfl | rfl | rfl <;> rcases y' with rfl | rfl | rfl
      all_goals first
        | exact (L.irrefl hxy).elim
        | exact (no_vb hxy).elim
        | exact (no_vb hxy.symm).elim
        | exact (no_vd hxy).elim
        | exact (no_vd hxy.symm).elim
        | exact (no_bd hxy).elim
        | exact (no_bd hxy.symm).elim
  exact @helper

/-- At equality either every point has degree three, or the two degree-two
points each have precisely the two degree-four points as their neighbors. -/
private theorem profile_of_pointwise_bound (limit : V → ℕ)
    (hlim : ∀ x, L.degree x ≤ limit x) (htot : ∑ x, limit x = 24) :
    L.edgeFinset.card ≤ 12 ∧
      (L.edgeFinset.card = 12 → ∀ x, L.degree x = limit x) := by
  have hdegree := L.sum_degrees_eq_twice_card_edges
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun x _ => hlim x)
  rw [htot,hdegree] at hsum
  refine ⟨by omega, fun e x => le_antisymm (hlim x) ?_⟩
  by_contra! less
  have hstrict := sum_lt_sum (s := (univ : Finset V)) (fun z _ => hlim z) ⟨x,mem_univ _,less⟩
  rw [htot,hdegree,e] at hstrict
  omega

set_option maxHeartbeats 1400000 in
theorem link_profile :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  ∀ (hV : Fintype.card V = 8) (hL : L.CliqueFree 3)
      (hbad : ¬ NearBipartite L),
    L.edgeFinset.card ≤ 12 ∧ (L.edgeFinset.card = 12 → EqualityProfile L) := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  have helper (hV : Fintype.card V = 8) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) : L.edgeFinset.card ≤ 12 ∧ (L.edgeFinset.card = 12 → EqualityProfile L) := by
    classical
    have high := max_degree_four L hV hL hbad
    by_cases h4 : ∃ v, L.degree v = 4
    · obtain ⟨v,hv⟩ := h4
      let A := L.neighborFinset v
      let B := (insert v A)ᶜ
      have hA : A.card = 4 := (L.card_neighborFinset_eq_degree v).trans hv
      have vA : v ∉ A := L.notMem_neighborFinset_self v
      have hB : B.card = 3 := by rw [card_compl, card_insert_of_notMem vA, hA, hV]
      obtain ⟨b,c,d,eqB,hbc,hcd,hbd⟩ := complement_path L hL hbad v hB
      change B = {b,c,d} at eqB
      have bB : b ∈ B := by rw [eqB]; simp
      have cB : c ∈ B := by rw [eqB]; simp
      have dB : d ∈ B := by rw [eqB]; simp
      have not_v_of_B (x : V) (hx : x ∈ B) : x ≠ v ∧ x ∉ A := by
        have h' := mem_compl.mp hx
        exact ⟨fun e => h' (mem_insert.mpr (Or.inl e)), fun h => h' (mem_insert_of_mem h)⟩
      have bv := (not_v_of_B _ bB).1
      have cv := (not_v_of_B _ cB).1
      have dv := (not_v_of_B _ dB).1
      have bA := (not_v_of_B _ bB).2
      have cA := (not_v_of_B _ cB).2
      have dA := (not_v_of_B _ dB).2
      have no_bd : ¬ L.Adj b d := triangle_false hL hbc hcd
      have no_vb : ¬ L.Adj v b := fun h => bA (L.mem_neighborFinset _ _ |>.mpr h)
      have no_vc : ¬ L.Adj v c := fun h => cA (L.mem_neighborFinset _ _ |>.mpr h)
      have no_vd : ¬ L.Adj v d := fun h => dA (L.mem_neighborFinset _ _ |>.mpr h)
      have no_AA {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ L.Adj x y :=
        fun h => triangle_false hL ((L.mem_neighborFinset _ _).mp hx) h ((L.mem_neighborFinset _ _).mp hy)
      have split (x : V) : x = v ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ A := by
        by_cases hx : x ∈ B
        · rw [eqB] at hx
          simp only [mem_insert,mem_singleton] at hx
          tauto
        · have hmem : x ∈ insert v A :=
            not_not.mp (fun h => hx (mem_compl.mpr h))
          exact (mem_insert.mp hmem).elim Or.inl
            (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))
      let P := A.filter (L.Adj c)
      let Q := A \ P
      have hPsub : P ⊆ A := filter_subset _ _
      have pLower : 2 ≤ P.card := by
        by_contra! h
        have small : P.card ≤ 1 := by omega
        exact hbad (near_of_small_path_center L hL v b c d eqB hbc hcd small)
      have cNeighbors : L.neighborFinset c = insert b (insert d P) := by
        ext x
        constructor
        · intro hx
          have h := (L.mem_neighborFinset _ _).mp hx
          rcases split x with rfl | rfl | rfl | rfl | hx
          · exact (no_vc h.symm).elim
          · simp
          · exact (L.irrefl h).elim
          · simp
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hx,h⟩))
        · intro hx
          rcases mem_insert.mp hx with rfl | hx
          · exact (L.mem_neighborFinset _ _).mpr hbc.symm
          rcases mem_insert.mp hx with rfl | hx
          · exact (L.mem_neighborFinset _ _).mpr hcd
          · exact (L.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
      have dc : L.degree c = P.card + 2 := by
        rw [← L.card_neighborFinset_eq_degree, cNeighbors,
          card_insert_of_notMem (by simp [hbd,show b ∉ P from fun h => bA (hPsub h)]),
          card_insert_of_notMem (fun h => dA (hPsub h))]
      have hc4 : L.degree c = 4 := by have := high c; omega
      have hP : P.card = 2 := by omega
      have hQ : Q.card = 2 := by
        change (A \ P).card = 2
        rw [card_sdiff_of_subset hPsub,hA,hP]
      let H : Finset V := {v,c}
      have hH : H.card = 2 := by simp [H,cv.symm]
      have hdis : Disjoint H P := by
        apply Finset.disjoint_left.mpr
        intro x hx hp
        simp only [H,mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact vA (hPsub hp)
        · exact cA (hPsub hp)
      have lowNeighbors (a : V) (ha : a ∈ P) : L.neighborFinset a = H := by
        have haA := hPsub ha
        have hca := (mem_filter.mp ha).2
        have hva := (L.mem_neighborFinset _ _).mp haA
        ext x
        simp only [mem_neighborFinset,H,mem_insert,mem_singleton]
        constructor
        · intro hax
          rcases split x with rfl | rfl | rfl | rfl | hx
          · exact Or.inl rfl
          · exact (triangle_false hL hbc hca hax.symm).elim
          · exact Or.inr rfl
          · exact (triangle_false hL hcd hax.symm hca).elim
          · exact (no_AA haA hx hax).elim
        · rintro (rfl | rfl)
          · exact hva.symm
          · exact hca.symm
      have degree_le_three_of_Q (x : V) (hx : x ∈ A) (hxP : x ∉ P) : L.degree x ≤ 3 := by
        have hn : ¬ L.Adj x c := fun h => hxP (mem_filter.mpr ⟨hx,h.symm⟩)
        have sub : L.neighborFinset x ⊆ {v,b,d} := by
          intro y hy
          have hxy := (L.mem_neighborFinset _ _).mp hy
          rcases split y with rfl | rfl | rfl | rfl | hy
          · simp
          · simp
          · exact (hn hxy).elim
          · simp
          · exact (no_AA hx hy hxy).elim
        have h := card_le_card sub
        rwa [L.card_neighborFinset_eq_degree,show ({v,b,d} : Finset V).card = 3 by
          simp [bv.symm,dv.symm,hbd]] at h
      have leaf_degree (x : V) (hx : x = b ∨ x = d) : L.degree x ≤ 3 := by
        have hxc : L.Adj x c := hx.elim (fun e => e.symm ▸ hbc) (fun e => e.symm ▸ hcd.symm)
        have sub : L.neighborFinset x ⊆ insert c Q := by
          intro y hy
          have hxy := (L.mem_neighborFinset _ _).mp hy
          rcases split y with rfl | rfl | rfl | rfl | hy
          · exact (hx.elim (fun e => no_vb (e ▸ hxy.symm)) (fun e => no_vd (e ▸ hxy.symm))).elim
          · exact (hx.elim (fun e => L.irrefl (e ▸ hxy)) (fun e => no_bd (e ▸ hxy).symm)).elim
          · exact mem_insert_self _ _
          · exact (hx.elim (fun e => no_bd (e ▸ hxy)) (fun e => L.irrefl (e ▸ hxy))).elim
          · apply mem_insert_of_mem
            exact mem_sdiff.mpr ⟨hy,fun hp => triangle_false hL hxc (mem_filter.mp hp).2 hxy⟩
        have h := card_le_card sub
        rwa [L.card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => cA (mem_sdiff.mp h).1),hQ] at h
      let limit (x : V) : ℕ := if x ∈ H then 4 else if x ∈ P then 2 else 3
      have bound (x : V) : L.degree x ≤ limit x := by
        by_cases hH' : x ∈ H
        · simpa [limit,hH'] using high x
        by_cases hP' : x ∈ P
        · have hd : L.degree x = 2 := by rw [← L.card_neighborFinset_eq_degree,lowNeighbors _ hP',hH]
          simp [limit,hH',hP',hd]
        have hnot : ¬ (x = v ∨ x = c) := by simpa [H] using hH'
        have hc : x = b ∨ x = d ∨ x ∈ A := by
          rcases split x with ev | eb | ec | ed | ea
          · exact (hnot (Or.inl ev)).elim
          · exact Or.inl eb
          · exact (hnot (Or.inr ec)).elim
          · exact Or.inr (Or.inl ed)
          · exact Or.inr (Or.inr ea)
        have hd : L.degree x ≤ 3 := hc.elim (fun e => leaf_degree _ (Or.inl e))
          (fun hc => hc.elim (fun e => leaf_degree _ (Or.inr e)) (fun hm => degree_le_three_of_Q _ hm hP'))
        simpa [limit,hH',hP'] using hd
      have total : ∑ x, limit x = 24 := by
        have he (x : V) : limit x + (if x ∈ P then 1 else 0) = 3 + (if x ∈ H then 1 else 0) := by
          by_cases hh : x ∈ H
          · have hn : x ∉ P := fun hp => Finset.disjoint_left.mp hdis hh hp
            simp [limit,hh,hn]
          · by_cases hp : x ∈ P <;> simp [limit,hh,hp]
        have s := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => he x)
        rw [sum_add_distrib,sum_add_distrib] at s
        simp only [sum_const,card_univ,hV,Nat.nsmul_eq_mul] at s
        rw [sum_boole,sum_boole,filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,hP,hH] at s
        omega
      obtain ⟨hUpper,hEqual⟩ := profile_of_pointwise_bound L limit bound total
      refine ⟨hUpper, fun e => Or.inr ⟨H,P,hH,hP, ?_, ?_,lowNeighbors⟩⟩
      · intro x
        rw [hEqual e x]
        by_cases hh : x ∈ H <;> by_cases hp : x ∈ P <;> simp [limit,hh,hp]
      · intro x
        rw [hEqual e x]
        by_cases hh : x ∈ H
        · have hn : x ∉ P := fun hp => Finset.disjoint_left.mp hdis hh hp
          simp [limit,hh,hn]
        · by_cases hp : x ∈ P <;> simp [limit,hh,hp]
    · have bound (x : V) : L.degree x ≤ 3 := by
        have hn : L.degree x ≠ 4 := fun h => h4 ⟨x,h⟩
        have := high x
        omega
      have h := profile_of_pointwise_bound L (fun _ => 3) bound (by simp [hV])
      exact ⟨h.1,fun e => Or.inl (h.2 e)⟩
  exact @helper

end Finite
end Erdos151DegreeEight

/-! A graph cannot realize the exceptional link profile at equality. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151DegreeEight

variable {V : Type} [Fintype V]

private theorem codegree_symm :
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    Codegree G a b = Codegree G b a := by
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  have helper (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Codegree G a b = Codegree G b a := by simp [Codegree,and_comm]

  exact @helper

theorem link_degree :
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
      (u : G.neighborSet v),
    (Link G v).degree u = Codegree G v u.val := by
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  have helper (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (u : G.neighborSet v) : (Link G v).degree u = Codegree G v u.val := by
    change (Link G v).degree u = (univ.filter fun z => G.Adj v z ∧ G.Adj u.val z).card
    rw [← (Link G v).card_neighborFinset_eq_degree]
    symm
    apply card_bij (fun x hx => (⟨x, (mem_filter.mp hx).2.1⟩ : G.neighborSet v))
    · intro x hx
      exact ((Link G v).mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.2
    · intro x _ y _ h
      exact congrArg Subtype.val h
    · intro x hx
      exact ⟨x.val, mem_filter.mpr ⟨mem_univ _,x.property,
        ((Link G v).mem_neighborFinset _ _).mp hx⟩,Subtype.ext rfl⟩
  exact @helper

private theorem profile_at_endpoint :
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {G : SimpleGraph V} [DecidableRel G.Adj]
      (h : ∀ v, 0 < G.degree v → EqualityProfile (Link G v)) {a b : V}
      (hab : G.Adj a b),
    EqualityProfile (Link G a) := by
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  have helper {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ v, 0 < G.degree v → EqualityProfile (Link G v)) {a b : V}
    (hab : G.Adj a b) : EqualityProfile (Link G a) :=
    h a ((G.degree_pos_iff_exists_adj a).mpr ⟨b,hab⟩)
  exact @helper

theorem no_high_codegree_of_profiles :
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ {G : SimpleGraph V} [DecidableRel G.Adj]
      (h : ∀ v, 0 < G.degree v → EqualityProfile (Link G v)),
    ∀ a b, G.Adj a b → Codegree G a b ≠ 4 := by
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  have helper {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ v, 0 < G.degree v → EqualityProfile (Link G v)) : ∀ a b, G.Adj a b → Codegree G a b ≠ 4 := by
    classical
    intro a b hab hd4
    let B : G.neighborSet a := ⟨b,hab⟩
    have b4 : (Link G a).degree B = 4 := (link_degree G a B).trans hd4
    rcases profile_at_endpoint h hab with h3 | ⟨H,P,hH,hP,hh,hp,hn⟩
    · have one : (Link G a).degree B = 3 := h3 B
      omega
    have bH := (hh B).mp b4
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < P.card from by omega)
    have xb : (Link G a).Adj x B := ((Link G a).mem_neighborFinset _ _).mp
      (by rw [hn x hx]; exact bH)
    have yb : (Link G a).Adj y B := ((Link G a).mem_neighborFinset _ _).mp
      (by rw [hn y hy]; exact bH)
    have ax : G.Adj a x.val := x.property
    have ay : G.Adj a y.val := y.property
    have bx : G.Adj b x.val := xb.symm
    have by' : G.Adj b y.val := yb.symm
    have x2 : Codegree G x.val a = 2 := by
      exact (codegree_symm G x.val a).trans
        ((link_degree G a x).symm.trans ((hp x).mpr hx))
    have y2 : Codegree G y.val a = 2 := by
      exact (codegree_symm G y.val a).trans
        ((link_degree G a y).symm.trans ((hp y).mpr hy))
    have from_low {z : V} (haz : G.Adj a z) (hbz : G.Adj b z) (hz2 : Codegree G z a = 2) :
        Codegree G b z = 4 := by
      let A : G.neighborSet z := ⟨a,haz.symm⟩
      let B' : G.neighborSet z := ⟨b,hbz.symm⟩
      have ha2 : (Link G z).degree A = 2 := (link_degree G z A).trans hz2
      rcases profile_at_endpoint h haz.symm with p3 | ⟨Hz,Pz,_,_,hhz,hpz,hnz⟩
      · have one : (Link G z).degree A = 3 := p3 A
        omega
      have bHz : B' ∈ Hz := by
        rw [← hnz A ((hpz A).mp ha2)]
        exact ((Link G z).mem_neighborFinset _ _).mpr hab
      exact (codegree_symm G b z).trans
        ((link_degree G z B').symm.trans ((hhz B').mpr bHz))
    have bx4 := from_low ax bx x2
    have by4 := from_low ay by' y2
    let A' : G.neighborSet b := ⟨a,hab.symm⟩
    let X' : G.neighborSet b := ⟨x.val,bx⟩
    let Y' : G.neighborSet b := ⟨y.val,by'⟩
    have a4 : (Link G b).degree A' = 4 :=
      (link_degree G b A').trans ((codegree_symm G b a).trans hd4)
    have x4 : (Link G b).degree X' = 4 := (link_degree G b X').trans bx4
    have y4 : (Link G b).degree Y' = 4 := (link_degree G b Y').trans by4
    rcases profile_at_endpoint h hab.symm with p3 | ⟨Hb,_,hc,_,hhb,_,_⟩
    · have one : (Link G b).degree A' = 3 := p3 A'
      omega
    have hAX : A' ≠ X' := fun he => ax.ne (congrArg Subtype.val he)
    have hAY : A' ≠ Y' := fun he => ay.ne (congrArg Subtype.val he)
    have hXY : X' ≠ Y' := fun he => hxy (Subtype.ext ((congrArg (fun w : G.neighborSet b => w.val) he)))
    have hs : ({A',X',Y'} : Finset _) ⊆ Hb := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨(hhb _).mp a4,(hhb _).mp x4,(hhb _).mp y4⟩
    have hc' := card_le_card hs
    simpa [hAX,hAY,hXY,hc] using hc'
  exact @helper

theorem codegree_three_of_profiles :
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ {G : SimpleGraph V} [DecidableRel G.Adj]
      (h : ∀ v, 0 < G.degree v → EqualityProfile (Link G v)),
    ∀ a b, G.Adj a b → Codegree G a b = 3 := by
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  have helper {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ v, 0 < G.degree v → EqualityProfile (Link G v)) : ∀ a b, G.Adj a b → Codegree G a b = 3 := by
    intro a b hab
    let B : G.neighborSet a := ⟨b,hab⟩
    rcases profile_at_endpoint h hab with p3 | ⟨H,_,hH,_,hh,_,_⟩
    · exact (link_degree G a B).symm.trans (p3 B)
    have hn : H.Nonempty := card_pos.mp (by omega)
    obtain ⟨z,hz⟩ := hn
    exact (no_high_codegree_of_profiles h a z.val z.property
      ((link_degree G a z).symm.trans ((hh _).mpr hz))).elim
  exact @helper

private theorem link_card_eq_triangles :
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
    (Link G v).edgeFinset.card = ((G.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  have helper [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : (Link G v).edgeFinset.card = ((G.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
    classical
    let f (e : Sym2 (G.neighborSet v)) : Finset V := insert v (e.map Subtype.val).toFinset
    apply card_bij (fun e _ => f e)
    · intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        have h : G.Adj a.val b.val := (Link G v).mem_edgeFinset.mp he
        refine mem_filter.mpr ⟨?_,by simp [f]⟩
        simpa only [f,Sym2.map_mk,Sym2.toFinset_mk_eq,mem_cliqueFinset_iff]
          using (is3Clique_triple_iff.mpr ⟨a.property,b.property,h⟩ :
            G.IsNClique 3 ({v,a.val,b.val} : Finset V))
    · intro e eG e' e'G eq
      induction e using Sym2.inductionOn with
      | _ a b =>
        induction e' using Sym2.inductionOn with
        | _ c d =>
          have va : a.val ≠ v := (show G.Adj v a.val from a.property).ne.symm
          have vb : b.val ≠ v := (show G.Adj v b.val from b.property).ne.symm
          have vc : c.val ≠ v := (show G.Adj v c.val from c.property).ne.symm
          have vd : d.val ≠ v := (show G.Adj v d.val from d.property).ne.symm
          have h := congrArg (fun q : Finset V => q.erase v) eq
          have ne₁ : v ∉ ({a.val,b.val} : Finset V) := by simp [va.symm,vb.symm]
          have ne₂ : v ∉ ({c.val,d.val} : Finset V) := by simp [vc.symm,vd.symm]
          simp [f,Sym2.toFinset_mk_eq,erase_eq_of_notMem ne₁,erase_eq_of_notMem ne₂] at h
          have x : a.val ∈ ({c.val,d.val} : Finset V) := by rw [← h]; simp
          have y : b.val ∈ ({c.val,d.val} : Finset V) := by rw [← h]; simp
          have habG : (Link G v).Adj a b := (Link G v).mem_edgeFinset.mp eG
          have hab : a ≠ b := habG.ne
          simp only [mem_insert,mem_singleton] at x y
          rw [Sym2.eq_iff]
          simp only [← Subtype.val_inj]
          rcases x with h1 | h1 <;> rcases y with h2 | h2
          · exact (hab (Subtype.ext (h1.trans h2.symm))).elim
          · exact Or.inl ⟨h1,h2⟩
          · exact Or.inr ⟨h1,h2⟩
          · exact (hab (Subtype.ext (h1.trans h2.symm))).elim
    · intro t ht
      obtain ⟨ht, hvt⟩ := mem_filter.mp ht
      have ht3 := mem_cliqueFinset_iff.mp ht
      have eq : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt,ht3.2]
      obtain ⟨a,b,hab,pair⟩ := card_eq_two.mp eq
      have a' : a ∈ t.erase v := by rw [pair]; simp
      have b' : b ∈ t.erase v := by rw [pair]; simp
      have ha := ht3.1 hvt (mem_of_mem_erase a') (ne_of_mem_erase a').symm
      have hb := ht3.1 hvt (mem_of_mem_erase b') (ne_of_mem_erase b').symm
      let A : G.neighborSet v := ⟨a,ha⟩
      let B : G.neighborSet v := ⟨b,hb⟩
      refine ⟨s(A,B),(Link G v).mem_edgeFinset.mpr
        (ht3.1 (mem_of_mem_erase a') (mem_of_mem_erase b') hab),?_⟩
      simpa [f,Sym2.toFinset_mk_eq,A,B] using
        ((congrArg (insert v) pair).symm.trans (insert_erase hvt))
  exact @helper

theorem sum_link_cards :
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∑ v, (Link G v).edgeFinset.card = 3 * (G.cliqueFinset 3).card := by
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  have helper [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ∑ v, (Link G v).edgeFinset.card = 3 * (G.cliqueFinset 3).card := by
    classical
    have hcard (v : V) : (Link G v).edgeFinset.card =
        ((G.cliqueFinset 3).filter (fun t => v ∈ t)).card := link_card_eq_triangles G v
    simp_rw [hcard,card_filter]
    rw [sum_comm]
    have hh (t : Finset V) (ht : t ∈ G.cliqueFinset 3) :
        (∑ v, (if v ∈ t then 1 else 0 : ℕ)) = 3 := by
      rw [sum_boole]
      have eq : univ.filter (fun v => v ∈ t) = t := by ext; simp
      rw [eq]
      exact (mem_cliqueFinset_iff.mp ht).2
    rw [sum_congr rfl hh]
    simp [Nat.mul_comm]
  exact @helper

omit [Fintype V] in
theorem link_triangle_free :
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {G : SimpleGraph V} (hG : G.CliqueFree 4) (v : V),
    (Link G v).CliqueFree 3 := by
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  have helper {G : SimpleGraph V} (hG : G.CliqueFree 4) (v : V) : (Link G v).CliqueFree 3 := by
    classical
    intro t ht
    let f : G.neighborSet v ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have hc : G.IsNClique 3 (t.map f) := by
      refine ⟨?_, by simpa using ht.2⟩
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
      exact ht.1 ha hb (fun e => hxy (congrArg f e))
    have h : ∀ a ∈ t.map f, G.Adj v a := by
      intro a ha
      obtain ⟨a,_,rfl⟩ := mem_map.mp ha
      exact a.property
    exact hG _ (hc.insert h)
  exact @helper

theorem codegree_three_of_eight_core :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hG : G.CliqueFree 4) (hdeg : ∀ v, 0 < G.degree v → G.degree v = 8)
      (hnon : ∀ v, 0 < G.degree v → ¬ NearBipartite (Link G v))
      (hdense : G.edgeFinset.card ≤ (G.cliqueFinset 3).card),
    ∀ a b, G.Adj a b → Codegree G a b = 3 := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let EqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  have helper [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hdeg : ∀ v, 0 < G.degree v → G.degree v = 8)
    (hnon : ∀ v, 0 < G.degree v → ¬ NearBipartite (Link G v))
    (hdense : G.edgeFinset.card ≤ (G.cliqueFinset 3).card) : ∀ a b, G.Adj a b → Codegree G a b = 3 := by
    classical
    let lim (v : V) := if 0 < G.degree v then 12 else 0
    have hbp (v : V) (h : 0 < G.degree v) :
        (Link G v).edgeFinset.card ≤ 12 ∧
          ((Link G v).edgeFinset.card = 12 → EqualityProfile (Link G v)) := by
      have hV := (G.card_neighborSet_eq_degree v).trans (hdeg v h)
      exact link_profile _ hV (link_triangle_free hG v) (hnon v h)
    have point (v : V) : (Link G v).edgeFinset.card ≤ lim v := by
      by_cases hv : 0 < G.degree v
      · simpa [lim,hv] using (hbp v hv).1
      · obtain z : G.degree v = 0 := by omega
        have empty : IsEmpty (G.neighborSet v) := Fintype.card_eq_zero_iff.mp
          ((G.card_neighborSet_eq_degree v).trans z)
        have h : (Link G v).edgeFinset = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e
          induction e using Sym2.inductionOn with
          | _ a _ => exact (empty.false a).elim
        simp [lim,hv,h]
    have limSum : ∑ v, lim v = 3 * G.edgeFinset.card := by
      have h (v : V) : 2 * lim v = 3 * G.degree v := by
        by_cases hv : 0 < G.degree v
        · simp [lim,hv,hdeg v hv]
        · have z : G.degree v = 0 := by omega
          simp [lim,z]
      have eq := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => h v)
      rw [← mul_sum, ← mul_sum, G.sum_degrees_eq_twice_card_edges] at eq
      omega
    apply codegree_three_of_profiles (G := G)
    intro v hv
    apply (hbp v hv).2
    refine le_antisymm (hbp v hv).1 ?_
    by_contra! hvlt
    have hv' : (Link G v).edgeFinset.card < lim v := by simpa [lim,hv] using hvlt
    have ineq := sum_lt_sum (s := (univ : Finset V)) (fun i _ => point i) ⟨v,mem_univ _,hv'⟩
    rw [limSum, sum_link_cards] at ineq
    omega
  exact @helper

end Erdos151DegreeEight

/-! Extending edge colors over a center with at most seven neighbors. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151DegreeEight

variable {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj]

private theorem extension_of_maxdeg_two (hdeg : ∀ v, L.degree v ≤ 2)
    (col : V → V → Bool) (hcol : ∀ a b, col a b = col b a) :
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = col x y ∧ d y = col x y) := by
  classical
  let E := {e : Sym2 V // e ∈ L.edgeFinset}
  let P (e : E) := e.val.toFinset
  have hp (e : E) : (P e).card = 2 := L.card_toFinset_mem_edgeFinset e
  have hall (S : Finset E) : S.card ≤ (S.biUnion P).card := by
    let T := S.biUnion P
    have colBound (x : V) : (S.filter (fun e => x ∈ P e)).card ≤ 2 := by
      have h : (S.filter (fun e => x ∈ P e)).card ≤ (L.incidenceFinset x).card := by
        apply card_le_card_of_injOn (fun e : E => e.val)
        · intro e he
          have hm : e ∈ S.filter (fun e => x ∈ P e) := he
          rw [L.incidenceFinset_eq_filter]
          exact mem_filter.mpr ⟨e.property,Sym2.mem_toFinset.mp (mem_filter.mp hm).2⟩
        · exact Subtype.val_injective.injOn
      rw [L.card_incidenceFinset_eq_degree] at h
      exact h.trans (hdeg x)
    have count : 2 * S.card = ∑ e ∈ S, ∑ x ∈ T, (if x ∈ P e then 1 else 0 : ℕ) := by
      calc
        _ = ∑ _ ∈ S, 2 := by simp [Nat.mul_comm]
        _ = _ := by
          apply sum_congr rfl
          intro e he
          rw [sum_boole]
          have eq : T.filter (fun x => x ∈ P e) = P e := by
            ext x
            exact ⟨fun h => (mem_filter.mp h).2, fun h =>
              mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,h⟩,h⟩⟩
          rw [eq,hp e]
          rfl
    rw [sum_comm] at count
    have h : 2 * S.card ≤ 2 * T.card := by
      calc
        _ = ∑ x ∈ T, (S.filter (fun e => x ∈ P e)).card := by
          simpa only [sum_boole,Nat.cast_id] using count
        _ ≤ ∑ _ ∈ T, 2 := sum_le_sum (fun x _ => colBound x)
        _ = _ := by simp [Nat.mul_comm]
    change S.card ≤ T.card
    omega
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp hall
  let C : Sym2 V → Bool := Sym2.lift ⟨col,hcol⟩
  let d (x : V) : Bool := if h : ∃ e, f e = x then !(C (Classical.choose h).val) else false
  have assigned (e : E) : d (f e) = !(C e.val) := by
    have h : ∃ p, f p = f e := ⟨e,rfl⟩
    have he := hf (Classical.choose_spec h)
    simp only [d,dif_pos h,he]
  refine ⟨d, ?_⟩
  intro x y hxy bad
  let e : E := ⟨s(x,y),L.mem_edgeFinset.mpr hxy⟩
  have hm : f e = x ∨ f e = y := by
    simpa only [P,e,Sym2.toFinset_mk_eq,mem_insert,mem_singleton] using hmem e
  have he : C e.val = col x y := rfl
  have invalid (b : Bool) : (!b) ≠ b := by cases b <;> decide
  rcases hm with hx | hy
  · exact invalid _ ((assigned e).symm.trans ((congrArg d hx).trans (bad.1.trans he.symm)))
  · exact invalid _ ((assigned e).symm.trans ((congrArg d hy).trans (bad.2.trans he.symm)))

theorem extension_at_most_seven :
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hV : Fintype.card V ≤ 7) (hL : L.CliqueFree 3)
      (col : V → V → Bool) (hcol : ∀ a b, col a b = col b a),
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = col x y ∧ d y = col x y) := by
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have helper (hV : Fintype.card V ≤ 7) (hL : L.CliqueFree 3)
    (col : V → V → Bool) (hcol : ∀ a b, col a b = col b a) : ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = col x y ∧ d y = col x y) := by
    classical
    by_cases hbig : ∃ v, 4 ≤ L.degree v
    · obtain ⟨v,hv⟩ := hbig
      have q : ((insert v (L.neighborFinset v))ᶜ : Finset V).card ≤ 2 := by
        rw [card_compl,card_insert_of_notMem (L.notMem_neighborFinset_self _),
          L.card_neighborFinset_eq_degree]
        omega
      exact extension_of_near (near_of_two_nonneighbors L hL v q) col hcol
    push Not at hbig
    by_cases h3 : ∃ v, L.degree v = 3
    · obtain ⟨v,hv⟩ := h3
      let A := L.neighborFinset v
      let B := (insert v A)ᶜ
      have bn : B.card ≤ 3 := by
        change ((insert v (L.neighborFinset v))ᶜ : Finset V).card ≤ 3
        rw [card_compl,card_insert_of_notMem (L.notMem_neighborFinset_self _),
          L.card_neighborFinset_eq_degree,hv]
        omega
      by_cases small : B.card ≤ 2
      · exact extension_of_near (near_of_two_nonneighbors L hL v small) col hcol
      have near : NearBipartite L := by
        by_contra hbad
        have size : B.card = 3 := by omega
        obtain ⟨b,c,d,he,hbc,hcd,hbd⟩ := complement_path L hL hbad v size
        let P := A.filter (L.Adj c)
        have bP : b ∉ P := by
          intro h
          have hb : b ∈ B := by change B = _ at he; rw [he]; simp
          exact (mem_compl.mp hb) (mem_insert_of_mem (mem_filter.mp h).1)
        have dP : d ∉ P := by
          intro h
          have hd : d ∈ B := by change B = _ at he; rw [he]; simp
          exact (mem_compl.mp hd) (mem_insert_of_mem (mem_filter.mp h).1)
        have sub : insert b (insert d P) ⊆ L.neighborFinset c := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact (L.mem_neighborFinset _ _).mpr hbc.symm
          rcases mem_insert.mp hx with rfl | hx
          · exact (L.mem_neighborFinset _ _).mpr hcd
          · exact (L.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
        have hle := card_le_card sub
        rw [card_insert_of_notMem (by simp [hbd,bP]),card_insert_of_notMem dP,
          L.card_neighborFinset_eq_degree] at hle
        have hlt := hbig c
        have hp : P.card ≤ 1 := by omega
        exact hbad (near_of_small_path_center L hL v b c d he hbc hcd hp)
      exact extension_of_near near col hcol
    have h2 (v : V) : L.degree v ≤ 2 := by
      have h := hbig v
      have hn : L.degree v ≠ 3 := fun e => h3 ⟨v,e⟩
      omega
    exact extension_of_maxdeg_two L h2 col hcol
  exact @helper

end Erdos151DegreeEight

/-! Reducing an uncolorable K₄-free graph to an edge-minimal core. -/

open Finset SimpleGraph Erdos151Peeling Erdos151Slack
open scoped Classical

namespace Erdos151DegreeEight

theorem good_iff_triangleColors :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let GoodEdgeColor {n : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Bool) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b : Bool, col s(x,y) = b → col s(x,z) = b → col s(y,z) ≠ b
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Bool),
    GoodEdgeColor G col ↔
      ∀ t ∈ triangleEdges G, ∃ e ∈ t, ∃ f ∈ t, col e ≠ col f := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let GoodEdgeColor {n : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Bool) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b : Bool, col s(x,y) = b → col s(x,z) = b → col s(y,z) ≠ b
  have helper {n : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Bool) : GoodEdgeColor G col ↔
    ∀ t ∈ triangleEdges G, ∃ e ∈ t, ∃ f ∈ t, col e ≠ col f := by
    classical
    constructor
    · intro h t ht
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := mem_triangleEdges_iff.mp ht
      by_cases same : col s(x,z) = col s(x,y)
      · exact ⟨s(y,z),by simp,s(x,y),by simp,h x y z hxy hxz hyz _ rfl same⟩
      · exact ⟨s(x,z),by simp,s(x,y),by simp,same⟩
    · intro h x y z hxy hxz hyz b e1 e2 e3
      let t : Finset (Sym2 (Fin n)) := {s(x,y),s(x,z),s(y,z)}
      have ht : t ∈ triangleEdges G :=
        mem_filter.mpr ⟨mem_univ _,x,y,z,hxy,hxz,hyz,rfl⟩
      have eq {p : Sym2 (Fin n)} (hp : p ∈ t) : col p = b := by
        simp only [t,mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      obtain ⟨a,ha,b',hb',hne⟩ := h t ht
      exact hne ((eq ha).trans (eq hb').symm)
  exact @helper

theorem unc_color_minimal :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      (h : ¬ Colorable (triangleEdges G)),
    ∃ C : SimpleGraph (Fin n), C ≤ G ∧ ¬ Colorable (triangleEdges C) ∧
        ∀ D : SimpleGraph (Fin n), D < C → Colorable (triangleEdges D) := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  have helper {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ¬ Colorable (triangleEdges G)) : ∃ C : SimpleGraph (Fin n), C ≤ G ∧ ¬ Colorable (triangleEdges C) ∧
      ∀ D : SimpleGraph (Fin n), D < C → Colorable (triangleEdges D) := by
    classical
    let Q := univ.filter (fun C : SimpleGraph (Fin n) => C ≤ G ∧ ¬ Colorable (triangleEdges C))
    have hg : G ∈ Q := mem_filter.mpr ⟨mem_univ _,le_rfl,h⟩
    obtain ⟨C,hC,hmin⟩ := exists_min_image Q (fun C => C.edgeFinset.card) ⟨G,hg⟩
    obtain ⟨hCG,hCno⟩ := (mem_filter.mp hC).2
    refine ⟨C,hCG,hCno,fun D hDC => ?_⟩
    by_contra hn
    have hdQ : D ∈ Q := mem_filter.mpr ⟨mem_univ _,hDC.le.trans hCG,hn⟩
    exact (card_lt_card (SimpleGraph.edgeFinset_strict_mono hDC)).not_ge (hmin D hdQ)
  exact @helper

theorem extend_at_center :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n)
      (h : Colorable (triangleEdges (G.deleteIncidenceSet v)))
      (hext : ∀ col : G.neighborSet v → G.neighborSet v → Bool, (∀ x y, col x y = col y x) →
        ∃ d : G.neighborSet v → Bool, ∀ x y, (Link G v).Adj x y →
          ¬ (d x = col x y ∧ d y = col x y)),
    Colorable (triangleEdges G) := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  have helper {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n)
    (h : Colorable (triangleEdges (G.deleteIncidenceSet v)))
    (hext : ∀ col : G.neighborSet v → G.neighborSet v → Bool, (∀ x y, col x y = col y x) →
      ∃ d : G.neighborSet v → Bool, ∀ x y, (Link G v).Adj x y →
        ¬ (d x = col x y ∧ d y = col x y)) : Colorable (triangleEdges G) := by
    classical
    obtain ⟨col,hcol⟩ := h
    have hg := (good_iff_triangleColors _ _).mpr hcol
    let linkCol (x y : G.neighborSet v) := col s(x.val,y.val)
    obtain ⟨d,hd⟩ := hext linkCol (fun x y => congrArg col (Sym2.eq_swap (a := x.val) (b := y.val)))
    let spoke (a : Fin n) := if h : G.Adj v a then d ⟨a,h⟩ else false
    let pair (x y : Fin n) :=
      if x = v then spoke y else if y = v then spoke x else col s(x,y)
    have pairSym (x y : Fin n) : pair x y = pair y x := by
      by_cases hx : x = v <;> by_cases hy : y = v
      · simp [pair,hx,hy]
      · simp [pair,hx,hy]
      · simp [pair,hx,hy]
      · simp [pair,hx,hy,Sym2.eq_swap]
    let next : Sym2 (Fin n) → Bool := Sym2.lift ⟨pair,pairSym⟩
    have center {x y : Fin n} (hx : G.Adj v x) (hy : G.Adj v y) (hxy : G.Adj x y)
        (b : Bool) (h1 : next s(v,x) = b) (h2 : next s(v,y) = b) (h3 : next s(x,y) = b) :
        False := by
      let X : G.neighborSet v := ⟨x,hx⟩
      let Y : G.neighborSet v := ⟨y,hy⟩
      change pair v x = b at h1
      change pair v y = b at h2
      change pair x y = b at h3
      have h₁ : d X = b := by simpa [pair,spoke,hx,X] using h1
      have h₂ : d Y = b := by simpa [pair,spoke,hy,Y] using h2
      have h₃ : linkCol X Y = b := by simpa [pair,hx.ne.symm,hy.ne.symm,linkCol,X,Y] using h3
      exact hd X Y hxy ⟨h₁.trans h₃.symm,h₂.trans h₃.symm⟩
    refine ⟨next, (good_iff_triangleColors _ _).mp ?_⟩
    intro x y z hxy hxz hyz b e1 e2 e3
    by_cases hx : x = v
    · subst x
      exact center hxy hxz hyz b e1 e2 e3
    by_cases hy : y = v
    · subst y
      rw [Sym2.eq_swap (a := x) (b := v)] at e1
      exact center hxy.symm hyz hxz b e1 e3 e2
    by_cases hz : z = v
    · subst z
      rw [Sym2.eq_swap (a := x) (b := v)] at e2
      rw [Sym2.eq_swap (a := y) (b := v)] at e3
      exact center hxz.symm hyz.symm hxy b e2 e3 e1
    apply hg x y z (deleteIncidenceSet_adj.mpr ⟨hxy,hx,hy⟩)
      (deleteIncidenceSet_adj.mpr ⟨hxz,hx,hz⟩) (deleteIncidenceSet_adj.mpr ⟨hyz,hy,hz⟩) b
    · change pair x y = b at e1
      simpa [pair,hx,hy] using e1
    · change pair x z = b at e2
      simpa [pair,hx,hz] using e2
    · change pair y z = b at e3
      simpa [pair,hy,hz] using e3
  exact @helper

theorem critical_link_conditions :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (hC4 : C.CliqueFree 4) (hbad : ¬ Colorable (triangleEdges C))
      (hdel : ∀ D : SimpleGraph (Fin n), D < C → Colorable (triangleEdges D))
      (v : Fin n) (hv : 0 < C.degree v),
    8 ≤ C.degree v ∧ ¬ NearBipartite (Link C v) := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  have helper {n : ℕ} (C : SimpleGraph (Fin n))
    (hC4 : C.CliqueFree 4) (hbad : ¬ Colorable (triangleEdges C))
    (hdel : ∀ D : SimpleGraph (Fin n), D < C → Colorable (triangleEdges D))
    (v : Fin n) (hv : 0 < C.degree v) : 8 ≤ C.degree v ∧ ¬ NearBipartite (Link C v) := by
    classical
    have smaller : C.deleteIncidenceSet v < C := by
      apply lt_of_le_of_ne (fun _ _ h => (deleteIncidenceSet_adj.mp h).1)
      intro eq
      obtain ⟨u,hu⟩ := (C.degree_pos_iff_exists_adj v).mp hv
      have hs : (C.deleteIncidenceSet v).Adj v u := by rwa [eq]
      exact (deleteIncidenceSet_adj.mp hs).2.1 rfl
    have cannot : ¬ (∀ col : C.neighborSet v → C.neighborSet v → Bool,
          (∀ x y, col x y = col y x) → ∃ d : C.neighborSet v → Bool,
            ∀ x y, (Link C v).Adj x y → ¬ (d x = col x y ∧ d y = col x y)) :=
      fun h => hbad (extend_at_center v (hdel _ smaller) h)
    constructor
    · by_contra! h
      have hV : Fintype.card (C.neighborSet v) ≤ 7 := by
        rw [C.card_neighborSet_eq_degree]
        omega
      exact cannot (extension_at_most_seven _ hV (link_triangle_free hC4 v))
    · exact fun h => cannot (extension_of_near h)
  exact @helper

private theorem triangleEdges_le_count :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj],
    (triangleEdges G).card ≤ (G.cliqueFinset 3).card := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  have helper {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (triangleEdges G).card ≤ (G.cliqueFinset 3).card := by
    classical
    let f (t : Finset (Fin n)) := t.sym2.filter (fun e => ¬e.IsDiag)
    refine (card_le_card (t := (G.cliqueFinset 3).image f) ?_).trans card_image_le
    intro t ht
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := mem_triangleEdges_iff.mp ht
    refine mem_image.mpr ⟨{a,b,c},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩),?_⟩
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [f,mem_filter,mk_mem_sym2_iff,mem_insert,mem_singleton,Sym2.eq_iff,Sym2.mk_isDiag_iff]
      constructor
      · rintro ⟨⟨hx,hy⟩,hn⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first | exact (hn rfl).elim | tauto
      · intro h
        rcases h with (⟨hx,hy⟩ | ⟨hx,hy⟩) | (⟨hx,hy⟩ | ⟨hx,hy⟩) | (⟨hx,hy⟩ | ⟨hx,hy⟩)
        all_goals subst x; subst y
        all_goals first | exact ⟨by tauto,hab.ne⟩ | exact ⟨by tauto,hab.ne.symm⟩ |
          exact ⟨by tauto,hac.ne⟩ | exact ⟨by tauto,hac.ne.symm⟩ |
          exact ⟨by tauto,hbc.ne⟩ | exact ⟨by tauto,hbc.ne.symm⟩
  exact @helper

private theorem no_private_edge :
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ {E : Type} [DecidableEq E] {D : Finset (Finset E)}
      (size : ∀ t ∈ D, t.card = 3) (bad : ¬ Colorable D)
      (minimal : ∀ B ⊂ D, Colorable B)
      {e : E} (he : e ∈ support id D),
    2 ≤ (D.filter (fun t => e ∈ t)).card := by
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  have helper {E : Type} [DecidableEq E] {D : Finset (Finset E)}
    (size : ∀ t ∈ D, t.card = 3) (bad : ¬ Colorable D)
    (minimal : ∀ B ⊂ D, Colorable B)
    {e : E} (he : e ∈ support id D) : 2 ≤ (D.filter (fun t => e ∈ t)).card := by
    classical
    by_contra! h
    obtain ⟨t,ht,het⟩ := mem_biUnion.mp he
    have het' : e ∈ t := by simpa using het
    have tf : t ∈ D.filter (fun t => e ∈ t) := mem_filter.mpr ⟨ht,het'⟩
    have small : (D.filter (fun t => e ∈ t)).card ≤ 1 := by omega
    have only (u : Finset E) (hu : u ∈ D) (heu : e ∈ u) : u = t :=
      card_le_one.mp small u (mem_filter.mpr ⟨hu,heu⟩) t tf
    have ss : D.erase t ⊂ D := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨erase_subset _ _, ?_⟩
      intro q
      exact (notMem_erase t D) (q.symm ▸ ht)
    obtain ⟨c,hc⟩ := minimal _ ss
    have hnon : (t.erase e).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem het',size t ht]
      decide
    obtain ⟨f,hf⟩ := hnon
    let C (x : E) := if x = e then !(c f) else c x
    apply bad
    refine ⟨C,fun u hu => ?_⟩
    by_cases eq : u = t
    · subst u
      exact ⟨e,het',f,mem_of_mem_erase hf,by
        simp [C,ne_of_mem_erase hf]⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := hc _ (mem_erase.mpr ⟨eq,hu⟩)
    have hx' : x ≠ e := fun h => eq (only _ hu (h ▸ hx))
    have hy' : y ≠ e := fun h => eq (only _ hu (h ▸ hy))
    exact ⟨x,hx,y,hy,by simpa [C,hx',hy'] using hxy⟩
  exact @helper

theorem dense_of_minimal :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) [DecidableRel C.Adj]
      (hbad : ¬ Colorable (triangleEdges C))
      (hdel : ∀ D : SimpleGraph (Fin n), D < C → Colorable (triangleEdges D)),
    C.edgeFinset.card ≤ (C.cliqueFinset 3).card ∧ ∀ a b, C.Adj a b →
        2 ≤ ((triangleEdges C).filter (fun t => s(a,b) ∈ t)).card := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  have helper {n : ℕ} (C : SimpleGraph (Fin n)) [DecidableRel C.Adj]
    (hbad : ¬ Colorable (triangleEdges C))
    (hdel : ∀ D : SimpleGraph (Fin n), D < C → Colorable (triangleEdges D)) : C.edgeFinset.card ≤ (C.cliqueFinset 3).card ∧ ∀ a b, C.Adj a b →
      2 ≤ ((triangleEdges C).filter (fun t => s(a,b) ∈ t)).card := by
    classical
    obtain ⟨D,hDC,_,hDno,hdens,hminimal⟩ := exists_minimal_dense_obstruction (triangleEdges C)
      (fun _ ht => triangleEdges_card C ht) hbad
    let F : SimpleGraph (Fin n) := {
      Adj := fun a b => C.Adj a b ∧ s(a,b) ∈ support id D
      symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩⟩
      loopless := ⟨fun _ h => C.irrefl h.1⟩ }
    have mono : F ≤ C := fun _ _ h => h.1
    have hDF : D ⊆ triangleEdges F := by
      intro t ht
      obtain ⟨a,b,c,hab,hac,hbc,eq⟩ := mem_triangleEdges_iff.mp (hDC ht)
      have m {e : Sym2 (Fin n)} (h : e ∈ t) : e ∈ support id D := member_support_id ht h
      exact mem_triangleEdges_iff.mpr ⟨a,b,c,
        ⟨hab,m (by rw [eq]; simp)⟩, ⟨hac,m (by rw [eq]; simp)⟩,
        ⟨hbc,m (by rw [eq]; simp)⟩,eq⟩
    have heq : F = C := by
      by_contra! hn
      obtain ⟨c,hc⟩ := hdel F (lt_of_le_of_ne mono hn)
      exact hDno ⟨c,fun t ht => hc _ (hDF ht)⟩
    have edge_subset : C.edgeFinset ⊆ support id D := by
      intro e he
      have he' := C.mem_edgeFinset.mp he
      rw [← heq] at he'
      induction e using Sym2.inductionOn with
      | _ a b =>
        have h : F.Adj a b := he'
        exact h.2
    refine ⟨(card_le_card edge_subset).trans (hdens.trans
      ((card_le_card hDC).trans (triangleEdges_le_count C))), ?_⟩
    intro a b hab
    have he : s(a,b) ∈ support id D := edge_subset (C.mem_edgeFinset.mpr hab)
    have lower := no_private_edge (fun t ht => triangleEdges_card C (hDC ht)) hDno hminimal he
    exact lower.trans (card_le_card (filter_subset_filter _ hDC))
  exact @helper

theorem trianglePages_le_codegree :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj] (a b : Fin n),
    (((triangleEdges G).filter (fun t => s(a,b) ∈ t)).card) ≤ Codegree G a b := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  have helper {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (a b : Fin n) : (((triangleEdges G).filter (fun t => s(a,b) ∈ t)).card) ≤ Codegree G a b := by
    classical
    let S := univ.filter (fun x => G.Adj a x ∧ G.Adj b x)
    let f (x : Fin n) : Finset (Sym2 (Fin n)) := {s(a,b),s(a,x),s(b,x)}
    have hsub : (triangleEdges G).filter (fun t => s(a,b) ∈ t) ⊆ S.image f := by
      intro t ht
      obtain ⟨htG,hab⟩ := mem_filter.mp ht
      obtain ⟨x,_,hax,hbx,eq⟩ := reindex_at_edge htG hab
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hax,hbx⟩,eq.symm⟩
    exact (card_le_card hsub).trans card_image_le
  exact @helper

theorem cap_of_codegree :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) [DecidableRel C.Adj]
      (H : ∀ a b, C.Adj a b → Codegree C a b = 3),
    ∀ e, ((triangleEdges C).filter fun t => e ∈ t).card ≤ 3 := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  have helper {n : ℕ} (C : SimpleGraph (Fin n)) [DecidableRel C.Adj]
    (H : ∀ a b, C.Adj a b → Codegree C a b = 3) : ∀ e, ((triangleEdges C).filter fun t => e ∈ t).card ≤ 3 := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      by_cases hab : C.Adj a b
      · exact (trianglePages_le_codegree C a b).trans (H a b hab).le
      · have eq : (triangleEdges C).filter (fun t => s(a,b) ∈ t) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          obtain ⟨htC,htab⟩ := mem_filter.mp ht
          obtain ⟨_,hadj,_,_,_⟩ := reindex_at_edge htC htab
          exact hab hadj
        rw [eq,card_empty]
        decide
  exact @helper

/-- The maximum-degree-eight coloring case follows from the published
triangle-free configuration theorem. -/
theorem colorable_of_degree_eight :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let BlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ support id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      Colorable D
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (hdeg : ∀ v, G.degree v ≤ 8)
      (hblocking : BlockingSetForTriangleFreeConfigurations (Sym2 (Fin n))),
    Colorable (triangleEdges G) := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let BlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ support id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      Colorable D
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  have helper {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hdeg : ∀ v, G.degree v ≤ 8)
    (hblocking : BlockingSetForTriangleFreeConfigurations (Sym2 (Fin n))) : Colorable (triangleEdges G) := by
    classical
    by_contra hno
    obtain ⟨C,hCG,hbad,hdel⟩ := unc_color_minimal G hno
    let : DecidableRel C.Adj := fun _ _ => Classical.propDecidable _
    have hC4 : C.CliqueFree 4 := hG.anti hCG
    have hcrit (v : Fin n) (hv : 0 < C.degree v) :=
      critical_link_conditions C hC4 hbad hdel v hv
    have deg8 (v : Fin n) (hv : 0 < C.degree v) : C.degree v = 8 :=
      le_antisymm ((C.degree_le_of_le (v := v) hCG).trans (hdeg v)) (hcrit v hv).1
    have hdense : C.edgeFinset.card ≤ (C.cliqueFinset 3).card :=
      (dense_of_minimal C hbad hdel).1
    have hnear (v : Fin n) (hv : 0 < C.degree v) : ¬ NearBipartite (Link C v) :=
      (hcrit v hv).2
    have H : ∀ a b : Fin n, C.Adj a b → Codegree C a b = 3 :=
      codegree_three_of_eight_core (G := C) hC4 deg8 hnear hdense
    exact hbad (colorable_of_cap_three C hC4 hblocking (cap_of_codegree C H))
  exact @helper

end Erdos151DegreeEight

open Finset SimpleGraph
open scoped Classical

namespace Erdos151DegreeEight

private theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s,hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnonempty.csSup_mem hfinite
  exact hmem F hF

private theorem transversal_of_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun h => Or.inl ((hs _ _).trans h))
      (fun h => Or.inr (fun ⟨w,hw,hw'⟩ => h ⟨w,hw',hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x,y,z,hxy,hxz,hyz,-⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.resolve_right (fun h => h ⟨z,hxz.1,hyz.1⟩),
        hxz.2.resolve_right (fun h => h ⟨y,hxy.1,hyz.1.symm⟩),
        hyz.2.resolve_right (fun h => h ⟨x,hxy.1.symm,hxz.1.symm⟩)⟩
  obtain ⟨I,hI⟩ := H_attained F hF
  have hhit : G.IsCliqueTransversal Iᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ I := by simpa using h x hx
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIn hx) (hIn hy) hxy.ne ⟨hxy,Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u,hu,huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy,huC⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z hxy hxz hyz false ⟨hNo hx hy hxy,hNo hx hz hxz,hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x,y,hxy,htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w,hwx,hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIn hx) (hIn hy) hxy ⟨hAdj,Or.inr hN⟩
  apply csInf_le'
  exact ⟨Iᶜ,hhit,by rw [card_compl,Fintype.card_fin,hI.card_eq]⟩

theorem bound_of_triangleColors :
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      (col : Sym2 (Fin n) → Bool)
      (hc : ∀ t ∈ triangleEdges G,
        ∃ e ∈ t, ∃ f ∈ t, col e ≠ col f),
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  have helper {n : ℕ} (G : SimpleGraph (Fin n))
    (col : Sym2 (Fin n) → Bool)
    (hc : ∀ t ∈ triangleEdges G,
      ∃ e ∈ t, ∃ f ∈ t, col e ≠ col f) : cliqueTransversalNumber G ≤ n - Erdos151.H n := by
    apply transversal_of_edge_coloring G (fun x y => col s(x,y))
      (fun x y => congrArg col (Sym2.eq_swap (a := x) (b := y)))
    intro x y z hxy hxz hyz b h
    exact (good_iff_triangleColors G col).mpr hc x y z hxy hxz hyz b h.1 h.2.1 h.2.2
  exact @helper

end Erdos151DegreeEight

/-! The residual case has a critical subgraph with a vertex of degree at least
nine. The small core is discharged by the configuration coloring theorem. -/

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151DegreeEight
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R5

/-- Choi, Kwon and Park, Corollary 6.2 (arXiv:2609.33902). -/
def H1 : Prop :=
  let support {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let BlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ support id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      Colorable D
  ∀ n : ℕ, BlockingSetForTriangleFreeConfigurations (Sym2 (Fin n))

/-- The comparison for graphs with a strictly larger edge-critical core.
The accumulated core conditions refer to the same spanning subgraph. -/
def H2 : Prop :=
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let Link {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, G.degree v < Erdos151.H n) →
    ∀ C : SimpleGraph (Fin n), C ≤ G →
    ¬ Colorable (triangleEdges C) →
    (∀ D : SimpleGraph (Fin n), D < C → Colorable (triangleEdges D)) →
    C.edgeFinset.card ≤ (C.cliqueFinset 3).card →
    (∀ a b, C.Adj a b → 2 ≤ Codegree C a b) →
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v ∧ ¬ NearBipartite (Link C v)) →
    (∃ v, 9 ≤ C.degree v) →
    (∃ a b, C.Adj a b ∧ 4 ≤ Codegree C a b) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

-- Neighborhood comparison from the first accepted reduction.
theorem neighborhood_bound {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (hv : Erdos151.H n ≤ G.degree v) : cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  classical
  let N := G.neighborFinset v
  have hhit : G.IsCliqueTransversal Nᶜ := by
    intro t ht
    by_contra! h
    have hAdj (w : Fin n) (hw : w ∈ t) : G.Adj v w :=
      (G.mem_neighborFinset v w).mp (not_not.mp (by simpa only [mem_compl] using h w hw))
    have hc : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun w hw _ => hAdj w hw)
    have hvt : v ∈ t := ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)
    exact G.irrefl (hAdj v hvt)
  refine (csInf_le' (show Nᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
    from ⟨Nᶜ,hhit,rfl⟩)).trans ?_
  rw [card_compl,Fintype.card_fin,G.card_neighborFinset_eq_degree]
  exact Nat.sub_le_sub_left hv n

theorem main : H1 → H2 → type_of% @Erdos151.erdos_151.variants.cliqueFree_four := by
  let triangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let Colorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let Codegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  classical
  intro block high n G hG
  by_cases hn : ∃ v, Erdos151.H n ≤ G.degree v
  · obtain ⟨v,hv⟩ := hn
    exact neighborhood_bound G v hv
  by_cases hc : Colorable (triangleEdges G)
  · obtain ⟨c,hc⟩ := hc
    exact bound_of_triangleColors G c hc
  obtain ⟨C,hCG,hC,hdel⟩ := unc_color_minimal G hc
  have hC4 := hG.anti hCG
  have h9 : ∃ v, 9 ≤ C.degree v := by
    by_contra! h
    exact hC (colorable_of_degree_eight C hC4 (fun v => Nat.le_of_lt_succ (h v)) (block n))
  have h4page : ∃ a b, C.Adj a b ∧ 4 ≤ Codegree C a b := by
    by_contra! h
    apply hC
    apply colorable_of_cap_three C hC4 (block n)
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      by_cases hab : C.Adj a b
      · exact (trianglePages_le_codegree C a b).trans (Nat.le_of_lt_succ (h a b hab))
      · have eq : (triangleEdges C).filter (fun t => s(a,b) ∈ t) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          obtain ⟨htC,htab⟩ := mem_filter.mp ht
          obtain ⟨_,ha,_,_,_⟩ := reindex_at_edge htC htab
          exact hab ha
        change ((triangleEdges C).filter (fun t => s(a,b) ∈ t)).card ≤ 3
        rw [eq,card_empty]
        decide
  obtain ⟨hd,hpage⟩ := dense_of_minimal C hC hdel
  exact high n G hG (fun v => lt_of_not_ge (fun hv => hn ⟨v,hv⟩)) C hCG hC hdel hd
    (fun a b hab => (hpage a b hab).trans (trianglePages_le_codegree C a b))
    (critical_link_conditions C hC4 hC hdel) h9 h4page


end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R5
