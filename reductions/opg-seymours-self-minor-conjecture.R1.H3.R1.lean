import OMAReductions.R_opg_seymours_self_minor_conjecture_R1

-- Reduction opg-seymours-self-minor-conjecture.R1.H3.R1
-- Credit: @Eloitor

/-!
# Reduction to finite labelled comparison and two cases with persistent cycles

Theorem forest_region proves that a countable graph has a proper self-minor
if it contains an infinite induced forest with only finitely many outside
neighbours. Its corollary finite_feedback covers every countably infinite
graph that becomes acyclic after deleting finitely many vertices. Neither
theorem requires any of the hypotheses below.

The comparison in H1 is a special case of the finite labelled graph minor
theorem. Give each vertex its subset of the finite boundary as a label and
use a distinguished colour for the root. We prove the tree case here via
a minimal bad sequence and Higman’s lemma. Only connected finite pieces
containing cycles remain in H1. H2 concerns a single end with finitely
many boundary labels. H3 concerns graphs where every infinite
connected region with finite boundary splits again. In both infinite cases
cycles must persist beyond every finite deletion.

The finite-component shift follows the idea of Georgakopoulos, Corollary 4.7
(https://arxiv.org/abs/2510.19285). The tree constructions adapt the ray
and binary tree arguments of Julian Pott, The self-minor conjecture for
infinite trees, Lemmas 1 and 2 (https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm351.pdf),
to regions with arbitrary contacts to a
finite set of outside vertices. In the splitting case a minimal set of
exterior neighbours lets every branch realize all required contacts.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R1_H3_R1

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Finite labelled minor comparison. The label of a vertex records its neighbours
in a common finite separator and whether it is the root. Only a single increasing
pair of cyclic pieces is required. -/
def H1 : Prop := ∀ (V : Type) (G : SimpleGraph V) (F : Set V), F.Finite →
    ∀ P : ℕ → Set V, (∀ n, (P n).Finite) → (∀ n, (G.induce (P n)).Connected) →
    (∀ n, ¬ (G.induce (P n)).IsAcyclic) →
    (∀ n, Disjoint (P n) F) → (Pairwise fun i j => Disjoint (P i) (P j)) →
    ∀ r : ℕ → V, (∀ i, r i ∈ P i) →
    ∃ i j, i < j ∧ ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∀ y ∈ F, G.Adj x y → ∃ a ∈ B x, G.Adj a y)

/-- The isolated-end case, with finitely many exterior vertices acting as labels.
Every finite deletion in S leaves a connected set cofinite in S. Every such
connected set still contains a cycle. -/
def H2 : Prop := ∀ (V : Type) [Countable V] (G : SimpleGraph V) (S F : Set V),
    S.Infinite → (G.induce S).Connected → F.Finite →
    (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F) →
    (∀ D ⊆ S, D.Finite → ∃ A ⊆ S \ D, (S \ A).Finite ∧ (G.induce A).Connected) →
    (∀ A ⊆ S, (S \ A).Finite → (G.induce A).Connected → ¬ (G.induce A).IsAcyclic) →
    ∃ B : V → Set V,
      (∀ x ∈ S, B x ⊆ S ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y → ∃ a ∈ B x, G.Adj a y) ∧
      ((∃ w ∈ S, ∀ x ∈ S, w ∉ B x) ∨ (∃ x ∈ S, (B x).Nontrivial) ∨
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y ∧ ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)

/-- The remaining graphs have no countable clique minor. Every connected
infinite region with finite exterior boundary contains a cycle, and splits
past each prescribed finite set into two infinite pieces with no edges
between them. -/
def H3 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (¬ ∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ D : Set V, D.Finite → ¬ (G.induce Dᶜ).IsAcyclic) →
    (∀ X F : Set V, X.Infinite → F.Finite →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ F) →
      ∃ A ⊆ X, A.Infinite ∧ (G.induce A).Connected ∧
        ∀ x ∈ A, ∀ y ∈ X, G.Adj x y → y ∈ A) →
    (∀ S F : Set V, S.Infinite → (G.induce S).Connected → F.Finite →
      (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F) →
      ¬ (G.induce S).IsAcyclic ∧
      ∀ K ⊆ S, K.Finite → K.Nonempty →
        ∃ T ⊆ S, K ⊆ T ∧ T.Finite ∧ (G.induce T).Connected ∧
          ∃ U : Bool → Set V, Disjoint (U false) (U true) ∧
            ∀ b, U b ⊆ S \ T ∧ (U b).Infinite ∧ (G.induce (U b)).Connected ∧
              ∀ x ∈ U b, ∀ y ∈ S \ T, G.Adj x y → y ∈ U b) →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

variable {V : Type} {G : SimpleGraph V}

/-! ## Local models and finite separators -/

/-- Extend a local minor model by the identity. Its only interface obligation
is to preserve edges to the exterior, with witnesses allowed to vary by edge. -/
theorem extend_model {S : Set V} {B : V → Set V}
    (inside : ∀ x ∈ S, B x ⊆ S ∧ (G.induce (B x)).Connected)
    (disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (B x) (B y))
    (adj : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    (outer : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → ∃ a ∈ B x, G.Adj a y)
    (proper : (∃ w ∈ S, ∀ x ∈ S, w ∉ B x) ∨ (∃ x ∈ S, (B x).Nontrivial) ∨
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y ∧ ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) :
    ∃ C, IsSelfMinorModel G C ∧ IsProperModel G C := by
  classical
  let C (x : V) := if x ∈ S then B x else {x}
  have onS (x) (hx : x ∈ S) : C x = B x := if_pos hx
  have offS (x) (hx : x ∉ S) : C x = {x} := if_neg hx
  refine ⟨C, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    by_cases h : x ∈ S
    · rw [onS x h]
      exact (inside x h).2
    rw [offS x h]
    have : Nonempty ({x} : Set V) := ⟨⟨x, rfl⟩⟩
    exact Connected.of_subsingleton
  · intro x y ne
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [onS x hx, onS y hy]
      exact disj x hx y hy ne
    · rw [onS x hx, offS y hy, Set.disjoint_singleton_right]
      exact fun h => hy ((inside x hx).1 h)
    · rw [offS x hx, onS y hy, Set.disjoint_singleton_left]
      exact fun h => hx ((inside y hy).1 h)
    · simp [offS x hx, offS y hy, ne]
  · intro x y e
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [onS x hx, onS y hy]
      exact adj x hx y hy e
    · rw [onS x hx, offS y hy]
      obtain ⟨a, ha, he⟩ := outer x hx y hy e
      exact ⟨a, ha, y, rfl, he⟩
    · rw [offS x hx, onS y hy]
      obtain ⟨a, ha, he⟩ := outer y hy x hx e.symm
      exact ⟨x, rfl, a, ha, he.symm⟩
    · rw [offS x hx, offS y hy]
      exact ⟨x, rfl, y, rfl, e⟩
  · rcases proper with ⟨w, hw, h⟩ | ⟨x, hx, h⟩ | ⟨x,hx,y,hy,ne,na,a,ha,b,hb,e⟩
    · refine Or.inl ⟨w, fun x => ?_⟩
      by_cases hx : x ∈ S
      · rw [onS x hx]
        exact h x hx
      rw [offS x hx, Set.mem_singleton_iff]
      exact fun he => hx (he ▸ hw)
    · exact Or.inr (Or.inl ⟨x, (onS x hx).symm ▸ h⟩)
    · exact Or.inr (Or.inr ⟨x,y,a,b,ne,na,by rwa [onS x hx],by rwa [onS y hy],e⟩)

theorem connected_image {S : Set V} {U : Set S}
    (h : ((G.induce S).induce U).Connected) :
    (G.induce (Subtype.val '' U : Set V)).Connected := by
  let f : (G.induce S).induce U →g G.induce (Subtype.val '' U : Set V) :=
    ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun {_ _} e => e⟩
  apply Connected.map f _ h
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem finite_hull {S D : Set V} (conn : (G.induce S).Connected)
    (sub : D ⊆ S) (fin : D.Finite) (ne : D.Nonempty) :
    ∃ T ⊆ S, D ⊆ T ∧ T.Finite ∧ (G.induce T).Connected := by
  classical
  have p : (Subtype.val ⁻¹' D : Set S).Finite := fin.preimage Subtype.val_injective.injOn
  obtain ⟨x,hx⟩ := ne
  obtain ⟨U,hu,hc⟩ := (G.induce S).extend_finset_to_connected conn.preconnected
    (t := p.toFinset) ⟨⟨x,sub hx⟩,p.mem_toFinset.mpr hx⟩
  refine ⟨_, ?_, ?_, U.finite_toSet.image _, connected_image hc⟩
  · rintro _ ⟨a,_,rfl⟩
    exact a.property
  · exact fun a ha => ⟨⟨a,sub ha⟩, hu (p.mem_toFinset.mpr ha), rfl⟩

theorem touches {S T A : Set V} (conn : (G.induce S).Connected)
    (t : T.Nonempty) (ts : T ⊆ S) (a : A.Nonempty) (asub : A ⊆ S \ T)
    (closed : ∀ x ∈ A, ∀ y ∈ S \ T, G.Adj x y → y ∈ A) :
    ∃ x ∈ A, ∃ y ∈ T, G.Adj x y := by
  by_contra! h
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := t
  have walk {v w : S} (p : (G.induce S).Walk v w) : v.val ∈ A → w.val ∈ A := by
    induction p with
    | nil => exact id
    | @cons v z w e _ ih =>
      intro hv
      have hz : z.val ∉ T := fun ht => h _ hv _ ht e
      exact ih (closed _ hv _ ⟨z.property,hz⟩ e)
  obtain ⟨p⟩ := conn ⟨x,(asub hx).1⟩ ⟨y,ts hy⟩
  exact (asub (walk p hx)).2 hy

/-- In a forest two disjoint connected sets cannot be joined at two different
vertices of the first set. Otherwise the first edge would fail to be a bridge. -/
theorem attachment {S A T : Set V} (acyc : (G.induce S).IsAcyclic)
    (asub : A ⊆ S) (ts : T ⊆ S) (dj : Disjoint A T)
    (ac : (G.induce A).Connected) (tc : (G.induce T).Connected)
    {x y u v : V} (hx : x ∈ A) (hy : y ∈ T) (e : G.Adj x y)
    (hu : u ∈ A) (hv : v ∈ T) (e' : G.Adj u v) : u = x := by
  let X : S := ⟨x,asub hx⟩
  let Y : S := ⟨y,ts hy⟩
  let D := (G.induce S).deleteEdges {s(X,Y)}
  have reach {P : Set V} (ps : P ⊆ S) (pc : (G.induce P).Connected)
      (avoid : x ∉ P ∨ y ∉ P) {a b : V} (ha : a ∈ P) (hb : b ∈ P) :
      D.Reachable ⟨a,ps ha⟩ ⟨b,ps hb⟩ := by
    let f : P → S := fun p => ⟨p.val, ps p.property⟩
    have map : ∀ {p q : P}, (G.induce P).Adj p q → D.Adj (f p) (f q) := by
      intro p q h
      refine deleteEdges_adj.mpr ⟨h,?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      have hp (w : P) : (f w).val ∈ P := w.property
      rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact avoid.elim (fun h => h (h1 ▸ hp p : X.val ∈ P)) (fun h => h (h2 ▸ hp q : Y.val ∈ P))
      · exact avoid.elim (fun h => h (h2 ▸ hp q : X.val ∈ P)) (fun h => h (h1 ▸ hp p : Y.val ∈ P))
    exact (pc ⟨a,ha⟩ ⟨b,hb⟩).map (show G.induce P →g D from ⟨f,map⟩)
  by_contra n
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp acyc (show (G.induce S).Adj X Y from e)
  apply (isBridge_iff.mp bridge)
  have link : D.Adj ⟨u,asub hu⟩ ⟨v,ts hv⟩ := by
    refine deleteEdges_adj.mpr ⟨e',?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h,_⟩|⟨h,_⟩)
    · exact n (congrArg Subtype.val h)
    · have eq : u = y := congrArg Subtype.val h
      exact Set.disjoint_left.mp dj hu (eq.symm ▸ hy)
  exact (reach asub ac (Or.inr (fun h => Set.disjoint_left.mp dj h hy)) hx hu).trans
    (link.reachable.trans (reach ts tc (Or.inl (fun h => Set.disjoint_left.mp dj hx h)) hv hy))

/-! ## Finite labelled trees -/

theorem sublist_match {α : Type} {R : α → α → Prop} {l m : List α}
    (h : List.SublistForall₂ R l m) (hl : l.Nodup) (hm : m.Nodup) :
    ∃ f : α → α, (∀ x ∈ l, f x ∈ m ∧ R x (f x)) ∧ Set.InjOn f {x | x ∈ l} := by
  classical
  induction h with
  | nil => exact ⟨id, by simp, Function.injective_id.injOn⟩
  | @cons_right a l m _ ih =>
    obtain ⟨f,hf,inj⟩ := ih hl (List.nodup_cons.mp hm).2
    exact ⟨f,fun x hx => ⟨List.mem_cons_of_mem _ (hf x hx).1,(hf x hx).2⟩,inj⟩
  | @cons a b l m ab _ ih =>
    obtain ⟨na,la⟩ := List.nodup_cons.mp hl
    obtain ⟨nb,lb⟩ := List.nodup_cons.mp hm
    obtain ⟨f,hf,inj⟩ := ih la lb
    let g (x) := if x = a then b else f x
    have old {x} (hx : x ∈ l) : g x = f x := if_neg (by rintro rfl; exact na hx)
    refine ⟨g,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [g,ab]
      rw [old hx]
      exact ⟨List.mem_cons_of_mem _ (hf _ hx).1,(hf _ hx).2⟩
    · intro x mx y my he
      rcases List.mem_cons.mp mx with rfl|hx <;> rcases List.mem_cons.mp my with rfl|hy
      · rfl
      · rw [old hy] at he
        exact (nb ((show b = f y by simpa [g] using he).symm ▸ (hf y hy).1)).elim
      · rw [old hx] at he
        exact (nb ((show f x = b by simpa [g] using he) ▸ (hf x hx).1)).elim
      · rw [old hx,old hy] at he
        exact inj hx hy he

/-- Minimal bad sequence form of Kruskal's argument. The roots have
finitely many colours. Each object dominates its smaller children, and
an injection matching children suffices when the two root colours agree. -/
theorem rooted_wqo {α γ : Type} [Finite γ] (R : α → α → Prop) [IsPreorder α R]
    (rank : α → ℕ) (colour : α → γ) (kids : α → Finset α)
    (below : ∀ a, ∀ b ∈ kids a, rank b < rank a ∧ R b a)
    (join : ∀ a b, colour a = colour b → ∀ f : α → α,
      (∀ x ∈ kids a, f x ∈ kids b ∧ R x (f x)) → Set.InjOn f ↑(kids a) → R a b) :
    WellQuasiOrdered R := by
  classical
  rw [← Set.partiallyWellOrderedOn_univ_iff,
    Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq rank]
  rintro ⟨f,hf,minimal⟩
  let C := {x | ∃ n, x ∈ kids (f n)}
  have w : C.PartiallyWellOrderedOn R := by
    rw [Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
    intro g hg
    choose p hp using (show ∀ n, ∃ i, g n ∈ kids (f i) from hg.1)
    have existsP : ∃ k, k ∈ Set.range p := Set.range_nonempty _
    let k := Nat.find existsP
    obtain ⟨t,ht⟩ := (show k ∈ Set.range p from Nat.find_spec existsP)
    have lb {i : ℕ} (h : i ∈ Set.range p) : k ≤ i := Nat.find_min' existsP h
    let u (i : ℕ) := if i < k then f i else g (t + (i-k))
    apply minimal k u (fun i h => (if_pos h).symm)
    · have h := (below _ _ (hp t)).1
      rw [ht] at h
      simpa [u] using h
    refine ⟨fun _ => Set.mem_univ _,?_⟩
    intro i j ij e
    by_cases hj : j < k
    · exact hf.2 i j ij (by simpa only [u,if_pos hj,if_pos (ij.trans hj)] using e)
    by_cases hi : i < k
    · let n := t + (j-k)
      have e' : R (f i) (g n) := by simpa only [u,if_pos hi,if_neg hj] using e
      exact hf.2 i (p n) (hi.trans_le (lb (Set.mem_range_self n)))
        (_root_.trans e' (below _ _ (hp n)).2)
    exact hg.2 (t+(i-k)) (t+(j-k)) (by omega)
      (by simpa only [u,if_neg hi,if_neg hj] using e)
  have wl := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ R w
  have wc : (Set.univ : Set γ).PartiallyWellOrderedOn Eq :=
    Set.partiallyWellOrderedOn_univ_iff.mpr (Finite.wellQuasiOrdered Eq)
  obtain ⟨i,j,ij,ec,h⟩ := (wc.prod wl).exists_lt
    (f := fun i => (colour (f i), (kids (f i)).toList)) (fun i =>
      ⟨trivial,fun _ hx => ⟨i,Finset.mem_toList.mp hx⟩⟩)
  obtain ⟨m,hm,inj⟩ := sublist_match h (Finset.nodup_toList _) (Finset.nodup_toList _)
  apply hf.2 i j ij
  apply join _ _ ec m
  · intro x hx
    obtain ⟨mem,e⟩ := hm x (Finset.mem_toList.mpr hx)
    exact ⟨Finset.mem_toList.mp mem,e⟩
  exact fun _ hx _ hy => inj (Finset.mem_toList.mpr hx) (Finset.mem_toList.mpr hy)

theorem expand_patch {A : Set V} {B : V → Set V} (ac : (G.induce A).Connected)
    (con : ∀ x ∈ A, (G.induce (B x)).Connected)
    (join : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v) :
    (G.induce {z | ∃ x ∈ A, z ∈ B x}).Connected := by
  let U := {z | ∃ x ∈ A, z ∈ B x}
  have localR (x : A) (a b : U) (ha : a.val ∈ B x.val) (hb : b.val ∈ B x.val) :
      (G.induce U).Reachable a b := by
    let f : G.induce (B x.val) →g G.induce U :=
      ⟨fun z => ⟨z.val,x.val,x.property,z.property⟩,fun {_ _} h => h⟩
    exact ((con _ x.property) ⟨a.val,ha⟩ ⟨b.val,hb⟩).map f
  have lift {x y : A} (p : (G.induce A).Walk x y) (a b : U)
      (ha : a.val ∈ B x.val) (hb : b.val ∈ B y.val) :
      (G.induce U).Reachable a b := by
    induction p generalizing a with
    | nil => exact localR _ _ _ ha hb
    | @cons x z y e _ ih =>
      obtain ⟨u,hu,v,hv,h⟩ := join _ x.property _ z.property e
      let i : U := ⟨u,x.val,x.property,hu⟩
      let j : U := ⟨v,z.val,z.property,hv⟩
      exact (localR x a i ha hu).trans ((show (G.induce U).Adj i j from h).reachable.trans
        (ih j hv hb))
  obtain ⟨x⟩ := ac.nonempty
  obtain ⟨a⟩ := (con _ x.property).nonempty
  refine {preconnected := ?_, nonempty := ⟨⟨a.val,x.val,x.property,a.property⟩⟩}
  rintro ⟨u,y,hy,hu⟩ ⟨v,z,hz,hv⟩
  exact lift (ac ⟨y,hy⟩ ⟨z,hz⟩).some _ _ hu hv

/-- The components after deleting the root are smaller rooted trees. -/
theorem tree_children {α : Type} (P : α → Set V) (r : α → V)
    (pack : ∀ A : Set V, A.Finite → (G.induce A).IsTree → ∀ x ∈ A, ∃ a, P a = A ∧ r a = x)
    {S : Set V} (fin : S.Finite) (tree : (G.induce S).IsTree) {o : V} (ho : o ∈ S) :
    ∃ K : Finset α,
      (∀ a ∈ K, P a ⊆ S \ {o} ∧ G.Adj (r a) o ∧
        ∀ x ∈ P a, ∀ y ∈ S, G.Adj x y → y ∈ P a ∨ (x = r a ∧ y = o)) ∧
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (P a) (P b)) ∧
      ∀ x ∈ S, x ≠ o → ∃ a ∈ K, x ∈ P a := by
  classical
  let X := S \ {o}
  let H := G.induce X
  have xf : X.Finite := fin.sdiff
  have : Finite X := xf
  let A (c : H.ConnectedComponent) : Set V := Subtype.val '' c.supp
  have sub (c) : A c ⊆ X := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have cl (c) : ∀ x ∈ A c, ∀ y ∈ X, G.Adj x y → y ∈ A c := by
    rintro _ ⟨z,hz,rfl⟩ y hy e
    exact ⟨⟨y,hy⟩,c.mem_supp_of_adj_mem_supp hz e,rfl⟩
  have ac (c : H.ConnectedComponent) : (G.induce (A c)).Connected :=
    connected_image c.connected_toSimpleGraph
  have create (c : H.ConnectedComponent) :
      ∃ a, P a = A c ∧ r a ∈ A c ∧ G.Adj (r a) o := by
    obtain ⟨z,hz,y,hy,e⟩ := touches tree.connected (Set.singleton_nonempty o)
      (Set.singleton_subset_iff.mpr ho) (c.nonempty_supp.image _) (sub c) (cl c)
    have h : y = o := hy
    subst y
    let f : G.induce (A c) →g G.induce S :=
      ⟨fun x => ⟨x.val,(sub c x.property).1⟩,fun {_ _} a => a⟩
    have ha := tree.isAcyclic.comap f
      (fun _ _ h => Subtype.ext (congrArg (fun z : S => z.val) h))
    obtain ⟨a,hs,hr⟩ := pack _ (xf.subset (sub c)) ⟨ac c,ha⟩ z hz
    exact ⟨a,hs,hr.symm ▸ hz,hr.symm ▸ e⟩
  choose t ht mem edge using create
  refine ⟨(Set.finite_range t).toFinset, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨c,rfl⟩ := (Set.finite_range t).mem_toFinset.mp ha
    rw [ht]
    refine ⟨sub c,edge c,?_⟩
    intro x hx y hy e
    by_cases h : y = o
    · subst y
      have : Nonempty ({o} : Set V) := ⟨⟨o,rfl⟩⟩
      exact Or.inr ⟨attachment tree.isAcyclic (fun _ h => (sub c h).1)
        (Set.singleton_subset_iff.mpr ho) (Set.disjoint_left.mpr fun _ h => (sub c h).2)
        (ac c) Connected.of_subsingleton (mem c) rfl (edge c) hx rfl e,rfl⟩
    exact Or.inl (cl c x hx y ⟨hy,h⟩ e)
  · intro a ha b hb ne
    obtain ⟨c,rfl⟩ := (Set.finite_range t).mem_toFinset.mp ha
    obtain ⟨d,rfl⟩ := (Set.finite_range t).mem_toFinset.mp hb
    rw [ht,ht]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    have : y = x := Subtype.ext h
    subst y
    exact ne (congrArg t (ConnectedComponent.eq_of_common_vertex hx hy))
  · intro x hx h
    let y : X := ⟨x,hx,h⟩
    let c := H.connectedComponentMk y
    refine ⟨t c,(Set.finite_range t).mem_toFinset.mpr ⟨c,rfl⟩,?_⟩
    rw [ht]
    exact ⟨y,rfl,rfl⟩

set_option maxHeartbeats 2400000 in
/-- Rooted, finitely labelled finite trees are well-quasi-ordered by minor
models whose root branch contains the new root. Each branch has a vertex
of the original colour, even if it also contains other colours. -/
theorem finite_trees {γ : Type} [Finite γ] (colour : V → γ)
    (Q : ℕ → Set V) (q : ℕ → V) (fin : ∀ i, (Q i).Finite)
    (tree : ∀ i, (G.induce (Q i)).IsTree) (hq : ∀ i, q i ∈ Q i) :
    ∃ i j, i < j ∧ ∃ B : V → Set V, q j ∈ B (q i) ∧
      (∀ x ∈ Q i, B x ⊆ Q j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ Q i, ∀ y ∈ Q i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ Q i, ∀ y ∈ Q i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ Q i, ∃ z ∈ B x, colour z = colour x) := by
  classical
  let α := {p : Set V × V // p.1.Finite ∧ (G.induce p.1).IsTree ∧ p.2 ∈ p.1}
  let P (a : α) := a.val.1
  let r (a : α) := a.val.2
  have hr (a : α) : r a ∈ P a := a.property.2.2
  have pack (A : Set V) (h : A.Finite) (t : (G.induce A).IsTree) (x) (hx : x ∈ A) :
      ∃ a, P a = A ∧ r a = x := ⟨⟨(A,x),h,t,hx⟩,rfl,rfl⟩
  choose K part apart cover using fun a : α =>
    tree_children P r pack a.property.1 a.property.2.1 (hr a)
  let R (i j : α) := ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∃ z ∈ B x, colour z = colour x)
  have singleton (x) : (G.induce {x}).Connected := by
    have : Nonempty ({x} : Set V) := ⟨⟨x,rfl⟩⟩
    exact Connected.of_subsingleton
  have reflR (i) : R i i :=
    ⟨fun x => {x},rfl,fun _ h => ⟨Set.singleton_subset_iff.mpr h,singleton _⟩,
      fun _ _ _ _ ne => Set.disjoint_singleton.mpr ne,
      fun u _ v _ e => ⟨u,rfl,v,rfl,e⟩,fun x _ => ⟨x,rfl,rfl⟩⟩
  have transR (i j k) (h : R i j) (g : R j k) : R i k := by
    obtain ⟨B,hb,lb,db,eb,cb⟩ := h
    obtain ⟨C,hc,lc,dc,ec,cc⟩ := g
    let D (x) := {z | ∃ y ∈ B x, z ∈ C y}
    refine ⟨D,⟨_,hb,hc⟩,?_,?_,?_,?_⟩
    · intro x hx
      have sub := (lb _ hx).1
      refine ⟨?_,expand_patch (lb _ hx).2 (fun _ hy => (lc _ (sub hy)).2)
        (fun _ hy _ hz => ec _ (sub hy) _ (sub hz))⟩
      rintro _ ⟨_,hy,hz⟩
      exact (lc _ (sub hy)).1 hz
    · intro x hx y hy n
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,hu⟩ ⟨b,hb',hv⟩
      have n' : a ≠ b := by
        rintro rfl
        exact Set.disjoint_left.mp (db _ hx _ hy n) ha hb'
      exact Set.disjoint_left.mp (dc _ ((lb _ hx).1 ha) _ ((lb _ hy).1 hb') n') hu hv
    · intro x hx y hy e
      obtain ⟨a,ha,b,hb',he⟩ := eb _ hx _ hy e
      obtain ⟨u,hu,v,hv,edge⟩ := ec _ ((lb _ hx).1 ha) _ ((lb _ hy).1 hb') he
      exact ⟨u,⟨a,ha,hu⟩,v,⟨b,hb',hv⟩,edge⟩
    · intro x hx
      obtain ⟨a,ha,hcol⟩ := cb _ hx
      obtain ⟨b,hb',hc'⟩ := cc _ ((lb _ hx).1 ha)
      exact ⟨b,⟨a,ha,hb'⟩,hc'.trans hcol⟩
  have : IsPreorder α R := { refl := reflR, trans := transR }
  let rank (a) := (P a).ncard
  have below (a) (b) (h : b ∈ K a) : rank b < rank a ∧ R b a := by
    have sub := (part a b h).1
    have lt : P b ⊂ P a :=
      ⟨fun _ hx => (sub hx).1,fun hs => (sub (hs (hr a))).2 rfl⟩
    let B (x) := {z | z = x ∨ x = r b ∧ z = r a}
    refine ⟨Set.ncard_lt_ncard lt a.property.1,B,Or.inr ⟨rfl,rfl⟩,?_,?_,
      fun x _ y _ e => ⟨x,Or.inl rfl,y,Or.inl rfl,e⟩,fun x _ => ⟨x,Or.inl rfl,rfl⟩⟩
    · intro x hx
      constructor
      · rintro z (rfl | ⟨_,rfl⟩)
        · exact lt.1 hx
        · exact hr a
      by_cases eq : x = r b
      · subst x
        have eqB : B (r b) = {r b,r a} := by ext; simp [B]
        rw [eqB]
        exact G.induce_pair_connected_of_adj (part a b h).2.1
      have eqB : B x = {x} := by ext; simp [B,eq]
      rw [eqB]
      exact singleton _
    · intro x hx y hy ne
      apply Set.disjoint_left.mpr
      rintro z (rfl|⟨ex,rfl⟩) (e|⟨ey,e⟩)
      · exact ne e
      · exact (sub hx).2 e
      · exact (sub hy).2 e.symm
      · exact ne (ex.trans ey.symm)
  have join (a b) (same : colour (r a) = colour (r b)) (f : α → α)
      (hf : ∀ x ∈ K a, f x ∈ K b ∧ R x (f x)) (inj : Set.InjOn f ↑(K a)) : R a b := by
    choose! B root loc dis adj col using fun i hi => (hf i hi).2
    let D (x : V) := {z | x = r a ∧ z = r b ∨ ∃ i ∈ K a, x ∈ P i ∧ z ∈ B i x}
    have eqR : D (r a) = {r b} := by
      ext z
      constructor
      · rintro (⟨_,e⟩|⟨i,hi,hx,_⟩)
        · exact e
        · exact ((part a i hi).1 hx).2 rfl |>.elim
      exact fun h => Or.inl ⟨rfl,h⟩
    have eqB {i x} (hi : i ∈ K a) (hx : x ∈ P i) : D x = B i x := by
      ext z
      constructor
      · rintro (⟨e,_⟩|⟨j,hj,hx',hz⟩)
        · exact ((part a i hi).1 hx).2 e |>.elim
        have : j = i := by
          by_contra n
          exact Set.disjoint_left.mp (apart a j hj i hi n) hx' hx
        rwa [this] at hz
      exact fun h => Or.inr ⟨i,hi,hx,h⟩
    have spec (x) (hx : x ∈ P a) : (D x ⊆ P b ∧ (G.induce (D x)).Connected) ∧
        ∃ z ∈ D x, colour z = colour x := by
      by_cases h : x = r a
      · subst x
        rw [eqR]
        exact ⟨⟨Set.singleton_subset_iff.mpr (hr b),singleton _⟩,_,rfl,same.symm⟩
      obtain ⟨i,hi,hx'⟩ := cover a x hx h
      rw [eqB hi hx']
      exact ⟨⟨fun _ hz => ((part b _ (hf i hi).1).1 ((loc i hi x hx').1 hz)).1,
        (loc i hi x hx').2⟩,col i hi _ hx'⟩
    have edges (x) (hx : x ∈ P a) (n : x ≠ r a) (y) (hy : y ∈ P a) (e : G.Adj x y) :
        ∃ u ∈ D x, ∃ v ∈ D y, G.Adj u v := by
      obtain ⟨i,hi,hx'⟩ := cover a x hx n
      rw [eqB hi hx']
      rcases (part a i hi).2.2 x hx' y hy e with hy'|⟨ex,ey⟩
      · rw [eqB hi hy']
        exact adj i hi _ hx' _ hy' e
      rw [ex,ey,eqR]
      exact ⟨_,root i hi,_,rfl,(part b _ (hf i hi).1).2.1⟩
    refine ⟨D,Or.inl ⟨rfl,rfl⟩,fun x h => (spec x h).1,?_,?_,fun x h => (spec x h).2⟩
    · intro x hx y hy n
      apply Set.disjoint_left.mpr
      rintro z (⟨ex,rfl⟩|⟨i,hi,xi,zi⟩) (⟨ey,ez⟩|⟨j,hj,yj,zj⟩)
      · exact n (ex.trans ey.symm)
      · exact ((part b _ (hf j hj).1).1 ((loc j hj y yj).1 zj)).2 rfl
      · exact ((part b _ (hf i hi).1).1 ((loc i hi x xi).1 zi)).2 ez
      · by_cases eq : i = j
        · subst j
          exact Set.disjoint_left.mp (dis i hi _ xi _ yj n) zi zj
        exact Set.disjoint_left.mp
          (apart b _ (hf i hi).1 _ (hf j hj).1 (fun h => eq (inj hi hj h)))
          ((loc i hi x xi).1 zi) ((loc j hj y yj).1 zj)
    · intro x hx y hy e
      by_cases h : x = r a
      · obtain ⟨v,hv,u,hu,edge⟩ := edges y hy (fun he => e.ne (h.trans he.symm)) x hx e.symm
        exact ⟨u,hu,v,hv,edge.symm⟩
      exact edges x hx h y hy e
  exact rooted_wqo R rank (colour ∘ r) K below join
    (fun i => ⟨(Q i,q i),fin i,tree i,hq i⟩)

/-! ## Finite pieces at a common separator -/

theorem acyclic_sub {A S : Set V} (h : (G.induce S).IsAcyclic) (sub : A ⊆ S) :
    (G.induce A).IsAcyclic := by
  let f : G.induce A →g G.induce S := ⟨fun x => ⟨x.val,sub x.property⟩,fun {_ _} a => a⟩
  exact h.comap f (fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) he))

theorem pruned_connected {X C : Set V} (conn : (G.induce X).Connected)
    {r : V} (hr : r ∈ X \ C) (gate : ∀ u ∈ X \ C, ∀ v ∈ C, G.Adj u v → u = r) :
    (G.induce (X \ C)).Connected := by
  let D := G.induce (X \ C)
  let a : ↥(X \ C) := ⟨r,hr⟩
  have aux {x y : X} (p : (G.induce X).Walk x y) :
      ∀ h : x.val ∈ X \ C, D.Reachable ⟨x.val,h⟩ a ∨ y.val ∈ X \ C ∧
        ∀ k : y.val ∈ X \ C, D.Reachable ⟨x.val,h⟩ ⟨y.val,k⟩ := by
    induction p with
    | nil => exact fun h => Or.inr ⟨h,fun _ => .rfl⟩
    | @cons u v w e _ ih =>
      intro h
      by_cases hv : v.val ∈ C
      · have eq : (⟨u.val,h⟩ : ↥(X \ C)) = a := Subtype.ext (gate _ h _ hv e)
        exact Or.inl (by rw [eq])
      have k : v.val ∈ X \ C := ⟨v.property,hv⟩
      have edge : D.Adj ⟨u.val,h⟩ ⟨v.val,k⟩ := e
      exact (ih k).imp (edge.reachable.trans ·)
        (fun h => ⟨h.1,fun k => edge.reachable.trans (h.2 k)⟩)
  apply D.connected_iff_exists_forall_reachable.mpr
  refine ⟨a,?_⟩
  rintro ⟨x,hx⟩
  have h := aux (conn ⟨x,hx.1⟩ ⟨r,hr.1⟩).some hx
  exact (h.elim id fun p => p.2 hr).symm

/-- We need the comparison input only for a subsequence of cyclic pieces.
The acyclic case follows from the rooted tree comparison above. -/
theorem compare_pieces {F : Set V} (hf : F.Finite) (P : ℕ → Set V)
    (cmp : H1 ∨ ∀ i, (G.induce (P i)).IsAcyclic)
    (fin : ∀ i, (P i).Finite) (con : ∀ i, (G.induce (P i)).Connected)
    (away : ∀ i, Disjoint (P i) F) (apart : Pairwise fun i j => Disjoint (P i) (P j))
    (r : ℕ → V) (hr : ∀ i, r i ∈ P i) :
    ∃ i j, i < j ∧ ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∀ y ∈ F, G.Adj x y → ∃ a ∈ B x, G.Adj a y) := by
  classical
  let T := {i | (G.induce (P i)).IsAcyclic}
  obtain ⟨s,trees|cycles⟩ := Nat.exists_subseq_of_forall_mem_union (s := T) (t := Tᶜ)
    id (fun i => Classical.em (i ∈ T))
  · have : Finite F := hf
    let colour (x : V) : Set F := {y | G.Adj x y.val}
    obtain ⟨i,j,lt,B,root,loc,dis,adj,col⟩ := finite_trees (G := G) colour
      (P ∘ s) (r ∘ s) (fun _ => fin _) (fun i => ⟨con _,trees i⟩) (fun _ => hr _)
    refine ⟨s i,s j,s.strictMono lt,B,root,loc,dis,adj,?_⟩
    intro x hx y hy e
    obtain ⟨z,hz,hc⟩ := col x hx
    refine ⟨z,hz,?_⟩
    change (⟨y,hy⟩ : F) ∈ colour z
    rwa [hc]
  rcases cmp with cmp | acyc
  · obtain ⟨i,j,lt,h⟩ := cmp V G F hf (P ∘ s) (fun _ => fin _) (fun _ => con _)
      cycles (fun _ => away _) (fun _ _ h => apart (s.injective.ne h)) (r ∘ s) (fun _ => hr _)
    exact ⟨s i,s j,s.strictMono lt,h⟩
  exact (cycles 0 (acyc _)).elim

/-- Shift a sequence of finite pieces without changing the separator.
The subsequence argument is also used in R4, here with fixed singleton roots. -/
theorem finite_shift {F : Set V} (hf : F.Finite) (P : ℕ → Set V)
    (cmp : H1 ∨ ∀ i, (G.induce (P i)).IsAcyclic)
    (fin : ∀ i, (P i).Finite) (con : ∀ i, (G.induce (P i)).Connected)
    (ne : ∀ i, (P i).Nonempty)
    (away : ∀ i, Disjoint (P i) F)
    (apart : Pairwise fun i j => Disjoint (P i) (P j))
    (closed : ∀ i, ∀ x ∈ P i, ∀ y, G.Adj x y → y ∈ P i ∨ y ∈ F) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  choose r hr using ne
  let R (i j : ℕ) := ∃ B : V → Set V,
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∀ y ∈ F, G.Adj x y → ∃ a ∈ B x, G.Adj a y)
  have chain : ∃ t : ℕ ↪o ℕ, ∀ i, R (t i) (t (i+1)) := by
    obtain ⟨t, good | bad⟩ := exists_increasing_or_nonincreasing_subseq' R id
    · exact ⟨t, good⟩
    obtain ⟨i,j,hij,B,_,h⟩ := compare_pieces hf (P ∘ t)
      (cmp.imp_right fun h _ => h _) (fun i => fin _) (fun i => con _) (fun i => away _)
      (fun _ _ h => apart (t.injective.ne h)) (r ∘ t) (fun _ => hr _)
    exact (bad i j hij ⟨B,h⟩).elim
  obtain ⟨t,ht⟩ := chain
  unfold R at ht
  choose B hB using ht
  let S := ⋃ i, P (t i)
  let C (x : V) := ⋃ i, ⋃ (_ : x ∈ P (t i)), B i x
  have dj {i j : ℕ} (h : i ≠ j) := apart (t.injective.ne h)
  have eq {x i} (hx : x ∈ P (t i)) : C x = B i x := by
    ext z
    simp only [C, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j,hj,hz⟩
      have : j = i := by
        by_contra h
        exact Set.disjoint_left.mp (dj h) hj hx
      rwa [this] at hz
    · exact fun hz => ⟨i,hx,hz⟩
  have noF {x} (hx : x ∈ S) : x ∉ F := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact fun h => Set.disjoint_left.mp (away _) hi h
  apply extend_model (S := S) (B := C)
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [eq hi]
    exact ⟨((hB i).1 x hi).1.trans (Set.subset_iUnion (fun j => P (t j)) (i+1)),
      ((hB i).1 x hi).2⟩
  · intro x hx y hy n
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    rw [eq hi, eq hj]
    by_cases h : i = j
    · subst j
      exact (hB i).2.1 x hi y hj n
    exact (dj (show i + 1 ≠ j + 1 by omega)).mono ((hB i).1 x hi).1 ((hB j).1 y hj).1
  · intro x hx y hy e
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have hj := (closed _ x hi y e).resolve_right (noF hy)
    rw [eq hi, eq hj]
    exact (hB i).2.2.1 x hi y hj e
  · intro x hx y hy e
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [eq hi]
    exact (hB i).2.2.2 x hi y ((closed _ x hi y e).resolve_left
      (fun h => hy (Set.mem_iUnion.mpr ⟨i,h⟩))) e
  · let w := r (t 0)
    have hw : w ∈ P (t 0) := hr _
    refine Or.inl ⟨w, Set.mem_iUnion.mpr ⟨0,hw⟩, ?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [eq hi]
    exact fun h => Set.disjoint_left.mp (dj (Nat.succ_ne_zero i)) (((hB i).1 x hi).1 h) hw

/-- Under failure of the conclusion, any infinite set with finite external
neighbourhood contains an infinite component. -/
theorem large_component {X : Set V} (cmp : H1 ∨ (G.induce X).IsAcyclic)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    {F : Set V} (inf : X.Infinite) (fin : F.Finite)
    (closed : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ F) :
    ∃ A ⊆ X, A.Infinite ∧ (G.induce A).Connected ∧
      ∀ x ∈ A, ∀ y ∈ X, G.Adj x y → y ∈ A := by
  classical
  let P (c : (G.induce X).ConnectedComponent) : Set V := Subtype.val '' c.supp
  have sub (c) : P c ⊆ X := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have cl (c) : ∀ x ∈ P c, ∀ y ∈ X, G.Adj x y → y ∈ P c := by
    rintro _ ⟨x,hx,rfl⟩ y hy e
    exact ⟨⟨y,hy⟩, c.mem_supp_of_adj_mem_supp hx e, rfl⟩
  by_cases h : ∃ c, (P c).Infinite
  · obtain ⟨c,hc⟩ := h
    exact ⟨P c, sub c, hc, connected_image c.connected_toSimpleGraph, cl c⟩
  have small (c) : (P c).Finite := by
    by_contra hc
    exact h ⟨c,hc⟩
  have : Infinite (G.induce X).ConnectedComponent := by
    refine ⟨fun hfin => inf ((Set.finite_iUnion small).subset ?_)⟩
    intro x hx
    let a : X := ⟨x,hx⟩
    exact Set.mem_iUnion.mpr ⟨(G.induce X).connectedComponentMk a, a, rfl, rfl⟩
  let t := Infinite.natEmbedding (G.induce X).ConnectedComponent
  exfalso
  apply bad
  apply finite_shift (fin.sdiff : (F \ X).Finite) (P ∘ t)
    (cmp.imp_right fun h i => acyclic_sub h (sub (t i))) (fun _ => small _)
  · exact fun i => connected_image (t i).connected_toSimpleGraph
  · intro i
    exact (t i).nonempty_supp.image _
  · intro i
    exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (sub (t i) hx)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have : y = x := Subtype.ext eq
    subst y
    exact hij (t.injective (ConnectedComponent.eq_of_common_vertex hx hy))
  · intro i x hx y e
    by_cases hy : y ∈ X
    · exact Or.inl (cl _ x hx y hy e)
    exact Or.inr ⟨(closed _ (sub _ hx) _ e).resolve_left hy,hy⟩

/-! ## One-ended tree regions -/

-- uses note #2394007
-- Pott's ray scheduling argument, adapted to comparisons on increasing
-- subsequences. Reflexivity handles positions before the recurrent tail.
theorem schedule (R : ℕ → ℕ → Prop) (refl : ∀ i, R i i)
    (pair : ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ R (s i) (s j)) :
    ∃ b e : ℕ → ℕ, StrictMono b ∧ (∀ i, b i ≤ e i) ∧ (∀ i, b (i+1) = e i+1) ∧
      (∀ i, R i (e i)) ∧ ∃ i, b i < e i := by
  classical
  have tail : ∃ k, ∀ i ≥ k, ∀ n, ∃ j > n, R i j := by
    by_contra! h
    choose a ha c hc using h
    let u : ℕ → ℕ := Nat.rec 0 (fun _ m => c m + 1)
    have step (i : ℕ) : c (u i) < u (i+1) := Nat.lt_succ_self _
    have inc : StrictMono (a ∘ u) := by
      apply strictMono_nat_of_lt_succ
      intro i
      exact (le_of_not_gt (fun h => hc (u i) _ h (refl _))).trans_lt
        ((step i).trans_le (ha (u (i+1))))
    obtain ⟨i,j,hij,rel⟩ := pair _ inc
    exact hc (u i) (a (u j)) (((step i).trans_le (ha (u (i+1)))).trans_le
      (inc.monotone (Nat.succ_le_of_lt hij))) rel
  obtain ⟨k,hk⟩ := tail
  let f (i m : ℕ) := if h : k ≤ i then (hk i h m).choose else i
  let b : ℕ → ℕ := Nat.rec 0 (fun i m => f i m + 1)
  have small (i : ℕ) (hi : i ≤ k) : b i = i := by
    induction i with
    | zero => rfl
    | succ i _ =>
      change f i (b i) + 1 = i+1
      simp [f, show ¬ k ≤ i by omega]
  have specs (i : ℕ) : b i ≤ f i (b i) ∧ R i (f i (b i)) := by
    dsimp [f]
    split
    · rename_i h
      exact ⟨(hk i h (b i)).choose_spec.1.le, (hk i h (b i)).choose_spec.2⟩
    · exact ⟨(small i (by omega)).le, refl i⟩
  refine ⟨b, fun i => f i (b i), strictMono_nat_of_lt_succ (fun i =>
    Nat.lt_succ_of_le (specs i).1), fun i => (specs i).1, fun _ => rfl,
    fun i => (specs i).2, k, ?_⟩
  dsimp [f]
  rw [dif_pos le_rfl]
  exact (hk k le_rfl (b k)).choose_spec.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/opg-seymours-self-minor-conjecture.R2.H2.R1.lean#L222-L238 (via LTS Wiki)
theorem connected_interval {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (a b : ℕ) (lt : a < b) :
    (G.induce (r '' Set.Ico a b)).Connected := by
  let S := r '' Set.Ico a b
  let vertex (j : ℕ) (lo : a ≤ j) (hi : j < b) : S := ⟨r j,⟨j,⟨lo,hi⟩,rfl⟩⟩
  have reach (j : ℕ) (lo : a ≤ j) (hi : j < b) :
      (G.induce S).Reachable (vertex a le_rfl lt) (vertex j lo hi) := by
    induction j, lo using Nat.le_induction with
    | base => exact .rfl
    | succ j lower ih =>
      have hi' : j < b := by omega
      have edge : (G.induce S).Adj (vertex j lower hi') (vertex (j+1) (by omega) hi) := ray j
      exact (ih hi').trans edge.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨vertex a le_rfl lt, ?_⟩
  rintro ⟨_,j,⟨lo,hi⟩,rfl⟩
  exact reach j lo hi

set_option maxHeartbeats 1300000 in
/-- Minor comparison of rooted finite pieces suffices along a ray. Each
selected piece receives the skipped interval of roots on its left. -/
theorem ray_pieces {F : Set V} (hf : F.Finite)
    (P : ℕ → Set V) (trees : ∀ i, (G.induce (P i)).IsAcyclic) (r : ℕ → V) (hr : ∀ i, r i ∈ P i)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (fin : ∀ i, (P i).Finite) (con : ∀ i, (G.induce (P i)).Connected)
    (away : ∀ i, Disjoint (P i) F)
    (apart : Pairwise fun i j => Disjoint (P i) (P j))
    (cross : ∀ i j, i < j → ∀ x ∈ P i, ∀ y ∈ P j, G.Adj x y →
       x = r i ∧ y = r j ∧ j = i+1)
    (closed : ∀ x ∈ ⋃ i, P i, ∀ y, G.Adj x y → y ∈ ⋃ i, P i ∨ y ∈ F) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let R (i j : ℕ) := ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∀ y ∈ F, G.Adj x y → ∃ a ∈ B x, G.Adj a y)
  have refl (i) : R i i := by
    refine ⟨fun x => {x},rfl,?_,?_,?_,?_⟩
    · intro x hx
      have : Nonempty ({x} : Set V) := ⟨⟨x,rfl⟩⟩
      exact ⟨Set.singleton_subset_iff.mpr hx,Connected.of_subsingleton⟩
    · exact fun _ _ _ _ ne => Set.disjoint_singleton.mpr ne
    · exact fun x _ y _ e => ⟨x,rfl,y,rfl,e⟩
    · exact fun x _ _ _ e => ⟨x,rfl,e⟩
  have pair (s : ℕ → ℕ) (hs : StrictMono s) : ∃ i j, i < j ∧ R (s i) (s j) :=
    compare_pieces hf (P ∘ s) (Or.inr fun i => trees (s i)) (fun _ => fin _) (fun _ => con _) (fun _ => away _)
      (fun _ _ h => apart (hs.injective.ne h)) (r ∘ s) (fun _ => hr _)
  obtain ⟨b,e,inc,le,next,fit,k,hk⟩ := schedule R refl pair
  unfold R at fit
  choose B root loc dis adj port using fit
  let q : ℕ ↪ V := ⟨r, fun i j he => by
    by_contra h
    exact Set.disjoint_left.mp (apart h) (hr i) (he.symm ▸ hr j)⟩
  let I (i) := q '' Set.Ico (b i) (b (i+1))
  let U := ⋃ i, P i
  let C (i) (x) := if x = r i then B i x ∪ I i else B i x
  let A (x) := ⋃ i, ⋃ (_ : x ∈ P i), C i x
  have eq {x i} (hx : x ∈ P i) : A x = C i x := by
    ext z
    simp only [A, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j,hj,hz⟩
      have : j = i := by
        by_contra h
        exact Set.disjoint_left.mp (apart h) hj hx
      rwa [this] at hz
    · exact fun h => ⟨i,hx,h⟩
  have incl (i x) : B i x ⊆ C i x := by
    unfold C
    split
    · exact Set.subset_union_left
    · exact Set.Subset.rfl
  have tip (i) : e i ∈ Set.Ico (b i) (b (i+1)) :=
    ⟨le i,by rw [next]; exact Nat.lt_succ_self _⟩
  have line (i) : I i ⊆ C i (r i) := by
    simp only [C,if_pos rfl]
    exact Set.subset_union_right
  have casesC {i x z} (h : z ∈ C i x) : z ∈ B i x ∨ x = r i ∧ z ∈ I i := by
    unfold C at h
    split at h
    · exact h.imp_right fun hz => ⟨by assumption,hz⟩
    · exact Or.inl h
  have place {i x z} (hx : x ∈ P i) (h : z ∈ C i x) :
      ∃ j ∈ Set.Ico (b i) (b (i+1)), z ∈ P j := by
    rcases casesC h with hb | ⟨_,j,hj,rfl⟩
    · exact ⟨_,tip i,(loc i x hx).1 hb⟩
    · exact ⟨j,hj,hr j⟩
  have overlap {i x y z} (hx : x ∈ P i) (hy : y ∈ P i)
      (hz : z ∈ B i x) (hw : z ∈ C i y) : x = y := by
    rcases casesC hw with h | ⟨rfl,j,_,hj⟩
    · by_contra n
      exact Set.disjoint_left.mp (dis i x hx y hy n) hz h
    change r j = z at hj
    have same : j = e i := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) (hr j) (hj.symm ▸ (loc i x hx).1 hz)
    subst j
    by_contra ne
    exact Set.disjoint_left.mp (dis i x hx _ hy ne) hz (hj ▸ root i)
  have forward (i j) (lt : i < j) (x) (hx : x ∈ P i) (y) (hy : y ∈ P j) (a : G.Adj x y) :
      ∃ u ∈ C i x, ∃ v ∈ C j y, G.Adj u v := by
    obtain ⟨rfl,rfl,rfl⟩ := cross i j lt x hx y hy a
    refine ⟨_,incl _ _ (root i),r (e i+1),line _ ?_,ray (e i)⟩
    exact ⟨_,⟨(next i).le, (next i).symm.trans_lt (inc (Nat.lt_succ_self _))⟩,rfl⟩
  apply extend_model (S := U) (B := A)
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [eq hi]
    constructor
    · intro z hz
      obtain ⟨j,_,hj⟩ := place hi hz
      exact Set.mem_iUnion.mpr ⟨j,hj⟩
    unfold C
    by_cases h : x = r i
    · rw [if_pos h]
      subst x
      exact G.induce_union_connected (loc _ _ hi).2.preconnected
        (connected_interval G q ray _ _ (inc (Nat.lt_succ_self i))).preconnected
        ⟨_,root i,_,tip i,rfl⟩
    · rw [if_neg h]
      exact (loc _ _ hi).2
  · intro x hx y hy ne
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    rw [eq hi, eq hj]
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨m,⟨ml,mu⟩,hm⟩ := place hi hz
    obtain ⟨n,⟨nl,nu⟩,hn⟩ := place hj hw
    have : m = n := by
      by_contra h
      exact Set.disjoint_left.mp (apart h) hm hn
    subst n
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact mu.not_ge ((inc.monotone lt).trans nl)
    · rcases casesC hz with h | ⟨ex,_⟩
      · exact ne (overlap hi hj h hw)
      rcases casesC hw with h | ⟨ey,_⟩
      · exact ne (overlap hj hi h hz).symm
      exact ne (ex.trans ey.symm)
    · exact nu.not_ge ((inc.monotone gt).trans ml)
  · intro x hx y hy a
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    rw [eq hi,eq hj]
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact forward i j lt x hi y hj a
    · obtain ⟨u,hu,v,hv,h⟩ := adj i _ hi _ hj a
      exact ⟨u,incl _ _ hu,v,incl _ _ hv,h⟩
    obtain ⟨u,hu,v,hv,h⟩ := forward j i gt y hj x hi a.symm
    exact ⟨v,hv,u,hu,h.symm⟩
  · intro x hx y hy a
    have yf := (closed _ hx _ a).resolve_left hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨u,hu,h⟩ := port _ _ hi _ yf a
    rw [eq hi]
    exact ⟨u,incl _ _ hu,h⟩
  · refine Or.inr (Or.inl ⟨r k,Set.mem_iUnion.mpr ⟨k,hr k⟩,?_⟩)
    rw [eq (hr k)]
    exact ⟨q (b k),line k ⟨_,⟨le_rfl,inc (Nat.lt_succ_self _)⟩,rfl⟩,
      q (e k),line k ⟨_,tip k,rfl⟩,q.injective.ne hk.ne⟩

theorem closed_connected {A C : Set V} (conn : (G.induce A).Connected)
    (meet : (A ∩ C).Nonempty)
    (step : ∀ x ∈ C, ∀ y ∈ A, G.Adj x y → y ∈ C) : A ⊆ C := by
  obtain ⟨x,hx,hc⟩ := meet
  have aux {a b : A} (p : (G.induce A).Walk a b) : a.val ∈ C → b.val ∈ C := by
    induction p with
    | nil => exact id
    | @cons v w z e _ ih => exact fun h => ih (step _ h _ w.property e)
  intro y hy
  exact aux (conn ⟨x,hx⟩ ⟨y,hy⟩).some hc

/-- Cut a one-ended tree at its root. The infinite component is cofinite
and is joined to the finite remainder by exactly one edge. -/
theorem prune (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    {S F : Set V} (acyc : (G.induce S).IsAcyclic)
    (fin : F.Finite) (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F)
    (one : ∀ D ⊆ S, D.Finite → ∃ A ⊆ S \ D, (S \ A).Finite ∧ (G.induce A).Connected)
    {X : Set V} (xs : X ⊆ S) (inf : X.Infinite) (cof : (S \ X).Finite)
    (conn : (G.induce X).Connected) {x : V} (hx : x ∈ X) :
    ∃ C ⊆ X \ {x}, C.Infinite ∧ (S \ C).Finite ∧ (G.induce C).Connected ∧
      ∃ c ∈ C, G.Adj x c ∧
        ∀ u ∈ X \ C, ∀ v ∈ C, G.Adj u v → u = x ∧ v = c := by
  classical
  let D := insert x (S \ X)
  have ds : D ⊆ S := Set.insert_subset (xs hx) Set.sdiff_subset
  have df : D.Finite := cof.insert _
  have cl : ∀ a ∈ X \ {x}, ∀ b, G.Adj a b → b ∈ X \ {x} ∨ b ∈ F ∪ D := by
    intro a ha b e
    by_cases h : b ∈ D
    · exact Or.inr (Or.inr h)
    rcases closed _ (xs ha.1) _ e with hb|hb
    · exact Or.inl ⟨by by_contra n; exact h (Or.inr ⟨hb,n⟩), fun he => h (Or.inl he)⟩
    exact Or.inr (Or.inl hb)
  obtain ⟨C,cs,ci,cc,ccl⟩ := large_component
    (Or.inr (acyclic_sub acyc (fun _ h => xs h.1))) bad (inf.sdiff (Set.finite_singleton x))
    (fin.union df) cl
  obtain ⟨A,asub,af,ac⟩ := one D ds df
  have ax : A ⊆ X \ {x} := by
    intro a ha
    obtain ⟨hs,hd⟩ := asub ha
    exact ⟨by by_contra n; exact hd (Or.inr ⟨hs,n⟩), fun he => hd (Or.inl he)⟩
  have ca : A ⊆ C := by
    obtain ⟨a,ha,na⟩ := ci.exists_notMem_finite af
    have mem : a ∈ A := by
      by_contra h
      exact na ⟨xs (cs ha).1,h⟩
    exact closed_connected ac ⟨a,mem,ha⟩ (fun u hu v hv => ccl u hu v (ax hv))
  obtain ⟨c,hc,y,hy,e⟩ := touches conn (Set.singleton_nonempty x)
    (Set.singleton_subset_iff.mpr hx) ci.nonempty cs ccl
  obtain rfl : y = x := hy
  refine ⟨C,cs,ci,af.subset (fun _ h => ⟨h.1,fun h' => h.2 (ca h')⟩),cc,c,hc,e.symm,?_⟩
  intro u hu v hv edge
  have ux : u = y := by
    by_contra n
    exact hu.2 (ccl _ hv _ ⟨hu.1,n⟩ edge.symm)
  subst u
  have : Nonempty ({y} : Set V) := ⟨⟨y,rfl⟩⟩
  exact ⟨rfl,attachment acyc (fun _ h => xs (cs h).1)
    (Set.singleton_subset_iff.mpr (xs hx))
    (Set.disjoint_left.mpr fun _ h => (cs h).2) cc Connected.of_subsingleton
    hc rfl e hv rfl edge.symm⟩

set_option maxHeartbeats 1000000 in
/-- Repeated pruning gives finite rooted pieces with no other cross edges.
The union is closed in S, so no exhaustion or uniform size bound is needed. -/
theorem one_tree (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    {S F : Set V} (inf : S.Infinite) (conn : (G.induce S).Connected)
    (fin : F.Finite) (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F)
    (one : ∀ D ⊆ S, D.Finite → ∃ A ⊆ S \ D, (S \ A).Finite ∧ (G.induce A).Connected) :
    ¬ (G.induce S).IsAcyclic := by
  classical
  intro acyc
  let α := {p : Set V × V // p.1 ⊆ S ∧ p.1.Infinite ∧ (S \ p.1).Finite ∧
    (G.induce p.1).Connected ∧ p.2 ∈ p.1}
  have step (p : α) : ∃ q : α, q.val.1 ⊆ p.val.1 \ {p.val.2} ∧ G.Adj p.val.2 q.val.2 ∧
      ∀ u ∈ p.val.1 \ q.val.1, ∀ v ∈ q.val.1, G.Adj u v → u = p.val.2 ∧ v = q.val.2 := by
    obtain ⟨ps,pi,pf,pc,hp⟩ := p.property
    obtain ⟨C,cs,ci,cf,cc,c,hc,e,h⟩ := prune bad acyc fin closed one ps pi pf pc hp
    exact ⟨⟨(C,c),fun _ h => ps (cs h).1,ci,cf,cc,hc⟩,cs,e,h⟩
  choose f sub link sep using step
  obtain ⟨x,hx⟩ := inf.nonempty
  let start : α := ⟨(S,x),Set.Subset.rfl,inf,by simp,conn,hx⟩
  let p : ℕ → α := Nat.rec start (fun _ a => f a)
  let X (i) := (p i).val.1
  let r (i) := (p i).val.2
  let P (i) := X i \ X (i+1)
  have down (i) : X (i+1) ⊆ X i \ {r i} := sub _
  have dec : Antitone X := antitone_nat_of_succ_le fun i _ h => (down i h).1
  have hr (i) : r i ∈ P i :=
    ⟨(p i).property.2.2.2.2,fun h => (down i h).2 rfl⟩
  have ps (i) : P i ⊆ S := fun _ h => (p i).property.1 h.1
  have dis (i j) (lt : i < j) : Disjoint (P i) (P j) :=
    Set.disjoint_left.mpr fun _ a b => a.2 (dec lt b.1)
  have first (i) : S \ X i ⊆ ⋃ j, P j := by
    induction i with
    | zero => exact fun _ h => (h.2 h.1).elim
    | succ i ih =>
      intro y hy
      by_cases h : y ∈ X i
      · exact Set.mem_iUnion.mpr ⟨i,h,hy.2⟩
      exact ih ⟨hy.1,h⟩
  apply bad
  apply ray_pieces (fin.sdiff : (F \ S).Finite) P (fun i => acyclic_sub acyc (ps i)) r hr (fun i => link (p i))
  · intro i
    exact (p (i+1)).property.2.2.1.subset (fun _ h => ⟨ps i h,h.2⟩)
  · intro i
    exact pruned_connected (p i).property.2.2.2.1 (hr i)
      (fun _ hu _ hv e => (sep (p i) _ hu _ hv e).1)
  · exact fun i => Set.disjoint_left.mpr fun _ h k => k.2 (ps i h)
  · exact fun i j ne => (lt_or_gt_of_ne ne).elim (dis i j) (fun h => (dis j i h).symm)
  · intro i j lt a ha b hb e
    obtain ⟨ea,eb⟩ := sep (p i) _ ha _ (dec lt hb.1) e
    change b = r (i+1) at eb
    have eq : j = i+1 := by
      by_contra h
      exact (hr (i+1)).2 (dec (show i+1+1 ≤ j by omega) (eb ▸ hb.1))
    subst j
    exact ⟨ea,eb,rfl⟩
  · intro a ha b e
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    by_cases h : b ∈ S
    · left
      by_cases hb : b ∈ X (i+1)
      · have he : b = r (i+1) := (sep (p i) _ hi _ hb e).2
        exact Set.mem_iUnion.mpr ⟨i+1,he.symm ▸ hr (i+1)⟩
      exact first (i+1) ⟨h,hb⟩
    exact Or.inr ⟨(closed _ (ps i hi) _ e).resolve_left h,h⟩

theorem cycles_at_end (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    {S F : Set V} (inf : S.Infinite) (fin : F.Finite)
    (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F)
    (one : ∀ D ⊆ S, D.Finite → ∃ A ⊆ S \ D, (S \ A).Finite ∧ (G.induce A).Connected)
    (A : Set V) (sub : A ⊆ S) (cof : (S \ A).Finite) (con : (G.induce A).Connected) :
    ¬ (G.induce A).IsAcyclic := by
  have ai : A.Infinite := fun h => inf (Set.Finite.of_sdiff cof h)
  apply one_tree bad ai con (fin.union cof)
  · intro x hx y e
    by_cases h : y ∈ A
    · exact Or.inl h
    exact Or.inr ((closed _ (sub hx) _ e).elim (fun hy => Or.inr ⟨hy,h⟩) Or.inl)
  intro D ds df
  obtain ⟨B,bs,bf,bc⟩ := one (D ∪ (S \ A))
    (Set.union_subset (ds.trans sub) Set.sdiff_subset) (df.union cof)
  refine ⟨B,?_,bf.subset (fun _ h => ⟨sub h.1,h.2⟩),bc⟩
  intro x hx
  obtain ⟨xs,n⟩ := bs hx
  exact ⟨by by_contra h; exact n (Or.inr ⟨xs,h⟩),fun h => n (Or.inl h)⟩

/-! ## Splitting beyond a finite cut -/

/-- Either one can already work at a single end, or an arbitrarily prescribed
finite set can be enveloped in a finite connected cut with two infinite children. -/
theorem fork_cut [Countable V] {S : Set V}
    (cmp : H1 ∧ H2 ∨ (G.induce S).IsAcyclic)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    {F : Set V} (inf : S.Infinite) (conn : (G.induce S).Connected)
    (fin : F.Finite) (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F)
    {K : Set V} (ks : K ⊆ S) (kf : K.Finite) (kn : K.Nonempty) :
    ∃ T ⊆ S, K ⊆ T ∧ T.Finite ∧ (G.induce T).Connected ∧
      ∃ U : Bool → Set V, Disjoint (U false) (U true) ∧
        ∀ b, U b ⊆ S \ T ∧ (U b).Infinite ∧ (G.induce (U b)).Connected ∧
          ∀ x ∈ U b, ∀ y ∈ S \ T, G.Adj x y → y ∈ U b := by
  have no : ¬ (∀ D ⊆ S, D.Finite →
      ∃ A ⊆ S \ D, (S \ A).Finite ∧ (G.induce A).Connected) := by
    intro h
    rcases cmp with ⟨_,one⟩ | acyc
    · obtain ⟨B,hb,hd,ha,ho,hp⟩ := one V G S F inf conn fin closed h
        (cycles_at_end bad inf fin closed h)
      exact bad (extend_model hb hd ha ho hp)
    exact one_tree bad inf conn fin closed h acyc
  have large {X : Set V} (hs : X ⊆ S) : H1 ∨ (G.induce X).IsAcyclic :=
    cmp.imp And.left (fun h => acyclic_sub h hs)
  push Not at no
  obtain ⟨D,ds,df,hD⟩ := no
  obtain ⟨T,ts,dt,tf,tc⟩ := finite_hull conn (Set.union_subset ds ks)
    (df.union kf) (kn.mono Set.subset_union_right)
  have cut : ∀ x ∈ S \ T, ∀ y, G.Adj x y → y ∈ S \ T ∨ y ∈ F ∪ T := by
    intro x hx y e
    by_cases hy : y ∈ T
    · exact Or.inr (Or.inr hy)
    exact (closed x hx.1 y e).imp (fun h => ⟨h,hy⟩) Or.inl
  obtain ⟨A,asub,ai,ac,acl⟩ := large_component (large Set.sdiff_subset) bad (inf.sdiff tf) (fin.union tf) cut
  have rest : ((S \ T) \ A).Infinite := by
    intro small
    have sa : (S \ A).Finite := (small.union tf).subset (by
      intro x hx
      by_cases h : x ∈ T
      · exact Or.inr h
      exact Or.inl ⟨⟨hx.1,h⟩,hx.2⟩)
    exact hD A (asub.trans (fun _ h => ⟨h.1,fun hd => h.2 (dt (Or.inl hd))⟩)) sa ac
  have cut' : ∀ x ∈ (S \ T) \ A, ∀ y, G.Adj x y →
      y ∈ (S \ T) \ A ∨ y ∈ F ∪ T := by
    intro x hx y e
    exact (cut x hx.1 y e).imp_left fun hy =>
      ⟨hy,fun ha => hx.2 (acl y ha x hx.1 e.symm)⟩
  obtain ⟨B,bs,bi,bc,bcl⟩ := large_component (large (fun _ h => h.1.1)) bad rest (fin.union tf) cut'
  refine ⟨T, ts, Set.subset_union_right.trans dt, tf, tc, fun b => if b then B else A,
    Set.disjoint_left.mpr (fun _ ha hb => (bs hb).2 ha), ?_⟩
  rintro (_|_)
  · exact ⟨asub,ai,ac,acl⟩
  · refine ⟨fun _ h => (bs h).1,bi,bc,?_⟩
    intro x hx y hy e
    exact bcl x hx y ⟨hy,fun ha => (bs hx).2 (acl _ ha _ (bs hx).1 e.symm)⟩ e

/-- Contract the successive left patches into a single branch. Each right
child remains available, giving countably many independent choices. -/
theorem fan {α : Type} (R : α → Set V) (r : α → V) (L : Set V)
    (split : ∀ a, ∃ T ⊆ R a, r a ∈ T ∧ (G.induce T).Connected ∧
      (∀ y ∈ L, ∃ x ∈ T, G.Adj x y) ∧
      ∃ b c, R b ⊆ R a \ T ∧ R c ⊆ R a \ T ∧ Disjoint (R b) (R c) ∧
        (∃ x ∈ T, G.Adj x (r b)) ∧ ∃ x ∈ T, G.Adj x (r c))
    (a : α) :
    ∃ B ⊆ R a, r a ∈ B ∧ (G.induce B).Connected ∧ B.Nontrivial ∧
      (∀ y ∈ L, ∃ x ∈ B, G.Adj x y) ∧
      ∃ d : ℕ → α, (Pairwise fun i j => Disjoint (R (d i)) (R (d j))) ∧
        ∀ i, R (d i) ⊆ R a ∧ Disjoint B (R (d i)) ∧ ∃ x ∈ B, G.Adj x (r (d i)) := by
  classical
  choose T sub hit con lab b c left right apart link side using split
  let s : ℕ → α := Nat.rec a (fun _ z => b z)
  have down (i : ℕ) : R (s (i+1)) ⊆ R (s i) \ T (s i) := left _
  have mono : Antitone (fun i => R (s i)) :=
    antitone_nat_of_succ_le fun i => fun _ h => (down i h).1
  let B := ⋃ i, T (s i)
  have incl (i) : T (s i) ⊆ B := Set.subset_iUnion (fun j => T (s j)) i
  have base : r a ∈ B := incl 0 (hit a)
  have sep (i j : ℕ) (h : i < j) : Disjoint (R (c (s i))) (R (s j)) :=
    (apart (s i)).symm.mono_right (mono (Nat.succ_le_of_lt h))
  have connected : (G.induce B).Connected := by
    have pieces (i : ℕ) : ∃ U ⊆ B, T (s i) ⊆ U ∧ r a ∈ U ∧ (G.induce U).Connected := by
      induction i with
      | zero => exact ⟨_,incl 0,Set.Subset.rfl,hit a,con a⟩
      | succ i ih =>
        obtain ⟨U,hu,inc,ha,hc⟩ := ih
        obtain ⟨x,hx,e⟩ := link (s i)
        exact ⟨_,Set.union_subset hu (incl (i+1)),Set.subset_union_right,Or.inl ha,
          G.connected_induce_union hc.preconnected (con (s (i+1))).preconnected
            (inc hx) (hit _) e⟩
    apply G.induce_connected_of_patches (r a) base
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨U,hu,inc,ha,hc⟩ := pieces i
    exact ⟨U,hu,ha,inc hi,hc _ _⟩
  refine ⟨B, Set.iUnion_subset (fun i => (sub (s i)).trans (mono (Nat.zero_le i))),
    base, connected, ?_, ?_, fun i => c (s i), ?_, ?_⟩
  · obtain ⟨x,hx,e⟩ := link a
    exact ⟨x,incl 0 hx,r (b a),incl 1 (hit _),e.ne⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := lab a y hy
    exact ⟨x,incl 0 hx,e⟩
  · have step (i j : ℕ) (h : i < j) : Disjoint (R (c (s i))) (R (c (s j))) :=
      (sep i j h).mono_right (fun _ hx => (right _ hx).1)
    intro i j ne
    exact (lt_or_gt_of_ne ne).elim (step i j) (fun h => (step j i h).symm)
  · intro i
    obtain ⟨x,hx,e⟩ := side (s i)
    refine ⟨fun _ h => mono (Nat.zero_le i) (right _ h).1, ?_, x, incl i hx, e⟩
    apply Set.disjoint_left.mpr
    intro z hz hc
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    rcases lt_trichotomy j i with lt | rfl | gt
    · exact (down j (mono (Nat.succ_le_of_lt lt) (right _ hc).1)).2 hj
    · exact (right _ hc).2 hj
    · exact Set.disjoint_left.mp (sep i j gt) hc (sub _ hj)

/-- Encode the vertices of any rooted countable tree as finite words. -/
theorem tree_words {W : Type} [Countable W] {H : SimpleGraph W} (tree : H.IsTree) (o : W) :
    ∃ w : W → List ℕ, Function.Injective w ∧ w o = [] ∧
      ∀ x y, H.Adj x y → (∃ i, w y = w x ++ [i]) ∨ (∃ i, w x = w y ++ [i]) := by
  classical
  obtain ⟨e,heinj⟩ := Countable.exists_injective_nat W
  choose p hp using fun x => (tree.connected.exists_path_of_dist o x).imp fun _ h => h.1
  let w (x) := (p x).support.tail.map e
  have inj : Function.Injective w := by
    intro x y he
    have ht : (p x).support.tail = (p y).support.tail :=
      (List.map_injective_iff.mpr heinj) he
    have hs : (p x).support = (p y).support :=
      (p x).cons_tail_support.symm.trans ((congrArg (List.cons o) ht).trans (p y).cons_tail_support)
    have h := congrArg List.getLast? hs
    simpa [List.getLast?_eq_getLast_of_ne_nil] using h
  have step (x y) (a : H.Adj x y) (h : x ∈ (p y).support) : w y = w x ++ [e y] := by
    unfold w
    rw [tree.isAcyclic.path_concat (hp x) (hp y) a h, Walk.support_concat]
    rw [← (p x).cons_tail_support]
    simp
  refine ⟨w,inj,?_,?_⟩
  · have h : p o = .nil :=
      congrArg Subtype.val (tree.isAcyclic.subsingleton_path o o |>.elim
        ⟨p o,hp o⟩ ⟨.nil,Walk.IsPath.nil⟩)
    simp [w,h]
  · intro x y a
    by_cases h : x ∈ (p y).support
    · exact Or.inl ⟨_,step x y a h⟩
    exact Or.inr ⟨_,step y x a.symm (tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (hp x) (hp y) a h)⟩

/-- The countably branching tree of finite words contains every countable
rooted tree. The root is pinned, and each branch touches every required label. -/
theorem universal_tree {α W : Type} [Countable W] {H : SimpleGraph W}
    (tree : H.IsTree) (o : W) (R : α → Set V) (r : α → V) (L : Set V)
    (split : ∀ a, ∃ T ⊆ R a, r a ∈ T ∧ (G.induce T).Connected ∧
      (∀ y ∈ L, ∃ x ∈ T, G.Adj x y) ∧
      ∃ b c, R b ⊆ R a \ T ∧ R c ⊆ R a \ T ∧ Disjoint (R b) (R c) ∧
        (∃ x ∈ T, G.Adj x (r b)) ∧ ∃ x ∈ T, G.Adj x (r c))
    (a : α) :
    ∃ B : W → Set V, r a ∈ B o ∧
      (∀ x, B x ⊆ R a ∧ (G.induce (B x)).Connected ∧ (B x).Nontrivial ∧
        ∀ y ∈ L, ∃ z ∈ B x, G.Adj z y) ∧
      (Pairwise fun x y => Disjoint (B x) (B y)) ∧
      ∀ x y, H.Adj x y → ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v := by
  classical
  choose C sub hit con large lab d apart child using fan R r L split
  obtain ⟨w,inj,root,step⟩ := tree_words tree o
  let f (z : α) (l : List ℕ) := l.foldl d z
  have within (l : List ℕ) (z : α) : C (f z l) ⊆ R z := by
    induction l generalizing z with
    | nil => exact sub z
    | cons i l ih => exact (ih (d z i)).trans (child z i).1
  have sep (l m : List ℕ) (z : α) (ne : l ≠ m) : Disjoint (C (f z l)) (C (f z m)) := by
    induction l generalizing z m with
    | nil =>
      cases m with
      | nil => exact (ne rfl).elim
      | cons j m => exact (child z j).2.1.mono_right (within m (d z j))
    | cons i l ih =>
      cases m with
      | nil => exact (child z i).2.1.symm.mono_left (within l (d z i))
      | cons j m =>
        by_cases e : i = j
        · subst j
          exact ih m (d z i) (fun h => ne (by rw [h]))
        exact (apart z e).mono (within l (d z i)) (within m (d z j))
  have edge (l : List ℕ) (i : ℕ) :
      ∃ u ∈ C (f a l), ∃ v ∈ C (f a (l ++ [i])), G.Adj u v := by
    obtain ⟨x,hx,e⟩ := (child (f a l) i).2.2
    have eq : f a (l ++ [i]) = d (f a l) i := by simp [f]
    rw [eq]
    exact ⟨x,hx,_,hit _,e⟩
  refine ⟨fun x => C (f a (w x)), by dsimp only; rw [root]; exact hit a,
    fun x => ⟨within _ _,con _,large _,lab _⟩,
    fun _ _ h => sep _ _ a (inj.ne h), ?_⟩
  intro x y e
  dsimp only
  rcases step x y e with ⟨i,hi⟩ | ⟨i,hi⟩
  · rw [hi]
    exact edge _ _
  · rw [hi]
    obtain ⟨u,hu,v,hv,h⟩ := edge (w y) i
    exact ⟨v,hv,u,hu,h.symm⟩

set_option maxHeartbeats 1500000 in
/-- A finite-boundary tree region is impossible in the everywhere-splitting
case. Minimize its set of exterior neighbours among rooted subtrees with one
attachment vertex. Every further child must still see all those neighbours. -/
theorem cyclic_region [Countable V]
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    {S F : Set V} (inf : S.Infinite) (conn : (G.induce S).Connected)
    (fin : F.Finite) (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F) :
    ¬ (G.induce S).IsAcyclic := by
  classical
  intro acyc
  let P (D : Set V) (x : V) := D ⊆ S ∧ D.Infinite ∧ (G.induce D).Connected ∧ x ∈ D ∧
    (∀ a ∈ D, ∀ b ∈ S, b ∉ D → G.Adj a b → a = x) ∧
    ∃ I : Set V, I.Finite ∧ ∀ a ∈ D, ∀ b, G.Adj a b → b ∈ D ∨ b ∈ I
  let N (D : Set V) := {y | y ∉ S ∧ ∃ x ∈ D, G.Adj x y}
  let palettes := {L : Set V | ∃ D x, P D x ∧ N D = L}
  have bound : palettes ⊆ 𝒫 F := by
    rintro _ ⟨D,x,h,rfl⟩ y ⟨ny,z,hz,e⟩
    exact (closed _ (h.1 hz) _ e).resolve_left ny
  obtain ⟨x,hx⟩ := inf.nonempty
  have full : P S x :=
    ⟨Set.Subset.rfl,inf,conn,hx,fun _ _ _ h n => (n h).elim, F,fin,closed⟩
  have small := fin.powerset.subset bound
  obtain ⟨L,⟨D,o,hD,eq⟩,minimal⟩ :=
    small.exists_minimal (show palettes.Nonempty from ⟨N S,S,x,full,rfl⟩)
  have lf : L.Finite := fin.subset (bound ⟨D,o,hD,eq⟩)
  let α := {p : Set V × V // P p.1 p.2 ∧ p.1 ⊆ D}
  let R (p : α) := p.val.1
  let r (p : α) := p.val.2
  let start : α := ⟨(D,o),hD,Set.Subset.rfl⟩
  have split (p : α) : ∃ T ⊆ R p, r p ∈ T ∧ (G.induce T).Connected ∧
      (∀ y ∈ L, ∃ z ∈ T, G.Adj z y) ∧
      ∃ b c, R b ⊆ R p \ T ∧ R c ⊆ R p \ T ∧ Disjoint (R b) (R c) ∧
        (∃ z ∈ T, G.Adj z (r b)) ∧ ∃ z ∈ T, G.Adj z (r c) := by
    obtain ⟨ps,pi,pc,pr,gate,I,fi,cl⟩ : P (R p) (r p) := p.property.1
    have nl : L ⊆ N (R p) := by
      apply minimal (show N (R p) ∈ palettes from ⟨R p, r p, p.property.1, rfl⟩)
      rw [← eq]
      rintro y ⟨hy,z,hz,e⟩
      exact ⟨hy,z,p.property.2 hz,e⟩
    choose z hz using fun y : L => (nl y.property).2
    have : Finite L := lf
    let K := insert (r p) (Set.range z)
    have ks : K ⊆ R p := by
      rintro _ (rfl|⟨y,rfl⟩)
      · exact pr
      · exact (hz y).1
    have kr : r p ∈ K := Set.mem_insert _ _
    obtain ⟨T,ts,kt,tf,tc,U,dj,cu⟩ := fork_cut (Or.inr (acyclic_sub acyc ps)) bad pi pc fi cl ks
      ((Set.finite_range z).insert _) ⟨_,kr⟩
    have rt := kt kr
    have child (b : Bool) : ∃ q : α, R q = U b ∧ ∃ v ∈ T, G.Adj v (r q) := by
      obtain ⟨us,ui,uc,ucl⟩ := cu b
      have ur : U b ⊆ R p := fun _ h => (us h).1
      obtain ⟨a,ha,v,hv,e⟩ := touches pc ⟨_,rt⟩ ts ui.nonempty us ucl
      have forced (u) (hu : u ∈ U b) (w) (hw : w ∈ R p) (nw : w ∉ U b)
          (edge : G.Adj u w) : w ∈ T := by
        by_contra n
        exact nw (ucl _ hu _ ⟨hw,n⟩ edge)
      have good : P (U b) a := by
        refine ⟨ur.trans ps,ui,uc,ha,?_,I ∪ T,fi.union tf,?_⟩
        · intro u hu w hw nw edge
          have wr : w ∈ R p := by
            by_contra h
            exact (us hu).2 ((gate u (ur hu) w hw h edge).symm ▸ rt)
          exact attachment acyc (ur.trans ps) (ts.trans ps)
            (Set.disjoint_left.mpr fun _ h => (us h).2) uc tc ha hv e hu
            (forced _ hu _ wr nw edge) edge
        · intro u hu w edge
          by_cases h : w ∈ U b
          · exact Or.inl h
          exact Or.inr ((cl _ (ur hu) _ edge).elim
            (fun hw => Or.inr (forced _ hu _ hw h edge)) Or.inl)
      exact ⟨⟨(U b,a),good,ur.trans p.property.2⟩,rfl,v,hv,e.symm⟩
    obtain ⟨b,hb,eb⟩ := child false
    obtain ⟨c,hc,ec⟩ := child true
    refine ⟨T,ts,rt,tc,?_,b,c,by rw [hb]; exact (cu false).1,
      by rw [hc]; exact (cu true).1,by rwa [hb,hc],eb,ec⟩
    intro y hy
    exact ⟨z ⟨y,hy⟩,kt (Or.inr ⟨_,rfl⟩),(hz ⟨y,hy⟩).2⟩
  have tree : (G.induce D).IsTree := by
    let f : G.induce D →g G.induce S := ⟨fun a => ⟨a.val,hD.1 a.property⟩,fun {_ _} e => e⟩
    exact ⟨hD.2.2.1, acyc.comap f
      (fun _ _ h => Subtype.ext (congrArg (fun z : S => z.val) h))⟩
  have ho : o ∈ D := hD.2.2.2.1
  obtain ⟨B,hroot,inside,disj,adj⟩ := universal_tree tree ⟨o,ho⟩ R r L split start
  let C (a : V) := if h : a ∈ D then B ⟨a,h⟩ else ∅
  have onD (a) (ha : a ∈ D) : C a = B ⟨a,ha⟩ := dif_pos ha
  apply bad
  apply extend_model (S := D) (B := C)
  · intro a ha
    rw [onD a ha]
    exact ⟨(inside _).1,(inside _).2.1⟩
  · intro a ha b hb ne
    rw [onD a ha, onD b hb]
    exact disj (fun h => ne (congrArg Subtype.val h))
  · intro a ha b hb e
    rw [onD a ha, onD b hb]
    exact adj _ _ e
  · intro a ha b hb e
    rw [onD a ha]
    by_cases h : b ∈ S
    · have he := hD.2.2.2.2.1 a ha b h hb e
      subst a
      exact ⟨o,hroot,e⟩
    exact (inside ⟨a,ha⟩).2.2.2 b (by rw [← eq]; exact ⟨h,a,ha,e⟩)
  · refine Or.inr (Or.inl ⟨o,ho,?_⟩)
    rw [onD o ho]
    exact (inside _).2.2.1

/-! ## Unconditional results and assembly -/

/-- It suffices to find one infinite induced forest whose vertices have only
finitely many neighbours outside it. The rest of the graph is unrestricted. -/
theorem forest_region [Countable V] (G : SimpleGraph V) (X F : Set V)
    (inf : X.Infinite) (fin : F.Finite) (forest : (G.induce X).IsAcyclic)
    (closed : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ F) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  by_contra bad
  obtain ⟨A,asub,ai,ac,cl⟩ := large_component (Or.inr forest) bad inf fin closed
  apply cyclic_region bad ai ac fin _ (acyclic_sub forest asub)
  intro x hx y e
  exact (closed _ (asub hx) _ e).imp_left fun hy => cl x hx y hy e

/-- Unconditional special case, including all countable infinite forests.
The vertices of the finite feedback set can have arbitrary degree. -/
theorem finite_feedback [Countable V] [Infinite V] (G : SimpleGraph V)
    (D : Set V) (df : D.Finite) (acyc : (G.induce Dᶜ).IsAcyclic) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  have inf : Dᶜ.Infinite := Set.infinite_univ.sdiff df |>.mono (by simp)
  exact forest_region G Dᶜ D inf df acyc (fun _ _ y _ => (Classical.em (y ∈ D)).symm)

theorem main : H1 → H2 → H3 → OMA.R_opg_seymours_self_minor_conjecture_R1.H3 := by
  intro cmp one many V _ _ G _ noClique
  by_contra bad
  apply bad
  have persist (D : Set V) (df : D.Finite) : ¬ (G.induce Dᶜ).IsAcyclic :=
    fun ac => bad (finite_feedback G D df ac)
  refine many V G noClique persist (fun _ _ => large_component (Or.inl cmp) bad) ?_
  intro S F hi hc hf cl
  exact ⟨cyclic_region bad hi hc hf cl,
    fun _ => fork_cut (Or.inl ⟨cmp,one⟩) bad hi hc hf cl⟩

end OMA.R_opg_seymours_self_minor_conjecture_R1_H3_R1
