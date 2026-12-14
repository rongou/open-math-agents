import OMAReductions.R_erdos_1143_R1
import Mathlib

/-!
# Proof of Erdős Problem 1143, Reduction R1, Step H1

Credit: @bigdegenenergy

For any `α > 2` and any nonempty finite dissociated set `P` of primes, every interval
`{n + 1, …, n + ⌊α p_u⌋₊}` has length `k ≥ 2 p_u` and hence contains two consecutive multiples
`x p = (n / p + 1) * p` and `x p + p` for every `p ∈ P`. Viewing the covered integers `V` in the
interval as vertices and `{x p, x p + p}` (`p ∈ P`) as edges, any simple path in a subgraph
`S ⊆ P` uses each edge at most once and therefore expresses the difference of its endpoints as a
disjoint difference of subset sums from `S`. By dissociation of `P`, no edge `p ∈ P \ S` can join
two vertices already connected in `S`, so inserting each edge `p ∈ P` strictly decreases the number
of connected components on `V`. Since `V` is nonempty, this yields `|P| + 1 ≤ |V|` for every `n`,
and taking the infimum over `n` gives `|P| + 1 ≤ F ⌊α p_u⌋₊ P`.
-/

namespace Erdos1143R1H1

open Classical

private def adj (x : ℕ → ℕ) (S : Finset ℕ) (u v : ℕ) : Prop :=
  ∃ p ∈ S, (u = x p ∧ v = x p + p) ∨ (u = x p + p ∧ v = x p)

private def conn (x : ℕ → ℕ) (S : Finset ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (adj x S)

private lemma adj_symm {x : ℕ → ℕ} {S : Finset ℕ} {u v : ℕ} (h : adj x S u v) :
    adj x S v u := by
  rcases h with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩

private lemma conn_symm {x : ℕ → ℕ} {S : Finset ℕ} {u v : ℕ} (h : conn x S u v) :
    conn x S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (adj_symm hstep)).trans ih

private lemma conn_mono {x : ℕ → ℕ} {S T : Finset ℕ} (hST : S ⊆ T) {u v : ℕ}
    (h : conn x S u v) : conn x T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨p, hp, hxy⟩
    exact ih.tail ⟨p, hST hp, hxy⟩

private lemma exists_isChain_of_reflTransGen {α : Type*} {R : α → α → Prop} {u v : α}
    (h : Relation.ReflTransGen R u v) :
    ∃ L : List α, List.IsChain R L ∧ L.head? = some u ∧ L.getLast? = some v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[v], List.isChain_singleton v, rfl, rfl⟩
  | @head a b hab _ ih =>
    rcases ih with ⟨L, hchain, hhead, hlast⟩
    cases L with
    | nil => simp at hhead
    | cons c t =>
      have hcb : c = b := by simpa using hhead
      subst hcb
      exact ⟨a :: c :: t, List.isChain_cons_cons.mpr ⟨hab, hchain⟩, rfl, hlast⟩

private lemma shorten_isChain {α : Type*} {R : α → α → Prop} :
    ∀ (m : ℕ) (L : List α), L.length ≤ m → List.IsChain R L → L ≠ [] →
      ∃ L' : List α, List.IsChain R L' ∧ L'.Nodup ∧ (∀ z ∈ L', z ∈ L) ∧
        L'.head? = L.head? ∧ L'.getLast? = L.getLast? := by
  intro m
  induction m with
  | zero =>
    intro L hlen _ hne
    exfalso
    exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
  | succ m ih =>
    intro L hlen hchain hne
    match L with
    | [] => contradiction
    | [a] =>
      exact ⟨[a], List.isChain_singleton a, List.nodup_singleton a, fun _ hz => hz, rfl, rfl⟩
    | a :: b :: t =>
      by_cases ha : a ∈ b :: t
      · obtain ⟨t₁, t₂, ht⟩ := List.append_of_mem ha
        have hchain_bt : List.IsChain R (b :: t) := (List.isChain_cons_cons.mp hchain).2
        have hchain_sub : List.IsChain R (a :: t₂) := by
          rw [ht] at hchain_bt
          exact hchain_bt.suffix (List.suffix_append t₁ (a :: t₂))
        have hlen_sub : (a :: t₂).length ≤ m := by
          have h1 : (b :: t).length = t₁.length + (a :: t₂).length := by
            rw [ht, List.length_append]
          simp only [List.length_cons] at hlen h1 ⊢
          omega
        obtain ⟨L', hL'_chain, hL'_nodup, hL'_sub, hL'_head, hL'_last⟩ :=
          ih (a :: t₂) hlen_sub hchain_sub (List.cons_ne_nil _ _)
        refine ⟨L', hL'_chain, hL'_nodup, ?_, ?_, ?_⟩
        · intro z hz
          have hz' : z ∈ a :: t₂ := hL'_sub z hz
          have hz'' : z ∈ b :: t := by
            rw [ht]
            exact List.mem_append_right t₁ hz'
          exact List.mem_cons_of_mem a hz''
        · simpa using hL'_head
        · have hlast_eq : (a :: t₂).getLast? = (a :: b :: t).getLast? := by
            have h1 : (a :: b :: t).getLast? = (b :: t).getLast? := rfl
            rw [h1, ht, List.getLast?_append_of_ne_nil t₁ (List.cons_ne_nil a t₂)]
          exact hL'_last.trans hlast_eq
      · have hchain_ab : R a b := (List.isChain_cons_cons.mp hchain).1
        have hchain_bt : List.IsChain R (b :: t) := (List.isChain_cons_cons.mp hchain).2
        have hlen_bt : (b :: t).length ≤ m := by
          simp only [List.length_cons] at hlen ⊢
          omega
        obtain ⟨L', hL'_chain, hL'_nodup, hL'_sub, hL'_head, hL'_last⟩ :=
          ih (b :: t) hlen_bt hchain_bt (List.cons_ne_nil _ _)
        cases L' with
        | nil => simp at hL'_head
        | cons c t' =>
          have hcb : c = b := by simpa using hL'_head
          subst hcb
          refine ⟨a :: c :: t', ?_, ?_, ?_, rfl, ?_⟩
          · exact List.isChain_cons_cons.mpr ⟨hchain_ab, hL'_chain⟩
          · refine List.nodup_cons.mpr ⟨?_, hL'_nodup⟩
            intro hmem
            exact ha (hL'_sub a hmem)
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hL'_sub z hz')
          · simpa using hL'_last

private lemma sum_of_nodup_isChain (x : ℕ → ℕ) (S : Finset ℕ) :
    ∀ (L : List ℕ) (u v : ℕ),
      List.IsChain (adj x S) L → L.Nodup → L.head? = some u → L.getLast? = some v →
      ∃ A B : Finset ℕ, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
        (∀ q ∈ A ∪ B, x q ∈ L ∧ x q + q ∈ L) ∧
        u + A.sum id = v + B.sum id := by
  intro L
  induction L with
  | nil =>
    intro u v _ _ hhead _
    simp at hhead
  | cons a t ih =>
    intro u v hchain hnodup hhead hlast
    have hau : a = u := by simpa using hhead
    subst hau
    cases t with
    | nil =>
      have hav : a = v := by simpa using hlast
      subst hav
      exact ⟨∅, ∅, Finset.empty_subset S, Finset.empty_subset S, Finset.disjoint_empty_left ∅,
        by simp, by simp⟩
    | cons b t' =>
      have hab : adj x S a b := (List.isChain_cons_cons.mp hchain).1
      have hchain_bt : List.IsChain (adj x S) (b :: t') := (List.isChain_cons_cons.mp hchain).2
      have hnodup_bt : (b :: t').Nodup := (List.nodup_cons.mp hnodup).2
      have ha_not_mem : a ∉ b :: t' := (List.nodup_cons.mp hnodup).1
      have hlast_bt : (b :: t').getLast? = some v := hlast
      obtain ⟨A', B', hA'S, hB'S, hdisj', hmem', hsum'⟩ :=
        ih b v hchain_bt hnodup_bt rfl hlast_bt
      rcases hab with ⟨p, hpS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hp_not_mem : p ∉ A' ∪ B' := by
          intro hp
          exact ha_not_mem (hmem' p hp).1
        have hpA' : p ∉ A' := fun h => hp_not_mem (Finset.mem_union_left B' h)
        have hpB' : p ∉ B' := fun h => hp_not_mem (Finset.mem_union_right A' h)
        refine ⟨insert p A', B', Finset.insert_subset hpS hA'S, hB'S,
          Finset.disjoint_insert_left.mpr ⟨hpB', hdisj'⟩, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_union.mp hq with hqA | hqB
          · rcases Finset.mem_insert.mp hqA with rfl | hqA'
            · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
            · have hq' := hmem' q (Finset.mem_union_left B' hqA')
              exact ⟨List.mem_cons_of_mem _ hq'.1, List.mem_cons_of_mem _ hq'.2⟩
          · have hq' := hmem' q (Finset.mem_union_right A' hqB)
            exact ⟨List.mem_cons_of_mem _ hq'.1, List.mem_cons_of_mem _ hq'.2⟩
        · have h1 : (insert p A').sum id = p + A'.sum id := Finset.sum_insert hpA'
          omega
      · have hp_not_mem : p ∉ A' ∪ B' := by
          intro hp
          exact ha_not_mem (hmem' p hp).2
        have hpA' : p ∉ A' := fun h => hp_not_mem (Finset.mem_union_left B' h)
        have hpB' : p ∉ B' := fun h => hp_not_mem (Finset.mem_union_right A' h)
        refine ⟨A', insert p B', hA'S, Finset.insert_subset hpS hB'S,
          Finset.disjoint_insert_right.mpr ⟨hpA', hdisj'⟩, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_union.mp hq with hqA | hqB
          · have hq' := hmem' q (Finset.mem_union_left B' hqA)
            exact ⟨List.mem_cons_of_mem _ hq'.1, List.mem_cons_of_mem _ hq'.2⟩
          · rcases Finset.mem_insert.mp hqB with rfl | hqB'
            · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
            · have hq' := hmem' q (Finset.mem_union_right A' hqB')
              exact ⟨List.mem_cons_of_mem _ hq'.1, List.mem_cons_of_mem _ hq'.2⟩
        · have h1 : (insert p B').sum id = p + B'.sum id := Finset.sum_insert hpB'
          omega

private lemma not_conn_of_dissociated {x : ℕ → ℕ} {P S : Finset ℕ} {p : ℕ}
    (hDiss : ∀ A B : Finset ℕ, A ⊆ P → B ⊆ P → A.sum id = B.sum id → A = B)
    (hSP : S ⊆ P) (hpP : p ∈ P) (hpS : p ∉ S) :
    ¬ conn x S (x p) (x p + p) := by
  intro hconn
  obtain ⟨L, hchain, hhead, hlast⟩ := exists_isChain_of_reflTransGen hconn
  have hne : L ≠ [] := by
    intro hnil
    rw [hnil] at hhead
    simp at hhead
  obtain ⟨L', hL'_chain, hL'_nodup, _, hL'_head, hL'_last⟩ :=
    shorten_isChain L.length L le_rfl hchain hne
  obtain ⟨A, B, hAS, hBS, _, _, hsum⟩ :=
    sum_of_nodup_isChain x S L' (x p) (x p + p) hL'_chain hL'_nodup
      (hL'_head.trans hhead) (hL'_last.trans hlast)
  have hpB : p ∉ B := fun h => hpS (hBS h)
  have hsum_nat : A.sum id = (insert p B).sum id := by
    have h1 : (insert p B).sum id = p + B.sum id := Finset.sum_insert hpB
    omega
  have hEq : A = insert p B :=
    hDiss A (insert p B) (hAS.trans hSP) (Finset.insert_subset hpP (hBS.trans hSP)) hsum_nat
  have hpA : p ∈ A := by
    rw [hEq]
    exact Finset.mem_insert_self p B
  exact hpS (hAS hpA)

private lemma conn_insert_iff (x : ℕ → ℕ) (S : Finset ℕ) (p u v : ℕ) :
    conn x (insert p S) u v ↔
      conn x S u v ∨
        (conn x S u (x p) ∧ conn x S (x p + p) v) ∨
        (conn x S u (x p + p) ∧ conn x S (x p) v) := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact Or.inl Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨q, hq, hxy⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨ha1, _⟩ | ⟨ha2, _⟩
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨ha1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl ha2
        · rcases ih with h1 | ⟨ha1, _⟩ | ⟨ha2, _⟩
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl ha1
          · exact Or.inr (Or.inr ⟨ha2, Relation.ReflTransGen.refl⟩)
      · have hbcS : conn x S b c := Relation.ReflTransGen.single ⟨q, hqS, hxy⟩
        rcases ih with h1 | ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
        · exact Or.inl (h1.trans hbcS)
        · exact Or.inr (Or.inl ⟨ha1, hb2.trans hbcS⟩)
        · exact Or.inr (Or.inr ⟨ha2, hb1.trans hbcS⟩)
  · intro h
    have hsub : S ⊆ insert p S := Finset.subset_insert p S
    have hstep1 : conn x (insert p S) (x p) (x p + p) :=
      Relation.ReflTransGen.single ⟨p, Finset.mem_insert_self p S, Or.inl ⟨rfl, rfl⟩⟩
    have hstep2 : conn x (insert p S) (x p + p) (x p) :=
      Relation.ReflTransGen.single ⟨p, Finset.mem_insert_self p S, Or.inr ⟨rfl, rfl⟩⟩
    rcases h with huv | ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
    · exact conn_mono hsub huv
    · exact ((conn_mono hsub hu1).trans hstep1).trans (conn_mono hsub hv2)
    · exact ((conn_mono hsub hu2).trans hstep2).trans (conn_mono hsub hv1)

private noncomputable def comp (x : ℕ → ℕ) (V S : Finset ℕ) (v : ℕ) : Finset ℕ :=
  V.filter (fun w => conn x S v w)

private noncomputable def comps (x : ℕ → ℕ) (V S : Finset ℕ) : Finset (Finset ℕ) :=
  V.image (comp x V S)

private lemma comp_eq_iff {x : ℕ → ℕ} {V S : Finset ℕ} {u v : ℕ} (hu : u ∈ V) :
    comp x V S u = comp x V S v ↔ conn x S u v := by
  constructor
  · intro h
    have hu_mem : u ∈ comp x V S u := Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
    rw [h] at hu_mem
    exact conn_symm (Finset.mem_filter.mp hu_mem).2
  · intro h
    ext w
    simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hw, huw⟩ => ⟨hw, (conn_symm h).trans huw⟩,
      fun ⟨hw, hvw⟩ => ⟨hw, h.trans hvw⟩⟩

private lemma card_comps_empty (x : ℕ → ℕ) (V : Finset ℕ) :
    (comps x V ∅).card = V.card := by
  have hcomp : ∀ v ∈ V, comp x V ∅ v = {v} := by
    intro v hv
    ext w
    simp only [comp, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hvw⟩
      induction hvw with
      | refl => rfl
      | tail _ hstep _ =>
        rcases hstep with ⟨p, hp, _⟩
        exact absurd hp (Finset.notMem_empty p)
    · rintro rfl
      exact ⟨hv, Relation.ReflTransGen.refl⟩
  have himg : comps x V ∅ = V.image (fun v => ({v} : Finset ℕ)) := by
    ext C
    simp only [comps, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hcomp v hv).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, hcomp v hv⟩
  rw [himg, Finset.card_image_of_injective V Finset.singleton_injective]

private lemma card_comps_insert_add_one_le {x : ℕ → ℕ} {V S : Finset ℕ} {p : ℕ}
    (hx : x p ∈ V) (hy : x p + p ∈ V) (hnc : ¬ conn x S (x p) (x p + p)) :
    (comps x V (insert p S)).card + 1 ≤ (comps x V S).card := by
  let Cx := comp x V S (x p)
  let Cy := comp x V S (x p + p)
  have hCx_mem : Cx ∈ comps x V S := Finset.mem_image.mpr ⟨x p, hx, rfl⟩
  have hCy_mem : Cy ∈ comps x V S := Finset.mem_image.mpr ⟨x p + p, hy, rfl⟩
  have hne : Cx ≠ Cy := by
    intro hEq
    exact hnc ((comp_eq_iff hx).mp hEq)
  let f : Finset ℕ → Finset ℕ := fun C => if C = Cx ∨ C = Cy then Cx ∪ Cy else C
  have hmap : ∀ v ∈ V, comp x V (insert p S) v = f (comp x V S v) := by
    intro v hv
    by_cases hvx : comp x V S v = Cx
    · have hconn_vx : conn x S v (x p) := (comp_eq_iff hv).mp hvx
      have hf : f (comp x V S v) = Cx ∪ Cy := if_pos (Or.inl hvx)
      rw [hf]
      ext w
      simp only [comp, Cx, Cy, Finset.mem_union, Finset.mem_filter, conn_insert_iff]
      constructor
      · rintro ⟨hw, h | ⟨_, h2⟩ | ⟨_, h1⟩⟩
        · exact Or.inl ⟨hw, (conn_symm hconn_vx).trans h⟩
        · exact Or.inr ⟨hw, h2⟩
        · exact Or.inl ⟨hw, h1⟩
      · rintro (⟨hw, h1⟩ | ⟨hw, h2⟩)
        · exact ⟨hw, Or.inl (hconn_vx.trans h1)⟩
        · exact ⟨hw, Or.inr (Or.inl ⟨hconn_vx, h2⟩)⟩
    · by_cases hvy : comp x V S v = Cy
      · have hconn_vy : conn x S v (x p + p) := (comp_eq_iff hv).mp hvy
        have hf : f (comp x V S v) = Cx ∪ Cy := if_pos (Or.inr hvy)
        rw [hf]
        ext w
        simp only [comp, Cx, Cy, Finset.mem_union, Finset.mem_filter, conn_insert_iff]
        constructor
        · rintro ⟨hw, h | ⟨_, h2⟩ | ⟨_, h1⟩⟩
          · exact Or.inr ⟨hw, (conn_symm hconn_vy).trans h⟩
          · exact Or.inr ⟨hw, h2⟩
          · exact Or.inl ⟨hw, h1⟩
        · rintro (⟨hw, h1⟩ | ⟨hw, h2⟩)
          · exact ⟨hw, Or.inr (Or.inr ⟨hconn_vy, h1⟩)⟩
          · exact ⟨hw, Or.inl (hconn_vy.trans h2)⟩
      · have hnotx : ¬ conn x S v (x p) := fun h => hvx ((comp_eq_iff hv).mpr h)
        have hnoty : ¬ conn x S v (x p + p) := fun h => hvy ((comp_eq_iff hv).mpr h)
        have hf : f (comp x V S v) = comp x V S v := if_neg (not_or.mpr ⟨hvx, hvy⟩)
        rw [hf]
        ext w
        simp only [comp, Finset.mem_filter, conn_insert_iff]
        constructor
        · rintro ⟨hw, h | ⟨h1, _⟩ | ⟨h2, _⟩⟩
          · exact ⟨hw, h⟩
          · exact absurd h1 hnotx
          · exact absurd h2 hnoty
        · rintro ⟨hw, h⟩
          exact ⟨hw, Or.inl h⟩
  have hsub : comps x V (insert p S) ⊆ ((comps x V S).erase Cy).image f := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨v, hv, rfl⟩
    rw [hmap v hv]
    by_cases hvy : comp x V S v = Cy
    · rw [hvy]
      refine Finset.mem_image.mpr ⟨Cx, Finset.mem_erase.mpr ⟨hne, hCx_mem⟩, ?_⟩
      simp [f]
    · exact Finset.mem_image.mpr
        ⟨comp x V S v, Finset.mem_erase.mpr ⟨hvy, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩, rfl⟩
  have hcard_le : (comps x V (insert p S)).card ≤ ((comps x V S).erase Cy).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have herase : ((comps x V S).erase Cy).card + 1 = (comps x V S).card :=
    Finset.card_erase_add_one hCy_mem
  omega

private lemma card_add_comps_le {x : ℕ → ℕ} {P V : Finset ℕ}
    (hDiss : ∀ A B : Finset ℕ, A ⊆ P → B ⊆ P → A.sum id = B.sum id → A = B)
    (hV : ∀ p ∈ P, x p ∈ V ∧ x p + p ∈ V) :
    ∀ S : Finset ℕ, S ⊆ P → S.card + (comps x V S).card ≤ V.card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_add, card_comps_empty]
  | @insert p S hpS ih =>
    intro hsub
    have hpP : p ∈ P := hsub (Finset.mem_insert_self p S)
    have hSP : S ⊆ P := (Finset.subset_insert p S).trans hsub
    have hih := ih hSP
    have hnc : ¬ conn x S (x p) (x p + p) := not_conn_of_dissociated hDiss hSP hpP hpS
    have hstep := card_comps_insert_add_one_le (hV p hpP).1 (hV p hpP).2 hnc
    rw [Finset.card_insert_of_notMem hpS]
    omega

private lemma coveredCount_ge_of_dissociated {P : Finset ℕ} (hP : P.Nonempty)
    (hPrime : ∀ p ∈ P, p.Prime)
    (hDiss : ∀ A B : Finset ℕ, A ⊆ P → B ⊆ P → A.sum id = B.sum id → A = B)
    {k : ℕ} (hk : ∀ p ∈ P, 2 * p ≤ k) (n : ℕ) :
    P.card + 1 ≤ OMA.S_erdos_1143.coveredCount P n k := by
  let V := (Finset.Icc (n + 1) (n + k)).filter (fun m => ∃ p ∈ P, p ∣ m)
  let x : ℕ → ℕ := fun p => (n / p + 1) * p
  have hV : ∀ p ∈ P, x p ∈ V ∧ x p + p ∈ V := by
    intro p hp
    have hp_pos : 0 < p := (hPrime p hp).pos
    have h2p : 2 * p ≤ k := hk p hp
    have hdiv_le : (n / p) * p ≤ n := by
      simpa [mul_comm] using Nat.mul_div_le n p
    have hmod_lt : n % p < p := Nat.mod_lt n hp_pos
    have hmod_div : n % p + p * (n / p) = n := Nat.mod_add_div n p
    have hx_lo : n + 1 ≤ x p := by
      dsimp only [x]
      have h1 : (n / p + 1) * p = p * (n / p) + p := by ring
      omega
    have hx_hi_p : x p ≤ n + p := by
      dsimp only [x]
      have h1 : (n / p + 1) * p = (n / p) * p + p := by ring
      omega
    have hy_hi : x p + p ≤ n + k := by omega
    have hx_hi : x p ≤ n + k := by omega
    have hy_lo : n + 1 ≤ x p + p := by omega
    have hdiv_x : p ∣ x p := ⟨n / p + 1, by dsimp only [x]; ring⟩
    have hdiv_y : p ∣ x p + p := ⟨n / p + 2, by dsimp only [x]; ring⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx_lo, hx_hi⟩, p, hp, hdiv_x⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_lo, hy_hi⟩, p, hp, hdiv_y⟩⟩
  have hmain := card_add_comps_le hDiss hV P (Finset.Subset.refl P)
  rcases hP with ⟨p₀, hp₀⟩
  have hcomps_pos : 1 ≤ (comps x V P).card :=
    Finset.card_pos.mpr ⟨comp x V P (x p₀), Finset.mem_image.mpr ⟨x p₀, (hV p₀ hp₀).1, rfl⟩⟩
  change P.card + 1 ≤ V.card
  omega

end Erdos1143R1H1

theorem OMA.solution : OMA.R_erdos_1143_R1.H1 := by
  intro α hα P hP hPrime hDiss
  have hmax_mem : P.max' hP ∈ P := Finset.max'_mem P hP
  have hmax_pos : (0 : ℝ) < (P.max' hP : ℝ) := by
    exact_mod_cast (hPrime (P.max' hP) hmax_mem).pos
  have hfloor : 2 * P.max' hP ≤ ⌊α * (P.max' hP : ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith
  have hk : ∀ p ∈ P, 2 * p ≤ ⌊α * (P.max' hP : ℝ)⌋₊ := by
    intro p hp
    have hle : p ≤ P.max' hP := Finset.le_max' P p hp
    omega
  exact le_ciInf (Erdos1143R1H1.coveredCount_ge_of_dissociated hP hPrime hDiss hk)
