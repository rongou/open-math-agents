import OMAStatements.S_mo_93972

/-!
# Completion of balanced block-colouring instances

The padding idea in desk note 2227438 is applied in two stages.
Nine copies first raise the minimum point degree to one, then another
nine copies raise it to two. Each stage adds at most one transversal
per point. This preserves linearity, even for points of degree zero.

H1 concerns simple 9-regular graphs partitioned into 8-edge matchings.
H2 is a repair problem with parallel edges. Every nonempty row has
size eight or nine. For each prescribed incidence we have a balanced
colouring failing only at its row and repaired by deleting that incidence.
These witnesses can differ. The reduction uses induction on incidences.
-/

namespace OMA.R_mo_93972_R2
open Finset

def H1 : Prop := ∀ (B I : Type) [Fintype B] [Fintype I] [DecidableEq B]
      (T : I → Finset (B × Fin 8)),
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8))) →
    (∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    ∃ a : B → Finset (Fin 8), (∀ b, (a b).card = 4) ∧
      ∀ i, ((T i).filter (fun x => x.2 ∈ a x.1)).card ≤ 3 ∨
           ((T i).filter (fun x => x.2 ∉ a x.1)).card ≤ 3

def H2 : Prop := ∀ (ℓ r : ℕ) (S : Fin r → Finset (Fin ℓ × Fin 8)),
    (∀ i, (S i).card ≤ 9) →
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
    (∀ v : Fin ℓ × Fin 8, (univ.filter (fun i => v ∈ S i)).card ≤ 2) →
    (∃ i j, i ≠ j ∧ 2 ≤ (S i ∩ S j).card) →
    (∀ i, S i = ∅ ∨ 8 ≤ (S i).card) →
    (∀ i, ∀ p ∈ S i, ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ b, (A.filter (fun x => x.1 = b)).card = 4) ∧
      (∀ k, k ≠ i → (S k ∩ A).card ≤ 3 ∨ (S k \ A).card ≤ 3) ∧
      4 ≤ (S i ∩ A).card ∧ 4 ≤ (S i \ A).card ∧
      (((S i).erase p ∩ A).card ≤ 3 ∨ ((S i).erase p \ A).card ≤ 3)) →
    ∃ C : Finset (Fin ℓ × Fin 8),
      (∀ b, (C.filter (fun x => x.1 = b)).card = 4) ∧
      ∀ k, (S k ∩ C).card ≤ 3 ∨ (S k \ C).card ≤ 3

section

set_option maxHeartbeats 800000 in
theorem complete_degree (k : ℕ) (hk : k ≤ 2)
    (step : ∀ (B I : Type) [Fintype B] [Fintype I] [DecidableEq B]
      (T : I → Finset (B × Fin 8)),
      (∀ i, (T i).card = 9) →
      (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8))) →
      (∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card ≤ 2) →
      (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
      (∀ p : B × Fin 8, k ≤ (univ.filter (fun i => p ∈ T i)).card) →
      ∃ a : B → Finset (Fin 8), (∀ b, (a b).card = 4) ∧
        ∀ i, ((T i).filter (fun x => x.2 ∈ a x.1)).card ≤ 3 ∨
             ((T i).filter (fun x => x.2 ∉ a x.1)).card ≤ 3)
    (B I : Type) [Fintype B] [Fintype I] [DecidableEq B]
    (T : I → Finset (B × Fin 8))
    (sz : ∀ i, (T i).card = 9)
    (sep : ∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8)))
    (deg : ∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card ≤ 2)
    (lin : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1)
    (lo : ∀ p : B × Fin 8, k - 1 ≤ (univ.filter (fun i => p ∈ T i)).card) :
    ∃ a : B → Finset (Fin 8), (∀ b, (a b).card = 4) ∧
      ∀ i, ((T i).filter (fun x => x.2 ∈ a x.1)).card ≤ 3 ∨
           ((T i).filter (fun x => x.2 ∉ a x.1)).card ≤ 3 := by
  classical
  let d := fun p : B × Fin 8 => (univ.filter (fun i => p ∈ T i)).card
  let copy (j : Fin 9) : (B × Fin 8) ↪ ((Fin 9 × B) × Fin 8) :=
    ⟨fun p => ((j,p.1),p.2), by rintro ⟨a,b⟩ ⟨c,e⟩ h; simpa using h⟩
  let line (p : B × Fin 8) : Fin 9 ↪ ((Fin 9 × B) × Fin 8) :=
    ⟨fun j => ((j,p.1),p.2), by intro a b h; simpa using h⟩
  let R : ((I × Fin 9) ⊕ (Σ p : B × Fin 8, Fin (k - d p))) →
      Finset ((Fin 9 × B) × Fin 8) :=
    Sum.elim (fun t => (T t.1).map (copy t.2)) (fun t => univ.map (line t.1))
  have hs : ∀ i, (R i).card = 9 := by
    rintro (a|a) <;> simp [R,sz]
  have hi : ∀ i, Set.InjOn Prod.fst (↑(R i) : Set ((Fin 9 × B) × Fin 8)) := by
    rintro (⟨i,j⟩|⟨p,_⟩) x hx y hy he
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp (show x ∈ (T i).map (copy j) from hx)
      obtain ⟨v,hv,rfl⟩ := mem_map.mp (show y ∈ (T i).map (copy j) from hy)
      exact congrArg (copy j) (sep i hu hv (congrArg Prod.snd he))
    · obtain ⟨u,_,rfl⟩ := mem_map.mp (show x ∈ univ.map (line p) from hx)
      obtain ⟨v,_,rfl⟩ := mem_map.mp (show y ∈ univ.map (line p) from hy)
      exact congrArg (line p) (congrArg Prod.fst he)
  have hd : ∀ p, k ≤ (univ.filter (fun i => p ∈ R i)).card ∧
      (univ.filter (fun i => p ∈ R i)).card ≤ 2 := by
    rintro ⟨⟨j,b⟩,v⟩
    have old (i : I) (k : Fin 9) :
        ((j,b),v) ∈ R (.inl (i,k)) ↔ j = k ∧ (b,v) ∈ T i := by
      change ((j,b),v) ∈ (T i).map (copy k) ↔ _
      constructor
      · intro h
        obtain ⟨⟨w,z⟩,hw,eq⟩ := mem_map.mp h
        change ((k,w),z) = ((j,b),v) at eq
        cases eq
        exact ⟨rfl,hw⟩
      · rintro ⟨rfl,h⟩
        exact mem_map.mpr ⟨(b,v),h,rfl⟩
    have extra (p : B × Fin 8) (l : Fin (k-d p)) :
        ((j,b),v) ∈ R (.inr ⟨p,l⟩) ↔ (b,v) = p := by
      change ((j,b),v) ∈ univ.map (line p) ↔ _
      rcases p with ⟨w,z⟩
      constructor
      · intro h
        obtain ⟨k,_,eq⟩ := mem_map.mp h
        change ((k,w),z) = ((j,b),v) at eq
        cases eq
        rfl
      · intro h
        cases h
        exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    rw [card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
    have key (i : I) :
        (∑ k : Fin 9, if ((j,b),v) ∈ R (.inl (i,k)) then 1 else 0 : ℕ) =
          if (b,v) ∈ T i then 1 else 0 := by
      simp only [old, ite_and]
      simp
    simp only [key, extra, sum_ite_irrel, sum_const_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Fintype.sum_ite_eq, ← card_filter]
    unfold d
    have := deg (b,v)
    simp only [Nat.cast_id]
    omega
  have cross (i : I) (j : Fin 9) (p : B × Fin 8) :
      ((T i).map (copy j) ∩ univ.map (line p)).card ≤ 1 := by
    have unique (x) (hx : x ∈ (T i).map (copy j) ∩ univ.map (line p)) : x = line p j := by
      obtain ⟨hu,hv⟩ := mem_inter.mp hx
      obtain ⟨u,_,rfl⟩ := mem_map.mp hu
      obtain ⟨v,_,eq⟩ := mem_map.mp hv
      have hvj : v = j := congrArg (fun x => x.1.1) eq
      exact eq.symm.trans (congrArg (line p) hvj)
    exact card_le_one.mpr fun x hx y hy => (unique x hx).trans (unique y hy).symm
  have simple : ∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1 := by
    rintro (⟨i,u⟩|⟨p,v⟩) (⟨j,w⟩|⟨q,z⟩) ne
    · apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
      obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
      obtain ⟨a,ha,rfl⟩ := mem_map.mp (show x ∈ (T i).map (copy u) from hx₁)
      obtain ⟨b,hb,rfl⟩ := mem_map.mp (show y ∈ (T i).map (copy u) from hy₁)
      obtain ⟨c,hc,ec⟩ := mem_map.mp (show copy u a ∈ (T j).map (copy w) from hx₂)
      obtain ⟨e,he,ee⟩ := mem_map.mp (show copy u b ∈ (T j).map (copy w) from hy₂)
      have wu : w = u := congrArg (fun x => x.1.1) ec
      subst w
      have ij : i ≠ j := by intro h; subst j; exact ne rfl
      have ca := (copy u).injective ec
      have eb := (copy u).injective ee
      subst c
      subst e
      exact congrArg (copy u) (card_le_one.mp (lin i j ij) a (mem_inter.mpr ⟨ha,hc⟩)
        b (mem_inter.mpr ⟨hb,he⟩))
    · exact cross i u q
    · rw [inter_comm]
      exact cross j w p
    · apply card_le_one.mpr
      intro x hx y _
      obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
      obtain ⟨a,_,rfl⟩ := mem_map.mp (show x ∈ univ.map (line p) from hx₁)
      obtain ⟨b,_,eq⟩ := mem_map.mp (show line p a ∈ univ.map (line q) from hx₂)
      have qp : q = p := congrArg (fun x => (x.1.2,x.2)) eq
      subst q
      have hl : k - 1 ≤ d p := lo p
      have vz : v = z := Fin.ext (by omega)
      subst z
      exact (ne rfl).elim
  obtain ⟨a,ha,hgood⟩ := step _ _ R hs hi (fun p => (hd p).2) simple (fun p => (hd p).1)
  refine ⟨fun b => a (0,b), fun b => ha _, fun i => ?_⟩
  have hh := hgood (.inl (i,0))
  simp only [R, Sum.elim_inl, filter_map, card_map] at hh
  exact hh

set_option maxHeartbeats 800000 in
theorem linear_case (h₁ : H1) (ℓ r : ℕ) (S : Fin r → Finset (Fin ℓ × Fin 8))
    (sz : ∀ i, (S i).card ≤ 9)
    (sep : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y)
    (deg : ∀ v : Fin ℓ × Fin 8, (univ.filter (fun i => v ∈ S i)).card ≤ 2)
    (lin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) :
    ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3 := by
  classical
  let old : (Fin ℓ × Fin 8) ↪ ((Fin ℓ ⊕ Fin r × Fin 9) × Fin 8) :=
    ⟨fun p => (.inl p.1,p.2), by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h⟩
  let pad (i : Fin r) : Fin 9 ↪ ((Fin ℓ ⊕ Fin r × Fin 9) × Fin 8) :=
    ⟨fun j => (.inr (i,j),0), by intro a b h; simpa using h⟩
  let D (i : Fin r) := univ.map (Fin.castLEEmb (Nat.sub_le 9 (S i).card))
  let T (i : Fin r) := (S i).map old ∪ (D i).map (pad i)
  have size : ∀ i, (T i).card = 9 := by
    intro i
    have dis : Disjoint ((S i).map old) ((D i).map (pad i)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      obtain ⟨v,_,he⟩ := mem_map.mp hy
      cases he
    unfold T D
    rw [card_union_of_disjoint dis,card_map,card_map,card_map,card_univ,
      Fintype.card_fin,Nat.add_sub_of_le (sz i)]
  have trans : ∀ i, Set.InjOn Prod.fst (↑(T i) : Set ((Fin ℓ ⊕ Fin r × Fin 9) × Fin 8)) := by
    intro i x hx y hy he
    rcases mem_union.mp (show x ∈ T i from hx) with hx|hx <;>
      rcases mem_union.mp (show y ∈ T i from hy) with hy|hy <;>
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx <;>
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    · exact congrArg old (sep i u hu v hv (Sum.inl.inj he))
    · cases he
    · cases he
    · exact congrArg (pad i) (congrArg Prod.snd (Sum.inr.inj he))
  have degree : ∀ p, (univ.filter (fun i => p ∈ T i)).card ≤ 2 := by
    rintro ⟨b|⟨k,j⟩,v⟩
    · apply le_trans _ (deg (b,v))
      apply card_le_card
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp (mem_filter.mp hi).2 with ho|hp
      · obtain ⟨⟨w,z⟩,hw,he⟩ := mem_map.mp ho
        cases he
        exact hw
      · obtain ⟨u,_,he⟩ := mem_map.mp hp
        cases he
    · refine le_trans (card_le_card (t := {k}) ?_) (by simp)
      intro i hi
      rcases mem_union.mp (mem_filter.mp hi).2 with ho|hp
      · obtain ⟨u,_,he⟩ := mem_map.mp ho
        cases he
      · obtain ⟨u,_,he⟩ := mem_map.mp hp
        cases he
        simp
  have simple : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1 := by
    intro i j ij
    have common (x) (hx : x ∈ T i ∩ T j) : ∃ u ∈ S i ∩ S j, old u = x := by
      obtain ⟨hx,hy⟩ := mem_inter.mp hx
      rcases mem_union.mp hx with hx|hx <;>
        rcases mem_union.mp hy with hy|hy <;>
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hx <;>
        obtain ⟨v,hv,he⟩ := mem_map.mp hy
      · have := old.injective he
        subst v
        exact ⟨u,mem_inter.mpr ⟨hu,hv⟩,rfl⟩
      · cases he
      · cases he
      · cases he
        exact (ij rfl).elim
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := common x hx
    obtain ⟨v,hv,rfl⟩ := common y hy
    exact congrArg old (card_le_one.mp (lin i j ij) u hu v hv)
  have both : ∃ a : (Fin ℓ ⊕ Fin r × Fin 9) → Finset (Fin 8), (∀ b, (a b).card = 4) ∧
      ∀ i, ((T i).filter (fun x => x.2 ∈ a x.1)).card ≤ 3 ∨
           ((T i).filter (fun x => x.2 ∉ a x.1)).card ≤ 3 := by
    refine complete_degree 1 (by decide) ?_ _ _ T size trans degree simple (fun _ => Nat.zero_le _)
    intro B I fB fI dB U su tu du lu low
    refine complete_degree 2 (by decide) ?_ _ _ U su tu du lu low
    intro C J fC fJ dC V sv tv dv lv high
    exact h₁ C J V sv tv (fun p => le_antisymm (dv p) (high p)) lv
  obtain ⟨a,ha,good⟩ := both
  let A := univ.filter (fun x : Fin ℓ × Fin 8 => x.2 ∈ a (.inl x.1))
  refine ⟨A,?_,?_⟩
  · intro j
    let e : Fin 8 ↪ (Fin ℓ × Fin 8) := ⟨fun v => (j,v), by intro u v h; simpa using h⟩
    have eq : A.filter (fun x => x.1 = j) = (a (.inl j)).map e := by
      ext ⟨b,v⟩
      constructor
      · intro h
        obtain ⟨hv,hb⟩ := mem_filter.mp h
        change b = j at hb
        subst b
        exact mem_map.mpr ⟨v,(mem_filter.mp hv).2,rfl⟩
      · intro h
        obtain ⟨u,hu,he⟩ := mem_map.mp h
        cases he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
    rw [eq,card_map,ha]
  · intro i
    have lift (x) (hx : x ∈ S i) : old x ∈ T i :=
      mem_union.mpr (Or.inl (mem_map.mpr ⟨x,hx,rfl⟩))
    rcases good i with h|h
    · left
      refine le_trans (card_le_card_of_injOn old ?_ old.injective.injOn) h
      intro x hx
      obtain ⟨hs,ha'⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨lift x hs,(mem_filter.mp ha').2⟩
    · right
      refine le_trans (card_le_card_of_injOn old ?_ old.injective.injOn) h
      intro x hx
      obtain ⟨hs,ha'⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨lift x hs,fun hv => ha' (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_93972.main := by
  classical
  intro h₁ h₂ ℓ r S sz sep deg
  let edges (T : Fin r → Finset (Fin ℓ × Fin 8)) :=
    univ.filter (fun t : Fin r × (Fin ℓ × Fin 8) => t.2 ∈ T t.1)
  suffices gen : ∀ n : ℕ, ∀ T : Fin r → Finset (Fin ℓ × Fin 8),
      (edges T).card ≤ n →
      (∀ i, (T i).card ≤ 9) →
      (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x.1 = y.1 → x = y) →
      (∀ v : Fin ℓ × Fin 8, (univ.filter (fun i => v ∈ T i)).card ≤ 2) →
      ∃ A : Finset (Fin ℓ × Fin 8),
        (∀ b, (A.filter (fun x => x.1 = b)).card = 4) ∧
        ∀ i, (T i ∩ A).card ≤ 3 ∨ (T i \ A).card ≤ 3 from
    gen _ S le_rfl sz sep deg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hn size trans degree
    by_cases lin : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1
    · exact linear_case h₁ ℓ r T size trans degree lin
    simp only [not_forall,not_le] at lin
    obtain ⟨i,j,hij,hh⟩ := lin
    by_contra bad
    have minimal (a : Fin r) (p) (hp : p ∈ T a) :
        ∃ A : Finset (Fin ℓ × Fin 8),
        (∀ b, (A.filter (fun x => x.1 = b)).card = 4) ∧
        (∀ k, k ≠ a → (T k ∩ A).card ≤ 3 ∨ (T k \ A).card ≤ 3) ∧
        4 ≤ (T a ∩ A).card ∧ 4 ≤ (T a \ A).card ∧
        (((T a).erase p ∩ A).card ≤ 3 ∨ ((T a).erase p \ A).card ≤ 3) := by
      let U (k) := if k = a then (T k).erase p else T k
      have sub (k) : U k ⊆ T k := by
        unfold U
        split
        · exact erase_subset _ _
        · exact Subset.rfl
      have smaller : (edges U).card < n := by
        apply lt_of_lt_of_le _ hn
        apply card_lt_card
        constructor
        · intro t ht
          exact mem_filter.mpr ⟨mem_univ _,sub t.1 (mem_filter.mp ht).2⟩
        · intro inc
          have has : (a,p) ∈ edges T := mem_filter.mpr ⟨mem_univ _,hp⟩
          have impossible : p ∈ U a := (mem_filter.mp (inc has)).2
          simp [U] at impossible
      have du (v) : (univ.filter (fun k => v ∈ U k)).card ≤ 2 := by
        refine le_trans (card_le_card ?_) (degree v)
        intro k hk
        exact mem_filter.mpr ⟨mem_univ _,sub k (mem_filter.mp hk).2⟩
      obtain ⟨A,bal,good⟩ := ih _ smaller U le_rfl
        (fun k => le_trans (card_le_card (sub k)) (size k))
        (fun k x hx y hy => trans k x (sub k hx) y (sub k hy)) du
      have rest : ∀ k, k ≠ a → (T k ∩ A).card ≤ 3 ∨ (T k \ A).card ≤ 3 := by
        intro k ne
        simpa only [U,if_neg ne] using good k
      have fail : ¬ ((T a ∩ A).card ≤ 3 ∨ (T a \ A).card ≤ 3) := by
        intro ok
        apply bad
        refine ⟨A,bal,fun k => ?_⟩
        by_cases e : k = a
        · subst k
          exact ok
        · exact rest k e
      refine ⟨A,bal,rest,by omega,by omega,?_⟩
      simpa only [U,if_pos rfl] using good a
    apply bad
    refine h₂ ℓ r T size trans degree ⟨i,j,hij,hh⟩ ?_ minimal
    intro k
    by_cases hem : (T k).Nonempty
    · right
      obtain ⟨p,hp⟩ := hem
      obtain ⟨A,_,_,one,two,_⟩ := minimal k p hp
      have := card_sdiff_add_card_inter (T k) A
      omega
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hem)

end

end OMA.R_mo_93972_R2
