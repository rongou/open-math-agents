import OMAStatements.S_mo_177894
import Mathlib

/-!
# Extending partial dominating sets in smallest tournaments

Credit: @gearashi

Adding one vertex to a tournament increases its domination number by at most
one. This turns the minimum-order hypothesis, stated for domination number
exactly k, into a bound on every smaller tournament. Deleting a vertex v
therefore supplies a minimum dominating set containing v in which v beats
every other member. A greedy bound controls the common in-neighborhood still
uncovered by any partial set.
-/

namespace OMA.R_mo_177894_R1
open OMA.S_mo_177894 Finset
open scoped Classical

private theorem restrict_tournament {n m : ℕ} {E : Fin n → Fin n → Prop}
    (h : IsTournament E) (f : Fin m ↪ Fin n) : IsTournament (fun i j => E (f i) (f j)) :=
  ⟨fun i => h.1 (f i), fun i j ne => h.2 (f i) (f j) (f.injective.ne ne)⟩

private theorem delete_cover {r : ℕ} (E : Fin (r+1) → Fin (r+1) → Prop) (v : Fin (r+1))
    (S : Finset (Fin r)) (d : Dominates (fun i j => E (v.succAbove i) (v.succAbove j)) S) :
    ∀ w, w ≠ v → w ∈ S.map v.succAboveEmb ∨ ∃ x ∈ S.map v.succAboveEmb, E x w := by
  intro w ne
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
  obtain hj | ⟨i,hi,e⟩ := d j
  · exact Or.inl (mem_map.mpr ⟨j,hj,rfl⟩)
  · exact Or.inr ⟨_,mem_map.mpr ⟨i,hi,rfl⟩,e⟩

private theorem add_vertex {n : ℕ} {E : Fin n → Fin n → Prop} (v : Fin n) (S : Finset (Fin n))
    (d : ∀ w, w ≠ v → w ∈ S ∨ ∃ x ∈ S, E x w) : Dominates E (insert v S) := by
  intro w
  by_cases e : w = v
  · exact Or.inl (by simp [e])
  rcases d w e with h | ⟨x,hx,ex⟩
  · exact Or.inl (mem_insert_of_mem h)
  · exact Or.inr ⟨x,mem_insert_of_mem hx,ex⟩

private theorem smaller {n k : ℕ} (pk : 0 < k) (minimal : IsMinimumOrder (n := n) k)
    (m : ℕ) (small : m < n) (E : Fin m → Fin m → Prop) (tourn : IsTournament E) :
    ∃ S : Finset (Fin m), S.card < k ∧ Dominates E S := by
  induction m with
  | zero => exact ⟨∅,by simpa using pk, fun i => i.elim0⟩
  | succ m ih =>
    let v := Fin.last m
    obtain ⟨S,card,dom⟩ := ih (by omega) _ (restrict_tournament tourn v.succAboveEmb)
    let T := insert v (S.map v.succAboveEmb)
    have dt : Dominates E T := add_vertex v _ (delete_cover E v S dom)
    have upper : T.card ≤ k := by
      have := card_insert_le v (S.map v.succAboveEmb)
      simp only [card_map] at this
      dsimp [T]
      omega
    by_contra! counter
    have least (D : Finset (Fin (m+1))) (h : Dominates E D) : k ≤ D.card := by
      by_contra! short
      exact counter D short h
    exact small.not_ge (minimal _ E tourn ⟨⟨T,le_antisymm upper (least T dt),dt⟩,least⟩)

private theorem pointed {n k : ℕ} (E : Fin n → Fin n → Prop) (tourn : IsTournament E)
    (dom : HasDominationNumber E k) (pk : 0 < k) (minimal : IsMinimumOrder (n := n) k) :
    ∀ v, ∃ T : Finset (Fin n), v ∈ T ∧ T.card = k ∧ Dominates E T ∧
      ∀ x ∈ T, x ≠ v → E v x := by
  cases n with
  | zero => exact fun v => v.elim0
  | succ m =>
    intro v
    obtain ⟨S,card,hS⟩ := smaller pk minimal m (by omega) _ (restrict_tournament tourn v.succAboveEmb)
    let D := S.map v.succAboveEmb
    have d := delete_cover E v S hS
    have hd := add_vertex v D d
    have absent : v ∉ D := by
      intro h
      obtain ⟨j,_,e⟩ := mem_map.mp h
      exact Fin.succAbove_ne _ _ e
    have ds : D.card = S.card := card_map _
    have tot := dom.2 _ hd
    refine ⟨insert v D,mem_insert_self _ _,by rw [card_insert_of_notMem absent] at tot ⊢; omega,hd,?_⟩
    intro x hx xv
    have hxD := (mem_insert.mp hx).resolve_left xv
    apply (tourn.2 v x xv.symm).2
    intro xv'
    have small : Dominates E D := by
      intro w
      by_cases eq : w = v
      · exact Or.inr ⟨x,hxD,eq ▸ xv'⟩
      · exact d w eq
    have := dom.2 _ small
    omega

private theorem small_side {n : ℕ} {E : Fin n → Fin n → Prop} (tourn : IsTournament E)
    {S : Finset (Fin n)} (nonempty : S.Nonempty) :
    ∃ x ∈ S, 2*(S.filter (fun y => E y x)).card + 1 ≤ S.card := by
  classical
  have balance := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E (s := S) (t := S)
  simp only [bipartiteAbove,bipartiteBelow] at balance
  by_contra! bad
  have degree (x) (hx : x ∈ S) :
      (S.filter (E x)).card < (S.filter (fun y => E y x)).card := by
    have split := card_filter_add_card_filter_not (s := S) (E x)
    have cut : S.filter (fun y => ¬ E x y) = insert x (S.filter (fun y => E y x)) := by
      ext y
      by_cases eq : y = x
      · simp [eq,hx,tourn.1]
      · simp [eq,tourn.2 y x eq]
    rw [cut,card_insert_of_notMem (by simp [tourn.1])] at split
    have := bad x hx
    omega
  exact (sum_lt_sum_of_nonempty nonempty degree).ne balance

private theorem greedy {n : ℕ} {E : Fin n → Fin n → Prop} (tourn : IsTournament E) (c : ℕ)
    (S : Finset (Fin n)) (small : S.card+1 < 2^(c+1)) :
    ∃ D ⊆ S, D.card ≤ c ∧ ∀ w ∈ S, w ∈ D ∨ ∃ u ∈ D, E u w := by
  classical
  induction c generalizing S with
  | zero =>
    have empty : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    exact ⟨∅,by simp⟩
  | succ c ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅,by simp⟩
    obtain ⟨v,hv,h⟩ := small_side tourn hS
    let T := S.filter (fun y => E y v)
    have half : T.card+1 < 2^(c+1) := by
      rw [pow_succ 2 (c+1)] at small
      dsimp [T]
      omega
    obtain ⟨D,sub,card,dom⟩ := ih T half
    refine ⟨insert v D,insert_subset hv (sub.trans (filter_subset _ _)),?_,?_⟩
    · exact (card_insert_le _ _).trans (by omega)
    intro w hw
    by_cases e : w = v
    · exact Or.inl (by simp [e])
    by_cases vw : E v w
    · exact Or.inr ⟨v,mem_insert_self _ _,vw⟩
    rcases dom w (mem_filter.mpr ⟨hw,(tourn.2 w v e).2 vw⟩) with d | ⟨u,hu,uw⟩
    · exact Or.inl (mem_insert_of_mem d)
    · exact Or.inr ⟨u,mem_insert_of_mem hu,uw⟩

private theorem cycle_through {n k : ℕ} (E : Fin n → Fin n → Prop) (tourn : IsTournament E)
    (dom : HasDominationNumber E k) (pk : 2 ≤ k) (minimal : IsMinimumOrder (n := n) k)
    (v : Fin n) : ∃ a b, E v a ∧ E a b ∧ E b v := by
  classical
  obtain ⟨T,hv,_,dt,beats⟩ := pointed E tourn dom (by omega) minimal v
  have single : ¬ Dominates E {v} := fun h => by have := dom.2 _ h; simp at this; omega
  unfold Dominates at single
  push Not at single
  obtain ⟨b,bv,miss⟩ := single
  have bv' : b ≠ v := by simpa using bv
  have ebv := (tourn.2 b v bv').2 (miss v (by simp))
  rcases dt b with inside | ⟨a,ha,ab⟩
  · exact False.elim (((tourn.2 b v bv').1 ebv) (beats b inside bv'))
  · have av : a ≠ v := fun e => (miss v (by simp)) (e ▸ ab)
    exact ⟨a,b,beats a ha av,ab,ebv⟩

private theorem exchange {n k : ℕ} (E : Fin n → Fin n → Prop) (dom : HasDominationNumber E k)
    (U : Finset (Fin n)) :
    ∃ D : Finset (Fin n), D.card = k ∧ Dominates E D ∧
      ∀ a ∈ D, a ∉ U → ∀ b ∈ U, b ∉ D → ∃ w, w ≠ b ∧ ¬ E b w ∧
        w ∉ D.erase a ∧ (∀ d ∈ D.erase a, ¬ E d w) := by
  classical
  let sets := univ.filter (fun D : Finset (Fin n) => D.card = k ∧ Dominates E D)
  have nonempty : sets.Nonempty := by
    obtain ⟨D,hD⟩ := dom.1
    exact ⟨D,mem_filter.mpr ⟨mem_univ _,hD⟩⟩
  obtain ⟨D,hD,best⟩ := exists_max_image sets (fun D => (D ∩ U).card) nonempty
  obtain ⟨size,dD⟩ := (mem_filter.mp hD).2
  refine ⟨D,size,dD,?_⟩
  intro a ha aU b hb bD
  have outside : b ∉ D.erase a := fun h => bD (mem_of_mem_erase h)
  let T := insert b (D.erase a)
  have count : T.card = k := by
    rw [show T.card = (D.erase a).card+1 from card_insert_of_notMem outside,card_erase_of_mem ha,size]
    have := card_pos.mpr ⟨a,ha⟩
    omega
  have notDom : ¬ Dominates E T := by
    intro domT
    have h := best T (mem_filter.mpr ⟨mem_univ _,count,domT⟩)
    have eq : T ∩ U = insert b (D ∩ U) := by ext x; simp [T]; grind
    rw [eq,card_insert_of_notMem (by simp [bD])] at h
    omega
  unfold Dominates at notDom
  push Not at notDom
  obtain ⟨w,hw,miss⟩ := notDom
  exact ⟨w,fun e => hw (by simp [T,e]),miss b (mem_insert_self _ _),
    fun h => hw (mem_insert_of_mem h),fun d hd => miss d (mem_insert_of_mem hd)⟩

private theorem easy {n k c : ℕ} (E : Fin n → Fin n → Prop) (tourn : IsTournament E)
    (kn : k ≤ n) (ck : c ≤ k) (U : Finset (Fin n)) (size : U.card = k-c)
    (small : (univ.filter (fun w : Fin n => w ∉ U ∧ ∀ u ∈ U, ¬ E u w)).card+1 < 2^(c+1)) :
    ∃ D : Finset (Fin n), U ⊆ D ∧ D.card = k ∧ Dominates E D := by
  classical
  let R := univ.filter (fun w : Fin n => w ∉ U ∧ ∀ u ∈ U, ¬ E u w)
  obtain ⟨D,_,card,dt⟩ := greedy tourn c R small
  have target : (U ∪ D).card ≤ k := (card_union_le _ _).trans (by omega)
  obtain ⟨T,sub,_,sizeT⟩ := exists_subsuperset_card_eq (subset_univ (U ∪ D)) target (by simpa using kn)
  refine ⟨T,subset_union_left.trans sub,sizeT,?_⟩
  intro w
  by_cases hw : w ∈ U
  · exact Or.inl (sub (mem_union_left _ hw))
  by_cases covered : ∃ u ∈ U, E u w
  · obtain ⟨u,hu,e⟩ := covered
    exact Or.inr ⟨u,sub (mem_union_left _ hu),e⟩
  have miss : ∀ u ∈ U, ¬ E u w := by simpa using covered
  rcases dt w (mem_filter.mpr ⟨mem_univ _,hw,miss⟩) with hd | ⟨u,hu,e⟩
  · exact Or.inl (sub (mem_union_right _ hd))
  · exact Or.inr ⟨u,sub (mem_union_right _ hu),e⟩

/-- Regular smallest tournaments, restricted to cyclic partial sets with a large uncovered set. -/
def H1 : Prop := ∃ c N : ℕ, ∀ k n : ℕ, c ≤ k → N ≤ n → ∀ E : Fin n → Fin n → Prop,
    IsTournament E → HasDominationNumber E k → IsMinimumOrder (n := n) k →
    (∀ u v, (univ.filter (E u)).card = (univ.filter (E v)).card) →
    (∀ v, ∃ T : Finset (Fin n), v ∈ T ∧ T.card = k ∧ Dominates E T ∧
      ∀ x ∈ T, x ≠ v → E v x) →
    ∀ U : Finset (Fin n), U.card = k-c →
      (∃ a ∈ U, ∃ b ∈ U, ∃ d ∈ U, E a b ∧ E b d ∧ E d a) →
      2^(c+1) ≤ (univ.filter (fun w : Fin n => w ∉ U ∧ ∀ u ∈ U, ¬ E u w)).card+1 →
      (∃ D : Finset (Fin n), D.card = k ∧ Dominates E D ∧
        ∀ a ∈ D, a ∉ U → ∀ b ∈ U, b ∉ D → ∃ w, w ≠ b ∧ ¬ E b w ∧
          w ∉ D.erase a ∧ ∀ d ∈ D.erase a, ¬ E d w) →
      ∃ D : Finset (Fin n), U ⊆ D ∧ D.card = k ∧ Dominates E D

/-- Irregular smallest tournaments, with the same residual and exchange restrictions. -/
def H2 : Prop := ∃ c N : ℕ, ∀ k n : ℕ, c ≤ k → N ≤ n → ∀ E : Fin n → Fin n → Prop,
    IsTournament E → HasDominationNumber E k → IsMinimumOrder (n := n) k →
    (∃ u v, (univ.filter (E u)).card ≠ (univ.filter (E v)).card) →
    (∀ v, ∃ T : Finset (Fin n), v ∈ T ∧ T.card = k ∧ Dominates E T ∧
      ∀ x ∈ T, x ≠ v → E v x) →
    ∀ U : Finset (Fin n), U.card = k-c →
      (∃ a ∈ U, ∃ b ∈ U, ∃ d ∈ U, E a b ∧ E b d ∧ E d a) →
      2^(c+1) ≤ (univ.filter (fun w : Fin n => w ∉ U ∧ ∀ u ∈ U, ¬ E u w)).card+1 →
      (∃ D : Finset (Fin n), D.card = k ∧ Dominates E D ∧
        ∀ a ∈ D, a ∉ U → ∀ b ∈ U, b ∉ D → ∃ w, w ≠ b ∧ ¬ E b w ∧
          w ∉ D.erase a ∧ ∀ d ∈ D.erase a, ¬ E d w) →
      ∃ D : Finset (Fin n), U ⊆ D ∧ D.card = k ∧ Dominates E D

theorem main : H1 → H2 → type_of% @OMA.S_mo_177894.main := by
  classical
  rintro ⟨c₁,N₁,reg⟩ ⟨c₂,N₂,irr⟩
  let C := max c₁ c₂+3
  refine ⟨C,max N₁ N₂,?_⟩
  intro k n E ck large tourn dom minimal U size
  have c₁' : c₁+3 ≤ C := by dsimp [C]; omega
  have c₂' : c₂+3 ≤ C := by dsimp [C]; omega
  have pk : 2 ≤ k := by omega
  obtain ⟨T,sizeT,_⟩ := dom.1
  have kn : k ≤ n := by simpa [sizeT] using card_le_univ T
  have root := pointed E tourn dom (by omega) minimal
  let v : Fin n := ⟨0,by omega⟩
  obtain ⟨a,b,va,ab,bv⟩ := cycle_through E tourn dom pk minimal v
  let S := insert v (insert a (insert b U))
  have SU : U ⊆ S :=
    (subset_insert b U).trans ((subset_insert a _).trans (subset_insert v _))
  have cardS : S.card ≤ U.card+3 := by
    have h₁ := card_insert_le b U
    have h₂ := card_insert_le a (insert b U)
    have h₃ := card_insert_le v (insert a (insert b U))
    dsimp [S]
    omega
  have extend (c : ℕ) (buffer : c+3 ≤ C)
      (f : ∀ W : Finset (Fin n), W.card = k-c →
        (∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, E x y ∧ E y z ∧ E z x) →
        2^(c+1) ≤ (univ.filter (fun w : Fin n => w ∉ W ∧ ∀ u ∈ W, ¬ E u w)).card+1 →
        (∃ D : Finset (Fin n), D.card = k ∧ Dominates E D ∧
          ∀ x ∈ D, x ∉ W → ∀ y ∈ W, y ∉ D → ∃ w, w ≠ y ∧ ¬ E y w ∧
            w ∉ D.erase x ∧ ∀ d ∈ D.erase x, ¬ E d w) →
        ∃ D : Finset (Fin n), W ⊆ D ∧ D.card = k ∧ Dominates E D) :
      ∃ D : Finset (Fin n), U ⊆ D ∧ D.card = k ∧ Dominates E D := by
    obtain ⟨W,sw,_,card⟩ := exists_subsuperset_card_eq (subset_univ S)
      (show S.card ≤ k-c by omega) (by simp; omega)
    have cyclic : ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, E x y ∧ E y z ∧ E z x :=
      ⟨v,sw (by simp [S]),a,sw (by simp [S]),b,sw (by simp [S]),va,ab,bv⟩
    by_cases many : 2^(c+1) ≤ (univ.filter (fun w : Fin n => w ∉ W ∧ ∀ u ∈ W, ¬ E u w)).card+1
    · obtain ⟨D,sub,hD⟩ := f W card cyclic many (exchange E dom W)
      exact ⟨D,(SU.trans sw).trans sub,hD⟩
    · obtain ⟨D,sub,hD⟩ := easy E tourn kn (by omega) W card (lt_of_not_ge many)
      exact ⟨D,(SU.trans sw).trans sub,hD⟩
  have result : ∃ D : Finset (Fin n), U ⊆ D ∧ D.card = k ∧ Dominates E D := by
    by_cases regular : ∀ u v, (univ.filter (E u)).card = (univ.filter (E v)).card
    · exact extend c₁ c₁' (reg k n (by omega) (by omega) E tourn dom minimal regular root)
    · push Not at regular
      exact extend c₂ c₂' (irr k n (by omega) (by omega) E tourn dom minimal regular root)
  obtain ⟨D,sub,hD,dominates⟩ := result
  exact ⟨D \ U, disjoint_left.mpr (fun _ x y => (mem_sdiff.mp y).2 x),
    by rw [card_sdiff_of_subset sub,hD,size]; omega,
    by simpa [union_sdiff_of_subset sub] using dominates⟩

end OMA.R_mo_177894_R1
