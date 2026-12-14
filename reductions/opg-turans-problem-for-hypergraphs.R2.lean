import OMAStatements.S_opg_turans_problem_for_hypergraphs

namespace OMA.R_opg_turans_problem_for_hypergraphs_R2
open Finset
open scoped Classical

section
variable {V : Type} [DecidableEq V] {x y : V} {r : ℕ} {F : Finset (Finset V)}

private theorem exchange {t : Finset V} (hx : x ∉ t) (hy : y ∈ t) :
    (insert x (t.erase y)).card = t.card ∧ insert y ((insert x (t.erase y)).erase x) = t := by
  have hn : x ∉ t.erase y := fun h => hx (mem_erase.mp h).2
  rw [card_insert_of_notMem hn, erase_insert hn, insert_erase hy, card_erase_add_one hy]
  exact ⟨rfl, rfl⟩

private theorem triple {z : V} (h : x ≠ y) (a : z ≠ x) (b : z ≠ y) :
    ({x, y, z} : Finset V).card = 3 := by
  simp [h, Ne.symm a, Ne.symm b]

private theorem pairCard {A : Finset V} (xa : x ∉ A) (ya : y ∉ A) :
    (A.image fun z => ({x,y,z} : Finset V)).card = A.card := by
  apply card_image_iff.mpr
  intro a ha b _ eq
  have ax : a ≠ x := fun e => xa (e ▸ (show a ∈ A from ha))
  have ay : a ≠ y := fun e => ya (e ▸ (show a ∈ A from ha))
  change ({x,y,a} : Finset V) = {x,y,b} at eq
  have mem : a ∈ ({x,y,b} : Finset V) := by rw [← eq]; simp
  simpa [ax,ay] using mem

-- A clique through the new vertex either projects to an old clique or
-- uses both twins, in which case all remaining vertices belong to A.
private theorem freeCopy (hxy : x ≠ y) (A : Finset V) (B : Finset (Finset V))
    (free : ∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ F)
    (avoid : ∀ S ⊆ A, S.card = r - 2 → ¬ (insert y S).powersetCard 3 ⊆ F)
    (old : ∀ t ∈ B, x ∉ t → t ∈ F)
    (rep : ∀ t ∈ B, x ∈ t → y ∉ t → insert y (t.erase x) ∈ F)
    (pair : ∀ z, z ≠ x → z ≠ y → ({x,y,z} : Finset V) ∈ B → z ∈ A) :
    ∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ B := by
  intro K hk cl
  by_cases hx : x ∈ K
  · have proj : ∀ S ⊆ K.erase x, y ∉ S → (insert y S).powersetCard 3 ⊆ F := by
      intro S sub ny t ht
      obtain ⟨ts, ct⟩ := mem_powersetCard.mp ht
      have tx : x ∉ t := fun h => (mem_erase.mp (sub ((mem_insert.mp (ts h)).resolve_left hxy))).1 rfl
      have et : t.erase y ⊆ S := by
        intro z hz
        obtain ⟨ne, mem⟩ := mem_erase.mp hz
        exact (mem_insert.mp (ts mem)).resolve_left ne
      have sk := sub.trans (erase_subset x K)
      by_cases yt : y ∈ t
      · obtain ⟨c, inv⟩ := exchange tx yt
        have m := cl (mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨hx, et.trans sk⟩, c.trans ct⟩)
        rw [← inv]
        exact rep _ m (mem_insert_self _ _) (by simp [Ne.symm hxy])
      · rw [erase_eq_of_notMem yt] at et
        exact old _ (cl (mem_powersetCard.mpr ⟨et.trans sk, ct⟩)) tx
    have d := card_erase_add_one hx
    by_cases hy : y ∈ K
    · have hy' := mem_erase.mpr ⟨Ne.symm hxy, hy⟩
      have e := card_erase_add_one hy'
      refine avoid ((K.erase x).erase y) ?_ (by omega)
        (proj _ (erase_subset _ _) (notMem_erase _ _))
      intro z hz
      obtain ⟨zy, m⟩ := mem_erase.mp hz
      obtain ⟨zx, zk⟩ := mem_erase.mp m
      exact pair z zx zy (cl (mem_powersetCard.mpr
        ⟨by simp [insert_subset_iff, hx, hy, zk], triple hxy zx zy⟩))
    · have ny : y ∉ K.erase x := fun h => hy (mem_erase.mp h).2
      exact free _ (by rw [card_insert_of_notMem ny, d, hk]) (proj _ (Subset.refl _) ny)
  · exact free K hk fun _ ht => old _ (cl ht) (fun h => hx ((mem_powersetCard.mp ht).1 h))

private theorem cloneBound (uni : ∀ t ∈ F, t.card = 3)
    (free : ∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ F)
    (best : ∀ B : Finset (Finset V), (∀ t ∈ B, t.card = 3) →
      (∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ B) → B.card ≤ F.card)
    (hxy : x ≠ y) (A : Finset V) (xa : x ∉ A) (ya : y ∉ A)
    (avoid : ∀ S ⊆ A, S.card = r - 2 → ¬ (insert y S).powersetCard 3 ⊆ F) :
    (F.filter fun t => y ∈ t).card + A.card ≤
      (F.filter fun t => x ∈ t).card + (F.filter fun t => x ∈ t ∧ y ∈ t).card := by
  let U := F.filter fun t => x ∉ t
  let Y := (F.filter fun t => y ∈ t).filter fun t => x ∉ t
  let J := Y.image fun t => insert x (t.erase y)
  let Z := A.image fun z => ({x,y,z} : Finset V)
  have fy : ∀ t ∈ Y, t ∈ F ∧ y ∈ t ∧ x ∉ t := by
    intro t ht
    obtain ⟨m, n⟩ := mem_filter.mp ht
    exact ⟨(mem_filter.mp m).1, (mem_filter.mp m).2, n⟩
  have ju : ∀ t ∈ J, x ∈ t ∧ y ∉ t ∧ insert y (t.erase x) ∈ F ∧ t.card = 3 := by
    intro t ht
    obtain ⟨s, m, rfl⟩ := mem_image.mp ht
    obtain ⟨a,b,c⟩ := fy s m
    obtain ⟨size, inv⟩ := exchange c b
    exact ⟨mem_insert_self _ _, by simp [Ne.symm hxy], inv.symm ▸ a, size.trans (uni s a)⟩
  have zu : ∀ t ∈ Z, x ∈ t ∧ y ∈ t ∧ t.card = 3 := by
    intro t ht
    obtain ⟨z, m, rfl⟩ := mem_image.mp ht
    exact ⟨mem_insert_self _ _, by simp, triple hxy (fun e => xa (e ▸ m)) (fun e => ya (e ▸ m))⟩
  have mZ : ∀ z, z ≠ x → z ≠ y → ({x,y,z} : Finset V) ∈ Z → z ∈ A := by
    intro z zx zy hz
    obtain ⟨w, hw, eq⟩ := mem_image.mp hz
    have mem : z ∈ ({x,y,w} : Finset V) := by rw [eq]; simp
    simp [zx, zy] at mem
    exact mem.symm ▸ hw
  have bound : (U ∪ J ∪ Z).card ≤ F.card := by
    apply best
    · intro t ht
      rcases mem_union.mp ht with m|m
      · rcases mem_union.mp m with u|j
        · exact uni t (mem_filter.mp u).1
        · exact (ju t j).2.2.2
      · exact (zu t m).2.2
    apply freeCopy hxy A _ free avoid
    · intro t ht nx
      rcases mem_union.mp ht with m|z
      · rcases mem_union.mp m with u|j
        · exact (mem_filter.mp u).1
        · exact (nx (ju _ j).1).elim
      · exact (nx (zu _ z).1).elim
    · intro t ht tx ny
      rcases mem_union.mp ht with m|z
      · rcases mem_union.mp m with u|j
        · exact ((mem_filter.mp u).2 tx).elim
        · exact (ju _ j).2.2.1
      · exact (ny (zu _ z).2.1).elim
    · intro z zx zy hz
      rcases mem_union.mp hz with m|w
      · rcases mem_union.mp m with u|j
        · exact ((mem_filter.mp u).2 (by simp)).elim
        · exact ((ju _ j).2.1 (by simp)).elim
      · exact mZ z zx zy w
  have dis : Disjoint U J := disjoint_left.mpr fun t u j => (mem_filter.mp u).2 (ju _ j).1
  have dz : Disjoint (U ∪ J) Z := by
    refine disjoint_left.mpr ?_
    intro t m z
    rcases mem_union.mp m with u|j
    · exact (mem_filter.mp u).2 (zu _ z).1
    · exact (ju _ j).2.1 (zu _ z).2.1
  have cj : J.card = Y.card := by
    apply card_image_iff.mpr
    intro a ha b hb eq
    obtain ⟨_, ay, ax⟩ := fy a ha
    obtain ⟨_, by', bx⟩ := fy b hb
    exact (exchange ax ay).2.symm.trans
      ((congrArg (fun t : Finset V => insert y (t.erase x)) eq).trans (exchange bx by').2)
  have cz : Z.card = A.card := pairCard xa ya
  rw [card_union_of_disjoint dz, card_union_of_disjoint dis, cj, cz] at bound
  have dx : (F.filter fun t => x ∈ t).card + U.card = F.card :=
    card_filter_add_card_filter_not _
  have dy : (F.filter fun t => x ∈ t ∧ y ∈ t).card + Y.card =
      (F.filter fun t => y ∈ t).card := by
    have h := card_filter_add_card_filter_not (s := F.filter fun t => y ∈ t) (fun t => x ∈ t)
    simpa only [Y, filter_filter, and_comm] using h
  omega

-- Keeping the two links fixed away from the pair gives a second test:
-- the pair neighborhood must be maximum, not merely inclusion-maximal.
private theorem pairBound (uni : ∀ t ∈ F, t.card = 3)
    (free : ∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ F)
    (best : ∀ B : Finset (Finset V), (∀ t ∈ B, t.card = 3) →
      (∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ B) → B.card ≤ F.card)
    (hxy : x ≠ y) (A : Finset V) (xa : x ∉ A) (ya : y ∉ A)
    (avoid : ∀ S ⊆ A, S.card = r - 2 → (insert x S).powersetCard 3 ⊆ F →
      ¬ (insert y S).powersetCard 3 ⊆ F) :
    A.card ≤ (F.filter fun t => x ∈ t ∧ y ∈ t).card := by
  let U := F.filter fun t => ¬ (x ∈ t ∧ y ∈ t)
  let Z := A.image fun z => ({x,y,z} : Finset V)
  have both : ∀ t ∈ Z, x ∈ t ∧ y ∈ t := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    simp
  have bound : (U ∪ Z).card ≤ F.card := by
    apply best
    · intro t ht
      rcases mem_union.mp ht with m|m
      · exact uni t (mem_filter.mp m).1
      obtain ⟨z,hz,rfl⟩ := mem_image.mp m
      exact triple hxy (fun e => xa (e ▸ hz)) (fun e => ya (e ▸ hz))
    intro K hk cl
    have old : ∀ T ⊆ K, (x ∉ T ∨ y ∉ T) → T.powersetCard 3 ⊆ F := by
      intro T sub miss t ht
      obtain ⟨ts, c⟩ := mem_powersetCard.mp ht
      rcases mem_union.mp (cl (mem_powersetCard.mpr ⟨ts.trans sub,c⟩)) with m|m
      · exact (mem_filter.mp m).1
      · exact (miss.elim (fun h => h (ts (both _ m).1)) (fun h => h (ts (both _ m).2))).elim
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · let S := (K.erase x).erase y
        have sk : S ⊆ K := (erase_subset _ _).trans (erase_subset _ _)
        have xs : x ∉ S := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
        have ys : y ∉ S := notMem_erase _ _
        have c := card_erase_add_one hx
        have d := card_erase_add_one (mem_erase.mpr ⟨Ne.symm hxy,hy⟩)
        refine avoid S ?_ (by unfold S; omega)
          (old _ (insert_subset_iff.mpr ⟨hx,sk⟩) (.inr (by simp [Ne.symm hxy,ys])))
          (old _ (insert_subset_iff.mpr ⟨hy,sk⟩) (.inl (by simp [hxy,xs])))
        intro z hz
        obtain ⟨zy, m⟩ := mem_erase.mp hz
        obtain ⟨zx, zk⟩ := mem_erase.mp m
        have h := cl (mem_powersetCard.mpr
          ⟨by simp [insert_subset_iff,hx,hy,zk], triple hxy zx zy⟩)
        rcases mem_union.mp h with u|w
        · exact ((mem_filter.mp u).2 (by simp)).elim
        obtain ⟨a,ma,eq⟩ := mem_image.mp w
        have zm : z ∈ ({x,y,a} : Finset V) := by rw [eq]; simp
        simp [zx,zy] at zm
        exact zm.symm ▸ ma
      · exact free K hk (old K (Subset.refl _) (.inr hy))
    · exact free K hk (old K (Subset.refl _) (.inl hx))
  have dis : Disjoint U Z := disjoint_left.mpr fun _ u z => (mem_filter.mp u).2 (both _ z)
  have cz : Z.card = A.card := pairCard xa ya
  rw [card_union_of_disjoint dis, cz] at bound
  have dx : (F.filter fun t => x ∈ t ∧ y ∈ t).card + U.card = F.card :=
    card_filter_add_card_filter_not _
  omega

private theorem extremal [Fintype V] (uni : ∀ t ∈ F, t.card = 3)
    (free : ∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ F) :
    ∃ G : Finset (Finset V), F.card ≤ G.card ∧ (∀ t ∈ G, t.card = 3) ∧
    (∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ G) ∧
    (∀ e : Finset V, e.card = 3 → e ∉ G →
      ∃ K : Finset V, K.card = r ∧ e ⊆ K ∧ K.powersetCard 3 ⊆ insert e G) ∧
    (∀ x y : V, x ≠ y → ∀ A : Finset V, x ∉ A → y ∉ A →
      ((∀ S ⊆ A, S.card = r - 2 → ¬ (insert y S).powersetCard 3 ⊆ G) →
        (G.filter fun t => y ∈ t).card + A.card ≤
          (G.filter fun t => x ∈ t).card + (G.filter fun t => x ∈ t ∧ y ∈ t).card) ∧
      ((∀ S ⊆ A, S.card = r - 2 → (insert x S).powersetCard 3 ⊆ G →
        ¬ (insert y S).powersetCard 3 ⊆ G) →
        A.card ≤ (G.filter fun t => x ∈ t ∧ y ∈ t).card)) := by
  let pool := (univ : Finset (Finset (Finset V))).filter fun B =>
    (∀ t ∈ B, t.card = 3) ∧ (∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ B)
  have f : F ∈ pool := mem_filter.mpr ⟨mem_univ _,uni,free⟩
  obtain ⟨G, g, mx⟩ := exists_max_image pool Finset.card ⟨F,f⟩
  obtain ⟨a,b⟩ := (mem_filter.mp g).2
  have best : ∀ B : Finset (Finset V), (∀ t ∈ B, t.card = 3) →
      (∀ K : Finset V, K.card = r → ¬ K.powersetCard 3 ⊆ B) → B.card ≤ G.card :=
    fun B u h => mx B (mem_filter.mpr ⟨mem_univ _,u,h⟩)
  refine ⟨G,mx _ f,a,b,?_,?_⟩
  · intro e ce ne
    by_contra miss
    apply (Nat.not_le.mpr (card_lt_card (ssubset_insert ne)))
    apply best
    · intro t ht
      rcases mem_insert.mp ht with rfl|m
      · exact ce
      · exact a _ m
    intro K hk cl
    apply miss
    refine ⟨K,hk,?_,cl⟩
    by_contra ns
    apply b K hk
    intro t ht
    rcases mem_insert.mp (cl ht) with rfl|m
    · exact (ns (mem_powersetCard.mp ht).1).elim
    · exact m
  · intro x y xy A xa ya
    exact ⟨cloneBound a b best xy A xa ya, pairBound a b best xy A xa ya⟩

end

def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin (3 * n)))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (3 * n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    (∀ e : Finset (Fin (3 * n)), e.card = 3 → e ∉ F →
      ∃ K : Finset (Fin (3 * n)), K.card = 4 ∧ e ⊆ K ∧ K.powersetCard 3 ⊆ insert e F) →
    (∀ x y : (Fin (3 * n)), x ≠ y → ∀ A : Finset (Fin (3 * n)), x ∉ A → y ∉ A →
      ((∀ S ⊆ A, S.card = 2 → ¬ (insert y S).powersetCard 3 ⊆ F) →
        (F.filter fun t => y ∈ t).card + A.card ≤
          (F.filter fun t => x ∈ t).card + (F.filter fun t => x ∈ t ∧ y ∈ t).card) ∧
      ((∀ S ⊆ A, S.card = 2 → (insert x S).powersetCard 3 ⊆ F →
        ¬ (insert y S).powersetCard 3 ⊆ F) →
        A.card ≤ (F.filter fun t => x ∈ t ∧ y ∈ t).card)) →
    2 * F.card ≤ n ^ 2 * (5 * n - 3)

def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin (2 * n)))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (2 * n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
    (∀ e : Finset (Fin (2 * n)), e.card = 3 → e ∉ F →
      ∃ K : Finset (Fin (2 * n)), K.card = 5 ∧ e ⊆ K ∧ K.powersetCard 3 ⊆ insert e F) →
    (∀ x y : (Fin (2 * n)), x ≠ y → ∀ A : Finset (Fin (2 * n)), x ∉ A → y ∉ A →
      ((∀ S ⊆ A, S.card = 3 → ¬ (insert y S).powersetCard 3 ⊆ F) →
        (F.filter fun t => y ∈ t).card + A.card ≤
          (F.filter fun t => x ∈ t).card + (F.filter fun t => x ∈ t ∧ y ∈ t).card) ∧
      ((∀ S ⊆ A, S.card = 3 → (insert x S).powersetCard 3 ⊆ F →
        ¬ (insert y S).powersetCard 3 ⊆ F) →
        A.card ≤ (F.filter fun t => x ∈ t ∧ y ∈ t).card)) →
    F.card ≤ n ^ 2 * (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_turans_problem_for_hypergraphs.main := by
  intro four five
  constructor
  · intro n F u f
    obtain ⟨G,le,a,b,c,d⟩ := extremal u f
    exact (Nat.mul_le_mul_left 2 le).trans (four n G a b c d)
  · intro n F u f
    obtain ⟨G,le,a,b,c,d⟩ := extremal u f
    exact le.trans (five n G a b c d)

end OMA.R_opg_turans_problem_for_hypergraphs_R2
