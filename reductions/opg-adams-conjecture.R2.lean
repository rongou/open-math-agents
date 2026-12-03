import OMAStatements.S_opg_adams_conjecture
import Mathlib

/-!
A tournament that fails Ádám's conjecture has a strongly connected tournament of
minimum outdegree at least three that also fails it, in which no minimum-outdegree
vertex has a source in its out-neighborhood. The minimum-outdegree-three case
therefore has a directed triangle in each minimum-outdegree vertex's out-neighborhood.
-/

namespace OMA.R_opg_adams_conjecture_R2

open OMA.S_opg_adams_conjecture (cycles reverse)


/-- On a directed cut, every cycle lies on one side. -/
private theorem cycle_index_uniform {n : ℕ} {adj : Fin n → Fin n → Prop}
    {U : Set (Fin n)} (hcut : ∀ x y, x ∉ U → y ∈ U → ¬ adj x y)
    {l : List (Fin n)} (hlen : 3 ≤ l.length) (h : ∀ p ∈ l.zip (l.rotate 1), adj p.1 p.2) :
    (∀ x ∈ l, x ∈ U) ∨ ∀ x ∈ l, x ∉ U := by
  classical
  have hpos : 0 < l.length := by omega
  let last := l.length - 1
  have hlast : last < l.length := by dsimp [last]; omega
  let f (i : ℕ) := if hlt : i < l.length then (if l[i] ∈ U then (0 : ℕ) else 1) else 1
  have step (i : ℕ) (hi : i < l.length) :
      f i ≤ f ((i + 1) % l.length) := by
    have hz : i < (l.zip (l.rotate 1)).length := by simpa [List.length_zip] using hi
    have hp := h _ (List.getElem_mem hz)
    simp only [List.getElem_zip, List.getElem_rotate] at hp
    have himod : (i+1) % l.length < l.length := Nat.mod_lt _ hpos
    simp only [f, dif_pos hi, dif_pos himod]
    split <;> split <;> try omega
    rename_i h1 h2
    exact (hcut _ _ h1 h2 hp).elim
  have chain (i j : ℕ) (hij : i ≤ j) (hj : j < l.length) : f i ≤ f j := by
    induction j with
    | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      rw [hi0]
    | succ j ih =>
      by_cases he : i = j+1
      · subst i; exact le_rfl
      · have hj0 : j < l.length := by omega
        have hh := step j hj0
        rw [Nat.mod_eq_of_lt hj] at hh
        exact (ih (by omega) hj0).trans hh
  have hlast0 := step last hlast
  have hwrap : (last+1) % l.length = 0 := by
    have h : last+1 = l.length := by dsimp [last]; omega
    rw [h,Nat.mod_self]
  rw [hwrap] at hlast0
  have hall (i : ℕ) (hi : i < l.length) : f i = f 0 := by
    have h0 := chain 0 i (by omega) hi
    have h1 := chain i last (by dsimp [last]; omega) hlast
    omega
  by_cases hfirst : l[0] ∈ U
  · left
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hEq := hall i hi
    by_contra hh
    simp [f,hi,hpos,hh,hfirst] at hEq
  · right
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hEq := hall i hi
    intro hh
    simp [f,hi,hpos,hh,hfirst] at hEq

private theorem zip_map_arcs {α β : Type*} (f : α → β) (l r : List α) :
    (l.map f).zip (r.map f) = (l.zip r).map (fun p => (f p.1, f p.2)) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih => cases r <;> simp [ih]

private def liftPair {m n : ℕ} (f : Fin m ↪ Fin n) :
    (Fin m × Fin m) ↪ (Fin n × Fin n) where
  toFun p := (f p.1, f p.2)
  inj' := fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h))
    (f.injective (congrArg Prod.snd h))

private theorem arcset_map {m n : ℕ} (f : Fin m ↪ Fin n) (l : List (Fin m)) :
    ((l.map f).zip ((l.map f).rotate 1)).toFinset =
      (l.zip (l.rotate 1)).toFinset.map (liftPair f) := by
  rw [← List.map_rotate, zip_map_arcs]
  ext x
  simp only [Finset.mem_map, List.mem_toFinset, List.mem_map]
  rfl

private theorem liftCycle {m n : ℕ} (f : Fin m ↪ Fin n)
    {adj : Fin n → Fin n → Prop} {C : Finset (Fin m × Fin m)}
    (hC : C ∈ cycles (fun a b => adj (f a) (f b))) :
    C.map (liftPair f) ∈ cycles adj := by
  obtain ⟨l, hl, hn, he, rfl⟩ := hC
  refine ⟨l.map f, hl.map f.injective, by simpa, ?_, (arcset_map f l).symm⟩
  intro p hp
  rw [← List.map_rotate, zip_map_arcs] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact he q hq

private theorem cycleInRange {m n : ℕ} (f : Fin m ↪ Fin n)
    {adj : Fin n → Fin n → Prop} {l : List (Fin n)}
    (hl : l.Nodup) (hn : 3 ≤ l.length) (he : ∀ p ∈ l.zip (l.rotate 1), adj p.1 p.2)
    (hrange : ∀ x ∈ l, x ∈ Set.range f) :
    (l.zip (l.rotate 1)).toFinset ∈
      (fun C : Finset (Fin m × Fin m) => C.map (liftPair f)) ''
        cycles (fun a b => adj (f a) (f b)) := by
  classical
  have hpos : 0 < l.length := by omega
  obtain ⟨x,_⟩ := hrange _ (List.getElem_mem hpos)
  let : Nonempty (Fin m) := ⟨x⟩
  let g : Fin n → Fin m := Function.invFun f
  have hg (i : Fin n) (hi : i ∈ l) : f (g i) = i := Function.invFun_eq (hrange i hi)
  let lp := l.map g
  have hmap : lp.map f = l := by
    dsimp [lp]
    rw [List.map_map]
    calc
      l.map (f ∘ g) = l.map id := List.map_congr_left (fun i hi => hg i hi)
      _ = l := List.map_id _
  have hnd : lp.Nodup := by
    rw [← hmap] at hl
    exact List.Nodup.of_map f hl
  refine ⟨(lp.zip (lp.rotate 1)).toFinset, ⟨lp,hnd,by simpa [lp],?_,rfl⟩,?_⟩
  · intro p hp
    have hin : (f p.1,f p.2) ∈ (lp.map f).zip ((lp.map f).rotate 1) := by
      rw [← List.map_rotate, zip_map_arcs]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [hmap] at hin
    exact he _ hin
  · change Finset.map (liftPair f) (lp.zip (lp.rotate 1)).toFinset = _
    rw [← arcset_map, hmap]

private theorem cutCycleUnion {m k n : ℕ} (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n)
    {adj : Fin n → Fin n → Prop}
    (hcomp : Set.range g = (Set.range f)ᶜ)
    (hcut : ∀ x y, x ∉ Set.range f → y ∈ Set.range f → ¬ adj x y) :
    cycles adj =
      ((fun C : Finset (Fin m × Fin m) => C.map (liftPair f)) ''
        cycles (fun a b => adj (f a) (f b))) ∪
      ((fun C : Finset (Fin k × Fin k) => C.map (liftPair g)) ''
        cycles (fun a b => adj (g a) (g b))) := by
  ext C
  constructor
  · rintro ⟨l, hl, hn, he, rfl⟩
    rcases cycle_index_uniform hcut hn he with hf | hg
    · exact Or.inl (cycleInRange f hl hn he hf)
    · exact Or.inr (cycleInRange g hl hn he (by rw [hcomp]; exact hg))
  · rintro (⟨B,hB,rfl⟩ | ⟨B,hB,rfl⟩)
    · exact liftCycle f hB
    · exact liftCycle g hB

private theorem cutCycleDisjoint {m k n : ℕ} (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n)
    {adj : Fin n → Fin n → Prop} (hcomp : Set.range g = (Set.range f)ᶜ) :
    Disjoint
      ((fun C : Finset (Fin m × Fin m) => C.map (liftPair f)) ''
        cycles (fun a b => adj (f a) (f b)))
      ((fun C : Finset (Fin k × Fin k) => C.map (liftPair g)) ''
        cycles (fun a b => adj (g a) (g b))) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨Cf,hf,rfl⟩ ⟨Cg,hg,he⟩
  obtain ⟨l,_,hn,_,rfl⟩ := hf
  have hpos : 0 < (l.zip (l.rotate 1)).length := by
    simp [List.length_zip]
    omega
  let p := (l.zip (l.rotate 1))[0]
  have hp : p ∈ (l.zip (l.rotate 1)).toFinset :=
    List.mem_toFinset.mpr (List.getElem_mem hpos)
  have hm : liftPair f p ∈ Cg.map (liftPair g) := by
    change Cg.map (liftPair g) = _ at he
    rw [he]
    exact Finset.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,_,hq⟩ := Finset.mem_map.mp hm
  have heq : g q.1 = f p.1 := congrArg Prod.fst hq
  have hgf : f p.1 ∈ Set.range g := ⟨q.1,heq⟩
  rw [hcomp] at hgf
  exact hgf ⟨p.1,rfl⟩

/-- The global cycle count is the sum of the two sides on a directed cut. -/
private theorem ncard_cut_eq {m k n : ℕ} (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n)
    {adj : Fin n → Fin n → Prop} (hcomp : Set.range g = (Set.range f)ᶜ)
    (hcut : ∀ x y, x ∉ Set.range f → y ∈ Set.range f → ¬ adj x y) :
    (cycles adj).ncard = (cycles (fun a b => adj (f a) (f b))).ncard +
      (cycles (fun a b => adj (g a) (g b))).ncard := by
  rw [cutCycleUnion f g hcomp hcut, Set.ncard_union_eq (cutCycleDisjoint f g hcomp)]
  rw [(Finset.map_injective (liftPair f)).injOn.ncard_image,
    (Finset.map_injective (liftPair g)).injOn.ncard_image]

private theorem chosenCut {n : ℕ} {adj : Fin n → Fin n → Prop}
    (h : ¬ ∀ x y, Relation.ReflTransGen adj x y) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ x ∉ S, ∀ y ∈ S, ¬ adj x y := by
  classical
  push Not at h
  obtain ⟨x,y,hxy⟩ := h
  let S := Finset.univ.filter (fun u => ¬ Relation.ReflTransGen adj x u)
  have hS (u) : u ∈ S ↔ ¬ Relation.ReflTransGen adj x u := by simp [S]
  refine ⟨S, ⟨y,(hS _).mpr hxy⟩, ⟨x,Finset.mem_compl.mpr
    (fun hn => (hS _).mp hn Relation.ReflTransGen.refl)⟩, ?_⟩
  intro a ha b hb hab
  have hra : Relation.ReflTransGen adj x a := by
    by_contra hn
    exact ha ((hS _).mpr hn)
  exact (hS _).mp hb (Relation.ReflTransGen.tail hra hab)

private noncomputable def side {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

private theorem range_side {n : ℕ} (S : Finset (Fin n)) :
    Set.range (side S) = (S : Set (Fin n)) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).2
  · intro hx
    refine ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe S)) ⟨x,hx⟩,?_⟩
    simp [side]

private theorem reverse_embedded {m n : ℕ} {adj : Fin n → Fin n → Prop}
    (f : Fin m ↪ Fin n) (a b : Fin m) (x y : Fin m) :
    reverse adj (f a) (f b) (f x) (f y) =
      reverse (fun u v => adj (f u) (f v)) a b x y := by
  simp only [reverse, f.injective.eq_iff]

private theorem reverse_other {k m n : ℕ} {adj : Fin n → Fin n → Prop}
    (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n) (hsep : Disjoint (Set.range f) (Set.range g))
    (a b : Fin m) (x y : Fin k) :
    reverse adj (f a) (f b) (g x) (g y) = adj (g x) (g y) := by
  have hne (u : Fin m) : g x ≠ f u :=
    fun h => Set.disjoint_left.mp hsep ⟨u,h.symm⟩ ⟨x,rfl⟩
  simp [reverse, hne]

private theorem liftFlip {m k n : ℕ} {adj : Fin n → Fin n → Prop}
    (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n) (hcomp : Set.range g = (Set.range f)ᶜ)
    (hcut : ∀ x y, x ∉ Set.range f → y ∈ Set.range f → ¬ adj x y) :
    ((∃ a b, adj (f a) (f b) ∧
      (cycles (reverse (fun x y => adj (f x) (f y)) a b)).ncard <
      (cycles (fun x y => adj (f x) (f y))).ncard) ∨
     (∃ a b, adj (g a) (g b) ∧
      (cycles (reverse (fun x y => adj (g x) (g y)) a b)).ncard <
      (cycles (fun x y => adj (g x) (g y))).ncard)) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  classical
  have hsep : Disjoint (Set.range f) (Set.range g) := by
    rw [hcomp]
    exact disjoint_compl_right
  rintro (⟨a,b,hab,hless⟩ | ⟨a,b,hab,hless⟩)
  · refine ⟨f a,f b,hab,?_⟩
    have hw : ∀ x y, x ∉ Set.range f → y ∈ Set.range f →
        ¬ reverse adj (f a) (f b) x y := by
      intro x y hx hy hrev
      rcases hrev with hrev | hrev
      · exact hcut _ _ hx hy hrev.1
      · exact hx ⟨b,hrev.1.symm⟩
    rw [ncard_cut_eq f g hcomp hw, ncard_cut_eq f g hcomp hcut]
    simp only [reverse_embedded, reverse_other f g hsep]
    exact Nat.add_lt_add_right hless _
  · refine ⟨g a,g b,hab,?_⟩
    have hw : ∀ x y, x ∉ Set.range f → y ∈ Set.range f →
        ¬ reverse adj (g a) (g b) x y := by
      intro x y hx hy hrev
      rcases hrev with hrev | hrev
      · exact hcut _ _ hx hy hrev.1
      · have hm : y ∈ Set.range g := ⟨a,hrev.2.symm⟩
        exact Set.disjoint_left.mp hsep hy hm
    rw [ncard_cut_eq f g hcomp hw, ncard_cut_eq f g hcomp hcut]
    simp only [reverse_embedded, reverse_other g f hsep.symm]
    exact Nat.add_lt_add_left hless _

private theorem transitive_from_sides {m k n : ℕ} {adj : Fin n → Fin n → Prop}
    (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n) (hcomp : Set.range g = (Set.range f)ᶜ)
    (hcut : ∀ x y, x ∉ Set.range f → y ∈ Set.range f → ¬ adj x y)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (hf : ∀ x y z, adj (f x) (f y) → adj (f y) (f z) → adj (f x) (f z))
    (hg : ∀ x y z, adj (g x) (g y) → adj (g y) (g z) → adj (g x) (g z)) :
    ∀ x y z, adj x y → adj y z → adj x z := by
  classical
  intro x y z hxy hyz
  by_cases hz : z ∈ Set.range f
  · have hy : y ∈ Set.range f := by by_contra h; exact hcut _ _ h hz hyz
    have hx : x ∈ Set.range f := by by_contra h; exact hcut _ _ h hy hxy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨c,rfl⟩ := hz
    exact hf a b c hxy hyz
  · by_cases hx : x ∈ Set.range f
    · exact (htour x z (fun h => hz (h ▸ hx))).mpr (hcut _ _ hz hx)
    have hy : y ∉ Set.range f := fun h => hcut _ _ hx h hxy
    rw [← Set.mem_compl_iff, ← hcomp] at hx hy hz
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨c,rfl⟩ := hz
    exact hg a b c hxy hyz

/-- A decreasing flip for strong tournaments suffices for every tournament. -/
private theorem from_strong
    (H : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
      (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
      ¬ (∀ x y z, adj x y → adj y z → adj x z) →
      (∀ x y, Relation.ReflTransGen adj x y) →
      ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard) :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
      (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
      ¬ (∀ x y z, adj x y → adj y z → adj x z) →
      ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro adj hirr htour hnt
    by_cases hs : ∀ x y, Relation.ReflTransGen adj x y
    · exact H n adj hirr htour hnt hs
    obtain ⟨S,hS,hT,hcut⟩ := chosenCut hs
    let f := side S
    let g := side Sᶜ
    have hcomp : Set.range g = (Set.range f)ᶜ := by
      simp [f,g,range_side]
    have hcut' : ∀ x y, x ∉ Set.range f → y ∈ Set.range f → ¬ adj x y := by
      intro x y hx hy
      exact hcut x (by simpa [f,range_side] using hx) y (by simpa [f,range_side] using hy)
    have hcard (U : Finset (Fin n)) (hne : Uᶜ.Nonempty) : U.card < n := by
      obtain ⟨x,hx⟩ := hne
      have hsub : U ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => Finset.mem_compl.mp hx
          (h.symm ▸ Finset.mem_univ x)⟩
      simpa using Finset.card_lt_card hsub
    apply liftFlip f g hcomp hcut'
    by_cases hf : ∀ x y z, adj (f x) (f y) → adj (f y) (f z) → adj (f x) (f z)
    · right
      refine ih Sᶜ.card (hcard _ (by simpa using hS)) _ (fun i => hirr (g i))
        (fun i j h => htour _ _ (fun he => h (g.injective he))) ?_
      exact fun hg => hnt (transitive_from_sides f g hcomp hcut' htour hf hg)
    · left
      exact ih S.card (hcard _ hT) _ (fun i => hirr (f i))
        (fun i j h => htour _ _ (fun he => h (f.injective he))) hf



private lemma zipped_unique {α : Type*} {l r : List α} (hl : l.Nodup) {p q : α × α}
    (hp : p ∈ l.zip r) (hq : q ∈ l.zip r) (he : p.1 = q.1) : p = q := by
  obtain ⟨i, hi, ri⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rj⟩ := List.mem_iff_getElem.mp hq
  have hi' : i < l.length := by simpa [List.length_zip] using (lt_of_lt_of_le hi (by simp [List.length_zip] : (l.zip r).length ≤ l.length))
  have hj' : j < l.length := lt_of_lt_of_le hj (by simp [List.length_zip])
  have hij : l[i] = l[j] := by
    simpa [← ri, ← rj, List.getElem_zip] using he
  have h := (List.nodup_iff_injective_get.mp hl) (show l.get ⟨i,hi'⟩ = l.get ⟨j,hj'⟩ from hij)
  have heq : i = j := congrArg Fin.val h
  subst j
  exact ri.symm.trans rj

private lemma zipped_unique_snd {α : Type*} {l r : List α} (hr : r.Nodup) {p q : α × α}
    (hp : p ∈ l.zip r) (hq : q ∈ l.zip r) (he : p.2 = q.2) : p = q := by
  have hp' : p.swap ∈ r.zip l := by rw [← List.zip_swap]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have hq' : q.swap ∈ r.zip l := by rw [← List.zip_swap]; exact List.mem_map.mpr ⟨q,hq,rfl⟩
  simpa using congrArg Prod.swap (zipped_unique hr hp' hq' he)

private lemma zip_map_pair {α β : Type*} (f : α → β) (l r : List α) :
    (l.map f).zip (r.map f) = (l.zip r).map (fun p => (f p.1, f p.2)) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => cases r <;> simp [ih]

private lemma cycle_map {n : ℕ} {adj adj' : Fin n → Fin n → Prop}
    {S : Finset (Fin n × Fin n)} (hS : S ∈ cycles adj)
    (e : Equiv.Perm (Fin n)) (h : ∀ p ∈ S, adj' (e p.1) (e p.2)) :
    S.map (Equiv.prodCongr e e).toEmbedding ∈ cycles adj' := by
  rcases hS with ⟨l, hn, hl, ha, rfl⟩
  refine ⟨l.map e, hn.map e.injective, by simpa, ?_, ?_⟩
  · intro p hp
    rw [← List.map_rotate, zip_map_pair] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact h q (List.mem_toFinset.mpr hq)
  · rw [← List.map_rotate, zip_map_pair]
    ext p
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_map]
    rfl

private lemma arc_in_cycle {n : ℕ} {adj : Fin n → Fin n → Prop}
    {S : Finset (Fin n × Fin n)} (hS : S ∈ cycles adj) {p : Fin n × Fin n}
    (hp : p ∈ S) : adj p.1 p.2 := by
  rcases hS with ⟨l, _, _, h, rfl⟩
  exact h p (List.mem_toFinset.mp hp)

private lemma cycle_reverse_swap {n : ℕ} {adj : Fin n → Fin n → Prop}
    (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) {a b : Fin n} (hab : adj a b)
    (hno_middle : ∀ x, ¬ (adj a x ∧ adj x b))
    {S : Finset (Fin n × Fin n)} (hS : S ∈ cycles (reverse adj a b)) (hm : (b,a) ∈ S) :
    S.map (Equiv.prodCongr (Equiv.swap a b) (Equiv.swap a b)).toEmbedding ∈ cycles adj := by
  have hn : a ≠ b := by intro h; subst b; exact hirr a hab
  have hfirst : ∀ p ∈ S, p.1 = b → p = (b,a) := by
    rcases hS with ⟨l, hd, _, _, rfl⟩
    intro p hp h
    exact zipped_unique hd (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hm) h
  have hlast : ∀ p ∈ S, p.2 = a → p = (b,a) := by
    rcases hS with ⟨l, hd, _, _, rfl⟩
    intro p hp h
    exact zipped_unique_snd ((List.nodup_rotate).2 hd)
      (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hm) h
  apply cycle_map hS
  intro p hp
  by_cases h : p = (b,a)
  · subst p
    simpa using hab
  have h1 : p.1 ≠ b := fun hh => h (hfirst p hp hh)
  have h2 : p.2 ≠ a := fun hh => h (hlast p hp hh)
  have hpa := arc_in_cycle hS hp
  have hpa' : adj p.1 p.2 := hpa.elim And.left (fun hr => (h (Prod.ext hr.1 hr.2)).elim)
  by_cases ha : p.1 = a
  · have hb : p.2 ≠ b := by
      intro he
      rcases hpa with hh | hh
      · exact hh.2 ⟨ha,he⟩
      · exact h (Prod.ext hh.1 hh.2)
    have hadj : adj b p.2 := (htour b p.2 hb.symm).mpr fun hz =>
      hno_middle p.2 ⟨ha ▸ hpa',hz⟩
    simpa [ha, Equiv.swap_apply_of_ne_of_ne h2 hb] using hadj
  by_cases hb : p.2 = b
  · have hadj : adj p.1 a := (htour p.1 a ha).mpr fun hz =>
      hno_middle p.1 ⟨hz,hb ▸ hpa'⟩
    simpa [hb, Equiv.swap_apply_of_ne_of_ne ha h1] using hadj
  simpa [Equiv.swap_apply_of_ne_of_ne ha h1, Equiv.swap_apply_of_ne_of_ne h2 hb] using hpa'

private lemma triangle_cycle {n : ℕ} {adj : Fin n → Fin n → Prop}
    (hirr : ∀ i, ¬ adj i i) {a b c : Fin n}
    (hab : adj a b) (hbc : adj b c) (hca : adj c a) :
    ({(a,b), (b,c), (c,a)} : Finset (Fin n × Fin n)) ∈ cycles adj := by
  have hab' : a ≠ b := by intro h; subst b; exact hirr a hab
  have hbc' : b ≠ c := by intro h; subst c; exact hirr b hbc
  have hca' : c ≠ a := by intro h; subst a; exact hirr c hca
  refine ⟨[a,b,c], by simp [hab', hbc', hca'.symm], by simp, ?_, ?_⟩
  · intro p hp
    simp only [List.rotate_cons_succ, List.rotate_zero, List.nil_append, List.cons_append,
      List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [hab, hbc, hca]
  · simp [List.rotate_cons_succ, List.rotate_zero]

private theorem decreases_on_nested_cycle_arc {n : ℕ} {adj : Fin n → Fin n → Prop}
    (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) {a b c : Fin n}
    (hab : adj a b) (hbc : adj b c) (hca : adj c a)
    (hno_middle : ∀ x, ¬ (adj a x ∧ adj x b)) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  have hn : a ≠ b := by intro h; subst b; exact hirr a hab
  have hbc' : b ≠ c := by intro h; subst c; exact hirr b hbc
  have hca' : c ≠ a := by intro h; subst a; exact hirr c hca
  have hback : ¬ adj b a := (htour a b hn).mp hab
  let e := Equiv.prodCongr (Equiv.swap a b) (Equiv.swap a b)
  let F : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) :=
    fun S => if (b,a) ∈ S then S.map e.toEmbedding else S
  have hmarks (S : Finset (Fin n × Fin n)) : (a,b) ∈ S.map e.toEmbedding ↔ (b,a) ∈ S := by
    constructor
    · intro h
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
      have hq' : q = (b,a) := e.injective (he.trans (by simp [e]))
      simpa [hq'] using hq
    · intro h
      exact Finset.mem_map.mpr ⟨(b,a),h,by simp [e]⟩
  have hno_old {S : Finset (Fin n × Fin n)} (hS : S ∈ cycles (reverse adj a b)) :
      (a,b) ∉ S := by
    intro h
    have h' := arc_in_cycle hS h
    rcases h' with ha | ha
    · exact ha.2 ⟨rfl,rfl⟩
    · exact hn ha.1
  have hmark (S : Finset (Fin n × Fin n)) (hS : S ∈ cycles (reverse adj a b)) :
      (a,b) ∈ F S ↔ (b,a) ∈ S := by
    by_cases h : (b,a) ∈ S
    · simpa [F, h] using hmarks S
    · simp [F, h, hno_old hS]
  have hinj : Set.InjOn F (cycles (reverse adj a b)) := by
    intro S hS T hT h
    have hiff : (b,a) ∈ S ↔ (b,a) ∈ T := (hmark S hS).symm.trans (h ▸ hmark T hT)
    by_cases hm : (b,a) ∈ S
    · apply Finset.map_injective e.toEmbedding
      simpa [F, hm, hiff.mp hm] using h
    · have ht : (b,a) ∉ T := fun ht => hm (hiff.mpr ht)
      simpa [F, hm, ht] using h
  have hsub : F '' cycles (reverse adj a b) ⊆ cycles adj := by
    rintro _ ⟨S,hS,rfl⟩
    by_cases hm : (b,a) ∈ S
    · simpa [F, e, hm] using cycle_reverse_swap hirr htour hab hno_middle hS hm
    · simp only [F, if_neg hm]
      rcases hS with ⟨l, hnd, hlen, ha, rfl⟩
      refine ⟨l, hnd, hlen, fun p hp => ?_, rfl⟩
      rcases ha p hp with h' | h'
      · exact h'.1
      · have he : p = (b,a) := Prod.ext h'.1 h'.2
        exact (hm (List.mem_toFinset.mpr (he ▸ hp))).elim
  let C : Finset (Fin n × Fin n) := {(a,b), (b,c), (c,a)}
  have hC : C ∈ cycles adj := triangle_cycle hirr hab hbc hca
  have hmiss : C ∉ F '' cycles (reverse adj a b) := by
    rintro ⟨S,hS,hEq⟩
    have hm : (b,a) ∈ S := (hmark S hS).mp (by rw [hEq]; simp [C])
    have hbcMem : (b,c) ∈ S.map e.toEmbedding := by
      rw [show S.map e.toEmbedding = F S from (if_pos hm).symm, hEq]
      simp [C]
    obtain ⟨q,hq,hq'⟩ := Finset.mem_map.mp hbcMem
    have he : e (a,c) = (b,c) := by simp [e, Equiv.swap_apply_of_ne_of_ne hca' hbc'.symm]
    have hqEq : q = (a,c) := e.injective (hq'.trans he.symm)
    have hArc := arc_in_cycle hS hq
    rw [hqEq] at hArc
    rcases hArc with ha | ha
    · exact (htour c a hca').mp hca ha.1
    · exact hn ha.1
  have hssub : F '' cycles (reverse adj a b) ⊂ cycles adj :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hmiss (h ▸ hC)⟩
  rw [← hinj.ncard_image]
  exact Set.ncard_lt_ncard hssub (Set.toFinite _)


open Finset

/-- A vertex whose out-neighborhood has a source admits a decreasing reversal when that source
has at least as many out-neighbors as the vertex itself. -/
private theorem decrease_at_neighborhood_source {n : ℕ} {adj : Fin n → Fin n → Prop}
    [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) {a b : Fin n}
    (hab : adj a b)
    (hsource : ∀ x, adj a x → x ≠ b → adj b x)
    (hdegree : (univ.filter (adj a)).card ≤ (univ.filter (adj b)).card) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  have hn : a ≠ b := by
    rintro rfl
    exact hirr _ hab
  have hba : ¬ adj b a := (htour a b hn).mp hab
  have hreach : ∃ c, adj b c ∧ ¬ adj a c := by
    by_contra! h
    have hsub : univ.filter (adj b) ⊂ univ.filter (adj a) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_,?_⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩
      · intro he
        have hb : b ∈ univ.filter (adj a) := mem_filter.mpr ⟨mem_univ _,hab⟩
        rw [← he] at hb
        exact hirr _ (mem_filter.mp hb).2
    exact (not_lt_of_ge hdegree) (Finset.card_lt_card hsub)
  obtain ⟨c,hbc,hac⟩ := hreach
  have hca' : c ≠ a := fun h => hba (h ▸ hbc)
  have hca : adj c a := (htour c a hca').mpr hac
  apply decreases_on_nested_cycle_arc hirr htour hab hbc hca
  rintro x ⟨hax,hxb⟩
  have hxb' : x ≠ b := fun h => hirr _ (h ▸ hxb)
  exact (htour x b hxb').mp hxb (hsource x hax hxb')

/-- The minimum-outdegree-two case is resolved by the source of the two-vertex out-neighborhood. -/
private theorem minimum_outdegree_two {n : ℕ} {adj : Fin n → Fin n → Prop}
    [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) {a : Fin n}
    (ha : (univ.filter (adj a)).card = 2)
    (hmin : ∀ v, 2 ≤ (univ.filter (adj v)).card) :
    ∃ b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  obtain ⟨u,v,huv,hset⟩ := Finset.card_eq_two.mp ha
  have hmem (x : Fin n) : adj a x ↔ x = u ∨ x = v := by
    calc
      adj a x ↔ x ∈ univ.filter (adj a) := by simp
      _ ↔ x = u ∨ x = v := by rw [hset]; simp
  by_cases huv' : adj u v
  · have hab : adj a u := (hmem _).mpr (Or.inl rfl)
    refine ⟨u, hab, decrease_at_neighborhood_source hirr htour hab ?_ (ha ▸ hmin u)⟩
    intro x hx hne
    rcases (hmem x).mp hx with h | rfl
    · exact (hne h).elim
    · exact huv'
  · have hvu : adj v u := (htour v u huv.symm).mpr huv'
    have hab : adj a v := (hmem _).mpr (Or.inr rfl)
    refine ⟨v, hab, decrease_at_neighborhood_source hirr htour hab ?_ (ha ▸ hmin v)⟩
    intro x hx hne
    rcases (hmem x).mp hx with rfl | h
    · exact hvu
    · exact (hne h).elim

private theorem tri_of_three_no_source {n : ℕ} {adj : Fin n → Fin n → Prop}
    [DecidableRel adj] (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    {a : Fin n} (ha : (Finset.univ.filter (adj a)).card = 3)
    (hno : ¬ ∃ b, adj a b ∧ ∀ x, adj a x → x ≠ b → adj b x) :
    ∃ x y z, adj a x ∧ adj a y ∧ adj a z ∧ adj x y ∧ adj y z ∧ adj z x := by
  obtain ⟨u,v,w,huv,huw,hvw,hset⟩ := Finset.card_eq_three.mp ha
  have hmem (x : Fin n) : adj a x ↔ x = u ∨ x = v ∨ x = w := by
    calc
      adj a x ↔ x ∈ Finset.univ.filter (adj a) := by simp
      _ ↔ x = u ∨ x = v ∨ x = w := by rw [hset]; simp
  have hau := (hmem _).mpr (Or.inl rfl)
  have hav := (hmem _).mpr (Or.inr (Or.inl rfl))
  have haw := (hmem _).mpr (Or.inr (Or.inr rfl))
  have hU : ¬ (adj u v ∧ adj u w) := by
    rintro ⟨hv,hw⟩
    refine hno ⟨u,hau,fun x hx hne => ?_⟩
    rcases (hmem x).mp hx with h | rfl | rfl
    · exact (hne h).elim
    · exact hv
    · exact hw
  have hV : ¬ (adj v u ∧ adj v w) := by
    rintro ⟨hu,hw⟩
    refine hno ⟨v,hav,fun x hx hne => ?_⟩
    rcases (hmem x).mp hx with rfl | h | rfl
    · exact hu
    · exact (hne h).elim
    · exact hw
  have hW : ¬ (adj w u ∧ adj w v) := by
    rintro ⟨hu,hv⟩
    refine hno ⟨w,haw,fun x hx hne => ?_⟩
    rcases (hmem x).mp hx with rfl | rfl | h
    · exact hu
    · exact hv
    · exact (hne h).elim
  have huw' := htour u w huw
  have hvw' := htour v w hvw
  by_cases h : adj u v
  · have hw : adj w u := (htour w u huw.symm).mpr fun h' => hU ⟨h,h'⟩
    have hv : adj v w := hvw'.mpr fun h' => hW ⟨hw,h'⟩
    exact ⟨u,v,w,hau,hav,haw,h,hv,hw⟩
  · have hv : adj v u := (htour v u huv.symm).mpr h
    have hw : adj w v := (htour w v hvw.symm).mpr fun h' => hV ⟨hv,h'⟩
    have hu : adj u w := huw'.mpr fun h' => hW ⟨h',hw⟩
    exact ⟨u,w,v,hau,haw,hav,hu,hw,hv⟩


/-- The case with minimum outdegree three and cyclic out-neighborhoods at every vertex of degree three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj],
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ x y, Relation.ReflTransGen adj x y) →
    (∀ a, 3 ≤ (Finset.univ.filter (adj a)).card) →
    (∃ a, (Finset.univ.filter (adj a)).card = 3) →
    (∀ a, (Finset.univ.filter (adj a)).card = 3 →
      ∃ x y z, adj a x ∧ adj a y ∧ adj a z ∧ adj x y ∧ adj y z ∧ adj z x) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- The case with minimum outdegree at least four and no source in a minimum-degree vertex's out-neighborhood. -/
def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj],
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ x y, Relation.ReflTransGen adj x y) →
    (∀ a, 4 ≤ (Finset.univ.filter (adj a)).card) →
    (∀ a, (∀ b, (Finset.univ.filter (adj a)).card ≤ (Finset.univ.filter (adj b)).card) →
      ¬ ∃ b, adj a b ∧ ∀ x, adj a x → x ≠ b → adj b x) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → type_of% @OMA.S_opg_adams_conjecture.main := by
  classical
  intro h1 h2
  apply from_strong
  intro n adj hirr htour hnt hs
  let d (a : Fin n) := (Finset.univ.filter (adj a)).card
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hn
    apply hnt
    intro a _ _ _ _
    exact (hn ⟨a,Finset.mem_univ _⟩).elim
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image _ d hn
  have hmin (b : Fin n) : d a ≤ d b := ha _ (Finset.mem_univ _)
  by_cases hsource : ∃ a b, (∀ c, d a ≤ d c) ∧ adj a b ∧
      ∀ x, adj a x → x ≠ b → adj b x
  · obtain ⟨a,b,hm,hab,hb⟩ := hsource
    exact ⟨a,b,hab,decrease_at_neighborhood_source hirr htour hab hb (hm b)⟩
  have hno (a : Fin n) (ha : ∀ c, d a ≤ d c) :
      ¬ ∃ b, adj a b ∧ ∀ x, adj a x → x ≠ b → adj b x := by
    rintro ⟨b,hab,hb⟩
    exact hsource ⟨a,b,ha,hab,hb⟩
  have hasOther : ∃ b : Fin n, a ≠ b := by
    by_contra! he
    apply hnt
    intro x y _ hxy _
    have h : x = y := (he x).symm.trans (he y)
    exact (hirr y (h ▸ hxy)).elim
  obtain ⟨b,hab⟩ := hasOther
  have hpos : 0 < d a := by
    obtain h | ⟨c,hac,_⟩ := (hs a b).cases_head
    · exact (hab h).elim
    · exact Finset.card_pos.mpr ⟨c,by simp [hac]⟩
  by_cases htwo : d a = 2
  · obtain ⟨b,hab,hlt⟩ := minimum_outdegree_two hirr htour htwo (fun x => htwo ▸ hmin x)
    exact ⟨a,b,hab,hlt⟩
  have hmin3 : 3 ≤ d a := by
    by_contra hn3
    have h12 : d a = 1 ∨ d a = 2 := by omega
    rcases h12 with he | he
    · obtain ⟨b,hb⟩ := Finset.card_eq_one.mp he
      have hm (x : Fin n) : adj a x ↔ x = b := by
        calc
          adj a x ↔ x ∈ Finset.univ.filter (adj a) := by simp
          _ ↔ x = b := by rw [hb]; simp
      exact hno a hmin ⟨b,(hm _).mpr rfl,fun x hx ne => (ne ((hm _).mp hx)).elim⟩
    · exact htwo he
  by_cases he : d a = 3
  · apply h1 n adj hirr htour hs (fun x => hmin3.trans (hmin x)) ⟨a,he⟩
    intro b hb
    exact tri_of_three_no_source htour hb (hno b (fun x => by
      change d b ≤ d x
      have hb' : d b = 3 := hb
      rw [hb', ← he]
      exact hmin x))
  · have hmin4 : 4 ≤ d a := by omega
    exact h2 n adj hirr htour hs (fun x => hmin4.trans (hmin x)) hno

end OMA.R_opg_adams_conjecture_R2
