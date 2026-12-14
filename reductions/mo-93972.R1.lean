import OMAStatements.S_mo_93972
import Mathlib

/-!
For disjoint rows a 4:4 coloring with minority at most two per row exists.
Pair the cells of each block and view a pair as an edge between its two row
owners (a separate dummy for each unused cell). A maximum cut leaves at most
four internal edges per owner. Hall's theorem assigns those edges to endpoints
with at most two losses per owner. Across the cut both endpoint signs agree
with their owner's preferences.

For rows of vertex multiplicity at most two, shared vertices define a multigraph
on the rows. If every subfamily spans at most as many shared vertices as rows,
a second Hall assignment deletes at most one cell per row to make rows disjoint.
Separately, a row using at most seven previously occupied block positions can be
extended by flipping fresh blocks. The remaining cases concern uniform size
eight and families containing a size-nine row.
-/

-- Credit: @Deldor14
namespace OMA.R_mo_93972_R1
open Classical
open Finset

/-- Assign signs to vertices so each vertex sees at most half its edges
inside its own sign class. Edges are indexed, so parallel edges count. -/
private theorem local_cut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (l r : E → V) (ne : ∀ e, l e ≠ r e) :
    ∃ c : V → Bool, ∀ v, 2 * (univ.filter (fun e => (l e = v ∨ r e = v) ∧ c (l e) = c (r e))).card ≤
      (univ.filter (fun e => l e = v ∨ r e = v)).card := by
  classical
  let cost (s : V → Bool) := ∑ e : E, (if s (l e) = s (r e) then 1 else 0 : ℕ)
  obtain ⟨c,_,lowest⟩ := univ.exists_min_image cost univ_nonempty
  refine ⟨c,fun v => ?_⟩
  let c' := Function.update c v (!(c v))
  have opt : cost c ≤ cost c' := lowest c' (mem_univ _)
  have changeAt (e : E) :
      (if c' (l e) = c' (r e) then 1 else 0 : ℕ) +
      2 * (if (l e = v ∨ r e = v) ∧ c (l e) = c (r e) then 1 else 0) =
      (if c (l e) = c (r e) then 1 else 0) + (if l e = v ∨ r e = v then 1 else 0) := by
    by_cases h : l e = v
    · have h' : r e ≠ v := fun eq => ne e (h.trans eq.symm)
      simp only [c',h,Function.update_self,Function.update_of_ne h',true_or,true_and,if_true]
      cases c v <;> cases c (r e) <;> decide
    by_cases h' : r e = v
    · simp only [c',h',Function.update_self,Function.update_of_ne h,or_true,true_and,if_true]
      cases c v <;> cases c (l e) <;> decide
    simp [c',h,h']
  have total := Finset.sum_congr (s₁ := (univ : Finset E)) rfl (fun e _ => changeAt e)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  change (cost c') + _ = (cost c) + _ at total
  simp only [Finset.card_filter]
  omega

/-- A multigraph of maximum degree four can charge each edge to one of
its endpoints, with at most two charges per vertex. -/
private theorem two_charges {V E : Type*} [Fintype E] [DecidableEq V] (l r : E → V)
    (ne : ∀ e, l e ≠ r e) (bd : ∀ v, (univ.filter (fun e => l e = v ∨ r e = v)).card ≤ 4) :
    ∃ f : E → V × Fin 2, Function.Injective f ∧ ∀ e, (f e).1 = l e ∨ (f e).1 = r e := by
  classical
  let ends (e : E) : Finset V := {l e,r e}
  let slots (e : E) := (ends e) ×ˢ (univ : Finset (Fin 2))
  have hall (s : Finset E) : s.card ≤ (s.biUnion slots).card := by
    let T := s.biUnion ends
    have low (e) (he : e ∈ s) : 2 ≤ (T.bipartiteAbove (fun e v => v ∈ ends e) e).card := by
      have sub : ends e ⊆ T := subset_biUnion_of_mem ends he
      have eq : T.bipartiteAbove (fun e v => v ∈ ends e) e = ends e := by
        ext v; simp [mem_bipartiteAbove]; exact fun hv => sub hv
      rw [eq]; simp [ends,ne e]
    have high (v) (_ : v ∈ T) : (s.bipartiteBelow (fun e v => v ∈ ends e) v).card ≤ 4 := by
      apply le_trans (Finset.card_le_card ?_) (bd v)
      intro e he
      have hv : v ∈ ends e := (Finset.mem_filter.mp he).2
      simpa [ends,eq_comm] using hv
    have count := card_mul_le_card_mul (s := s) (t := T) (fun e v => v ∈ ends e) low high
    have prod : s.biUnion slots = T ×ˢ (univ : Finset (Fin 2)) := by ext p; simp [slots,T]
    rw [prod,card_product]; simp only [card_univ,Fintype.card_fin]; omega
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective slots).mp hall
  exact ⟨f,inj,fun e => by simpa [slots,ends] using hf e⟩

/-- For degree at most nine, signs at the two ends of each edge can be
chosen oppositely with at most two disagreements per vertex. -/
theorem sign_edges {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (l r : E → V) (ne : ∀ e, l e ≠ r e)
    (deg : ∀ v, (univ.filter (fun e => l e = v ∨ r e = v)).card ≤ 9) :
    ∃ (c : V → Bool) (a : E → Bool), ∀ v,
      (univ.filter (fun e => (l e = v ∧ a e ≠ c v) ∨ (r e = v ∧ (!(a e)) ≠ c v))).card ≤ 2 := by
  classical
  obtain ⟨c,cut⟩ := local_cut l r ne
  let I := {e : E // c (l e) = c (r e)}
  have internal (v : V) :
      (univ.filter (fun e : I => l e.val = v ∨ r e.val = v)).card ≤ 4 := by
    have le := Finset.card_le_card_of_injOn (fun e : I => e.val)
      (s := univ.filter (fun e : I => l e.val = v ∨ r e.val = v))
      (t := univ.filter (fun e : E => (l e = v ∨ r e = v) ∧ c (l e) = c (r e)))
      (fun e h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,e.property⟩)
      Subtype.val_injective.injOn
    have hc := cut v
    have hd := deg v
    omega
  obtain ⟨f,inj,ends⟩ := two_charges (fun e : I => l e.val) (fun e : I => r e.val)
    (fun e => ne _) internal
  let a (e : E) := if h : c (l e) = c (r e) then
    (if (f ⟨e,h⟩).1 = l e then !(c (l e)) else c (l e)) else c (l e)
  refine ⟨c,a,fun v => ?_⟩
  let bad (e : E) := (l e = v ∧ a e ≠ c v) ∨ (r e = v ∧ (!(a e)) ≠ c v)
  have charged (e : E) (he : bad e) : ∃ h : c (l e) = c (r e), (f ⟨e,h⟩).1 = v := by
    have bits : ∀ u v : Bool, u ≠ v → (!u) = v := by decide
    by_cases h : c (l e) = c (r e)
    · refine ⟨h,?_⟩
      rcases he with ⟨hl,loss⟩ | ⟨hr,loss⟩
      · by_contra miss
        have m : (f ⟨e,h⟩).1 ≠ l e := fun eq => miss (eq.trans hl)
        exact loss (by simpa only [a,dif_pos h,if_neg m] using congrArg c hl)
      · rcases ends ⟨e,h⟩ with left | right
        · exact False.elim (loss (by simpa only [a,dif_pos h,if_pos left,Bool.not_not] using h.trans (congrArg c hr)))
        · exact right.trans hr
    · have h' : a e = c (l e) := dif_neg h
      rcases he with ⟨hl,loss⟩ | ⟨hr,loss⟩
      · exact False.elim (loss (h'.trans (congrArg c hl)))
      · exact False.elim (loss (by rw [h',← hr]; exact bits _ _ h))
  let slot (e : E) : Fin 2 := if he : bad e then (f ⟨e,(charged e he).choose⟩).2 else 0
  have injSlot : Set.InjOn slot (↑(univ.filter bad) : Set E) := by
    intro x hx y hy eq
    have bx : bad x := (mem_filter.mp hx).2
    have by' : bad y := (mem_filter.mp hy).2
    let x' : I := ⟨x,(charged x bx).choose⟩
    let y' : I := ⟨y,(charged y by').choose⟩
    have first : (f x').1 = (f y').1 := (charged x bx).choose_spec.trans (charged y by').choose_spec.symm
    have second : (f x').2 = (f y').2 := by simpa only [slot,dif_pos bx,dif_pos by',x',y'] using eq
    exact congrArg Subtype.val (inj (Prod.ext first second))
  have card := Finset.card_le_card_of_injOn slot (t := (univ : Finset (Fin 2)))
    (fun _ _ => mem_univ _) injSlot
  simpa only [card_univ,Fintype.card_fin] using card

/-- For pairwise disjoint transversal rows of size at most nine, two
vertices on the minority side per row suffice, with every block split 4:4. -/
theorem disjoint_rows {ℓ : ℕ} {ι : Type*} [Fintype ι] (T : ι → Finset (Fin ℓ × Fin 8))
    (size : ∀ i, (T i).card ≤ 9)
    (tr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x.1 = y.1 → x = y)
    (uniq : ∀ x i j, x ∈ T i → x ∈ T j → i = j) :
    ∃ A : Finset (Fin ℓ × Fin 8), (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i, (T i ∩ A).card ≤ 2 ∨ (T i \ A).card ≤ 2 := by
  classical
  let Cell := Fin ℓ × Fin 8
  let Pair := Fin ℓ × Fin 4
  let Owner := ι ⊕ Cell
  let e : Fin 8 ≃ Fin 4 × Bool := Fintype.equivOfCardEq (by decide)
  let cell (p : Pair) (s : Bool) : Cell := (p.1,e.symm (p.2,s))
  let key (x : Cell) : Pair := (x.1,(e x.2).1)
  have key_cell (p : Pair) (s : Bool) : key (cell p s) = p := by simp [key,cell]
  have repr (x : Cell) : cell (key x) (e x.2).2 = x := by simp [key,cell]
  let own (x : Cell) : Owner := if h : ∃ i, x ∈ T i then Sum.inl h.choose else Sum.inr x
  have row {x : Cell} {i : ι} : own x = Sum.inl i ↔ x ∈ T i := by
    by_cases h : ∃ j, x ∈ T j
    · simp only [own,dif_pos h]
      exact ⟨fun eq => (Sum.inl.inj eq) ▸ h.choose_spec,fun hx => congrArg Sum.inl (uniq x _ _ h.choose_spec hx)⟩
    · simp [own,h,show x ∉ T i from fun hi => h ⟨i,hi⟩]
  have dummy {x y : Cell} (h : own x = Sum.inr y) : x = y := by
    unfold own at h
    split at h
    · contradiction
    · exact Sum.inr.inj h
  let L (p : Pair) := own (cell p true)
  let R (p : Pair) := own (cell p false)
  have ne (p : Pair) : L p ≠ R p := by
    intro h
    have contra : cell p true ≠ cell p false := by
      intro eq
      have := congrArg (fun x : Cell => (e x.2).2) eq
      simp [cell] at this
    generalize hval : L p = o at h
    cases o with
    | inl i => exact contra (tr i _ (row.mp hval) _ (row.mp h.symm) rfl)
    | inr x => exact contra ((dummy hval).trans (dummy h.symm).symm)
  have deg (v : Owner) : (univ.filter (fun p => L p = v ∨ R p = v)).card ≤ 9 := by
    let pick (p : Pair) := if L p = v then cell p true else cell p false
    have kp (p : Pair) : key (pick p) = p := by dsimp [pick]; split <;> apply key_cell
    have inject : Function.Injective pick := fun x y h => (kp x).symm.trans ((congrArg key h).trans (kp y))
    have tag p (hp : L p = v ∨ R p = v) : own (pick p) = v := by
      dsimp [pick]; split <;> tauto
    cases v with
    | inl i =>
      exact (card_le_card_of_injOn pick (fun p hp => row.mp (tag p (mem_filter.mp hp).2))
        inject.injOn).trans (size i)
    | inr x =>
      have bound := card_le_card_of_injOn pick (t := {x}) (s := univ.filter (fun p => L p = Sum.inr x ∨ R p = Sum.inr x))
        (fun p hp => mem_singleton.mpr (dummy (tag p (mem_filter.mp hp).2))) inject.injOn
      simpa using bound.trans (by simp : ({x} : Finset Cell).card ≤ 9)
  obtain ⟨c,a,bound⟩ := sign_edges L R ne deg
  let val (x : Cell) := if (e x.2).2 then a (key x) else !(a (key x))
  have vc (p : Pair) (s : Bool) : val (cell p s) = if s then a p else !(a p) := by
    simp [val,cell,key]
  let A := univ.filter (fun x : Cell => val x = true)
  refine ⟨A,?_,?_⟩
  · intro j
    let chosen (t : Fin 4) := cell (j,t) (a (j,t))
    have inj : Function.Injective chosen := by
      intro x y heq
      have := congrArg (fun z => (key z).2) heq
      simpa only [chosen,key_cell] using this
    have eq : A.filter (fun x => x.1 = j) = univ.image chosen := by
      ext x
      simp only [A,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨red,hj⟩
        have hmark : (e x.2).2 = a (key x) := by
          change (if (e x.2).2 then a (key x) else !(a (key x))) = true at red
          revert red; cases (e x.2).2 <;> cases a (key x) <;> decide
        refine ⟨(e x.2).1,?_⟩
        change cell (j,(e x.2).1) (a (j,(e x.2).1)) = x
        rw [← hj]
        change cell (key x) (a (key x)) = x
        rw [← hmark,repr]
      · rintro ⟨t,rfl⟩
        refine ⟨?_,rfl⟩
        rw [show chosen t = cell (j,t) (a (j,t)) from rfl,vc]
        cases a (j,t) <;> decide
    calc
      _ = (univ.image chosen).card := congrArg Finset.card eq
      _ = _ := by rw [card_image_of_injective _ inj]; decide
  · intro i
    let D := (T i).filter (fun x => val x ≠ c (Sum.inl i))
    have count : D.card ≤ 2 := by
      apply le_trans (card_le_card_of_injOn key ?_ ?_) (bound (Sum.inl i))
      · intro x hx
        obtain ⟨hx,loss⟩ := mem_filter.mp hx
        have owner := row.mpr hx
        have rep := repr x
        cases hh : (e x.2).2 with
        | false =>
          rw [hh] at rep
          exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨(congrArg own rep).trans owner,
            fun eq => loss (by rw [← rep,vc]; exact eq)⟩⟩
        | true =>
          rw [hh] at rep
          exact mem_filter.mpr ⟨mem_univ _,Or.inl ⟨(congrArg own rep).trans owner,
            fun eq => loss (by rw [← rep,vc]; exact eq)⟩⟩
      · intro x hx y hy eq
        exact tr i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (congrArg (fun p : Pair => p.1) eq)
    cases h : c (Sum.inl i) with
    | false =>
      left
      apply (card_le_card ?_).trans count
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).1,by
        have red := (mem_filter.mp (mem_inter.mp hx).2).2
        rw [h,red]; decide⟩
    | true =>
      right
      apply (card_le_card ?_).trans count
      intro x hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,by
        rw [h]; exact fun red => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,red⟩)⟩

/-- Shared vertices are edges of a multigraph on the rows. If no row
subfamily spans more such edges than it has rows, one may discard at most
one vertex per row to recover disjoint rows. -/
theorem pseudoforest_rows {ℓ : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (Fin ℓ × Fin 8))
    (size : ∀ i, (S i).card ≤ 9)
    (tr : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y)
    (deg : ∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ 2)
    (sparse : ∀ I : Finset ι, (univ.filter (fun x =>
      2 ≤ (I.filter (fun i => x ∈ S i)).card)).card ≤ I.card) :
    ∃ A : Finset (Fin ℓ × Fin 8), (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3 := by
  classical
  let Cell := Fin ℓ × Fin 8
  let flags (x : Cell) := univ.filter (fun i => x ∈ S i)
  let Shared := {x : Cell // 2 ≤ (flags x).card}
  let opts (x : Shared) := flags x.val
  have hall (U : Finset Shared) : U.card ≤ (U.biUnion opts).card := by
    let I := U.biUnion opts
    have le := card_le_card_of_injOn (fun x : Shared => x.val) (s := U)
      (t := univ.filter (fun x => 2 ≤ (I.filter (fun i => x ∈ S i)).card)) (by
        intro x hx
        refine mem_filter.mpr ⟨mem_univ _,x.property.trans (card_le_card ?_)⟩
        intro i hi
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hi⟩,(mem_filter.mp hi).2⟩)
      Subtype.val_injective.injOn
    exact le.trans (sparse I)
  obtain ⟨lose,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective opts).mp hall
  let T (i : ι) := (S i).filter (fun x => ¬ ∃ h : 2 ≤ (flags x).card, lose ⟨x,h⟩ = i)
  have sub (i : ι) : T i ⊆ S i := filter_subset _ _
  have unique x i j (hx : x ∈ T i) (hy : x ∈ T j) : i = j := by
    by_contra ne
    have hi : i ∈ flags x := mem_filter.mpr ⟨mem_univ _,sub i hx⟩
    have hj : j ∈ flags x := mem_filter.mpr ⟨mem_univ _,sub j hy⟩
    have eq : ({i,j} : Finset ι) = flags x := by
      apply Finset.eq_of_subset_of_card_le
      · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hi hj
      · simpa [ne,flags] using deg x
    have hs : 2 ≤ (flags x).card := by simp [← eq,ne]
    have hm : lose ⟨x,hs⟩ ∈ ({i,j} : Finset ι) := eq ▸ mem ⟨x,hs⟩
    rcases (show lose ⟨x,hs⟩ = i ∨ lose ⟨x,hs⟩ = j by simpa using hm) with a | b
    · exact (mem_filter.mp hx).2 ⟨hs,a⟩
    · exact (mem_filter.mp hy).2 ⟨hs,b⟩
  have omitted (i : ι) : (S i \ T i).card ≤ 1 := by
    have loss {x} (hx : x ∈ S i \ T i) : ∃ h : 2 ≤ (flags x).card, lose ⟨x,h⟩ = i := by
      by_contra miss
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,miss⟩)
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,ha⟩ := loss hx
    obtain ⟨b,hb⟩ := loss hy
    exact congrArg (fun z : Shared => z.val) (inj (ha.trans hb.symm))
  obtain ⟨A,bal,hA⟩ := disjoint_rows T (fun i => (card_le_card (sub _)).trans (size _))
    (fun i x hx y hy => tr i x (sub _ hx) y (sub _ hy)) unique
  refine ⟨A,bal,fun i => ?_⟩
  have transfer (P : Finset Cell) : (S i ∩ P).card ≤ (T i ∩ P).card + 1 := by
    have incl : S i ∩ P ⊆ (T i ∩ P) ∪ (S i \ T i) := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hs,hp⟩
      by_cases ht : x ∈ T i
      · exact mem_union_left _ (mem_inter.mpr ⟨ht,hp⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hs,ht⟩)
    exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left (omitted i) _))
  rcases hA i with a | b
  · left; have := transfer A; omega
  · right
    have h := transfer (univ \ A)
    have diff (U : Finset Cell) : U ∩ (univ \ A) = U \ A := by ext; simp
    rw [diff,diff] at h; omega

private def balanced {ℓ : ℕ} (A : Finset (Fin ℓ × Fin 8)) :=
  ∀ j, (A.filter (fun x => x.1 = j)).card = 4

private def safeRow {V : Type*} [DecidableEq V] (S A : Finset V) :=
  (S ∩ A).card ≤ 3 ∨ (S \ A).card ≤ 3

private def good {ℓ r : ℕ} (S : Fin r → Finset (Fin ℓ × Fin 8)) (I : Finset (Fin r)) :=
  ∃ A : Finset (Fin ℓ × Fin 8), balanced A ∧ ∀ i ∈ I, safeRow (S i) A

private theorem flip_blocks {ℓ : ℕ} (A : Finset (Fin ℓ × Fin 8)) (bal : balanced A)
    (flip : Fin ℓ → Prop) [DecidablePred flip] :
    balanced (univ.filter (fun x : Fin ℓ × Fin 8 => if flip x.1 then x ∉ A else x ∈ A)) := by
  classical
  intro j
  let U : Finset (Fin ℓ × Fin 8) := (univ : Finset (Fin 8)).image (fun t => (j,t))
  have memU (x : Fin ℓ × Fin 8) : x ∈ U ↔ x.1 = j := by
    rcases x with ⟨k,t⟩; simp [U,eq_comm]
  have sizeU : U.card = 8 := by
    rw [show U = _ from rfl,card_image_of_injective _ (fun x y eq => congrArg Prod.snd eq)]
    decide
  let old := A.filter (fun x => x.1 = j)
  have oldsize : old.card = 4 := bal j
  by_cases f : flip j
  · have eq : (univ.filter (fun x : Fin ℓ × Fin 8 => if flip x.1 then x ∉ A else x ∈ A)).filter
        (fun x => x.1 = j) = U \ old := by
      ext x
      by_cases hj : x.1 = j <;> simp [memU,old,hj,f]
    have sub : old ⊆ U := fun x hx => (memU x).2 (mem_filter.mp hx).2
    have := card_sdiff_add_card_eq_card sub
    rw [eq]; omega
  · have eq : (univ.filter (fun x : Fin ℓ × Fin 8 => if flip x.1 then x ∉ A else x ∈ A)).filter
        (fun x => x.1 = j) = old := by
      ext x
      by_cases hj : x.1 = j <;> simp [old,hj,f]
    exact eq ▸ oldsize

/-- A new transversal row with at most seven previously occupied block
positions can always be added. In each fresh block flip both colors if
needed, leaving every older row untouched. -/
private theorem extend_row {ℓ r : ℕ} (S : Fin r → Finset (Fin ℓ × Fin 8)) (I : Finset (Fin r))
    (i : Fin r) (tr : ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y)
    (before : good S I)
    (few : ((S i).filter (fun x => ∃ j ∈ I, ∃ y ∈ S j, y.1 = x.1)).card ≤ 7) :
    good S (insert i I) := by
  classical
  obtain ⟨A,hA,hI⟩ := before
  let used (j : Fin ℓ) := ∃ k ∈ I, ∃ y ∈ S k, y.1 = j
  let F := (S i).filter (fun x => used x.1)
  have sum : (F ∩ A).card + (F \ A).card = F.card := by
    simpa [Nat.add_comm] using card_sdiff_add_card_inter F A
  let red : Prop := (F \ A).card ≤ 3
  let flip (j : Fin ℓ) := ¬ used j ∧ ∃ x ∈ S i, x.1 = j ∧ ¬ (x ∈ A ↔ red)
  let B := univ.filter (fun x : Fin ℓ × Fin 8 => if flip x.1 then x ∉ A else x ∈ A)
  have old x (h : used x.1) : x ∈ B ↔ x ∈ A := by
    have nf : ¬ flip x.1 := fun pair => pair.1 h
    simp [B,nf]
  have fresh x (hx : x ∈ S i) (h : ¬ used x.1) : x ∈ B ↔ red := by
    have f : flip x.1 ↔ ¬ (x ∈ A ↔ red) := by
      constructor
      · rintro ⟨_,y,hy,eq,miss⟩
        exact tr _ hy _ hx eq ▸ miss
      · exact fun miss => ⟨h,x,hx,rfl,miss⟩
    by_cases hr : red <;> by_cases ha : x ∈ A <;> simp [B,f,hr,ha]
  refine ⟨B,flip_blocks A hA flip,?_⟩
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · by_cases hr : red
    · right
      have inc : S k \ B ⊆ F \ A := by
        intro x hx
        obtain ⟨hs,hb⟩ := mem_sdiff.mp hx
        by_cases hu : used x.1
        · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,hu⟩,fun ha => hb ((old x hu).2 ha)⟩
        · exact False.elim (hb ((fresh x hs hu).2 hr))
      exact (card_le_card inc).trans hr
    · left
      have inc : S k ∩ B ⊆ F ∩ A := by
        intro x hx
        obtain ⟨hs,hb⟩ := mem_inter.mp hx
        by_cases hu : used x.1
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,hu⟩,(old x hu).1 hb⟩
        · exact False.elim (hr ((fresh x hs hu).1 hb))
      apply (card_le_card inc).trans
      change ¬ (F \ A).card ≤ 3 at hr
      change F.card ≤ 7 at few
      omega
  · have same (x) (hx : x ∈ S k) := old x ⟨k,hk,x,hx,rfl⟩
    have eq1 : S k ∩ B = S k ∩ A := by ext x; by_cases h : x ∈ S k <;> simp [h,same x]
    have eq2 : S k \ B = S k \ A := by ext x; by_cases h : x ∈ S k <;> simp [h,same x]
    simpa only [safeRow,eq1,eq2] using hI k hk

/-- Uniform size eight in the remaining core. -/
def H1 : Prop := ∀ (ℓ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (S : ι → Finset (Fin ℓ × Fin 8)), (∀ i, (S i).card = 8) →
  (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
  (∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ 2) →
  (∀ i, 8 ≤ ((S i).filter (fun x => ∃ j, j ≠ i ∧ ∃ y ∈ S j, y.1 = x.1)).card) →
  (∃ K : Finset ι, K.card < (univ.filter (fun x => 2 ≤ (K.filter (fun i => x ∈ S i)).card)).card) →
  ∃ A : Finset (Fin ℓ × Fin 8), (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
    ∀ i, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3

/-- A size-nine row occurs in the remaining core. -/
def H2 : Prop := ∀ (ℓ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (S : ι → Finset (Fin ℓ × Fin 8)), (∀ i, (S i).card ≤ 9) → (∃ i, (S i).card = 9) →
  (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
  (∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ 2) →
  (∀ i, 8 ≤ ((S i).filter (fun x => ∃ j, j ≠ i ∧ ∃ y ∈ S j, y.1 = x.1)).card) →
  (∃ K : Finset ι, K.card < (univ.filter (fun x => 2 ≤ (K.filter (fun i => x ∈ S i)).card)).card) →
  ∃ A : Finset (Fin ℓ × Fin 8), (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
    ∀ i, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_93972.main := by
  classical
  intro eight mixed ℓ r S size tr deg
  have solve (I : Finset (Fin r)) : good S I := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      by_cases core : ∀ i ∈ I, 8 ≤ ((S i).filter (fun x =>
          ∃ j ∈ I.erase i, ∃ y ∈ S j, y.1 = x.1)).card
      · let T (i : I) := S i.val
        have sizeT (i : I) : (T i).card ≤ 9 := size i
        have trT (i : I) : ∀ x ∈ T i, ∀ y ∈ T i, x.1 = y.1 → x = y := tr i
        have degT (x : Fin ℓ × Fin 8) :
            (univ.filter (fun i : I => x ∈ T i)).card ≤ 2 := by
          exact (card_le_card_of_injOn Subtype.val
            (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
            Subtype.val_injective.injOn).trans (deg x)
        have coreT (i : I) : 8 ≤ ((T i).filter (fun x =>
            ∃ j : I, j ≠ i ∧ ∃ y ∈ T j, y.1 = x.1)).card := by
          apply (core i i.property).trans (card_le_card ?_)
          intro x hx
          obtain ⟨hxi,j,hj,y,hy,eq⟩ := mem_filter.mp hx
          obtain ⟨ne,hj⟩ := mem_erase.mp hj
          exact mem_filter.mpr ⟨hxi,⟨j,hj⟩,fun eq => ne (congrArg Subtype.val eq),y,hy,eq⟩
        have lift (h : ∃ A : Finset (Fin ℓ × Fin 8), balanced A ∧ ∀ i : I, safeRow (T i) A) :
            good S I := by
          obtain ⟨A,hA,hT⟩ := h
          exact ⟨A,hA,fun i hi => hT ⟨i,hi⟩⟩
        apply lift
        by_cases thin : ∀ K : Finset I, (univ.filter (fun x =>
            2 ≤ (K.filter (fun i => x ∈ T i)).card)).card ≤ K.card
        · exact pseudoforest_rows T sizeT trT degT thin
        push Not at thin
        by_cases nine : ∃ i : I, (T i).card = 9
        · exact mixed ℓ I T sizeT nine trT degT coreT thin
        · have all8 (i : I) : (T i).card = 8 := by
            have low := (coreT i).trans (card_filter_le _ _)
            have high := sizeT i
            have exc : (T i).card ≠ 9 := fun h => nine ⟨i,h⟩
            omega
          exact eight ℓ I T all8 trT degT coreT thin
      · push Not at core
        obtain ⟨i,hi,hsmall⟩ := core
        have prev := ih (I.erase i) (erase_ssubset hi)
        have next := extend_row S (I.erase i) i (tr i) prev (by omega)
        simpa [insert_erase hi] using next
  obtain ⟨A,bal,h⟩ := solve univ
  exact ⟨A,bal,fun i => h i (mem_univ i)⟩

end OMA.R_mo_93972_R1
