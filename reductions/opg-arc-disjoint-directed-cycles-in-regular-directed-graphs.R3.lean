import OMAStatements.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3
open Finset Function OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open scoped Classical

section
variable {V : Type} [Fintype V] {G : Digraph V}

-- A lifted cycle can revisit the split vertex. Extract a simple cycle
-- inside its own support, so distinct supports stay disjoint.
private theorem extractCycle (loop : ∀ x, ¬ G.Adj x x) (R : V → V → Prop)
    (sub : ∀ x y, R x y → G.Adj x y)
    (start : ∃ x y, R x y) (step : ∀ x y, R x y → ∃ z, R y z) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ p ∈ arcSet c, R p.1 p.2 := by
  let S := {x : V // ∃ y, R x y}
  have next : ∀ x : S, ∃ y : S, R x.val y.val := by
    intro x
    obtain ⟨y,h⟩ := x.property
    exact ⟨⟨y,step _ _ h⟩,h⟩
  choose f hf using next
  obtain ⟨x,hx⟩ := start
  let a : S := ⟨x,hx⟩
  have rep : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
    obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] a)
    rcases h.lt_or_gt with l|l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  obtain ⟨i,j,l,e⟩ := rep
  let b := f^[i] a
  have per : IsPeriodicPt f (j-i) b := by
    change f^[j-i] (f^[i] a) = f^[i] a
    rw [← iterate_add_apply, Nat.sub_add_cancel l.le,e]
  let m := minimalPeriod f b
  have pos : 0 < m := per.minimalPeriod_pos (by omega)
  have two : 2 ≤ m := by
    by_contra h
    have fix : f b = b := minimalPeriod_eq_one_iff_isFixedPt.mp (show m = 1 by omega)
    have z := hf b
    rw [fix] at z
    exact loop _ (sub _ _ z)
  let c : Fin m → V := fun t => (f^[t.val] b).val
  have edges : ∀ t, R (c t) (c (finRotate m t)) := by
    intro t
    have : NeZero m := ⟨by omega⟩
    have rot : (finRotate m t).val = (t.val+1)%m := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one']
      exact (Nat.add_mod_mod _ _ _)
    change R (f^[t.val] b).val (f^[(finRotate m t).val] b).val
    rw [rot, show f^[(t.val+1)%m] b = f^[t.val+1] b from iterate_mod_minimalPeriod_eq,
      iterate_succ_apply']
    exact hf _
  refine ⟨m,c,⟨two,?_,fun t => sub _ _ (edges t)⟩,?_⟩
  · intro s t eq
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := b) s.isLt t.isLt).mp (Subtype.ext eq))
  · rintro p ⟨t,rfl⟩
    exact edges t

private theorem liftPacking (v : V) (M : V → V → Prop)
    (loop : ∀ x, ¬ G.Adj x x)
    (legs : ∀ x y, M x y → G.Adj x v ∧ G.Adj v y)
    (row : ∀ x y z, M x y → M x z → y = z)
    (col : ∀ x y z, M x z → M y z → x = y)
    (D : Digraph {x : V // x ≠ v})
    (expand : ∀ a b, D.Adj a b → G.Adj a.val b.val ∨ M a.val b.val)
    {t : ℕ} (len : Fin t → ℕ) (cyc : ∀ j, Fin (len j) → {x : V // x ≠ v})
    (ok : ∀ j, IsDirectedCycle D (cyc j))
    (dis : ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))) :
    ∃ (l : Fin t → ℕ) (c : ∀ j, Fin (l j) → V),
      (∀ j, IsDirectedCycle G (c j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j)) := by
  let W := {x : V // x ≠ v}
  let E := fun (a b : W) (x y : V) =>
    (x = a.val ∧ y = b.val ∧ G.Adj x y) ∨
    (M a.val b.val ∧ ((x = a.val ∧ y = v) ∨ (x = v ∧ y = b.val)))
  have unique : ∀ (a b c d : W) x y, E a b x y → E c d x y → a = c ∧ b = d := by
    intro a b c d x y h g
    by_cases xv : x = v
    · subst x
      simp only [E, Ne.symm a.property, Ne.symm c.property, false_and,
        false_or, true_and] at h g
      obtain ⟨ma,rfl⟩ := h
      obtain ⟨mc,eq⟩ := g
      have e : b = d := Subtype.ext eq
      subst d
      exact ⟨Subtype.ext (col _ _ _ ma mc),rfl⟩
    by_cases yv : y = v
    · subst y
      simp only [E, Ne.symm b.property, Ne.symm d.property, false_and, and_false,
        false_or, and_true, xv, or_false] at h g
      obtain ⟨ma,rfl⟩ := h
      obtain ⟨mc,eq⟩ := g
      have e : a = c := Subtype.ext eq
      subst c
      exact ⟨rfl,Subtype.ext (row _ _ _ ma mc)⟩
    simp only [E,xv,yv,false_and,and_false,or_false] at h g
    exact ⟨Subtype.ext (h.1.symm.trans g.1),Subtype.ext (h.2.1.symm.trans g.2.1)⟩
  let R := fun (j : Fin t) (x y : V) =>
    ∃ a b : W, (a,b) ∈ arcSet (cyc j) ∧ E a b x y
  have one : ∀ j, ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ p ∈ arcSet c, R j p.1 p.2 := by
    intro j
    have beginAt : ∀ i : Fin (len j), ∃ z, R j (cyc j i).val z := by
      intro i
      let k := finRotate (len j) i
      rcases expand _ _ ((ok j).2.2 i) with e|e
      · exact ⟨_,_,_,⟨i,rfl⟩,Or.inl ⟨rfl,rfl,e⟩⟩
      · exact ⟨v,cyc j i,cyc j k,⟨i,rfl⟩,Or.inr ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩
    apply extractCycle loop (R j)
    · rintro x y ⟨a,b,_,h⟩
      rcases h with h | ⟨m,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact h.2.2
      · exact (legs _ _ m).1
      · exact (legs _ _ m).2
    · have h := (ok j).1
      exact ⟨_,beginAt ⟨0,by omega⟩⟩
    · rintro x y ⟨a,b,ab,h⟩
      have endAt : ∃ z, R j b.val z := by
        obtain ⟨i,hi⟩ := ab
        have eq : cyc j (finRotate (len j) i) = b := congrArg Prod.snd hi
        rw [← eq]
        exact beginAt _
      rcases h with h | ⟨m,l|l⟩
      · exact h.2.1.symm ▸ endAt
      · rw [l.2]
        exact ⟨b.val,a,b,ab,Or.inr ⟨m,Or.inr ⟨rfl,rfl⟩⟩⟩
      · exact l.2.symm ▸ endAt
  choose l c hc using one
  refine ⟨l,c,fun j => (hc j).1,?_⟩
  intro i j ij
  apply Set.disjoint_left.mpr
  intro p pi pj
  obtain ⟨a,b,ab,h⟩ := (hc i).2 p pi
  obtain ⟨d,e,de,g⟩ := (hc j).2 p pj
  obtain ⟨rfl,rfl⟩ := unique _ _ _ _ _ _ h g
  exact Set.disjoint_left.mp (dis i j ij) ab de

-- Map the new neighbor back to v and keep every old neighbor fixed.
private theorem replaceDegree [DecidableEq V] (v : V) (P Q : V → Prop) [DecidablePred P]
    [DecidablePred Q] (legal : ∀ y, Q y → y ≠ v ∧ ¬ P y)
    (existsQ : P v ↔ ∃ y, Q y) (uniq : ∀ y z, Q y → Q z → y = z) :
    (univ.filter fun y : {x : V // x ≠ v} => P y.val ∨ Q y.val).card =
      (univ.filter P).card := by
  refine card_bij (fun y _ => if Q y.val then v else y.val) ?_ ?_ ?_
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    split
    · exact existsQ.mpr ⟨_,by assumption⟩
    · exact ((mem_filter.mp hy).2).resolve_right (by assumption)
  · intro y _ z _ eq
    apply Subtype.ext
    split at eq <;> split at eq
    · exact uniq _ _ (by assumption) (by assumption)
    · exact (z.property eq.symm).elim
    · exact (y.property eq).elim
    · exact eq
  · intro y hy
    have py := (mem_filter.mp hy).2
    by_cases h : y = v
    · subst y
      obtain ⟨z,hz⟩ := existsQ.mp py
      exact ⟨⟨z,(legal _ hz).1⟩,mem_filter.mpr ⟨mem_univ _,Or.inr hz⟩,if_pos hz⟩
    · have hq : ¬ Q y := fun q => (legal y q).2 py
      exact ⟨⟨y,h⟩,mem_filter.mpr ⟨mem_univ _,Or.inl py⟩,if_neg hq⟩

-- A failed matching gives a rectangle in the adjacency matrix with
-- more than k rows and columns in total, allowing diagonal entries.
private theorem pairing [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (k : ℕ)
    (ho : (univ.filter fun w => G.Adj v w).card = k)
    (hi : (univ.filter fun w => G.Adj w v).card = k)
    (noRect : ¬ ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b) :
    ∃ M : V → V → Prop,
      (∀ a b, M a b → G.Adj a v ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b) ∧
      (∀ a, G.Adj a v → ∃ b, M a b) ∧ (∀ b, G.Adj v b → ∃ a, M a b) ∧
      (∀ x y z, M x y → M x z → y = z) ∧ (∀ x y z, M x z → M y z → x = y) := by
  let I := univ.filter fun w => G.Adj w v
  let O := univ.filter fun w => G.Adj v w
  let T := fun a : I => O.filter fun b => a.val ≠ b ∧ ¬ G.Adj a.val b
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion T).card := by
    intro S
    by_contra bad
    have sub : S.biUnion T ⊆ O := by
      intro b hb
      obtain ⟨a,_,t⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp t).1
    apply noRect
    refine ⟨S.image Subtype.val,O \ S.biUnion T,?_,?_,?_,?_⟩
    · intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp x.property).2
    · intro b hb
      exact (mem_filter.mp (mem_sdiff.mp hb).1).2
    · rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset sub]
      have h : O.card = k := ho
      omega
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨ob,nb⟩ := mem_sdiff.mp hb
      by_contra! h
      exact nb (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ob,h⟩⟩)
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have onto : univ.image f = O := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp (hf x)).1
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
      exact le_of_eq (ho.trans hi.symm)
  refine ⟨fun a b => ∃ x : I, x.val = a ∧ f x = b,?_,?_,?_,?_,?_⟩
  · rintro a b ⟨x,rfl,rfl⟩
    obtain ⟨o,other⟩ := mem_filter.mp (hf x)
    exact ⟨(mem_filter.mp x.property).2,(mem_filter.mp o).2,other⟩
  · intro a ha
    let x : I := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    exact ⟨f x,x,rfl,rfl⟩
  · intro b hb
    have mem : b ∈ O := mem_filter.mpr ⟨mem_univ _,hb⟩
    rw [← onto] at mem
    obtain ⟨a,_,rfl⟩ := mem_image.mp mem
    exact ⟨a.val,a,rfl,rfl⟩
  · rintro x y z ⟨a,rfl,rfl⟩ ⟨b,e,rfl⟩
    exact congrArg f (Subtype.ext e.symm)
  · rintro x y z ⟨a,rfl,rfl⟩ ⟨b,rfl,e⟩
    exact congrArg Subtype.val (inj e.symm)

end

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    0 < k →
    (∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b) →
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    0 < k →
    (∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b) →
    (∃ x y, G.Adj x y ∧ G.Adj y x) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → type_of% @OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs.main := by
  intro oriented reciprocal
  suffices all : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V ≤ n → (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) by
    intro V _ _ _ G _ k
    exact all (Fintype.card V) V G k le_rfl
  intro n
  induction n with
  | zero =>
    intro V _ _ _ G _ k size
    have := Fintype.card_pos (α := V)
    omega
  | succ n ih =>
    intro V _ _ _ G _ k size loop ho hi
    by_cases zero : k = 0
    · subst k
      exact ⟨fun _ => 0,fun _ => Fin.elim0,fun j => (Fin.elim0 (show Fin 0 from j)),
        fun i => (Fin.elim0 (show Fin 0 from i))⟩
    have pos := Nat.pos_of_ne_zero zero
    by_cases rect : ∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
        k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b
    · by_cases two : ∃ x y, G.Adj x y ∧ G.Adj y x
      · exact reciprocal V G k loop ho hi pos rect two
      · exact oriented V G k loop ho hi pos rect (fun x y h g => two ⟨x,y,h,g⟩)
    obtain ⟨v,fail⟩ := not_forall.mp rect
    obtain ⟨M,legal,fromIn,toOut,row,col⟩ := pairing v k (ho v) (hi v) fail
    let W := {x : V // x ≠ v}
    have ne : Nonempty W := by
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (univ.filter fun w => G.Adj v w).card by
        rw [ho]; exact pos)
      exact ⟨⟨b,fun e => loop v (e ▸ (mem_filter.mp hb).2)⟩⟩
    have smaller : Fintype.card W ≤ n := by
      have h : Fintype.card W < Fintype.card V :=
        Fintype.card_subtype_lt (p := fun x => x ≠ v) (x := v) (by simp)
      omega
    let D : Digraph W := ⟨fun a b => G.Adj a.val b.val ∨ M a.val b.val⟩
    have dl : ∀ a, ¬ D.Adj a a := by
      intro a h
      exact Or.elim h (loop _) (fun m => (legal _ _ m).2.2.1 rfl)
    have outD : ∀ a, (univ.filter fun b => D.Adj a b).card = k := by
      intro a
      have h := replaceDegree v (G.Adj a.val) (M a.val)
        (fun y m => ⟨fun e => loop v (e ▸ (legal _ _ m).2.1), (legal _ _ m).2.2.2⟩)
        ⟨fromIn _,fun ⟨_,m⟩ => (legal _ _ m).1⟩ (row _)
      exact h.trans (ho a.val)
    have inD : ∀ b, (univ.filter fun a => D.Adj a b).card = k := by
      intro b
      have h := replaceDegree v (fun a => G.Adj a b.val) (fun a => M a b.val)
        (fun x m => ⟨fun e => loop v (e ▸ (legal _ _ m).1), (legal _ _ m).2.2.2⟩)
        ⟨toOut _,fun ⟨_,m⟩ => (legal _ _ m).2.1⟩ (fun x y => col x y b.val)
      exact h.trans (hi b.val)
    obtain ⟨len,cyc,ok,dis⟩ := ih W D k smaller dl outD inD
    exact liftPacking v M loop
      (fun x y m => ⟨(legal x y m).1,(legal x y m).2.1⟩)
      row col D (fun _ _ h => h) len cyc ok dis

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3
