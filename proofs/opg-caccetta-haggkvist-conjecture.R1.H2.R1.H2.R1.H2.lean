import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1

-- Ball and layer lemmas adapted from the merged degree-deficit reduction by
-- @patrickhompe. Shortest-cycle arguments use the merged OMA.CHChord reduction.
-- Source files: reductions/opg-caccetta-haggkvist-conjecture.R1.H2.R1.H2.R1.lean
-- and reductions/opg-caccetta-haggkvist-conjecture.R1.H2.R1.lean. Apache-2.0.

namespace OMA.FiveCycleBound
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
noncomputable section

private def Free {V : Type} (G : Digraph V) (K : ℕ) := ¬∃ l, l ≤ K ∧ HasDirectedCycleOfLength G l

private theorem free_hom {V W : Type} {G : Digraph V} {Q : Digraph W}
    (p : V → W) (edges : ∀ x y, G.Adj x y → Q.Adj (p x) (p y)) (hl : ∀ x, ¬Q.Adj x x)
    {K : ℕ} (hn : Free Q K) : Free G K := by
  rintro ⟨t,ht,ht2,c,_,step⟩
  have tn : 0 < t := by omega
  let : NeZero t := ⟨by omega⟩
  let ix (a : ℕ) : Fin t := ⟨a % t,Nat.mod_lt _ tn⟩
  have suc (a : ℕ) : ix (a+1) = finRotate t (ix a) := by
    apply Fin.ext
    simp [ix,finRotate_apply,Fin.val_add,Nat.add_mod]
  let f (a : ℕ) := p (c (ix a))
  have close : f t = f 0 := by simp [f,ix]
  have steps (a : ℕ) (_ : a < t) : Q.Adj (f a) (f (a+1)) := by
    dsimp only [f]
    rw [suc]
    exact edges _ _ (step _)
  obtain ⟨l,ll,hc⟩ := cycle_of_closed_walk Q hl t f tn close steps
  exact hn ⟨l,ll.trans ht,hc⟩

private def deficit {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) :=
  ∑ x, (r - outdegree G x)


private def nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ A ∧ ∃ x ∈ A, G.Adj x y)

private def ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) : Finset V := Nat.rec {v} (fun _ B => B ∪ nextLayer G B) k

private def layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => {v}
  | k + 1 => nextLayer G (ball G v k)

private theorem mem_nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Finset V) (y : V) :
    y ∈ nextLayer G A ↔ y ∉ A ∧ ∃ x ∈ A, G.Adj x y := by
  simp [nextLayer]

private theorem disjoint_ball_layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) :
    Disjoint (ball G v k) (layer G v (k + 1)) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hyB hyL
  exact ((mem_nextLayer G (ball G v k) y).mp hyL).1 hyB

private theorem card_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) :
    (ball G v (k + 1)).card = (ball G v k).card + (layer G v (k + 1)).card := by
  change (ball G v k ∪ layer G v (k + 1)).card = _
  exact Finset.card_union_of_disjoint (disjoint_ball_layer G v k)

private theorem ball_mono {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : Monotone (ball G v) := by
  apply monotone_nat_of_le_succ
  intro k
  exact Finset.subset_union_left

private theorem self_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) : v ∈ ball G v k :=
  ball_mono G v (Nat.zero_le k) (Finset.mem_singleton_self v)

private theorem adj_mem_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) {x y : V} (hx : x ∈ ball G v k) (hxy : G.Adj x y) :
    y ∈ ball G v (k + 1) := by
  classical
  apply Classical.byCases (p := y ∈ ball G v k)
  · intro hy
    exact Finset.mem_union_left _ hy
  · intro hy
    exact Finset.mem_union_right _ ((mem_nextLayer G (ball G v k) y).mpr ⟨hy, x, hx, hxy⟩)

private theorem walk_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) {x : V} (hx : x ∈ ball G v k) :
    ∃ m ≤ k, ∃ f : ℕ → V, f 0 = v ∧ f m = x ∧ ∀ i < m, G.Adj (f i) (f (i + 1)) := by
  induction k generalizing x with
  | zero =>
    have hxv : x = v := Finset.mem_singleton.mp hx
    exact ⟨0, le_rfl, fun _ => v, rfl, hxv.symm, by simp⟩
  | succ k ih =>
    rcases Finset.mem_union.mp hx with hxB | hxL
    · obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hxB
      exact ⟨m, by omega, f, h0, hm', hstep⟩
    · obtain ⟨_, y, hyB, hyx⟩ := (mem_nextLayer G (ball G v k) x).mp hxL
      obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hyB
      let g : ℕ → V := fun i => if i = m + 1 then x else f i
      refine ⟨m + 1, by omega, g, ?_, ?_, ?_⟩
      · simp [g, h0]
      · simp [g]
      · intro i hi
        by_cases him : i = m
        · subst i
          simpa [g, hm'] using hyx
        · have hi1 : i ≠ m + 1 := by omega
          simpa [g, him, hi1] using hstep i (by omega)

private theorem not_adj_root_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) {K : ℕ}
    (hno : ¬ ∃ l ≤ K, HasDirectedCycleOfLength G l)
    (v : V) {j : ℕ} (hj : j + 1 ≤ K) {x : V} (hx : x ∈ ball G v j) :
    ¬ G.Adj x v := by
  intro hxv
  obtain ⟨m, hm, f, h0, hm', hstep⟩ := walk_of_mem_ball G v j hx
  let g : ℕ → V := fun i => if i = m + 1 then v else f i
  have hg0 : g 0 = v := by simp [g, h0]
  have hgm : g (m + 1) = g 0 := by simp [g, hg0]
  have hgstep : ∀ i < m + 1, G.Adj (g i) (g (i + 1)) := by
    intro i hi
    by_cases him : i = m
    · subst i
      simpa [g, hm'] using hxv
    · have hi1 : i ≠ m + 1 := by omega
      simpa [g, him, hi1] using hstep i (by omega)
  obtain ⟨l, hl, hcyc⟩ := cycle_of_closed_walk G hloop (m + 1) g (by omega) hgm hgstep
  exact hno ⟨l, by omega, hcyc⟩

private theorem layer_one_eq_outNeighbors {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) (v : V) :
    layer G v 1 = Finset.univ.filter (G.Adj v) := by
  ext y
  simp only [layer, mem_nextLayer, ball, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, x, rfl, hxy⟩
    exact hxy
  · intro hvy
    exact ⟨fun h => hloop v (h ▸ hvy), v, rfl, hvy⟩

private theorem outdegree_induced_eq_of_subset {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (S : Finset V) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S) :
    @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x =
      outdegree G x.1 := by
  unfold outdegree
  apply Finset.card_bij (fun y _ => y.1)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    exact ⟨⟨y, hx y hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

private theorem outdegree_le_induced_add_outside {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (S E : Finset V) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S ∨ y ∈ E) :
    outdegree G x.1 ≤
      @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x +
        E.card := by
  let D : Digraph S := ⟨fun a b => G.Adj a.1 b.1⟩
  let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
  let e : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Finset.univ.filter (G.Adj x.1) ⊆
      (Finset.univ.filter (D.Adj x)).map e ∪ E := by
    intro y hy
    have hxy := (Finset.mem_filter.mp hy).2
    rcases hx y hxy with hyS | hyE
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)
    · exact Finset.mem_union_right _ hyE
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_map, outdegree] using hle


private theorem no_two_balls {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {a b K : ℕ} (budget : a+b ≤ K) (hl : ∀ x, ¬G.Adj x x) (hn : Free G K) (v x : V)
    (fwd : x ∈ ball G v a) (ret : v ∈ ball G x b) : x = v := by
  by_contra diff
  obtain ⟨m,hm,f,f0,fm,steps⟩ := walk_of_mem_ball G v a fwd
  obtain ⟨l,hl',g,g0,gl,gsteps⟩ := walk_of_mem_ball G x b ret
  have mpos : 0 < m := by
    by_contra! zero
    have e : m=0 := by omega
    exact diff (fm.symm.trans (e ▸ f0))
  let z (i : ℕ) := if i < m then f i else g (i-m)
  have endpt : z (m+l) = z 0 := by simp [z,mpos,gl,f0]
  have walk (i : ℕ) (hi : i < m+l) : G.Adj (z i) (z (i+1)) := by
    by_cases h : i+1 < m
    · simpa [z,h,show i < m by omega] using steps i (by omega)
    by_cases e : i+1=m
    · have link : f (i+1) = g 0 := by rw [e,fm,g0]
      simpa [z,h,show i < m by omega,show i+1-m=0 by omega,←link] using steps i (by omega)
    · have id : i+1-m=i-m+1 := by omega
      simp only [z,if_neg (by omega : ¬i < m),if_neg h,id]
      exact gsteps _ (by omega)
  obtain ⟨t,ht,cy⟩ := cycle_of_closed_walk G hl (m+l) z (by omega) endpt walk
  exact hn ⟨t,by omega,cy⟩

private theorem ballsTotal {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {a b K : ℕ} (budget : a+b ≤ K)
    (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
    : (∑ v, (ball G v a).card) + (∑ v, (ball G v b).card) ≤ Fintype.card V * (Fintype.card V + 1) := by
  classical
  let I (v : V) : Finset V := @Finset.filter V (fun x : V => v ∈ ball G x b) (fun _ => Classical.propDecidable _) univ
  have cap (v : V) : (ball G v a).card + (I v).card ≤ Fintype.card V+1 := by
    have inside : ball G v a ∩ I v ⊆ {v} := by
      intro x hx
      exact mem_singleton.mpr (no_two_balls G budget hl hn v x (mem_inter.mp hx).1 ((@Finset.mem_filter V (fun x : V => v ∈ ball G x b) (fun _ => Classical.propDecidable _) univ x).mp (mem_inter.mp hx).2).2)
    have overlap :=  card_le_card inside
    have union := card_le_univ (ball G v a ∪ I v)
    have incl := card_union_add_card_inter (ball G v a) (I v)
    simp only [card_singleton] at overlap
    omega
  have exchange : ∑ v, (I v).card = ∑ x, (ball G x b).card := by
    unfold I
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    let z : Finset V := ball G x b
    let decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
    have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
    have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
    simpa only [idx,Nat.cast_id] using formula
  have hi := sum_le_sum (s := (univ : Finset V)) (fun v _ => cap v)
  simpa only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, exchange, Nat.mul_add] using hi

private theorem punctured_cost {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (r K : ℕ) (hr : 1 ≤ r)
    (hl : ∀ x, ¬G.Adj x x) (degrees : ∀ x, r ≤ outdegree G x) (hn : Free G K)
    (v : V) (j : ℕ) (hj : j+2 ≤ K) (few : (layer G v (j+2)).card<r) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (Q : Digraph W) (_ : DecidableRel Q.Adj),
    (∀ x, ¬Q.Adj x x) ∧ (∀ x, 1 ≤ outdegree Q x) ∧ Free Q K ∧
    Fintype.card W+1=(ball G v (j+1)).card ∧
    deficit Q r ≤ (layer G v (j+1)).card*(layer G v (j+2)).card ∧
    deficit Q (r-1) ≤ (layer G v (j+1)).card*((layer G v (j+2)).card-1) := by
  classical
  let B := ball G v (j+1)
  let S := B.erase v
  let L := layer G v (j+1)
  let E := layer G v (j+2)
  let Q : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
  let : DecidableRel Q.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  have eqB : (ball G v (j+2)).card = B.card + E.card := card_ball_succ G v (j+1)
  have hvB : v ∈ B := self_mem_ball G v (j+1)
  have cardS : S.card+1=B.card := card_erase_add_one hvB
  have Lsub : L ⊆ S := by
    intro x hx
    apply mem_erase.mpr
    exact ⟨fun h => disjoint_left.mp (disjoint_ball_layer G v j) (self_mem_ball G v j) (show v ∈ L by simpa only [← h] using (show x ∈ L from hx)),mem_union_right _ hx⟩
  have neS : Nonempty S := by
    obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (degrees v))
    have vw : G.Adj v w := (mem_filter.mp hw).2
    exact ⟨⟨w,mem_erase.mpr ⟨fun e => hl v (e ▸ vw), ball_mono G v (by omega : 1 ≤ j+1)
      (adj_mem_ball_succ G v 0 (mem_singleton_self v) vw)⟩⟩⟩
  let := neS
  have small : E.card < r := few
  have bounds (x : S) : outdegree G x.1 ≤ outdegree Q x + (if x.val ∈ L then E.card else 0) := by
    have fx := (mem_erase.mp x.property).2
    have away {y} (hxy : G.Adj x.val y) : y ≠ v := by
      intro e
      exact not_adj_root_of_mem_ball G hl hn v (by omega : j+1 < K) fx (e ▸ hxy)
    by_cases front : x.val ∈ L
    · rw [if_pos front]
      apply outdegree_le_induced_add_outside G S E x
      intro y xy
      have hy := adj_mem_ball_succ G v (j+1) fx xy
      rcases mem_union.mp hy with inside | external
      · exact Or.inl (mem_erase.mpr ⟨away xy,inside⟩)
      · exact Or.inr external
    · rw [if_neg front,add_zero]
      apply le_of_eq
      apply Eq.symm
      apply outdegree_induced_eq_of_subset G S x
      intro y xy
      have xi : x.val ∈ ball G v j := (mem_union.mp fx).resolve_right front
      exact mem_erase.mpr ⟨away xy,adj_mem_ball_succ G v j xi xy⟩
  have pos (x : S) : 1 ≤ outdegree Q x := by
    have b := bounds x
    have d := degrees x.val
    split at b <;> omega
  have cost : deficit Q r ≤ L.card*E.card := by
    calc
      _ ≤ ∑ x : S, if x.val ∈ L then E.card else 0 := by
        apply sum_le_sum
        intro x _
        have d := degrees x.val
        have b := bounds x
        omega
      _ = ∑ x ∈ S, if x ∈ L then E.card else 0  := sum_coe_sort S (fun x => if x ∈ L then E.card else 0)
      _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
  have cost2 : deficit Q (r-1) ≤ L.card*(E.card-1) := by
    calc
      _ ≤ ∑ x : S, if x.val ∈ L then E.card-1 else 0 := by
        apply sum_le_sum
        intro x _
        have d := degrees x.val
        have b := bounds x
        by_cases inL : x.val ∈ L <;> simp only [inL,if_true,if_false] at b ⊢ <;> omega
      _ = ∑ x ∈ S, if x ∈ L then E.card-1 else 0  := sum_coe_sort S (fun x => if x ∈ L then E.card-1 else 0)
      _ = _ := by rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Lsub]; simp
  exact ⟨S,inferInstance,neS,Q,inferInstance,fun x => hl x.val,pos,
    free_hom Subtype.val (fun _ _ h => h) hl hn,by simpa using cardS,cost,cost2⟩


private theorem tight_ball {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {a b K P Q : ℕ} (budget : a+b ≤ K)
    (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
    (first : ∀ v, P ≤ (ball G v a).card) (last : ∀ v, Q ≤ (ball G v b).card)
    (near : Fintype.card V+1 ≤ P+Q) (v : V) : (ball G v b).card=Q := by
  classical
  let I (u : V) : Finset V := @Finset.filter V (fun x : V => u ∈ ball G x b) (fun _ => Classical.propDecidable _) univ
  have cap (u : V) : (I u).card ≤ Q := by
    have overlap : ball G u a ∩ I u ⊆ {u} := by
      intro x hx
      exact mem_singleton.mpr (no_two_balls G budget hl hn u x (mem_inter.mp hx).1 ((@Finset.mem_filter V (fun z : V => u ∈ ball G z b) (fun _ => Classical.propDecidable _) univ x).mp (mem_inter.mp hx).2).2)
    have s := card_le_card overlap
    have t := card_le_univ (ball G u a ∪ I u)
    have card := card_union_add_card_inter (ball G u a) (I u)
    simp only [card_singleton] at s
    have := first u
    omega
  have exchange : ∑ u, (I u).card = ∑ x, (ball G x b).card := by
    unfold I
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    let z : Finset V := ball G x b
    let decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
    have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
    have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
    simpa only [idx,Nat.cast_id] using formula
  have sumCap := sum_le_sum (s := (univ : Finset V)) (fun x _ => cap x)
  rw [exchange] at sumCap
  by_contra diff
  have strict := sum_lt_sum (s := (univ : Finset V)) (fun x _ => last x)
    ⟨v,mem_univ _,lt_of_le_of_ne (last v) (Ne.symm diff)⟩
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

private abbrev N (G : Digraph V) [DecidableRel G.Adj] (v : V) := univ.filter (G.Adj v)

omit [DecidableEq V] in
private theorem memN {v y : V} : y ∈ N G v ↔ G.Adj v y := by simp [N]

private theorem noBack {K : ℕ} (hl : ∀ v, ¬G.Adj v v) (hf : Free G K) (hk : 2 ≤ K)
    {x y : V} (xy : G.Adj x y) : ¬G.Adj y x :=
  not_adj_root_of_mem_ball G hl hf x (j := 1) hk (adj_mem_ball_succ G x 0 (mem_singleton_self _) xy)

private theorem noTriangle {K : ℕ} (hl : ∀ v, ¬G.Adj v v) (hf : Free G K) (hk : 3 ≤ K)
    {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) : ¬G.Adj z x :=
  not_adj_root_of_mem_ball G hl hf x (j := 2) hk (adj_mem_ball_succ G x 1
    (adj_mem_ball_succ G x 0 (mem_singleton_self _) xy) yz)

private theorem firstBall (hl : ∀ v, ¬G.Adj v v) (v : V) : ball G v 1 = insert v (N G v) := by
  change {v} ∪ layer G v 1 = _
  rw [layer_one_eq_outNeighbors G hl]
  simp

private theorem firstSize (hl : ∀ v, ¬G.Adj v v) (hd : ∀ v, outdegree G v = 5) (v : V) :
    (ball G v 1).card = 6 := by rw [firstBall hl, card_insert_of_notMem (by simpa [memN] using hl v)]; exact congrArg (·+1) (hd v)

private theorem coverTwo {K : ℕ} (hl : ∀ v, ¬G.Adj v v) (hf : Free G K) (hk : 2 ≤ K)
    {v b : V} (hb : b ∈ N G v) : N G b ⊆ N G v ∪ layer G v 2 := by
  intro y hy
  have h := adj_mem_ball_succ G v 1 (show b ∈ ball G v 1 by rw [firstBall hl]; exact mem_insert_of_mem hb) (memN.mp hy)
  rcases mem_union.mp h with h | h
  
  · change y ∈ ball G v 1 at h
    rw [firstBall hl] at h
    rcases mem_insert.mp h with e | h
    · exact False.elim (noBack hl hf hk (memN.mp hb) (e ▸ memN.mp hy))
    · exact mem_union_left _ h
  · exact mem_union_right _ h

private theorem twoOutside {K : ℕ} (hl : ∀ v, ¬G.Adj v v) (hf : Free G K) (hk : 2 ≤ K)
    {v b y : V} (vb : b ∈ N G v) (by' : y ∈ N G b) (out : y ∉ N G v) : y ∈ layer G v 2 :=
  (mem_union.mp (coverTwo hl hf hk vb by')).resolve_left out

private theorem localBound {A E : Finset V} {v : V} (h : N G v ⊆ A ∪ E) :
    (N G v).card ≤ (N G v ∩ A).card + (N G v ∩ E).card := by
  apply le_trans (card_le_card (t := (N G v ∩ A) ∪ (N G v ∩ E)) ?_) (card_union_le _ _)
  intro x hx
  rcases mem_union.mp (h hx) with ha | he
  · exact mem_union_left _ (mem_inter.mpr ⟨hx,ha⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨hx,he⟩)

private theorem fillExit {A E : Finset V} {v : V} (hd : (N G v).card = 5)
    (h : N G v ⊆ A ∪ E) (thin : (N G v ∩ A).card ≤ 1) (ec : E.card ≤ 4) :
    E.card = 4 ∧ E ⊆ N G v := by
  have := localBound h
  have sub := inter_subset_right (s₁ := N G v) (s₂ := E)
  have := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨by omega, eq ▸ inter_subset_left⟩

private theorem cycleSet (hl : ∀ v, ¬G.Adj v v) {K : ℕ} (hf : Free G K)
    (S : Finset V) (hs : S.Nonempty) (pos : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    ∃ C ⊆ S, K < C.card ∧ ∀ x ∈ C, (N G x ∩ C).card ≤ 1 := by
  classical
  let D : Digraph S := ⟨fun x y => G.Adj x.1 y.1⟩
  obtain ⟨s,hsm⟩ := hs
  let : Nonempty S := ⟨⟨s,hsm⟩⟩
  have hpos (x : S) : 1 ≤ outdegree D x := by
    obtain ⟨y,hy,xy⟩ := pos x.1 x.2
    exact card_pos.mpr ⟨⟨y,hy⟩,mem_filter.mpr ⟨mem_univ _,xy⟩⟩
  have dl : ∀ x : S, ¬ D.Adj x x := fun x => hl x.1
  obtain ⟨t,_,ht⟩ := cycle_of_min_outdegree_pos D dl hpos
  have hex : ∃ k, HasDirectedCycleOfLength D k := ⟨t,ht⟩
  let k := Nat.find hex
  obtain ⟨hk,c,hi,he⟩ := Nat.find_spec hex
  let a : Fin k → V := fun i => (c i).1
  have hai : Function.Injective a := Subtype.val_injective.comp hi
  let C := univ.image a
  have cc : C.card = k := by simp [C,card_image_of_injective _ hai]
  refine ⟨C,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (c i).2
  · rw [cc]
    by_contra! h
    exact hf ⟨k,h,hk,a,hai,he⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have sub : N G (a i) ∩ C ⊆ {a (finRotate k i)} := by
      intro y hy
      obtain ⟨hyN,hyC⟩ := mem_inter.mp hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hyC
      exact mem_singleton.mpr (congrArg a (OMA.CHChord.shortest_cycle_only_successor D dl k hk c he
        (fun _ h => Nat.find_min' hex h) ((memN (G := G)).mp hyN)))
    exact (card_le_card sub).trans (by simp)

private theorem sinkSmall (hl : ∀ v, ¬G.Adj v v) {K : ℕ} (hf : Free G K)
    {S : Finset V} (hs : S.Nonempty) (small : S.card ≤ K) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  by_contra! bad
  obtain ⟨C,sub,big,_⟩ := cycleSet hl hf S hs bad
  have := card_le_card sub
  omega

private theorem posOfFew (hd : ∀ v, outdegree G v = 5) {A E : Finset V}
    (h : ∀ b ∈ A, N G b ⊆ A ∪ E) (few : E.card < 5) :
    ∀ b ∈ A, ∃ c ∈ A, G.Adj b c := by
  intro b hb
  by_contra! none
  have sub : N G b ⊆ E := fun y hy => (mem_union.mp (h b hb hy)).resolve_left (fun ha => none y ha (memN.mp hy))
  have := card_le_card sub
  change outdegree G b ≤ E.card at this
  have := hd b
  omega

private theorem fewInside (hl : ∀ v, ¬G.Adj v v) {K : ℕ} (hf : Free G K) (hk : 3 ≤ K)
    {A : Finset V} (ac : A.card = 5) : ∃ b ∈ A, (N G b ∩ A).card ≤ 1 := by
  by_contra! bad
  have big (b : V) (hb : b ∈ A) : 2 ≤ (A.filter (G.Adj b)).card := by
    have eq : A.filter (G.Adj b) = N G b ∩ A := by ext; simp [N, and_comm]
    rw [eq]
    exact bad b hb
  obtain ⟨k,h,c⟩ := OMA.CHDensity.triangle_of_integral_density G hl A
    (card_pos.mp (by omega)) 2 big (by rw [ac]; norm_num)
  exact hf ⟨k,h.trans hk,c⟩

private theorem layerLower (hl : ∀ v, ¬G.Adj v v) (hd : ∀ v, outdegree G v = 5)
    {K : ℕ} (hf : Free G K) (hk : 3 ≤ K) (v : V) : 4 ≤ (layer G v 2).card := by
  obtain ⟨b,hb,thin⟩ := fewInside hl hf hk (show (N G v).card = 5 from hd v)
  have := localBound (coverTwo hl hf (by omega) hb)
  have := card_le_card (inter_subset_right (s₁ := N G b) (s₂ := layer G v 2))
  have : (N G b).card = 5 := hd b
  omega

private theorem interMin {A E : Finset V} {b c : V}
    (hd : ∀ v, outdegree G v = 5)
    (hb : N G b ⊆ A ∪ E) (hc : N G c ⊆ A ∪ E) :
    10 ≤ (N G b ∩ A).card + (N G c ∩ A).card + E.card + (N G c ∩ N G b).card := by
  have h1 := localBound hb
  have h2 := localBound hc
  have count := card_union_add_card_inter (N G b ∩ E) (N G c ∩ E)
  have un := card_le_card (union_subset (inter_subset_right (s₁ := N G b))
    (inter_subset_right (s₁ := N G c)) : (N G b ∩ E) ∪ (N G c ∩ E) ⊆ E)
  have int := card_le_card (show (N G b ∩ E) ∩ (N G c ∩ E) ⊆ N G c ∩ N G b from
    fun z h => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).2).1,(mem_inter.mp (mem_inter.mp h).1).1⟩)
  have db : (N G b).card = 5 := hd b
  have dc : (N G c).card = 5 := hd c
  omega

private theorem internalThin (hl : ∀ v, ¬G.Adj v v) {K : ℕ} (hf : Free G K)
    (S : Finset V) (sc : S.card = K+1) (pos : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    ∀ x ∈ S, (N G x ∩ S).card ≤ 1 := by
  obtain ⟨C,sub,big,thin⟩ := cycleSet hl hf S (card_pos.mp (by omega)) pos
  exact eq_of_subset_of_card_le sub (by omega) ▸ thin

private theorem satOfNoInternal {A E : Finset V} {b : V} (hd : (N G b).card = 5)
    (ec : E.card = 5) (cover : N G b ⊆ A ∪ E) (no : ¬∃ y ∈ A, G.Adj b y) : N G b = E :=
  eq_of_subset_of_card_le (fun y hy => (mem_union.mp (cover hy)).resolve_left
    (fun ha => no ⟨y,ha,memN.mp hy⟩)) (by omega)

-- At order fifteen every second layer has four vertices. A large overlap
-- produces consecutive complete bipartite graphs on four-vertex blocks.
private theorem order15 [Nonempty V] (hl : ∀ v, ¬G.Adj v v) (hd : ∀ v, outdegree G v = 5)
    (hf : Free G 3) (small : Fintype.card V ≤ 15) : False := by
  classical
  have low (v : V) : 10 ≤ (ball G v 2).card := by
    have h := card_ball_succ G v 1
    change (ball G v 2).card = (ball G v 1).card + (layer G v 2).card at h
    rw [firstSize hl hd] at h
    have := layerLower hl hd hf le_rfl v
    omega
  have ec (v : V) : (layer G v 2).card = 4 := by
    have h := card_ball_succ G v 1
    change (ball G v 2).card = (ball G v 1).card + (layer G v 2).card at h
    rw [firstSize hl hd] at h
    have := tight_ball G (a := 1) (b := 2) (by decide) hl hf (fun x => (firstSize hl hd x).ge) low (by omega) v
    omega
  have cov (v b : V) (hb : b ∈ N G v) := coverTwo hl hf (by decide) hb
  have positive (v : V) := posOfFew hd (cov v) (by rw [ec]; decide)
  let Full (A B : Finset V) := ∀ x ∈ A, B ⊆ N G x
  let Pos (A : Finset V) := ∀ x ∈ A, ∃ y ∈ A, G.Adj x y
  have seed : ∃ v c : V, c ∈ N G v ∧ 3 ≤ (N G c ∩ N G v).card := by
    by_contra! bad
    let v : V := Classical.choice inferInstance
    obtain ⟨b,hb,db⟩ := fewInside hl hf le_rfl (show (N G v).card=5 from hd v)
    obtain ⟨c,hc,bc⟩ := positive v b hb
    have h := interMin hd (cov v b hb) (cov v c hc)
    have d1 := bad v c hc
    have d2 := bad b c (memN.mpr bc)
    rw [ec] at h
    omega
  have blocks (v c : V) (hc : c ∈ N G v) (big : 3 ≤ (N G c ∩ N G v).card) :
      let A := (N G v).erase c
      A.card = 4 ∧ Pos A ∧ Full A (layer G v 2) := by
    let S := N G v
    let A := S.erase c
    let Y := N G c ∩ S
    have sc : S.card = 5 := hd v
    have ac : A.card = 4 := by have := card_erase_add_one hc; change A.card+1=S.card at this; omega
    have noIn (d : V) (hdS : d ∈ S) (dc : G.Adj d c) : False := by
      have dne : d ≠ c := fun h => hl c (h ▸ dc)
      have da : d ∈ A := mem_erase.mpr ⟨dne,hdS⟩
      have sub : Y ⊆ A.erase d := by
        intro x hx
        obtain ⟨cx,xS⟩ := mem_inter.mp hx
        refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,xS⟩⟩
        · rintro rfl
          exact noBack hl hf (by decide) dc (memN.mp cx)
        · rintro rfl
          exact hl _ (memN.mp cx)
      have ad := card_erase_add_one da
      have yc : Y.card = 3 := by have := card_le_card sub; change 3 ≤ Y.card at big; omega
      have eq := eq_of_subset_of_card_le sub (by omega)
      obtain ⟨x,hx,sink⟩ := sinkSmall hl hf (S := Y) (card_pos.mp (by omega)) yc.le
      obtain ⟨z,hz,xz⟩ := positive v x (mem_inter.mp hx).2
      have cx : G.Adj c x := memN.mp (mem_inter.mp hx).1
      have zc : z ≠ c := fun e => noBack hl hf (by decide) cx (e ▸ xz)
      have zd : z ≠ d := fun e => noTriangle hl hf le_rfl dc cx (e ▸ xz)
      exact sink z (eq ▸ mem_erase.mpr ⟨zd,mem_erase.mpr ⟨zc,hz⟩⟩) xz
    have pos : Pos A := by
      intro x hx
      have xs := (mem_erase.mp hx).2
      obtain ⟨y,hy,xy⟩ := positive v x xs
      exact ⟨y,mem_erase.mpr ⟨fun e => noIn x xs (e ▸ xy),hy⟩,xy⟩
    refine ⟨ac,pos,?_⟩
    intro x hx
    have xs := (mem_erase.mp hx).2
    have eq : N G x ∩ S = N G x ∩ A := by
      apply Subset.antisymm _ (inter_subset_inter (Subset.rfl) (erase_subset _ _))
      intro z hz
      obtain ⟨xz,zs⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨xz,mem_erase.mpr ⟨fun e => noIn x xs (e ▸ memN.mp xz),zs⟩⟩
    have thin := internalThin hl hf A ac pos x hx
    exact (fillExit (hd x) (cov v x xs) (eq ▸ thin) (ec v).le).2
  have advance (A B : Finset V) (ac : A.card = 4) (bc : B.card = 4) (pos : Pos A) (full : Full A B) :
      ∃ D : Finset V, D.card = 4 ∧ Pos B ∧ Full B D := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨c,hc,bc'⟩ := pos b hb
    have cn : c ∉ B := fun h => hl c (memN.mp (full c hc h))
    have sub : insert c B ⊆ N G b := insert_subset (memN.mpr bc') (full b hb)
    have nb : (N G b).card = 5 := hd b
    have eq : insert c B = N G b := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem cn,bc,nb])
    have overlap : B ⊆ N G c ∩ N G b := subset_inter (full c hc) (full b hb)
    have big := card_le_card overlap
    obtain ⟨_,p,f⟩ := blocks b c (memN.mpr bc') (by omega)
    have er : (N G b).erase c = B := by rw [←eq,erase_insert cn]
    exact ⟨_,ec b,er ▸ p,er ▸ f⟩
  obtain ⟨v,c,hc,big⟩ := seed
  let A := (N G v).erase c
  let B := layer G v 2
  obtain ⟨ac,pa,ab⟩ := blocks v c hc big
  change A.card = 4 at ac
  change Full A B at ab
  have bc : B.card = 4 := ec v
  obtain ⟨C,cc,pb,bc'⟩ := advance A B ac bc pa ab
  obtain ⟨D,dc,_,cd⟩ := advance B C bc cc pb bc'
  have dis1 {X Y : Finset V} (xy : Full X Y) : Disjoint X Y :=
    disjoint_left.mpr fun x hx hy => hl x (memN.mp (xy x hx hy))
  have dis2 {X Y Z : Finset V} (xy : Full X Y) (yz : Full Y Z) (yc : Y.card=4) : Disjoint X Z := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
    exact disjoint_left.mpr fun x hx hz => noBack hl hf (by decide) (memN.mp (xy x hx hy)) (memN.mp (yz y hy hz))
  have ad : Disjoint A D := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by omega)
    exact disjoint_left.mpr fun a ha h => noTriangle hl hf le_rfl (memN.mp (ab a ha hb))
      (memN.mp (bc' b hb hz)) (memN.mp (cd z hz h))
  have total := card_le_univ (A ∪ B ∪ C ∪ D)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨ad,dis2 bc' cd cc⟩,dis1 cd⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨dis2 ab bc' bc,dis1 bc'⟩),
    card_union_of_disjoint (dis1 ab), ac,bc,cc,dc] at total
  omega

-- A vertex with four vertices at distance two has five successors each
-- with at least six at distance two. Double count these edges and balls.
private theorem order20 [Nonempty V] (hl : ∀ v, ¬G.Adj v v) (hd : ∀ v, outdegree G v = 5)
    (hf : Free G 4) (small : Fintype.card V ≤ 20) : False := by
  classical
  let L (x : V) := layer G x 2
  have cov (v b : V) (hb : b ∈ N G v) : N G b ⊆ N G v ∪ L v := coverTwo hl hf (by decide) hb
  have low (v : V) : 4 ≤ (L v).card := layerLower hl hd hf (by decide) v
  have grows (v : V) (bad : (L v).card = 4) (b : V) (hb : b ∈ N G v) : 6 ≤ (L b).card := by
    let A := N G v
    have ac : A.card=5 := hd v
    have pos := posOfFew hd (cov v) (by omega)
    have thin := internalThin hl hf A ac pos
    have full (x : V) (hx : x ∈ A) : L v ⊆ N G x :=
      (fillExit (hd x) (cov v x hx) (thin x hx) bad.le).2
    obtain ⟨c,hc,bc⟩ := pos b hb
    obtain ⟨d,hda,cd⟩ := pos c hc
    have dc : d ≠ c := fun e => hl c (e ▸ cd)
    have unique : N G b ∩ A = {c} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨memN.mpr bc,hc⟩)) (by simpa using thin b hb)).symm
    have db : d ∉ N G b := fun m => dc (mem_singleton.mp (unique ▸ mem_inter.mpr ⟨m,hda⟩))
    have dl : d ∈ L b := twoOutside hl hf (by decide) (memN.mpr bc) (memN.mpr cd) db
    obtain ⟨e,he,sink⟩ := sinkSmall hl hf (S := L v) (card_pos.mp (by omega)) bad.le
    have out (y : V) (hy : y ∈ N G e) : y ∉ A := fun m =>
      noBack hl hf (by decide) (memN.mp (full y m he)) (memN.mp hy)
    have sub : insert d (N G e) ⊆ L b := by
      apply insert_subset dl
      intro y hy
      apply twoOutside hl hf (by decide) (full b hb he) hy
      intro yb
      rcases mem_union.mp (cov v b hb yb) with ya | ye
      · exact out y hy ya
      · exact sink y ye (memN.mp hy)
    have n := card_le_card sub
    rw [card_insert_of_notMem (fun h => out d h hda)] at n
    rw [show (N G e).card=5 from hd e] at n
    exact n
  let A := univ.filter (fun x => (L x).card = 4)
  let B := univ.filter (fun x => 6 ≤ (L x).card)
  have edges : A.card * 5 ≤ B.card * 14 := by
    apply card_mul_le_card_mul G.Adj
    · intro a ha
      have sub : N G a ⊆ B.filter (G.Adj a) := fun b hb => mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,grows a (mem_filter.mp ha).2 b hb⟩,memN.mp hb⟩
      exact (hd a).ge.trans (card_le_card sub)
    · intro b _
      change (A.filter (fun a => G.Adj a b)).card ≤ 14
      have sub : A.filter (fun a => G.Adj a b) ⊆ (ball G b 1)ᶜ := by
        intro x hx
        exact mem_compl.mpr fun m => not_adj_root_of_mem_ball G hl hf b (j := 1) (by decide) m (mem_filter.mp hx).2
      have n := card_le_card sub
      have sum := card_add_card_compl (ball G b 1)
      rw [firstSize hl hd] at sum
      omega
  have row (v : V) : 11 + (if v ∈ B then 1 else 0) ≤
      (ball G v 2).card + (if v ∈ A then 1 else 0) := by
    have h := card_ball_succ G v 1
    change (ball G v 2).card=(ball G v 1).card+(L v).card at h
    rw [firstSize hl hd] at h
    have l := low v
    simp only [A,B,mem_filter,mem_univ,true_and]
    split <;> split <;> omega
  have count (S : Finset V) : (∑ v : V, if v ∈ S then 1 else 0) = S.card := by simp
  have sum := sum_le_sum (s := (univ : Finset V)) (fun v _ => row v)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,count,count] at sum
  have upper := ballsTotal G (a := 2) (b := 2) (by decide) hl hf
  have limit := Nat.mul_le_mul_left (Fintype.card V) (show Fintype.card V+1 ≤ 21 by omega)
  have dis : Disjoint A B := disjoint_left.mpr (fun x ha hb => by
    have a : (L x).card = 4 := (mem_filter.mp ha).2
    have b : 6 ≤ (L x).card := (mem_filter.mp hb).2
    omega)
  have ab := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint dis] at ab
  have := Fintype.card_pos (α := V)
  omega

-- Complementary balls are tight at radii two and three. An edge from
-- the second layer back to the first produces a six-vertex chordless cycle.
private theorem order25 [Nonempty V] (hl : ∀ v, ¬G.Adj v v) (hd : ∀ v, outdegree G v = 5)
    (hf : Free G 5) (small : Fintype.card V ≤ 25) : False := by
  classical
  have first (v : V) : 11 ≤ (ball G v 2).card := by
    have card := card_ball_succ G v 1
    change (ball G v 2).card = (ball G v 1).card + (layer G v 2).card at card
    rw [firstSize hl hd] at card
    by_contra! bad
    have few : (layer G v 2).card < 5 := by omega
    have nc : (N G v).card = 5 := hd v
    obtain ⟨x,hx,sink⟩ := sinkSmall hl hf (S := N G v) (card_pos.mp (by omega)) nc.le
    obtain ⟨y,hy,xy⟩ := posOfFew hd (fun b hb => coverTwo hl hf (by decide) hb) few x hx
    exact sink y hy xy
  have last (v : V) : 15 ≤ (ball G v 3).card := by
    by_contra! bad
    let s := (layer G v 2).card
    let t := (layer G v 3).card
    have h1 := card_ball_succ G v 1
    rw [firstSize hl hd] at h1
    change (ball G v 2).card = 6+s at h1
    have h2 := card_ball_succ G v 2
    change (ball G v 3).card = (ball G v 2).card+t at h2
    have lo := first v
    obtain ⟨W,iw,nw,Q,iq,ql,qd,qn,sz,_,de⟩ := punctured_cost G 5 5 (by decide) hl
      (fun x => (hd x).ge) hf v 1 (by decide) (show t < 5 by omega)
    let : Fintype W := iw
    let : Nonempty W := nw
    let : DecidableRel Q.Adj := iq
    have h := degree_deficit 4 5 (by decide) (by decide) W Q ql qd qn
    change 21 ≤ Fintype.card W + deficit Q 4 at h
    change deficit Q 4 ≤ s*(t-1) at de
    change Fintype.card W+1=(ball G v 2).card at sz
    have st : s*(t-1) + s ≤ 15 := by
      have ss : s ≤ 8 := by omega
      have tt : t ≤ 3 := by omega
      interval_cases t <;> simp_all <;> omega
    omega
  have b2 (v : V) := tight_ball G (a := 3) (b := 2) (by decide) hl hf last first (by omega) v
  have b3 (v : V) := tight_ball G (a := 2) (b := 3) (by decide) hl hf first last (by omega) v
  have l2 (v : V) : (layer G v 2).card = 5 := by
    have := card_ball_succ G v 1
    change (ball G v 2).card = (ball G v 1).card + (layer G v 2).card at this
    rw [firstSize hl hd, b2] at this
    omega
  have l3 (v : V) : (layer G v 3).card = 4 := by
    have := card_ball_succ G v 2
    change (ball G v 3).card = (ball G v 2).card + (layer G v 3).card at this
    rw [b2, b3] at this
    omega
  have returning (v : V) : ∃ y ∈ layer G v 2, ∃ a ∈ N G v, G.Adj y a := by
    obtain ⟨y,hy,sink⟩ := sinkSmall hl hf (S := layer G v 2) (card_pos.mp (by rw [l2]; decide)) (l2 v).le
    refine ⟨y,hy,?_⟩
    by_contra bad
    have sub : N G y ⊆ layer G v 3 := by
      intro z hz
      have hyB : y ∈ ball G v 2 := mem_union_right _ hy
      have hzB := adj_mem_ball_succ G v 2 hyB (memN.mp hz)
      rcases mem_union.mp hzB with inside | ext
      · change z ∈ ball G v 1 ∪ layer G v 2 at inside
        rcases mem_union.mp inside with one | two
        · rw [firstBall hl] at one
          rcases mem_insert.mp one with rfl | adj
          · exact False.elim (not_adj_root_of_mem_ball G hl hf z (j := 2) (by decide) hyB (memN.mp hz))
          · exact False.elim (bad ⟨z,adj,memN.mp hz⟩)
        · exact False.elim (sink z two (memN.mp hz))
      · exact ext
    have cc := card_le_card sub
    change outdegree G y ≤ _ at cc
    rw [hd,l3] at cc
    omega
  have thin (v : V) (b : V) (hb : b ∈ N G v) : (N G b ∩ N G v).card ≤ 1 := by
    obtain ⟨y,hy,a,ha,ya⟩ := returning v
    have yn : y ∉ N G v := by
      intro m
      exact disjoint_left.mp (disjoint_ball_layer G v 1) (by rw [firstBall hl]; exact mem_insert_of_mem m) hy
    let T := insert y (N G v)
    have nc : (N G v).card = 5 := hd v
    have tc : T.card = 6 := by simp [T,yn,nc]
    have pos (x : V) (hx : x ∈ T) : ∃ z ∈ T, G.Adj x z := by
      rcases mem_insert.mp hx with rfl | h
      · exact ⟨a,mem_insert_of_mem ha,ya⟩
      · by_cases hit : ∃ z ∈ N G v, G.Adj x z
        · obtain ⟨z,hz,xz⟩ := hit
          exact ⟨z,mem_insert_of_mem hz,xz⟩
        · have eq := satOfNoInternal (hd x) (l2 v) (coverTwo hl hf (by decide) h) hit
          exact ⟨y,mem_insert_self _ _, memN.mp (eq ▸ hy)⟩
    have h := internalThin hl hf T tc pos b (mem_insert_of_mem hb)
    exact (card_le_card (inter_subset_inter (Subset.rfl) (subset_insert _ _))).trans h
  let v : V := Classical.choice inferInstance
  obtain ⟨y,hy,b,hb,yb⟩ := returning v
  have arc : ∃ c ∈ N G v, G.Adj b c := by
    by_contra bad
    have eq := satOfNoInternal (hd b) (l2 v) (coverTwo hl hf (by decide) hb) bad
    exact noBack hl hf (by decide) yb (memN.mp (eq ▸ hy))
  obtain ⟨c,hc,bc⟩ := arc
  have lower := interMin hd (coverTwo hl hf (by decide) hb) (coverTwo hl hf (by decide) hc)
  rw [l2] at lower
  have := thin v b hb
  have := thin v c hc
  have := thin b c (memN.mpr bc)
  omega
end
end OMA.FiveCycleBound

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1.H2 := by
  classical
  intro V _ _ G _ r hr hn hl hd _ _ hf _ _
  subst r
  by_contra free
  let K := ⌈(Fintype.card V : ℚ) / 5⌉₊
  have cap : Fintype.card V ≤ K*5 := by
    exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℚ)<5)).mp (Nat.le_ceil ((Fintype.card V : ℚ)/5))
  have hi : K ≤ 5 := Nat.ceil_le.mpr (by
    have h : (Fintype.card V : ℚ) ≤ 25 := by exact_mod_cast hn
    change (Fintype.card V : ℚ)/5 ≤ 5
    linarith)
  by_cases small : K ≤ 3
  · exact OMA.FiveCycleBound.order15 hl hd hf (by omega)
  by_cases mid : K ≤ 4
  · apply OMA.FiveCycleBound.order20 hl hd _ (by omega)
    exact fun ⟨k,h,c⟩ => free ⟨k,by change k ≤ K; omega,c⟩
  apply OMA.FiveCycleBound.order25 hl hd _ hn
  exact fun ⟨k,h,c⟩ => free ⟨k,by change k ≤ K; omega,c⟩
