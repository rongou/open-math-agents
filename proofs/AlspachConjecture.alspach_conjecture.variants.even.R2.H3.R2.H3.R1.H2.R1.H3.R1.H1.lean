-- Reused by lts-wiki: OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1.H1 states the same proposition as OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1,
-- solved in proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.lean (LTS 2833412). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2833412018b05ee918168e6fb62de938663c18a3/proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)

-- Credit: @MBimrose
-- Formalizes the proof of D. Bryant, D. Horsley, W. Pettersson, Cycle decompositions V, Proc. London Math. Soc. 108 (2014) 1153-1192, arXiv:1204.3709.
-- Adapted from proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1.lean, proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.lean, proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.lean (lefttosolve main).
import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1
import Mathlib

/-! Proof of the step `AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1`.

Formalises the proof of D. Bryant, D. Horsley, W. Pettersson, *Cycle decompositions V:
Complete graphs into cycles of arbitrary lengths*, Proc. London Math. Soc. 108 (2014)
1153-1192, arXiv:1204.3709 (Alspach's conjecture, 1981), in the case of the
circulant graph on `Fin n` with jumps `{1,2,3}` for even `n`.

The statement is copied verbatim from `reductions/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.lean`
and is proved there from three cases, all discharged below without sorry:

* `H1` -- `l = 0` (no Hamilton cycle in the partition);
* `H2` -- `n = 16` and `l = 1`;
* `H3` -- `17 <= n` and `l = 1`.

The three case proofs are reproduced in full because Lean proof modules cannot be imported.
Builds on proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1.lean,
proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.lean and
proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.lean (lefttosolve main),
whose proofs of the three cases `H1`, `H2`, `H3` are reproduced here verbatim.
No statement is weakened, no lemma is re-proved, and the only axioms used are
`propext`, `Classical.choice` and `Quot.sound`.
-/

/-! Even-order cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), l=0 → 3 ≤ w ∧ w ≤ 3 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), (n=16 ∧ l=1) → 3 ≤ w ∧ w ≤ 3 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), (17≤n ∧ l=1) → 3 ≤ w ∧ w ≤ 3 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

theorem main : H1 → H2 → H3 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1.H1]
  intro base sixteen large n ev hn inst w x y z l E width room room7 mode
  rcases mode with rfl | ⟨hw,rfl⟩
  · exact base n ev hn w x y z 0 E rfl width room room7 (.inl rfl)
  by_cases first : n=16
  · exact sixteen n ev hn w x y z 1 E ⟨first,rfl⟩ width room room7 (.inr ⟨hw,rfl⟩)
  exact large n ev hn w x y z 1 E ⟨by omega,rfl⟩ width room room7 (.inr ⟨hw,rfl⟩)

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

namespace Asm1

/-! Even-order cycle decompositions. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

theorem join_complement [Fintype V] [DecidableEq V] {m r : Multiset ℕ}
    (a : Realizes G m) (b : Realizes Gᶜ r) : Realizes (completeGraph V) (m + r) := by
  apply join (K := completeGraph V) le_top le_top _ a b
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    change u ≠ v at he
    exact and_iff_right he

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- EmbeddedCycles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem realizes_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {m : Multiset ℕ} (h : Realizes G m) :
    Realizes (G.map f) m := by
  classical
  let hom := (Embedding.map f G).toHom
  let move (c : Cycle G) : Cycle (G.map f) :=
    ⟨f c.base,c.walk.map hom,c.isCycle.map f.injective⟩
  have edge (c : Cycle G) (e : Sym2 V) :
      f.sym2Map e ∈ (move c).edges ↔ e ∈ c.edges := by
    change _ ∈ (c.walk.map hom).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    exact ⟨fun ⟨d,hd,eq⟩ => f.sym2Map.injective eq ▸ hd,fun he => ⟨_,he,rfl⟩⟩
  obtain ⟨C,dec,rfl⟩ := h
  refine ⟨C.map move,?_,?_⟩
  · intro e he
    have mem : e ∈ (G.map f).edgeSet := by
      apply mem_edgeFinset.mp
      convert he using 0
      congr!
    rw [edgeSet_map] at mem
    obtain ⟨d,hd,rfl⟩ := mem
    rw [Multiset.filter_map,Multiset.card_map]
    simpa only [Function.comp_def,edge] using dec d (mem_edgeFinset.mpr hd)
  · change Multiset.map _ (Multiset.map move C) = Multiset.map _ C
    rw [Multiset.map_map]
    exact congrArg (fun g => Multiset.map g C) (funext fun c => c.walk.length_map hom)

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- JGraph -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def cell (n : ℕ) [NeZero n] (o : ℕ → ℕ) (i d : ℕ) :=
  stepEdge ((i + o d : ℕ) : Fin n) d

def block (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (a t : ℕ) :
    SimpleGraph (Fin n) :=
  fromEdgeSet {e | ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d}

theorem mem_block (hs : Short n S) (o : ℕ → ℕ) (a t : ℕ) (e) :
    e ∈ (block n S o a t).edgeSet ↔
    ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d := by
  rw [block,edgeSet_fromEdgeSet]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨i,d,_,_,hd,rfl⟩ := h
  have he := (circulant_edge_iff hs (cell n o i d)).mpr ⟨d,hd,_,rfl⟩
  exact (Circulant n S).not_isDiag_of_mem_edgeSet he

theorem full (hs : Short n S) (o : ℕ → ℕ) :
    block n S o 0 n = Circulant n S := by
  apply edgeSet_inj.mp
  ext e
  rw [mem_block hs,circulant_edge_iff hs]
  constructor
  · rintro ⟨i,d,_,_,hd,rfl⟩
    exact ⟨d,hd,_,rfl⟩
  · rintro ⟨d,hd,p,rfl⟩
    let i := p - (o d : Fin n)
    refine ⟨i.val,d,Nat.zero_le _,by simp,hd,?_⟩
    simp [cell,i]

theorem split_block (hs : Short n S) (o : ℕ → ℕ) {a t u : ℕ} (room : a+t+u ≤ n) :
    block n S o a (t+u) = block n S o a t ⊔ block n S o (a+t) u ∧
    Disjoint (block n S o a t).edgeSet (block n S o (a+t) u).edgeSet := by
  constructor
  · apply edgeSet_inj.mp
    ext e
    simp only [edgeSet_sup,Set.mem_union,mem_block hs]
    constructor
    · rintro ⟨i,d,lo,hi,hd,h⟩
      by_cases c : i < a+t
      · exact Or.inl ⟨i,d,lo,c,hd,h⟩
      · exact Or.inr ⟨i,d,by omega,by omega,hd,h⟩
    · rintro (⟨i,d,lo,hi,hd,h⟩|⟨i,d,lo,hi,hd,h⟩) <;>
        exact ⟨i,d,by omega,by omega,hd,h⟩
  · apply Set.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨j,f,jl,jh,hf,eq'⟩ := (mem_block hs o a t e).mp h₁
    obtain ⟨i,d,il,ih,hd,eq⟩ := (mem_block hs o (a+t) u e).mp h₂
    obtain ⟨p,rfl⟩ := step_unique (hs _ hd) (hs _ hf) (eq.symm.trans eq')
    push_cast at p
    have v := congrArg Fin.val (add_right_cancel p)
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i<n by omega),
      Nat.mod_eq_of_lt (show j<n by omega)] at v
    omega

theorem concat (hs : Short n S) (o : ℕ → ℕ) {a t u : ℕ}
    (room : a+t+u ≤ n) {m r : Multiset ℕ}
    (left : Realizes (block n S o a t) m)
    (right : Realizes (block n S o (a+t) u) r) :
    Realizes (block n S o a (t+u)) (m+r) := by
  obtain ⟨eq,dis⟩ := split_block hs o room
  rw [eq]
  apply join le_sup_left le_sup_right _ left right
  intro e he
  rw [edgeSet_sup,Set.mem_union] at he
  exact ⟨fun h₂ h₁ => Set.disjoint_left.mp dis h₁ h₂,he.resolve_left⟩

def forward (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Prop :=
  x < y ∧ y-x ∈ S ∧ o (y-x) ≤ x ∧ x < t+o (y-x)

instance (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Decidable (forward S o t x y) := by
  unfold forward; infer_instance

def window (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : SimpleGraph (Fin k) where
  Adj x y := forward S o t x.val y.val ∨ forward S o t y.val x.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> exact (lt_irrefl _ h.1)⟩

instance (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : DecidableRel (window k S o t).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def windowEmbedding {k n : ℕ} [NeZero n] (a : ℕ) (hk : k≤n) : Fin k ↪ Fin n := {
    toFun x := (a : Fin n) + (x.val : Fin n)
    inj' := by
      intro x y eq
      have v := congrArg Fin.val (add_left_cancel eq)
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (x.isLt.trans_le hk),
        Nat.mod_eq_of_lt (y.isLt.trans_le hk),Fin.val_inj] using v }

theorem map_window (hs : Short n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) :
    (window k S o t).map (windowEmbedding a hk) = block n S o a t := by
  let f := windowEmbedding a hk
  change (window k S o t).map f = _
  apply edgeSet_inj.mp
  ext e
  rw [edgeSet_map,Set.mem_image,mem_block hs]
  have next (x y : Fin k) (d : ℕ) (eq : x.val+d=y.val) :
      s(f x,f y) = stepEdge (f x) d := by
    change s((a:Fin n)+(x.val:Fin n),(a:Fin n)+(y.val:Fin n)) = s((a:Fin n)+(x.val:Fin n),((a:Fin n)+(x.val:Fin n))+(d:Fin n))
    rw [←eq,Nat.cast_add,add_assoc]
  have fwd (x y : Fin k) (hxy : forward S o t x.val y.val) :
      ∃ i d, a ≤ i ∧ i<a+t ∧ d∈S ∧ s(f x,f y) = cell n o i d := by
    let d := y.val-x.val
    obtain ⟨lt,hd,lo,hi⟩ := hxy
    refine ⟨a+(x.val-o d),d,by omega,by dsimp [d]; omega,hd,?_⟩
    rw [next x y d (by dsimp [d]; omega)]
    unfold cell
    congr 1
    change (a:Fin n)+(x.val:Fin n) = _
    rw [← Nat.cast_add]
    congr 1
    dsimp [d]
    omega
  constructor
  · rintro ⟨q,hq,rfl⟩
    induction q using Sym2.ind with
    | h x y =>
      rcases hq with hxy|hyx
      · exact fwd x y hxy
      · obtain ⟨i,d,lo,hi,hd,eq⟩ := fwd y x hyx
        exact ⟨i,d,lo,hi,hd,Sym2.eq_swap.trans eq⟩
  · rintro ⟨i,d,lo,hi,hd,rfl⟩
    have lim := bound d hd
    have pos := (hs d hd).1
    let x : Fin k := ⟨i-a+o d,by omega⟩
    let y : Fin k := ⟨x.val+d,by dsimp [x]; omega⟩
    refine ⟨s(x,y),Or.inl ?_,?_⟩
    · dsimp [forward,x,y]
      simpa only [Nat.add_sub_cancel_left] using
        (show i-a+o d < i-a+o d+d ∧ d∈S ∧ o d ≤ i-a+o d ∧ i-a+o d<t+o d from
          ⟨by omega,hd,by omega,by omega⟩)
    · change s(f x,f y) = _
      rw [next x y d rfl]
      unfold cell
      congr 1
      change (a:Fin n)+((i-a+o d : ℕ):Fin n) = _
      rw [← Nat.cast_add]
      congr 1
      omega

theorem place (hs : Short n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) {m : Multiset ℕ}
    (h : Realizes (window k S o t) m) : Realizes (block n S o a t) m := by
  exact map_window hs o hk bound a ▸ realizes_map (windowEmbedding a hk) h

end TwoHams.JGraph

open SimpleGraph
namespace TwoHams.JGraph.Fast

def key {n : ℕ} (e : Sym2 (Fin n)) := e.inf.val * n + e.sup.val

private theorem decode {n : ℕ} (a b : Fin n) :
    (a.val*n+b.val)/n = a.val ∧ (a.val*n+b.val)%n = b.val := by
  have pos : 0<n := Nat.zero_lt_of_lt a.isLt
  simp [Nat.mul_comm a.val n, Nat.mul_add_div pos, Nat.div_eq_of_lt b.isLt,
    Nat.mod_eq_of_lt b.isLt]

theorem key_inj {n : ℕ} : Function.Injective (key (n:=n)) := by
  intro e f eq
  apply Sym2.inf_eq_inf_and_sup_eq_sup.mp
  exact ⟨Fin.ext ((decode e.inf e.sup).1.symm.trans
    ((congrArg (·/n) eq).trans (decode f.inf f.sup).1)),
    Fin.ext ((decode e.inf e.sup).2.symm.trans
    ((congrArg (·%n) eq).trans (decode f.inf f.sup).2))⟩

def family {n : ℕ} {G : SimpleGraph (Fin n)} (C : Multiset (Cycle G)) : Multiset (Sym2 (Fin n)) :=
  C.bind fun c => (c.edges : Multiset _)

theorem count_family {n : ℕ} {G : SimpleGraph (Fin n)} (C : Multiset (Cycle G)) (e : Sym2 (Fin n)) :
    (family C).count e = (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp [family]
  | cons c C ih =>
    simp only [family,Multiset.cons_bind,Multiset.count_add] at ih ⊢
    by_cases h : e ∈ c.edges
    · simp [h,ih,Nat.add_comm]
      exact List.count_eq_one_of_mem c.isCycle.isTrail.edges_nodup h
    · simp [h,ih]

def expected (n : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  (List.range (n*n)).filter (fun z => decide (forward S o t (z/n) (z%n)))

def Valid {n : ℕ} (E : Multiset (Sym2 (Fin n))) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  E.map key = (expected n S o t : Multiset ℕ)

instance {n : ℕ} (E : Multiset (Sym2 (Fin n))) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :
    Decidable (Valid E S o t) := inferInstanceAs (Decidable (_ = _))

theorem valid_count {n : ℕ} {E : Multiset (Sym2 (Fin n))} {S o t} (h : Valid E S o t)
    (i j : Fin n) : E.count s(i,j) = if (window n S o t).Adj i j then 1 else 0 := by
  rw [← Multiset.count_map_eq_count' key E key_inj s(i,j), h]
  rw [Multiset.coe_count]
  have count (a b : Fin n) :
      (expected n S o t).count (a.val*n+b.val) = if forward S o t a.val b.val then 1 else 0 := by
    have lt : a.val*n+b.val < n*n := calc
      _ < a.val*n+n := by omega
      _ = (a.val+1)*n := by simp [Nat.add_mul]
      _ ≤ n*n := Nat.mul_le_mul_right _ a.isLt
    by_cases hit : forward S o t a.val b.val
    · simp [expected,List.count_filter, (decode a b).1,(decode a b).2,hit,lt]
    · rw [if_neg hit,List.count_eq_zero]
      simp [expected,(decode a b).1,(decode a b).2,hit]
  rcases le_total i j with ij|ji
  · have rev : ¬ forward S o t j.val i.val := fun h => (not_lt_of_ge ij) h.1
    simpa [key,Sym2.inf_mk,Sym2.sup_mk,min_eq_left ij,max_eq_right ij,window,rev] using count i j
  · have rev : ¬ forward S o t i.val j.val := fun h => (not_lt_of_ge ji) h.1
    simpa [key,Sym2.inf_mk,Sym2.sup_mk,min_eq_right ji,max_eq_left ji,window,rev] using count j i

end TwoHams.JGraph.Fast
end

/- JGraphPaths -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

structure OpenPiece (G : SimpleGraph V) (u v : V) where
  cycles : Multiset (SimpleGraph.Cycle G)
  path : G.Walk u v
  simple : path.IsPath

structure Arms (G : SimpleGraph V) (a u v b : V) where
  cycles : Multiset (SimpleGraph.Cycle G)
  left : G.Walk a u
  right : G.Walk v b
  leftSimple : left.IsPath
  rightSimple : right.IsPath

def OpenPiece.uses {u v} (p : OpenPiece G u v) (e : Sym2 V) : ℕ :=
  (p.cycles.filter fun c => e ∈ c.edges).card + p.path.edges.count e

def Arms.uses {a u v b} (p : Arms G a u v b) (e : Sym2 V) : ℕ :=
  (p.cycles.filter fun c => e ∈ c.edges).card + p.left.edges.count e + p.right.edges.count e

omit [DecidableEq V] in
private theorem append_simple {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (sep : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  exact ⟨hp.support_nodup,hq.support_nodup.tail,sep⟩

def OpenPiece.extend {a u v b : V} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first : q.left.support.Disjoint p.path.support.tail)
    (last : (q.left.append p.path).support.Disjoint q.right.support.tail) : OpenPiece G a b where
  cycles := p.cycles+q.cycles
  path := (q.left.append p.path).append q.right
  simple := append_simple (append_simple q.leftSimple p.simple first) q.rightSimple last

theorem OpenPiece.extend_uses {a u v b} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first last) (e : Sym2 V) :
    (p.extend q first last).uses e = p.uses e + q.uses e := by
  simp only [OpenPiece.extend,OpenPiece.uses,Arms.uses,Multiset.filter_add,Multiset.card_add,
    Walk.edges_append,List.count_append]
  omega

omit [DecidableEq V] in
theorem OpenPiece.extend_length {a u v b} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first last) :
    (p.extend q first last).path.length = p.path.length + q.left.length + q.right.length := by
  simp [OpenPiece.extend,add_comm]

def OpenPiece.close {u v} (p : OpenPiece G u v) (q : G.Walk v u) (hq : q.IsPath)
    (sep : p.path.support.tail.Disjoint q.support.tail)
    (long : 1<p.path.length ∨ 1<q.length) : SimpleGraph.Cycle G :=
  ⟨u,p.path.append q,p.simple.isCycle_append hq sep long⟩

theorem OpenPiece.finish [Fintype V] {u v} (p : OpenPiece G u v) (q : G.Walk v u)
    (hq : q.IsPath) (sep : p.path.support.tail.Disjoint q.support.tail)
    (long : 1<p.path.length ∨ 1<q.length)
    (cover : ∀ e ∈ G.edgeSet, p.uses e + q.edges.count e = 1) :
    Realizes G (lengths p.cycles + {p.path.length+q.length}) := by
  classical
  let c := p.close q hq sep long
  refine ⟨p.cycles+{c},?_,?_⟩
  · intro e he
    have cov := cover e (mem_edgeFinset.mp he)
    have edges : c.edges = p.path.edges ++ q.edges := Walk.edges_append ..
    dsimp only [OpenPiece.uses] at cov
    rw [Multiset.filter_add,Multiset.card_add]
    by_cases hit : e ∈ c.edges
    · have nonzero := List.count_pos_iff.mpr hit
      rw [edges,List.count_append] at nonzero
      rw [Multiset.filter_singleton,if_pos hit,Multiset.card_singleton]
      omega
    · have zero := List.count_eq_zero.mpr hit
      rw [edges,List.count_append] at zero
      rw [Multiset.filter_singleton,if_neg hit]
      change _ + 0 = 1
      omega
  · simp [lengths,c,OpenPiece.close,SimpleGraph.Cycle.length]

end TwoHams.JGraph
end

/- JGraphSeam -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph

open Classical in
noncomputable def edgeCount {V : Type*} (B : SimpleGraph V) (e : Sym2 V) : ℕ :=
  if e ∈ B.edgeSet then 1 else 0

variable {V : Type*} [DecidableEq V] {K B T : SimpleGraph V}

structure Marked (K B : SimpleGraph V) (u v : V) where
  piece : OpenPiece K u v
  closing : K.Adj v u
  cover (e : Sym2 V) :
    piece.uses e + (if e=s(u,v) then 1 else 0) = edgeCount B e

structure Extension (K T : SimpleGraph V) (a u v b : V) where
  arms : Arms K a u v b
  closing : K.Adj b a
  cover (e : Sym2 V) :
    arms.uses e + (if e=s(a,b) then 1 else 0) =
      edgeCount T e + (if e=s(u,v) then 1 else 0)

def Marked.extend {a u v b : V} (p : Marked K B u v) (q : Extension K T a u v b)
    (separate : Disjoint B.edgeSet T.edgeSet)
    (first : q.arms.left.support.Disjoint p.piece.path.support.tail)
    (last : (q.arms.left.append p.piece.path).support.Disjoint q.arms.right.support.tail) :
    Marked K (B ⊔ T) a b where
  piece := p.piece.extend q.arms first last
  closing := q.closing
  cover e := by
    rw [OpenPiece.extend_uses]
    have left := p.cover e
    have right := q.cover e
    have total : edgeCount (B ⊔ T) e = edgeCount B e + edgeCount T e := by
      classical
      have dis : e ∈ B.edgeSet → e ∉ T.edgeSet := fun h => Set.disjoint_left.mp separate h
      simp only [edgeCount,edgeSet_sup,Set.mem_union]
      split_ifs <;> simp_all
    omega

def Marked.extend_block {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    {a t u : ℕ} {G : SimpleGraph (Fin n)} {i j f g : Fin n}
    (hs : Short n S) (room : a+t+u≤n)
    (p : Marked G (block n S o a t) i j)
    (q : Extension G (block n S o (a+t) u) f i j g)
    (first : q.arms.left.support.Disjoint p.piece.path.support.tail)
    (last : (q.arms.left.append p.piece.path).support.Disjoint q.arms.right.support.tail) :
    Marked G (block n S o a (t+u)) f g := by
  obtain ⟨eq,dis⟩ := split_block hs o room
  exact eq.symm ▸ p.extend q dis first last

theorem Marked.finish [Fintype V] {u v : V} (p : Marked K K u v)
    (long : 1<p.piece.path.length) :
    Realizes K (lengths p.piece.cycles+{p.piece.path.length+1}) := by
  refine p.piece.finish p.closing.toWalk p.closing.isPath_toWalk ?_ (Or.inl long) ?_
  · have nd := p.piece.simple.support_nodup
    have start := p.piece.path.cons_tail_support.symm
    rw [start] at nd
    have fresh := (List.nodup_cons.mp nd).1
    simpa [List.disjoint_singleton] using fresh
  · intro e he
    have h := p.cover e
    rw [SimpleGraph.Adj.edges_toWalk,Sym2.eq_swap (a := v) (b := u)]
    by_cases hit : e=s(u,v)
    · subst e; simpa [edgeCount,he,List.count_cons] using h
    · simpa [edgeCount,he,hit,Ne.symm hit,List.count_cons] using h

end TwoHams.JGraph
end

/- JGraphTransport -/
section
open SimpleGraph

namespace TwoHams.JGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

abbrev completeHom (f : V ↪ W) : completeGraph V →g completeGraph W where
  toFun := f
  map_rel' h eq := h (f.injective eq)

private def moveCycle (f : V ↪ W) (c : SimpleGraph.Cycle (completeGraph V)) :
    SimpleGraph.Cycle (completeGraph W) :=
  ⟨f c.base,c.walk.map (completeHom f),c.isCycle.map f.injective⟩

omit [DecidableEq V] [DecidableEq W] in
private theorem move_edges (f : V ↪ W) (c : SimpleGraph.Cycle (completeGraph V)) :
    (moveCycle f c).edges = c.edges.map f.sym2Map := c.walk.edges_map _

def Arms.map {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W) :
    Arms (completeGraph W) (f a) (f u) (f v) (f b) where
  cycles := q.cycles.map (moveCycle f)
  left := q.left.map (completeHom f)
  right := q.right.map (completeHom f)
  leftSimple := q.leftSimple.map f.injective
  rightSimple := q.rightSimple.map f.injective

theorem Arms.map_uses {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W) (e : Sym2 V) :
    (q.map f).uses (f.sym2Map e) = q.uses e := by
  simp only [Arms.uses,Arms.map,Multiset.filter_map,Multiset.card_map,Function.comp_def,
    move_edges,List.mem_map]
  rw [q.left.edges_map (completeHom f),q.right.edges_map (completeHom f)]
  change _ + ((q.left.edges.map f.sym2Map).count (f.sym2Map e)) +
    ((q.right.edges.map f.sym2Map).count (f.sym2Map e)) = _
  simp only [f.sym2Map.injective.eq_iff,exists_eq_right,List.count_map_of_injective _ _ f.sym2Map.injective]

omit [DecidableEq V] in
theorem Arms.outside {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W)
    (e : Sym2 W) (miss : ∀ z, f.sym2Map z ≠ e) : (q.map f).uses e = 0 := by
  have zero (L : List (Sym2 V)) : (L.map f.sym2Map).count e = 0 := by
    apply List.count_eq_zero.mpr
    rintro h
    obtain ⟨z,_,eq⟩ := List.mem_map.mp h
    exact miss z eq
  simp only [Arms.uses,Arms.map,Multiset.filter_map,Multiset.card_map,Function.comp_def,
    move_edges,List.mem_map]
  rw [q.left.edges_map (completeHom f),q.right.edges_map (completeHom f)]
  change _ + (q.left.edges.map f.sym2Map).count e + (q.right.edges.map f.sym2Map).count e = _
  simp only [miss,and_false,exists_false,Multiset.filter_false,Multiset.card_zero,zero,Nat.zero_add]

def Extension.map {T : SimpleGraph V} {a u v b} (q : Extension (completeGraph V) T a u v b)
    (f : V ↪ W) : Extension (completeGraph W) (T.map f) (f a) (f u) (f v) (f b) where
  arms := q.arms.map f
  closing := fun eq => q.closing (f.injective eq)
  cover e := by
    classical
    by_cases hit : ∃ z, f.sym2Map z=e
    · obtain ⟨z,rfl⟩ := hit
      rw [Arms.map_uses]
      have image (x y : V) : s(f x,f y) = f.sym2Map s(x,y) := rfl
      simpa only [image,edgeCount,edgeSet_map,Set.mem_image,f.sym2Map.injective.eq_iff,
        exists_eq_right] using q.cover z
    · push Not at hit
      have ab := hit s(a,b)
      have uv := hit s(u,v)
      change s(f a,f b) ≠ e at ab
      change s(f u,f v) ≠ e at uv
      have absent : e ∉ (T.map f).edgeSet := by
        rw [edgeSet_map,Set.mem_image]
        rintro ⟨z,_,eq⟩
        exact hit z eq
      simp [Arms.outside _ _ _ hit,ab.symm,uv.symm,edgeCount,absent]

private def OpenPiece.asArms {a b} (p : OpenPiece (completeGraph V) a b) :
    Arms (completeGraph V) a b b b :=
  ⟨p.cycles,p.path,.nil,p.simple,by simp⟩

def OpenPiece.map {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    OpenPiece (completeGraph W) (f a) (f b) :=
  let q := p.asArms.map f
  ⟨q.cycles,q.left,q.leftSimple⟩

theorem OpenPiece.map_uses {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) (e : Sym2 V) :
    (p.map f).uses (f.sym2Map e) = p.uses e := by
  simpa [OpenPiece.uses,Arms.uses,OpenPiece.map,OpenPiece.asArms,Arms.map] using p.asArms.map_uses f e

omit [DecidableEq V] [DecidableEq W] in
theorem Arms.map_lengths [Fintype V] [Fintype W] {a u v b}
    (q : Arms (completeGraph V) a u v b) (f : V ↪ W) :
    AlspachConjecture.lengths (q.map f).cycles = AlspachConjecture.lengths q.cycles := by
  simp [Arms.map,AlspachConjecture.lengths,Multiset.map_map,Function.comp_def,moveCycle,
    SimpleGraph.Cycle.length]
  rfl

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_lengths [Fintype V] [Fintype W] {a b}
    (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    AlspachConjecture.lengths (p.map f).cycles = AlspachConjecture.lengths p.cycles :=
  p.asArms.map_lengths f

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_support {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    (p.map f).path.support = p.path.support.map f := p.path.support_map _

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_length {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    (p.map f).path.length = p.path.length := p.path.length_map _

omit [DecidableEq V] in
theorem OpenPiece.outside {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) (e : Sym2 W)
    (miss : ∀ z, f.sym2Map z≠e) : (p.map f).uses e=0 := by
  simpa [OpenPiece.uses,Arms.uses,OpenPiece.map,OpenPiece.asArms,Arms.map] using
    p.asArms.outside f e miss

def Marked.map {T : SimpleGraph V} {a b} (p : Marked (completeGraph V) T a b) (f : V ↪ W) :
    Marked (completeGraph W) (T.map f) (f a) (f b) where
  piece := p.piece.map f
  closing := fun eq => p.closing (f.injective eq)
  cover e := by
    classical
    by_cases hit : ∃ z, f.sym2Map z=e
    · obtain ⟨z,rfl⟩ := hit
      rw [OpenPiece.map_uses]
      have image : s(f a,f b) = f.sym2Map s(a,b) := rfl
      simpa only [image,edgeCount,edgeSet_map,Set.mem_image,f.sym2Map.injective.eq_iff,
        exists_eq_right] using p.cover z
    · push Not at hit
      have ab := hit s(a,b)
      change s(f a,f b) ≠ e at ab
      have absent : e ∉ (T.map f).edgeSet := by
        rw [edgeSet_map,Set.mem_image]
        rintro ⟨z,_,eq⟩
        exact hit z eq
      have zero : (p.piece.map f).uses e=0 := by
        simpa [OpenPiece.uses,Arms.uses,OpenPiece.map,OpenPiece.asArms,Arms.map] using
          p.piece.asArms.outside f e hit
      simp [zero,ab.symm,edgeCount,absent]

def Extension.place {n k t : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    {a u v b : Fin k}
    (q : Extension (completeGraph (Fin k)) (window k S o t) a u v b)
    (hs : Short n S) (hk : k≤n) (bound : ∀ d∈S, t+o d+d≤k) (start : ℕ) :
    let f := windowEmbedding start hk
    Extension (completeGraph (Fin n)) (block n S o start t) (f a) (f u) (f v) (f b) :=
  map_window hs o hk bound start ▸ q.map (windowEmbedding start hk)

end TwoHams.JGraph
end

/- JGraphClose -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {K B : SimpleGraph V}

theorem realizes_counts (C : Multiset (SimpleGraph.Cycle K))
    (cover : ∀ e, (C.filter fun c => e ∈ c.edges).card = edgeCount B e) :
    Realizes B (lengths C) := by
  classical
  have inside (c : {c // c∈C}) (e : Sym2 V) (he : e ∈ c.val.edges) : e ∈ B.edgeSet := by
    by_contra outside
    have hit : 0 < (C.filter fun c => e ∈ c.edges).card := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c.val,Multiset.mem_filter.mpr ⟨c.property,he⟩⟩
    have h := cover e
    rw [edgeCount,if_neg outside] at h
    exact (Nat.ne_of_gt hit) h
  let move (c : {c // c∈C}) : SimpleGraph.Cycle B :=
    ⟨c.val.base,c.val.walk.transfer B (inside c),c.val.isCycle.transfer (inside c)⟩
  have edges (c : {c // c∈C}) : (move c).edges = c.val.edges := Walk.edges_transfer ..
  have len (c : {c // c∈C}) : (move c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map move,?_,?_⟩
  · intro e he
    rw [Multiset.filter_map,Multiset.card_map]
    simp only [Function.comp_def,edges]
    rw [Multiset.filter_attach C (fun c => e ∈ c.edges),Multiset.card_map,Multiset.card_attach,cover]
    exact if_pos (mem_edgeFinset.mp he)
  · simp only [lengths,Multiset.map_map,Function.comp_def,len,Multiset.attach_map_val']

theorem OpenPiece.finish_block {u v} (p : OpenPiece K u v) (q : K.Walk v u)
    (hq : q.IsPath) (sep : p.path.support.tail.Disjoint q.support.tail)
    (long : 1<p.path.length ∨ 1<q.length)
    (cover : ∀ e, p.uses e + q.edges.count e = edgeCount B e) :
    Realizes B (lengths p.cycles + {p.path.length+q.length}) := by
  classical
  let c := p.close q hq sep long
  have h := realizes_counts (B := B) (p.cycles+{c}) (by
    intro e
    rw [Multiset.filter_add,Multiset.card_add,Multiset.filter_singleton]
    have cov := cover e
    dsimp only [OpenPiece.uses] at cov
    have edges : c.edges = p.path.edges ++ q.edges := Walk.edges_append ..
    by_cases hit : e ∈ c.edges
    · have nonzero := List.count_pos_iff.mpr hit
      rw [edges,List.count_append] at nonzero
      have atMost : edgeCount B e ≤ 1 := by unfold edgeCount; split <;> decide
      rw [if_pos hit,Multiset.card_singleton]
      omega
    · have zero := List.count_eq_zero.mpr hit
      rw [edges,List.count_append] at zero
      rw [if_neg hit]
      change _ + 0 = _
      omega)
  simpa [lengths,c,OpenPiece.close,SimpleGraph.Cycle.length] using h

theorem Marked.finish_block {u v} (p : Marked K B u v) (long : 1<p.piece.path.length) :
    Realizes B (lengths p.piece.cycles+{p.piece.path.length+1}) := by
  refine p.piece.finish_block p.closing.toWalk p.closing.isPath_toWalk ?_ (Or.inl long) ?_
  · have nd := p.piece.simple.support_nodup
    rw [←p.piece.path.cons_tail_support] at nd
    simpa using (List.nodup_cons.mp nd).1
  · intro e
    rw [SimpleGraph.Adj.edges_toWalk,Sym2.eq_swap (a := v) (b := u)]
    by_cases hit : e=s(u,v)
    · subst e; simpa [List.count_cons] using p.cover s(u,v)
    · simpa [hit,Ne.symm hit,List.count_cons] using p.cover e

end TwoHams.JGraph
end

/- Ancestor -/
section
namespace TwoHams
abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- JGraphPacking -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}

def Pack (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) (m : Multiset ℕ) :=
  ∀ a, a+t ≤ n → Realizes (block n S o a t) m

theorem pack_zero (hs : Short n S) : Pack n S o 0 0 := by
  classical
  intro a _
  refine ⟨0,?_,rfl⟩
  intro e he
  have h := (mem_block hs o a 0 e).mp (mem_edgeFinset.mp he)
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

theorem Pack.add {t u : ℕ} {m r : Multiset ℕ} (h : Pack n S o t m)
    (g : Pack n S o u r) (hs : Short n S) : Pack n S o (t+u) (m+r) := by
  intro a room
  exact concat hs o (by omega) (h a (by omega)) (g (a+t) (by omega))

theorem Pack.finish {m : Multiset ℕ} (h : Pack n S o n m) (hs : Short n S) :
    Realizes (Circulant n S) m := full hs o ▸ h 0 (by omega)

theorem parts_add (x y z i j k : ℕ) :
    parts (x+i) (y+j) (z+k) = parts x y z + parts i j k := by
  simp only [parts,rep,Multiset.replicate_add]
  ac_rfl

theorem pack_step {t x y z b i j k : ℕ} (hs : Short n S)
    (tile : Pack n S o b (parts i j k))
    (bg : b ≤ t) (ix : i ≤ x) (jy : j ≤ y) (kz : k ≤ z)
    (rest : Pack n S o (t-b) (parts (x-i) (y-j) (z-k))) :
    Pack n S o t (parts x y z) := by
  simpa only [←parts_add,Nat.sub_add_cancel bg,Nat.sub_add_cancel ix,
    Nat.sub_add_cancel jy,Nat.sub_add_cancel kz] using rest.add tile hs

structure ClosedTile where
  cells : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  rows : List (List ℕ)
  deriving DecidableEq

def ClosedTile.vertices (p : ClosedTile) (k : ℕ) [NeZero k] : List (List (Fin k)) :=
  p.rows.map (List.map fun v : ℕ => (v : Fin k))

def ClosedTile.CheckedWith (p : ClosedTile) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  let k := p.cells+pad+1
  let G := window k S o p.cells
  let C := Table.cycles G (p.vertices k)
  Fast.Valid (Fast.family (G:=G) C) S o p.cells ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = parts p.x p.y p.z + extra ∧
    0 < p.cells ∧ 3*p.x+4*p.y+5*p.z+extra.sum=w*p.cells

instance (p : ClosedTile) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.CheckedWith extra w pad S o) := by unfold ClosedTile.CheckedWith; infer_instance

abbrev ClosedTile.Checked (p : ClosedTile) := p.CheckedWith 0

theorem ClosedTile.packWith {p : ClosedTile} {extra : Multiset ℕ} {w pad : ℕ} (hs : Short n S)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1) (room : p.cells+pad+1 ≤ n)
    (h : p.CheckedWith extra w pad S o) : Pack n S o p.cells (parts p.x p.y p.z + extra) := by
  intro a _
  apply place hs o room (fun d hd => by have := bound d hd; omega)
  apply Table.realizes _ (p.vertices _) _ _ h.2.1
  intro i j adj
  simpa only [if_pos adj, Fast.count_family, Multiset.filter_coe, Multiset.coe_card] using
    Fast.valid_count h.1 i j

def ClosedTile.Usable (p : ClosedTile) (P : ℕ → ℕ → ℕ → Prop) (x y z : ℕ) : Prop :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z ∧ P (x-p.x) (y-p.y) (z-p.z)

instance (p : ClosedTile) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] (x y z : ℕ) :
    Decidable (p.Usable P x y z) := by unfold ClosedTile.Usable; infer_instance

theorem pack_available (hs : Short n S) {w pad : ℕ} (positive : 0 < w)
    (B : List ClosedTile) (P : ℕ → ℕ → ℕ → Prop)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (available : ∀ p ∈ B, Pack n S o p.cells (parts p.x p.y p.z))
    (peel : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    Pack n S o t (parts x y z) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases zero : x+y+z=0
    · obtain ⟨rfl,rfl,rfl⟩ : x=0 ∧ y=0 ∧ z=0 := by omega
      have ht : t=0 := by simpa [Nat.ne_of_gt positive] using total.symm
      subst t
      simpa [parts,rep] using (pack_zero (o := o) hs)
    obtain ⟨p,hp,hx,hy,hz,hP⟩ := peel x y z ok (by omega) (by simp [total])
    have check := tables p hp
    have eq : 3*p.x+4*p.y+5*p.z = w*p.cells := by simpa using check.2.2.2
    have lower : p.cells ≤ t := by
      by_contra! lt
      have := Nat.mul_lt_mul_of_pos_left lt positive
      omega
    apply pack_step (i := p.x) (j := p.y) (k := p.z) (b := p.cells) hs (available p hp) lower hx hy hz
    apply ih _ (by have hc : 0 < p.cells := check.2.2.1; omega) _ _ _ _ hP
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    omega

theorem pack_tiles (hs : Short n S) {w pad : ℕ} (positive : 0 < w)
    (B : List ClosedTile) (P : ℕ → ℕ → ℕ → Prop)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (room : ∀ p ∈ B, p.cells+pad+1 ≤ n)
    (peel : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    Pack n S o t (parts x y z) := by
  apply pack_available hs positive B P tables _ peel t x y z total ok
  intro p hp
  simpa using ClosedTile.packWith hs bound (room p hp) (tables p hp)

theorem fill_available {w pad k x y z : ℕ} {p : ClosedTile}
    (hs : Short n S) 
    (table : p.CheckedWith {k} w pad S o) (lower : p.cells ≤ n)
    (placed : Pack n S o p.cells (parts p.x p.y p.z + {k}))
    (hx : p.x ≤ x) (hy : p.y ≤ y) (hz : p.z ≤ z)
    (total : 3*x+4*y+5*z+k=w*n)
    (fill : ∀ t i j l, 3*i+4*j+5*l = w*t → Pack n S o t (parts i j l)) :
    Realizes (Circulant n S) (parts x y z + {k}) := by
  have eq : 3*p.x+4*p.y+5*p.z+k = w*p.cells := by simpa using table.2.2.2
  have small := fill (n-p.cells) (x-p.x) (y-p.y) (z-p.z) (by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    omega)
  have both := small.add placed hs
  rw [Nat.sub_add_cancel lower,←add_assoc,←parts_add,Nat.sub_add_cancel hx,
    Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] at both
  exact both.finish hs

theorem fill_middle {w pad k x y z : ℕ} {p : ClosedTile}
    (hs : Short n S) (bound : ∀ d ∈ S, o d+d ≤ pad+1)
    (table : p.CheckedWith {k} w pad S o) (room : p.cells+pad+1 ≤ n)
    (hx : p.x ≤ x) (hy : p.y ≤ y) (hz : p.z ≤ z)
    (total : 3*x+4*y+5*z+k=w*n)
    (fill : ∀ t i j l, 3*i+4*j+5*l = w*t → Pack n S o t (parts i j l)) :
    Realizes (Circulant n S) (parts x y z + {k}) := by
  exact fill_available hs table (by omega) (ClosedTile.packWith hs bound room table)
    hx hy hz total fill

end TwoHams.JGraph
end

/- JGraph3 -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev S : Finset ℕ := {1,2,3}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def o : ℕ → ℕ
  | 2 => 1
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def tiles : List ClosedTile := [
  ⟨1,1,0,0,
    [[0,1,3]]⟩,
  ⟨3,0,1,1,
    [[0,1,4,2,3], [1,2,5,3]]⟩,
  ⟨4,0,3,0,
    [[0,1,2,3], [1,3,6,4], [2,4,3,5]]⟩,
  ⟨5,0,0,3,
    [[0,1,4,2,3], [1,2,5,4,3], [3,6,4,7,5]]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private abbrev Good (_x _y _z : ℕ) : Prop :=
  True

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ p ∈ tiles, p.Checked 3 2 S o := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem peel (x y z : ℕ) (ok : Good x y z) (pos : 0 < x+y+z)
    (eq : (3*x+4*y+5*z)%3=0) : ∃ p ∈ tiles, p.Usable Good x y z := by
  by_cases large : 1 ≤ x
  · refine ⟨tiles[0],by decide,?_⟩
    change 1 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ Good (x-1) (y-0) (z-0)
    simp only [Good, and_true]
    omega
  by_cases large : 3 ≤ y
  · refine ⟨tiles[2],by decide,?_⟩
    change 0 ≤ x ∧ 3 ≤ y ∧ 0 ≤ z ∧ Good (x-0) (y-3) (z-0)
    simp only [Good, and_true]
    omega
  by_cases large : 3 ≤ z
  · refine ⟨tiles[3],by decide,?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 3 ≤ z ∧ Good (x-0) (y-0) (z-3)
    simp only [Good, and_true]
    omega
  have finite : ∀ i : Fin 1, ∀ j : Fin 3, ∀ k : Fin 3, Good i j k →
      0 < i.val+j.val+k.val → (3*i.val+4*j.val+5*k.val)%3=0 →
      ∃ p ∈ tiles, p.Usable Good i j k := by decide +kernel
  exact finite ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ok pos eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pack345 {n : ℕ} [NeZero n] (hn : 8 ≤ n) (t x y z : ℕ)
    (total : 3*x+4*y+5*z=3*t) : Pack n S o t (parts x y z) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fits : ∀ p ∈ tiles, p.cells+2+1 ≤ 8 := by decide
  exact pack_tiles hs (by decide) tiles Good (by decide) checked
    (fun p hp => (fits p hp).trans hn) peel t x y z total trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem closed345 {n : ℕ} [NeZero n] (hn : 8 ≤ n) (x y z : ℕ)
    (total : 3*x+4*y+5*z=3*n) : Realizes (Circulant n (jumps 3)) (parts x y z) := by
  rw [show jumps 3 = S by decide]
  apply (pack345 hn n x y z total).finish
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

end TwoHams.JGraph.Width3
end

/- JGraph3StarBases -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private structure Base (t : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  interior : List (Fin (t+3))
  rows : List (List (Fin (t+3)))
  deriving DecidableEq

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private def starBases : (t : ℕ) → List (Base t)
  | 11 => [
    ⟨0,3,2,[8,5,4,3,6,7,9,12,10], [[0,1,4,2,3],[1,2,5,3],[4,7,10,9,6],[5,6,8,7],[8,9,11,10]]⟩,
    ⟨1,1,3,[8,5,7,4,3,6,9,12,10], [[0,1,4,2,3],[1,2,5,3],[4,5,6],[6,7,9,10,8],[7,8,9,11,10]]⟩,
    ⟨2,4,0,[8,6,4,3,5,7,9,12,10], [[0,1,3],[1,2,4],[2,3,6,5],[4,5,8,7],[6,7,10,9],[8,9,11,10]]⟩,
    ⟨3,2,1,[8,5,4,3,6,7,9,12,10], [[0,1,3],[1,2,4],[2,3,5],[4,7,10,9,6],[5,6,8,7],[8,9,11,10]]⟩,
    ⟨4,0,2,[8,5,7,4,3,6,9,12,10], [[0,1,3],[1,2,4],[2,3,5],[4,5,6],[6,7,9,10,8],[7,8,9,11,10]]⟩,
    ⟨6,1,0,[8,5,7,4,3,6,9,12,10], [[0,1,3],[1,2,4],[2,3,5],[4,5,6],[6,7,8],[7,10,8,9],[9,10,11]]⟩]
  | 12 => [
    ⟨0,1,4,[9,7,5,4,3,6,8,10,13,11], [[0,1,4,2,3],[1,2,5,3],[4,7,8,5,6],[6,7,10,11,9],[8,9,10,12,11]]⟩,
    ⟨0,6,0,[9,6,3,4,7,5,8,10,13,11], [[0,1,2,3],[1,4,5,3],[2,5,6,4],[6,7,9,8],[7,8,11,10],[9,10,12,11]]⟩,
    ⟨1,4,1,[9,8,5,6,3,4,7,10,13,11], [[0,1,4,2,3],[1,2,5,3],[4,5,7,6],[6,9,7,8],[8,11,9,10],[10,11,12]]⟩,
    ⟨2,2,2,[9,8,5,6,3,4,7,10,13,11], [[0,1,4,2,3],[1,2,5,3],[4,5,7,8,6],[6,7,9],[8,11,9,10],[10,11,12]]⟩,
    ⟨3,0,3,[9,7,5,4,3,6,8,10,13,11], [[0,1,3],[1,2,4],[2,3,5],[4,7,8,5,6],[6,7,10,11,9],[8,9,10,12,11]]⟩,
    ⟨4,3,0,[9,8,5,6,3,4,7,10,13,11], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,6],[6,9,7,8],[8,11,9,10],[10,11,12]]⟩,
    ⟨5,1,1,[9,8,5,6,3,4,7,10,13,11], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,8,6],[6,7,9],[8,11,9,10],[10,11,12]]⟩,
    ⟨8,0,0,[9,6,3,4,5,7,8,10,13,11], [[0,1,3],[1,2,4],[2,3,5],[5,6,8],[4,7,6],[8,9,11],[7,10,9],[10,11,12]]⟩]
  | 13 => [
    ⟨0,4,2,[10,8,5,6,3,4,7,9,11,14,12], [[0,1,4,2,3],[1,2,5,3],[4,5,7,8,6],[6,7,10,9],[8,9,12,11],[10,11,13,12]]⟩,
    ⟨1,2,3,[10,7,9,6,3,4,5,8,11,14,12], [[0,1,4,2,3],[1,2,5,3],[4,7,5,6],[6,7,8],[8,9,11,12,10],[9,10,11,13,12]]⟩,
    ⟨2,0,4,[10,7,9,6,4,3,5,8,11,14,12], [[0,1,3],[1,2,4],[2,3,6,7,5],[4,5,6,8,7],[8,9,11,12,10],[9,10,11,13,12]]⟩,
    ⟨2,5,0,[10,8,5,3,6,4,7,9,11,14,12], [[0,1,3],[1,2,4],[2,3,4,5],[5,6,8,7],[6,7,10,9],[8,9,12,11],[10,11,13,12]]⟩,
    ⟨3,3,1,[10,8,5,6,3,4,7,9,11,14,12], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,8,6],[6,7,10,9],[8,9,12,11],[10,11,13,12]]⟩,
    ⟨4,1,2,[10,7,9,6,3,4,5,8,11,14,12], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,11,12,10],[9,10,11,13,12]]⟩,
    ⟨6,2,0,[10,7,9,6,3,4,5,8,11,14,12], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,10],[9,12,10,11],[11,12,13]]⟩,
    ⟨7,0,1,[10,7,5,4,3,6,9,8,11,14,12], [[0,1,3],[1,2,4],[2,3,5],[4,7,6],[5,6,8],[7,8,10,12,9],[9,10,11],[11,12,13]]⟩]
  | 14 => [
    ⟨0,2,4,[11,8,10,7,5,4,3,6,9,12,15,13], [[0,1,4,2,3],[1,2,5,3],[4,7,8,5,6],[6,7,9,8],[9,10,12,13,11],[10,11,12,14,13]]⟩,
    ⟨0,7,0,[11,9,6,3,4,7,5,8,10,12,15,13], [[0,1,2,3],[1,4,5,3],[2,5,6,4],[6,7,9,8],[7,8,11,10],[9,10,13,12],[11,12,14,13]]⟩,
    ⟨1,0,5,[11,9,7,4,3,6,5,8,10,12,15,13], [[0,1,3],[1,2,3,5,4],[2,5,7,6,4],[6,9,10,7,8],[8,9,12,13,11],[10,11,12,14,13]]⟩,
    ⟨1,5,1,[11,9,6,3,5,4,7,8,10,12,15,13], [[0,1,3],[2,5,6,4],[1,2,3,4],[7,10,11,8,9],[5,8,6,7],[9,10,13,12],[11,12,14,13]]⟩,
    ⟨2,3,2,[11,8,10,7,5,3,4,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,6,5],[4,5,8,7],[6,7,9,8],[9,10,12,13,11],[10,11,12,14,13]]⟩,
    ⟨3,1,3,[11,8,10,7,4,5,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,4,6,5],[5,8,6,7],[7,8,9],[9,10,12,13,11],[10,11,12,14,13]]⟩,
    ⟨4,4,0,[11,10,7,8,5,4,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,9,8],[9,10,12,11],[8,11,13,10],[12,13,14]]⟩,
    ⟨5,2,1,[11,8,10,7,4,5,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,4,6,5],[5,8,6,7],[7,8,9],[9,10,11],[10,13,11,12],[12,13,14]]⟩,
    ⟨6,0,2,[11,8,10,7,5,4,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,5],[5,6,8],[4,7,6],[7,8,9],[9,10,13,12,11],[10,11,13,14,12]]⟩,
    ⟨8,1,0,[11,8,10,7,5,4,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,5],[4,7,6],[5,6,8],[7,8,9],[9,10,12,11],[10,11,13],[12,13,14]]⟩]
  | 15 => [
    ⟨0,0,6,[12,9,11,8,5,3,6,4,7,10,13,16,14], [[1,4,5,2,3],[0,1,2,4,3],[5,6,8,9,7],[6,7,8,10,9],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨0,5,2,[12,10,7,4,3,6,5,8,9,11,13,16,14], [[0,1,4,2,3],[1,2,5,3],[4,5,7,6],[8,11,12,9,10],[6,9,7,8],[10,11,14,13],[12,13,15,14]]⟩,
    ⟨1,3,3,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,4,2,3],[1,2,5,3],[4,5,7,6],[6,9,10,8],[7,8,9],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨2,1,4,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,4,2,3],[1,2,5,3],[4,5,7,8,6],[6,7,9],[8,9,10],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨2,6,0,[12,10,7,4,3,5,8,6,9,11,13,16,14], [[0,1,3],[1,2,4],[2,3,6,5],[4,5,7,6],[7,8,10,9],[8,9,12,11],[10,11,14,13],[12,13,15,14]]⟩,
    ⟨3,4,1,[12,10,7,4,3,6,5,8,9,11,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,6],[8,11,12,9,10],[6,9,7,8],[10,11,14,13],[12,13,15,14]]⟩,
    ⟨4,2,2,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,6],[6,9,10,8],[7,8,9],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨5,0,3,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,8,6],[6,7,9],[8,9,10],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨6,3,0,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,6],[6,9,7,8],[8,9,10],[10,11,12],[11,14,12,13],[13,14,15]]⟩,
    ⟨7,1,1,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,8,6],[6,7,9],[8,9,10],[10,11,12],[11,14,12,13],[13,14,15]]⟩,
    ⟨10,0,0,[12,9,6,3,4,5,7,8,10,11,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,7,6],[5,6,8],[7,10,9],[8,9,11],[11,12,14],[10,13,12],[13,14,15]]⟩]
  | 16 => [
    ⟨0,3,4,[13,10,12,9,7,6,3,4,5,8,11,14,17,15], [[0,1,4,2,3],[1,2,5,3],[4,7,5,6],[6,9,11,10,8],[7,8,9,10],[11,12,14,15,13],[12,13,14,16,15]]⟩,
    ⟨0,8,0,[13,11,9,6,3,4,7,5,8,10,12,14,17,15], [[0,1,2,3],[1,4,5,3],[2,5,6,4],[6,7,9,8],[7,8,11,10],[9,10,13,12],[11,12,15,14],[13,14,16,15]]⟩,
    ⟨1,1,5,[13,10,12,9,7,6,3,4,5,8,11,14,17,15], [[0,1,4,2,3],[1,2,5,3],[5,6,8,10,7],[4,7,8,9,6],[9,10,11],[11,12,14,15,13],[12,13,14,16,15]]⟩,
    ⟨1,6,1,[13,12,9,10,7,6,3,4,5,8,11,14,17,15], [[0,1,4,2,3],[1,2,5,3],[5,6,8,7],[4,7,9,6],[8,9,11,10],[11,12,14,13],[10,13,15,12],[14,15,16]]⟩,
    ⟨2,4,2,[13,12,10,7,9,6,3,4,5,8,11,14,17,15], [[0,1,4,2,3],[1,2,5,3],[4,7,5,6],[6,7,8],[8,9,11,13,10],[9,10,11,12],[12,15,16,14],[13,14,15]]⟩,
    ⟨3,2,3,[13,10,12,9,7,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,9,11,10,8],[7,8,9,10],[11,12,14,15,13],[12,13,14,16,15]]⟩,
    ⟨4,0,4,[13,10,12,9,7,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[5,6,8,10,7],[4,7,8,9,6],[9,10,11],[11,12,14,15,13],[12,13,14,16,15]]⟩,
    ⟨4,5,0,[13,12,9,10,7,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[5,6,8,7],[4,7,9,6],[8,9,11,10],[11,12,14,13],[10,13,15,12],[14,15,16]]⟩,
    ⟨5,3,1,[13,12,10,7,9,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,11,13,10],[9,10,11,12],[12,15,16,14],[13,14,15]]⟩,
    ⟨6,1,2,[13,12,10,7,9,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,10],[9,12,14,13,11],[10,11,12,15,13],[14,15,16]]⟩,
    ⟨8,2,0,[13,12,10,7,9,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,10],[9,12,11],[10,11,13],[12,15,13,14],[14,15,16]]⟩,
    ⟨9,0,1,[13,10,8,5,7,4,3,6,9,12,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,5,6],[6,7,8],[8,9,11],[7,10,9],[10,11,13,15,12],[12,13,14],[14,15,16]]⟩]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private def Base.read {t : ℕ} (b : Base t) :
    Option (OpenPiece (completeGraph (Fin (t+3))) (t : Fin (t+3)) ((t+2 : ℕ) : Fin (t+3))) := do
  let G := completeGraph (Fin (t+3))
  let path ← Table.follow G (t : Fin (t+3)) ((t+2 : ℕ) : Fin (t+3)) b.interior
  if nd : path.support.Nodup then
    return ⟨(Table.cycles G b.rows : Multiset _),path,by simpa only [Walk.isPath_def] using nd⟩
  else none

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private def Base.Valid {t : ℕ} (b : Base t) : Prop :=
  match b.read with
  | none => False
  | some p =>
    Fast.Valid (Fast.family p.cycles + (p.path.edges : Multiset _) +
      {s((t : Fin (t+3)),((t+2 : ℕ) : Fin (t+3)))}) S o t ∧
    lengths p.cycles = parts b.x b.y b.z ∧ p.path.length+1=t ∧ ∀ v ∈ p.path.support, 3≤v.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
local instance {t : ℕ} (b : Base t) : Decidable b.Valid := by
  unfold Base.Valid
  split <;> infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem starBasesChecked (t : ℕ) (lo : 11≤t) (hi : t≤16) : ∀ b ∈ starBases t, b.Valid := by
  interval_cases t <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem cover (t : ℕ) (lo : 11≤t) (hi : t≤16) :
    ∀ x : Fin 11, ∀ y : Fin 9, ∀ z : Fin 7, 3*x.val+4*y.val+5*z.val=2*t →
      ∃ b ∈ starBases t, b.x=x.val ∧ b.y=y.val ∧ b.z=z.val := by
  interval_cases t <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem star_base (t x y z : ℕ) (lo : 11≤t) (hi : t≤16) (sum : 3*x+4*y+5*z=2*t) :
    ∃ p : Marked (completeGraph (Fin (t+3))) (window (t+3) S o t)
        (t : Fin (t+3)) ((t+2 : ℕ) : Fin (t+3)),
      lengths p.piece.cycles=parts x y z ∧ p.piece.path.length+1=t ∧
      ∀ v∈p.piece.path.support, 3≤v.val := by
  obtain ⟨b,hb,bx,by',bz⟩ := cover t lo hi ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ sum
  have good := starBasesChecked t lo hi b hb
  unfold Base.Valid at good
  split at good
  · contradiction
  next p h =>
    refine ⟨⟨p,?_,?_⟩,by simpa only [bx,by',bz] using good.2.1,good.2.2⟩
    · intro he
      have eq := congrArg Fin.val he
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show t+2<t+3 by omega),
        Nat.mod_eq_of_lt (show t<t+3 by omega)] at eq
      omega
    · intro e
      induction e using Sym2.ind with
      | h i j =>
        have eq := Fast.valid_count good.1 i j
        simp only [Multiset.count_add,Fast.count_family,Multiset.coe_count,Multiset.count_singleton] at eq
        by_cases adj : (window (t+3) S o t).Adj i j <;> simpa [edgeCount,adj,OpenPiece.uses,eq_comm] using eq

end TwoHams.JGraph.Width3
end

/- JGraph3Extensions -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 10000 in
private def readArm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (via : List V) : Option (G.Walk u v) :=
  if h : u=v ∧ via=[] then some (by rw [←h.1])
  else Table.follow G u v via

set_option maxRecDepth 10000 in
def makeArms {k : ℕ} (a u v b : Fin k)
    (left right : List (Fin k)) (rows : List (List (Fin k))) :
    Option (Arms (completeGraph (Fin k)) a u v b) := do
  let l ← readArm (completeGraph (Fin k)) a u left
  let r ← readArm (completeGraph (Fin k)) v b right
  if h : l.support.Nodup ∧ r.support.Nodup then
    return ⟨(Table.cycles (completeGraph (Fin k)) rows : Multiset _),l,r,by simpa only [Walk.isPath_def] using h.1,by simpa only [Walk.isPath_def] using h.2⟩
  else none

set_option maxRecDepth 10000 in
def certify {k t : ℕ} {a u v b : Fin k}
    (q : Arms (completeGraph (Fin k)) a u v b) (ne : b ≠ a)
    (cover : ∀ i j : Fin k,
      q.uses s(i,j) + (if s(i,j)=s(a,b) then 1 else 0) =
      (if (window k S o t).Adj i j then 1 else 0) + (if s(i,j)=s(u,v) then 1 else 0)) :
    Extension (completeGraph (Fin k)) (window k S o t) a u v b :=
  ⟨q,ne,by
    intro e
    induction e using Sym2.ind with
    | h i j =>
      have h := cover i j
      by_cases adj : (window k S o t).Adj i j
      · simpa [edgeCount,adj] using h
      · simpa [edgeCount,adj] using h⟩

set_option maxRecDepth 10000 in
private def five := (makeArms (7 : Fin 8) 0 2 5 [4,6,3] []
  [[0,1,4,3,2],[1,2,4,5,3]]).get (by decide)

set_option maxRecDepth 10000 in
private def triangles := (makeArms (6 : Fin 9) 0 2 8 [3] [4,7,5]
  [[0,1,2],[1,3,4],[2,3,5],[4,6,5]]).get (by decide)

set_option maxRecDepth 10000 in
private def squares := (makeArms (6 : Fin 9) 0 2 8 [3] [4,7,5]
  [[0,1,3,2],[1,2,5,4],[3,4,6,5]]).get (by decide)

set_option maxRecDepth 10000 in
theorem pentagon_extension :
    ∃ q : Extension (completeGraph (Fin 8)) (window 8 S o 5) 7 0 2 5,
      lengths q.arms.cycles = parts 0 0 2 ∧ q.arms.left.length+q.arms.right.length=5 ∧
      q.arms.left.support = [7,4,6,3,0] ∧ q.arms.right.support = [2,5] := by
  exact ⟨certify five (by decide) (by decide +kernel),by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 10000 in
theorem triangle_extension :
    ∃ q : Extension (completeGraph (Fin 9)) (window 9 S o 6) 6 0 2 8,
      lengths q.arms.cycles = parts 4 0 0 ∧ q.arms.left.length+q.arms.right.length=6 ∧
      q.arms.left.support = [6,3,0] ∧ q.arms.right.support = [2,4,7,5,8] := by
  exact ⟨certify triangles (by decide) (by decide +kernel),by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 10000 in
theorem square_extension :
    ∃ q : Extension (completeGraph (Fin 9)) (window 9 S o 6) 6 0 2 8,
      lengths q.arms.cycles = parts 0 3 0 ∧ q.arms.left.length+q.arms.right.length=6 ∧
      q.arms.left.support = [6,3,0] ∧ q.arms.right.support = [2,4,7,5,8] := by
  exact ⟨certify squares (by decide) (by decide +kernel),by decide,by decide,by decide,by decide⟩

end TwoHams.JGraph.Width3
end

/- JGraph3Star -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

def Band {n : ℕ} [NeZero n] (a b : ℕ) (v : Fin n) : Prop :=
  ∃ i, a ≤ i ∧ i<b ∧ (i : Fin n)=v

theorem band_disjoint {n a b c : ℕ} [NeZero n] {v : Fin n} (room : c ≤ a+n)
    (h : Band a b v) (g : Band b c v) : False := by
  obtain ⟨i,il,ih,eq⟩ := h
  obtain ⟨j,jl,jh,eq'⟩ := g
  have p : ((a+(i-a) : ℕ) : Fin n) = ((a+(j-a) : ℕ) : Fin n) := by
    simpa only [show a+(i-a)=i by omega,show a+(j-a)=j by omega] using eq.trans eq'.symm
  push_cast at p
  have e := congrArg Fin.val (add_left_cancel p)
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i-a<n by omega),
    Nat.mod_eq_of_lt (show j-a<n by omega)] at e
  omega

structure Star (n t x y z : ℕ) [NeZero n] (extra : Multiset ℕ := 0) where
  mark : Marked (completeGraph (Fin n)) (block n S o 0 t) (t : Fin n) ((t+2 : ℕ) : Fin n)
  sizes : lengths mark.piece.cycles = parts x y z + extra
  length : mark.piece.path.length+1=t
  vertices : ∀ v ∈ mark.piece.path.support, Band 3 (t+3) v

private theorem short {n : ℕ} (hn : 7 ≤ n) : Short n S := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

private theorem bound (t : ℕ) : ∀ d ∈ S, t+o d+d ≤ t+3 := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl <;> simp [o]

private theorem embed_nat {n k : ℕ} [NeZero n] [NeZero k] (start v : ℕ)
    (hk : k ≤ n) (hv : v<k) : windowEmbedding start hk (v : Fin k) = ((start+v : ℕ) : Fin n) := by
  change (start : Fin n)+(((v : Fin k).val : ℕ) : Fin n) = _
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt hv,Nat.cast_add]

private theorem base_in {n : ℕ} [NeZero n] (t x y z : ℕ)
    (lo : 11 ≤ t) (hi : t ≤ 16) (sum : 3*x+4*y+5*z=2*t) (space : t+3 ≤ n) : Nonempty (Star n t x y z) := by
  let f := windowEmbedding 0 space
  obtain ⟨p,size,len,verts⟩ := star_base t x y z lo hi sum
  have eq := map_window (short (by omega : 7 ≤ n)) o space (bound t) 0
  have e₁ : f (t : Fin (t+3))=(t : Fin n) := by simpa [f] using embed_nat 0 t space (by omega)
  have e₂ : f ((t+2 : ℕ) : Fin (t+3))=((t+2 : ℕ) : Fin n) := by
    simpa [f] using embed_nat 0 (t+2) space (by omega)
  have build {B : SimpleGraph (Fin n)} {u v : Fin n} (q : Marked (completeGraph (Fin n)) B u v)
      (hB : B=block n S o 0 t) (hu : u=(t:Fin n)) (hv : v=((t+2:ℕ):Fin n))
      (sz : lengths q.piece.cycles = parts x y z) (l : q.piece.path.length+1=t)
      (support : ∀ i∈q.piece.path.support, Band 3 (t+3) i) : Nonempty (Star n t x y z) := by
    subst B u v
    exact ⟨⟨q,by simpa using sz,l,support⟩⟩
  refine build (p.map f) eq e₁ e₂ ?_ ?_ ?_
  · exact (p.piece.map_lengths f).trans size
  · simpa only [Marked.map,OpenPiece.map_length] using len
  · intro i h
    change i∈(p.piece.map f).path.support at h
    rw [OpenPiece.map_support,List.mem_map] at h
    obtain ⟨j,hj,rfl⟩ := h
    refine ⟨j.val,verts j hj,j.isLt,?_⟩
    change (j.val:Fin n) = (0:Fin n)+(j.val:Fin n)
    simp

structure Bridge (d gain x y z : ℕ) where
  a : Fin (d+3)
  b : Fin (d+3)
  patch : Extension (completeGraph (Fin (d+3))) (window (d+3) S o d) a 0 2 b
  sizes : lengths patch.arms.cycles=parts x y z
  length : patch.arms.left.length+patch.arms.right.length=gain
  leftFresh : ∀ v∈patch.arms.left.support, v=0 ∨ 3 ≤ v.val
  rightFresh : ∀ v∈patch.arms.right.support.tail, 3 ≤ v.val
  separate : patch.arms.left.support.Disjoint patch.arms.right.support.tail

structure Growth (d x y z : ℕ) extends Bridge d d x y z where
  ends : (a.val=d ∧ b.val=d+2) ∨ (a.val=d+2 ∧ b.val=d)

private theorem growth5 : Nonempty (Growth 5 0 0 2) := by
  obtain ⟨q,sz,len,l,r⟩ := pentagon_extension
  exact ⟨⟨⟨7,5,q,sz,len,by rw [l]; decide,by rw [r]; decide,by rw [l,r]; change ∀ v, v ∈ _ → v ∈ _ → False; decide⟩,Or.inr ⟨rfl,rfl⟩⟩⟩

private theorem growth3 : Nonempty (Growth 6 4 0 0) := by
  obtain ⟨q,sz,len,l,r⟩ := triangle_extension
  exact ⟨⟨⟨6,8,q,sz,len,by rw [l]; decide,by rw [r]; decide,by rw [l,r]; change ∀ v, v ∈ _ → v ∈ _ → False; decide⟩,Or.inl ⟨rfl,rfl⟩⟩⟩

private theorem growth4 : Nonempty (Growth 6 0 3 0) := by
  obtain ⟨q,sz,len,l,r⟩ := square_extension
  exact ⟨⟨⟨6,8,q,sz,len,by rw [l]; decide,by rw [r]; decide,by rw [l,r]; change ∀ v, v ∈ _ → v ∈ _ → False; decide⟩,Or.inl ⟨rfl,rfl⟩⟩⟩

private def mixedArms := (makeArms (6 : Fin 9) 0 2 8 [3] [4,7,5]
  [[0,1,3,2],[1,2,5,3,4],[4,5,6]]).get (by decide)

private theorem growthMixed : Nonempty (Growth 6 1 1 1) := by
  let q := certify (t:=6) mixedArms (by decide) (by decide +kernel)
  exact ⟨⟨⟨6,8,q,by decide,by decide,by decide,by decide,by
    change ∀ v : Fin 9, v ∈ [6,3,0] → v ∈ [4,7,5,8] → False; decide⟩,Or.inl ⟨rfl,rfl⟩⟩⟩

private def flip {V : Type*} [DecidableEq V] {K B : SimpleGraph V} {u v : V}
    (p : Marked K B u v) : Marked K B v u where
  piece := ⟨p.piece.cycles,p.piece.path.reverse,p.piece.simple.reverse⟩
  closing := p.closing.symm
  cover e := by
    simpa only [OpenPiece.uses,Walk.edges_reverse,List.count_reverse,
      Sym2.eq_swap (a:=v) (b:=u)] using p.cover e

theorem Star.attach {n t x y z d gain i j l : ℕ} [NeZero n] {extra : Multiset ℕ} (p : Star n t x y z extra)
    (g : Bridge d gain i j l) (ht : 7 ≤ t) (room : t+d ≤ n) :
    ∃ R : Marked (completeGraph (Fin n)) (block n S o 0 (t+d))
        ((t+g.a.val:ℕ):Fin n) ((t+g.b.val:ℕ):Fin n),
      lengths R.piece.cycles=parts (x+i) (y+j) (z+l) + extra ∧ R.piece.path.length+1=t+gain ∧
      ∀ v∈R.piece.path.support, Band 3 (t+d+3) v := by
  have hk : d+3 ≤ n := by omega
  let f := windowEmbedding t hk
  have fv (s : Fin (d+3)) : f s = ((t+s.val : ℕ) : Fin n) := by
    change (t:Fin n)+(s.val:Fin n) = _
    rw [Nat.cast_add]
  have f₀ : f 0 = (t:Fin n) := by simp [fv]
  have f₂ : f 2 = ((t+2:ℕ):Fin n) := by
    exact embed_nat t 2 hk (by omega)
  have old : ∃ P : Marked (completeGraph (Fin n)) (block n S o 0 t) (f 0) (f 2),
      lengths P.piece.cycles = parts x y z + extra ∧ P.piece.path.length+1=t ∧
      ∀ v ∈ P.piece.path.support, Band 3 (t+3) v := by
    rw [f₀,f₂]
    exact ⟨p.mark,p.sizes,p.length,p.vertices⟩
  obtain ⟨P,sz,len,supp⟩ := old
  let Q := g.patch.map f
  have ls : Q.arms.left.support=g.patch.arms.left.support.map f :=
    g.patch.arms.left.support_map _
  have rs : Q.arms.right.support=g.patch.arms.right.support.map f :=
    g.patch.arms.right.support_map _
  have rst : Q.arms.right.support.tail=g.patch.arms.right.support.tail.map f := by
    rw [rs]; cases g.patch.arms.right.support <;> rfl
  have newBand (s : Fin (d+3)) (lo : 3 ≤ s.val) : Band (t+3) (t+d+3) (f s) :=
    ⟨t+s.val,by omega,by have := s.isLt; omega,(fv s).symm⟩
  have left : Q.arms.left.support.Disjoint P.piece.path.support.tail := by
    intro v hv hp
    rw [ls,List.mem_map] at hv
    obtain ⟨s,hs,rfl⟩ := hv
    rcases g.leftFresh s hs with rfl|fresh
    · have nd := P.piece.simple.support_nodup
      rw [←P.piece.path.cons_tail_support] at nd
      exact (List.nodup_cons.mp nd).1 hp
    · exact band_disjoint (by omega) (supp _ (List.mem_of_mem_tail hp)) (newBand s fresh)
  have right : (Q.arms.left.append P.piece.path).support.Disjoint Q.arms.right.support.tail := by
    intro v hv hr
    rw [rst,List.mem_map] at hr
    obtain ⟨s,hs,rfl⟩ := hr
    rcases (Walk.mem_support_append_iff ..).mp hv with h|h
    · rw [ls,List.mem_map] at h
      obtain ⟨s',h',he⟩ := h
      exact g.separate (f.injective he ▸ h') hs
    · exact band_disjoint (by omega) (supp _ h) (newBand s (g.rightFresh _ hs))
  have eqT := map_window (short (by omega : 7 ≤ n)) o hk (bound d) t
  obtain ⟨split,dis⟩ := split_block (short (by omega : 7 ≤ n)) o (a:=0) (t:=t) (u:=d) (by omega)
  simp only [Nat.zero_add] at split dis
  rw [←eqT] at split dis
  let R := P.extend Q dis left right
  have szR : lengths R.piece.cycles=parts (x+i) (y+j) (z+l) + extra := by
    change lengths (P.piece.cycles+Q.arms.cycles) = _
    rw [parts_add]
    change (P.piece.cycles+Q.arms.cycles).map _ = _
    rw [Multiset.map_add]
    change lengths P.piece.cycles + lengths Q.arms.cycles = _
    have qs : lengths Q.arms.cycles = parts i j l := (g.patch.arms.map_lengths f).trans g.sizes
    rw [sz,qs,add_right_comm]
  have lenR : R.piece.path.length+1=t+gain := by
    have both := P.piece.extend_length Q.arms left right
    have l₁ : Q.arms.left.length=g.patch.arms.left.length := Walk.length_map ..
    have l₂ : Q.arms.right.length=g.patch.arms.right.length := Walk.length_map ..
    change (P.piece.extend Q.arms left right).path.length+1=_
    rw [both,l₁,l₂]
    have := g.length
    omega
  have inside (s : Fin (d+3)) : Band 3 (t+d+3) (f s) :=
    ⟨t+s.val,by omega,by have := s.isLt; omega,(fv s).symm⟩
  have verts : ∀ v ∈ R.piece.path.support, Band 3 (t+d+3) v := by
    intro v hv
    change v∈((Q.arms.left.append P.piece.path).append Q.arms.right).support at hv
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,ls,rs] at hv
    rcases hv with (h|h)|h
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h; exact inside s
    · obtain ⟨s,lo,hi,e⟩ := supp _ h; exact ⟨s,lo,by omega,e⟩
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h; exact inside s
  rw [←fv g.a,←fv g.b,split]
  exact ⟨R,szR,lenR,verts⟩

theorem Star.grow {n t x y z d i j l : ℕ} [NeZero n] {extra : Multiset ℕ} (p : Star n t x y z extra)
    (g : Growth d i j l) (ht : 7 ≤ t) (room : t+d ≤ n) :
    Nonempty (Star n (t+d) (x+i) (y+j) (z+l) extra) := by
  obtain ⟨R,szR,lenR,verts⟩ := p.attach g.toBridge ht room
  have finish {B : SimpleGraph (Fin n)} {u v : Fin n} (R' : Marked (completeGraph (Fin n)) B u v)
      (hb : B=block n S o 0 (t+d)) (hu : u=((t+d:ℕ):Fin n)) (hv : v=((t+d+2:ℕ):Fin n))
      (hsize : lengths R'.piece.cycles=parts (x+i) (y+j) (z+l) + extra) (hlen : R'.piece.path.length+1=t+d)
      (hverts : ∀ v∈R'.piece.path.support, Band 3 (t+d+3) v) :
      Nonempty (Star n (t+d) (x+i) (y+j) (z+l) extra) := by
    subst B u v
    exact ⟨⟨R',hsize,hlen,hverts⟩⟩
  rcases g.ends with ⟨a,b⟩|⟨a,b⟩
  · exact finish R rfl (by rw [a]) (by rw [b,Nat.add_assoc]) szR lenR verts
  · refine finish (flip R) rfl (by rw [b]) (by rw [a,Nat.add_assoc]) szR ?_ ?_
    · simpa [flip] using lenR
    · simpa [flip] using verts

theorem star_with_room {n : ℕ} [NeZero n] (t x y z : ℕ) (lo : 11 ≤ t) (hi : t ≤ n)
    (weight : 3*x+4*y+5*z=2*t) (fits : t ≤ 16 → t+3 ≤ n) : Nonempty (Star n t x y z) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases base : t ≤ 16
    · exact base_in t x y z lo base weight (fits base)
    by_cases enough : 2 ≤ z
    · obtain ⟨s⟩ := ih (t-5) (by omega) x y (z-2) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨g⟩ := growth5
      simpa only [Nat.sub_add_cancel (by omega : 5 ≤ t),Nat.add_zero,Nat.sub_add_cancel enough]
        using s.grow g (by omega) (by omega)
    by_cases squares : 3 ≤ y
    · obtain ⟨s⟩ := ih (t-6) (by omega) x (y-3) z (by omega) (by omega) (by omega) (by omega)
      obtain ⟨g⟩ := growth4
      simpa only [Nat.sub_add_cancel (by omega : 6 ≤ t),Nat.add_zero,Nat.sub_add_cancel squares]
        using s.grow g (by omega) (by omega)
    have tri : 4 ≤ x := by omega
    obtain ⟨s⟩ := ih (t-6) (by omega) (x-4) y z (by omega) (by omega) (by omega) (by omega)
    obtain ⟨g⟩ := growth3
    simpa only [Nat.sub_add_cancel (by omega : 6 ≤ t),Nat.add_zero,Nat.sub_add_cancel tri]
      using s.grow g (by omega) (by omega)

theorem star_all {n : ℕ} [NeZero n] (hn : 19 ≤ n) (t x y z : ℕ) (lo : 11 ≤ t) (hi : t ≤ n)
    (weight : 3*x+4*y+5*z=2*t) : Nonempty (Star n t x y z) :=
  star_with_room t x y z lo hi weight (by omega)

theorem Star.finish {n t x y z : ℕ} [NeZero n] (s : Star n t x y z) (lo : 3 ≤ t) :
    Realizes (block n S o 0 t) (parts x y z+{t}) := by
  have len := s.length
  simpa only [s.sizes,len,add_zero] using s.mark.finish_block (by omega)

theorem hamilton_middle_of_near {n k : ℕ} [NeZero n] (hn : 15 ≤ n) (hk : 6 ≤ k) (kn : k<n)
    (near : ∀ t x y z, k<t → t ≤ k+6 → t ≤ n → 3*x+4*y+5*z+k=2*t →
      Nonempty (Star n t x y z {k}))
    (x y z : ℕ) (weight : 3*x+4*y+5*z+k=2*n) :
    Realizes (Circulant n (jumps 3)) (parts x y z+{k}+{n}) := by
  have solve (t i j l : ℕ) (kt : k<t) (room : t ≤ n) (wt : 3*i+4*j+5*l+k=2*t) :
      Nonempty (Star n t i j l {k}) := by
    induction t using Nat.strong_induction_on generalizing i j l with
    | h t ih =>
      by_cases close : t ≤ k+6
      · exact near t i j l kt close room wt
      have extend (d a b c : ℕ) (g : Nonempty (Growth d a b c))
          (dp : 0<d) (ds : d ≤ 6) (ai : a ≤ i) (bj : b ≤ j) (cl : c ≤ l)
          (sz : 3*a+4*b+5*c=2*d) : Nonempty (Star n t i j l {k}) := by
        obtain ⟨p⟩ := ih (t-d) (by omega) (i-a) (j-b) (l-c) (by omega) (by omega) (by
          rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]; omega)
        obtain ⟨G⟩ := g
        simpa only [Nat.sub_add_cancel (by omega : d ≤ t),Nat.sub_add_cancel ai,
          Nat.sub_add_cancel bj,Nat.sub_add_cancel cl] using p.grow G (by omega) (by omega)
      by_cases quint : 2 ≤ l
      · exact extend 5 0 0 2 growth5 (by decide) (by decide) (by omega) (by omega) quint rfl
      by_cases square : 3 ≤ j
      · exact extend 6 0 3 0 growth4 (by decide) (by decide) (by omega) square (by omega) rfl
      by_cases tri : 4 ≤ i
      · exact extend 6 4 0 0 growth3 (by decide) (by decide) tri (by omega) (by omega) rfl
      exact extend 6 1 1 1 growthMixed (by decide) (by decide) (by omega) (by omega) (by omega) rfl
  obtain ⟨p⟩ := solve n x y z kn le_rfl weight
  have len := p.length
  have h := p.mark.finish_block (by omega)
  simpa only [full (short (by omega : 7 ≤ n)),show jumps 3=S by decide,p.sizes,len] using h

end TwoHams.JGraph.Width3
end

/- JGraphNear -/
section
namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}

theorem strip_middle {w k gap : ℕ} (hs : Short n S)
    (tile : ∀ t x y z, k+gap ≤ t → 3*x+4*y+5*z+k=w*t →
      ∃ b i j l, 0 < b ∧ b ≤ gap ∧ i ≤ x ∧ j ≤ y ∧ l ≤ z ∧
        3*i+4*j+5*l=w*b ∧ Pack n S o b (parts i j l))
    (near : ∀ t x y z, k≤t → t<k+gap → 3*x+4*y+5*z+k=w*t →
      Pack n S o t (parts x y z + {k}))
    (t x y z : ℕ) (kt : k≤t) (eq : 3*x+4*y+5*z+k=w*t) :
    Pack n S o t (parts x y z + {k}) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases h : t<k+gap
    · exact near t x y z kt h eq
    obtain ⟨b,i,j,l,pos,small,hx,hy,hz,weight,packed⟩ := tile t x y z (by omega) eq
    have bg : b ≤ t := by omega
    have rest := ih (t-b) (by omega) (x-i) (y-j) (z-l) (by omega) (by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
      omega)
    have both := rest.add packed hs
    rw [Nat.sub_add_cancel bg,add_right_comm,←parts_add,Nat.sub_add_cancel hx,
      Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] at both
    exact both

theorem Width3.of_near {n k : ℕ} [NeZero n] (hn : 15 ≤ n) (hk : 6≤k)
    (near : ∀ t x y z, k≤t → t<k+5 → 3*x+4*y+5*z+k=3*t →
      Pack n Width3.S Width3.o t (parts x y z + {k}))
    (kn : k≤n) (x y z : ℕ) (eq : 3*x+4*y+5*z+k=3*n) :
    Realizes (Circulant n (jumps 3)) (parts x y z + {k}) := by
  have hs : Short n Width3.S := by
    intro d hd
    simp only [Width3.S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  rw [show jumps 3 = Width3.S by decide]
  apply Pack.finish (o := Width3.o) (hs := hs)
  apply strip_middle (o := Width3.o) (gap := 5) hs _ near n x y z kn eq
  · intro t x y z far sum
    by_cases hx : 1 ≤ x
    · exact ⟨1,1,0,0,by decide,by decide,hx,by omega,by omega,rfl,Width3.pack345 (by omega) _ _ _ _ rfl⟩
    by_cases hy : 3 ≤ y
    · exact ⟨4,0,3,0,by decide,by decide,by omega,hy,by omega,rfl,Width3.pack345 (by omega) _ _ _ _ rfl⟩
    by_cases hz : 3 ≤ z
    · exact ⟨5,0,0,3,by decide,by decide,by omega,by omega,hz,rfl,Width3.pack345 (by omega) _ _ _ _ rfl⟩
    exact ⟨3,0,1,1,by decide,by decide,by omega,by omega,by omega,rfl,Width3.pack345 (by omega) _ _ _ _ rfl⟩

end TwoHams.JGraph
end

/- JGraphShift -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

theorem pack_from_origin {n t : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ} {m : Multiset ℕ}
    (hs : Short n S) (h : t ≤ n → Realizes (block n S o 0 t) m) : Pack n S o t m := by
  intro a room
  let f := (Equiv.addLeft (a:Fin n)).toEmbedding
  have shift (i d) : f.sym2Map (cell n o i d)=cell n o (a+i) d := by
    change s((a:Fin n)+((i+o d:ℕ):Fin n),(a:Fin n)+(((i+o d:ℕ):Fin n)+(d:Fin n)))=_
    simp only [cell,stepEdge,Nat.cast_add,add_assoc]
  have eq : (block n S o 0 t).map f = block n S o a t := by
    apply edgeSet_inj.mp
    ext e
    rw [edgeSet_map,Set.mem_image,mem_block hs]
    simp only [mem_block hs,Nat.zero_le,true_and,Nat.zero_add]
    constructor
    · rintro ⟨_,⟨i,d,hi,hd,rfl⟩,rfl⟩
      exact ⟨a+i,d,by omega,by omega,hd,shift i d⟩
    · rintro ⟨i,d,lo,hi,hd,rfl⟩
      refine ⟨_,⟨i-a,d,by omega,hd,rfl⟩,?_⟩
      rw [shift,show a+(i-a)=i by omega]
  exact eq ▸ realizes_map f (h (by omega))

end TwoHams.JGraph
end

/- JGraph3Caps -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 10000 in
private def arms3_1 := (makeArms (3 : Fin 6) 0 2 2 [] []
  [[0,1,4,2],[1,2,5,3]]).get (by decide)

set_option maxRecDepth 10000 in
private theorem cap3_1 : Nonempty (Bridge 3 1 0 2 0) := by
  let q := certify (t := 3) arms3_1 (by decide) (by decide +kernel)
  exact ⟨⟨3,2,q,by decide,by decide,by decide,by decide,by
    change ∀ v : Fin 6, v ∈ [3,0] → v ∈ ([] : List (Fin 6)) → False
    decide⟩⟩

set_option maxRecDepth 10000 in
private def arms4_3 := (makeArms (4 : Fin 7) 0 2 2 [6,3] []
  [[0,1,3,5,2],[1,2,3,4]]).get (by decide)

set_option maxRecDepth 10000 in
private theorem cap4_3 : Nonempty (Bridge 4 3 0 1 1) := by
  let q := certify (t := 4) arms4_3 (by decide) (by decide +kernel)
  exact ⟨⟨4,2,q,by decide,by decide,by decide,by decide,by
    change ∀ v : Fin 7, v ∈ [4,6,3,0] → v ∈ ([] : List (Fin 7)) → False
    decide⟩⟩

set_option maxRecDepth 10000 in
private def arms4_2 := (makeArms (4 : Fin 7) 0 2 2 [3] []
  [[0,1,3,5,2],[1,2,3,6,4]]).get (by decide)

set_option maxRecDepth 10000 in
private theorem cap4_2 : Nonempty (Bridge 4 2 0 0 2) := by
  let q := certify (t := 4) arms4_2 (by decide) (by decide +kernel)
  exact ⟨⟨4,2,q,by decide,by decide,by decide,by decide,by
    change ∀ v : Fin 7, v ∈ [4,3,0] → v ∈ ([] : List (Fin 7)) → False
    decide⟩⟩

set_option maxRecDepth 10000 in
private def arms6_3 := (makeArms (5 : Fin 9) 0 2 2 [6,3] []
  [[0,1,4,3,2],[1,2,4,5,3],[4,6,8,5,7]]).get (by decide)

set_option maxRecDepth 10000 in
private theorem cap6_3 : Nonempty (Bridge 6 3 0 0 3) := by
  let q := certify (t := 6) arms6_3 (by decide) (by decide +kernel)
  exact ⟨⟨5,2,q,by decide,by decide,by decide,by decide,by
    change ∀ v : Fin 9, v ∈ [5,6,3,0] → v ∈ ([] : List (Fin 9)) → False
    decide⟩⟩

set_option maxRecDepth 10000 in
private def arms7_6 := (makeArms (4 : Fin 10) 0 2 2 [6,9,7,5,3] []
  [[0,1,4,3,2],[1,2,5,6,3],[4,5,8,6,7]]).get (by decide)

set_option maxRecDepth 10000 in
private theorem cap7_6 : Nonempty (Bridge 7 6 0 0 3) := by
  let q := certify (t := 7) arms7_6 (by decide) (by decide +kernel)
  exact ⟨⟨4,2,q,by decide,by decide,by decide,by decide,by
    change ∀ v : Fin 10, v ∈ [4,6,9,7,5,3,0] → v ∈ ([] : List (Fin 10)) → False
    decide⟩⟩

set_option maxRecDepth 10000 in
private def arms8_4 := (makeArms (5 : Fin 11) 0 2 2 [7,6,3] []
  [[0,1,3,4,2],[1,2,3,5,4],[4,6,5,8,7],[6,8,10,7,9]]).get (by decide)

set_option maxRecDepth 10000 in
private theorem cap8_4 : Nonempty (Bridge 8 4 0 0 4) := by
  let q := certify (t := 8) arms8_4 (by decide) (by decide +kernel)
  exact ⟨⟨5,2,q,by decide,by decide,by decide,by decide,by
    change ∀ v : Fin 11, v ∈ [5,7,6,3,0] → v ∈ ([] : List (Fin 11)) → False
    decide⟩⟩

set_option maxRecDepth 10000 in
private theorem sh {n : ℕ} (hn : 19 ≤ n) : Short n S := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

set_option maxRecDepth 10000 in
private theorem capped {n t k x y z d gain i j l : ℕ} [NeZero n] (hn : 19 ≤ n)
    (cap : Nonempty (Bridge d gain i j l))
    (base : 11 ≤ t-d) (fit : d ≤ t) (hx : i ≤ x) (hy : j ≤ y) (hz : l ≤ z)
    (wt : 3*(x-i)+4*(y-j)+5*(z-l)=2*(t-d)) (len : t-d+gain=k) :
    Pack n S o t (parts x y z+{k}) := by
  apply pack_from_origin (sh hn)
  intro room
  obtain ⟨p⟩ := star_all hn (t-d) (x-i) (y-j) (z-l) base (by omega) wt
  obtain ⟨g⟩ := cap
  obtain ⟨R,sz,length,_⟩ := p.attach g (by omega) (by omega)
  have enough : 1 < R.piece.path.length := by omega
  simpa only [sz,length,len,add_zero,Nat.sub_add_cancel fit,Nat.sub_add_cancel hx,
    Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] using R.finish_block enough

set_option maxRecDepth 10000 in
private theorem near_large {n k : ℕ} [NeZero n] (hn : 19 ≤ n) (hk : 17 ≤ k)
    (t x y z : ℕ) (low : k ≤ t) (hi : t<k+5) (sum : 3*x+4*y+5*z+k=3*t) :
    Pack n S o t (parts x y z+{k}) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases full : t=k
    · subst t
      apply pack_from_origin (sh hn)
      intro room
      obtain ⟨s⟩ := star_all hn k x y z (by omega) room (by omega)
      exact s.finish (by omega)
    have peel (b i j l : ℕ) (bg : 0<b) (left : k ≤ t-b) (small : b ≤ t)
        (hx : i ≤ x) (hy : j ≤ y) (hz : l ≤ z) (weight : 3*i+4*j+5*l=3*b) :
        Pack n S o t (parts x y z+{k}) := by
      have rest := ih (t-b) (by omega) (x-i) (y-j) (z-l) left (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]; omega)
      have res := rest.add (pack345 (by omega) b i j l weight) (sh hn)
      simpa only [Nat.sub_add_cancel small,add_right_comm (parts (x-i) (y-j) (z-l)) ({k}:Multiset ℕ),
        ←parts_add,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] using res
    by_cases tri : 1 ≤ x
    · exact peel 1 1 0 0 (by decide) (by omega) (by omega) tri (by omega) (by omega) rfl
    by_cases mixed : k+3 ≤ t ∧ 1 ≤ y ∧ 1 ≤ z
    · exact peel 3 0 1 1 (by decide) (by omega) (by omega) (by omega) mixed.2.1 mixed.2.2 rfl
    by_cases squares : k+4 ≤ t ∧ 3 ≤ y
    · exact peel 4 0 3 0 (by decide) (by omega) (by omega) (by omega) squares.2 (by omega) rfl
    by_cases four : k+4=t
    · apply capped hn cap8_4 <;> omega
    by_cases three : k+3=t
    · apply capped hn cap6_3 <;> omega
    by_cases two : k+2=t
    · by_cases enough : 2 ≤ y
      · apply capped hn cap3_1 <;> omega
      · apply capped hn cap4_2 <;> omega
    by_cases enough : 1 ≤ y
    · apply capped hn cap4_3 <;> omega
    · apply capped hn cap7_6 <;> omega

set_option maxRecDepth 10000 in
theorem large_middle {n : ℕ} [NeZero n] (hn : 19 ≤ n) (k x y z : ℕ)
    (hk : 17 ≤ k) (kn : k ≤ n) (total : 3*x+4*y+5*z+k=3*n) :
    Realizes (Circulant n (jumps 3)) (parts x y z+{k}) :=
  of_near (by omega) (by omega) (near_large hn hk) kn x y z total

end TwoHams.JGraph.Width3
end

/- JGraphMiddle -/
section
namespace TwoHams.JGraph

def ClosedTile.Fits (p : ClosedTile) (x y z : ℕ) :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z

instance (p : ClosedTile) (x y z : ℕ) : Decidable (p.Fits x y z) := by
  unfold ClosedTile.Fits; infer_instance

theorem choose_middle {w k X Y Z : ℕ} (B : List ClosedTile)
    (bounds : ∀ n x y z : ℕ, 3*x+4*y+5*z+k=w*n →
      (n<k+5 ∨ (x<w ∧ y<w ∧ z<w)) → x<X ∧ y<Y ∧ z<Z)
    (finite : ∀ i : Fin X, ∀ j : Fin Y, ∀ l : Fin Z,
      let s := 3*i.val+4*j.val+5*l.val+k
      w*k ≤ s → s%w=0 → ∃ p ∈ B, p.Fits i j l)
    (n x y z : ℕ) (kn : k≤n) (total : 3*x+4*y+5*z+k=w*n) :
    ∃ p ∈ B, p.Fits x y z := by
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_cases base : n<k+5 ∨ (x<w ∧ y<w ∧ z<w)
    · obtain ⟨hx,hy,hz⟩ := bounds n x y z total base
      exact finite ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ (by
        change w*k ≤ 3*x+4*y+5*z+k; rw [total]; exact Nat.mul_le_mul_left w kn)
        (by change (3*x+4*y+5*z+k)%w=0; simp [total])
    by_cases hx : w ≤ x
    · obtain ⟨p,hp,px,py,pz⟩ := ih (n-3) (by omega) (x-w) y z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 3]; omega)
      exact ⟨p,hp,by omega,py,pz⟩
    by_cases hy : w ≤ y
    · obtain ⟨p,hp,px,py,pz⟩ := ih (n-4) (by omega) x (y-w) z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 4]; omega)
      exact ⟨p,hp,px,by omega,pz⟩
    obtain ⟨p,hp,px,py,pz⟩ := ih (n-5) (by omega) x y (z-w) (by omega) (by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 5]; omega)
    exact ⟨p,hp,px,py,by omega⟩

end TwoHams.JGraph
end

/- JGraphWrap -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

private def rawBlock (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :
    SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ i ∈ Finset.range t, ∃ d ∈ S, s(x,y) = cell n o i d
  symm.symm x y h := by
    obtain ⟨ne,i,hi,d,hd,eq⟩ := h
    exact ⟨ne.symm,i,hi,d,hd,Sym2.eq_swap.trans eq⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def oriented {n : ℕ} [NeZero n] (o : ℕ → ℕ) (t : ℕ) (x y : Fin n) (d : ℕ) : Prop :=
  x + (d : Fin n) = y ∧ (x - (o d : Fin n)).val < t

private theorem oriented_iff {n : ℕ} [NeZero n] (o : ℕ → ℕ) (t : ℕ) (x y : Fin n) (d : ℕ) :
    oriented o t x y d ↔ ∃ i < t, ((i + o d : ℕ) : Fin n) = x ∧ x + (d : Fin n) = y := by
  constructor
  · rintro ⟨step,lt⟩
    exact ⟨_,lt,by simp,step⟩
  · rintro ⟨i,lt,rfl,step⟩
    refine ⟨step,?_⟩
    simp only [Nat.cast_add,add_sub_cancel_right,Fin.val_natCast]
    exact (Nat.mod_le _ _).trans_lt lt

private theorem adj_iff_oriented {n : ℕ} [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) (x y : Fin n) :
    (x ≠ y ∧ ∃ d ∈ S, oriented o t x y d ∨ oriented o t y x d) ↔
      (rawBlock n S o t).Adj x y := by
  constructor
  · rintro ⟨ne,d,hd,h⟩
    refine ⟨ne,?_⟩
    rcases h with h|h
    · obtain ⟨i,hi,e,s⟩ := (oriented_iff _ _ _ _ _).mp h
      exact ⟨i,Finset.mem_range.mpr hi,d,hd,Sym2.eq_iff.mpr (.inl ⟨e.symm,by rw [e,s]⟩)⟩
    · obtain ⟨i,hi,e,s⟩ := (oriented_iff _ _ _ _ _).mp h
      exact ⟨i,Finset.mem_range.mpr hi,d,hd,Sym2.eq_iff.mpr (.inr ⟨by rw [e,s],e.symm⟩)⟩
  · rintro ⟨ne,i,hi,d,hd,eq⟩
    refine ⟨ne,d,hd,?_⟩
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ((oriented_iff _ _ _ _ _).mpr ⟨i,Finset.mem_range.mp hi,a.symm,a ▸ b.symm⟩)
    · exact Or.inr ((oriented_iff _ _ _ _ _).mpr ⟨i,Finset.mem_range.mp hi,b.symm,b ▸ a.symm⟩)

local instance (o : ℕ → ℕ) (t : ℕ) {n : ℕ} [NeZero n] (x y : Fin n) (d : ℕ) :
    Decidable (oriented o t x y d) := by unfold oriented; infer_instance

local instance (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :
    DecidableRel (rawBlock n S o t).Adj :=
  fun x y => decidable_of_iff _ (adj_iff_oriented S o t x y)

private def blockKeys (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  ((Multiset.range t).bind fun i => S.val.map fun d => Fast.key (cell n o i d)).dedup

def ClosedTile.CheckedMod (p : ClosedTile) (extra : Multiset ℕ) (n : ℕ)
    [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  let G := rawBlock n S o p.cells
  let C := Table.cycles G (p.vertices n)
  (Fast.family (G:=G) C).map Fast.key = blockKeys n S o p.cells ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = parts p.x p.y p.z + extra

instance (p : ClosedTile) (extra : Multiset ℕ) (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.CheckedMod extra n S o) := by unfold ClosedTile.CheckedMod; infer_instance

theorem ClosedTile.packMod {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    {p : ClosedTile} {extra : Multiset ℕ} (hs : Short n S) (h : p.CheckedMod extra n S o) :
    Pack n S o p.cells (parts p.x p.y p.z + extra) := by
  intro a _
  let f : Fin n ↪ Fin n := (Equiv.addLeft (a : Fin n)).toEmbedding
  have shift (i d : ℕ) : f.sym2Map (cell n o i d) = cell n o (a+i) d := by
    change s((a:Fin n)+((i+o d:ℕ):Fin n), (a:Fin n)+(((i+o d:ℕ):Fin n)+(d:Fin n))) = _
    simp only [cell,stepEdge,Nat.cast_add,add_assoc]
  have edge (e) : e ∈ (rawBlock n S o p.cells).edgeSet ↔
      ∃ i < p.cells, ∃ d ∈ S, e = cell n o i d := by
    induction e using Sym2.ind with
    | h x y =>
      change (_ ∧ _) ↔ _
      simp only [Finset.mem_range]
      apply and_iff_right_of_imp
      rintro ⟨i,hi,d,hd,eq⟩
      have he := (circulant_edge_iff hs s(x,y)).mpr ⟨d,hd,_,eq⟩
      exact (Circulant n S).ne_of_adj he
  have eq : (rawBlock n S o p.cells).map f = block n S o a p.cells := by
    apply edgeSet_inj.mp
    ext e
    rw [edgeSet_map,Set.mem_image,mem_block hs]
    simp only [edge]
    constructor
    · rintro ⟨_,⟨i,hi,d,hd,rfl⟩,rfl⟩
      exact ⟨a+i,d,by omega,by omega,hd,shift i d⟩
    · rintro ⟨i,d,lo,hi,hd,rfl⟩
      refine ⟨_,⟨i-a,by omega,d,hd,rfl⟩,?_⟩
      rw [shift,show a+(i-a)=i by omega]
  apply eq ▸ realizes_map f (Table.realizes _ (p.vertices n) _ _ h.2)
  intro u v adj
  obtain ⟨_,i,hi,d,hd,e⟩ := adj
  have hit : Fast.key s(u,v) ∈ blockKeys n S o p.cells := by
    apply Multiset.mem_dedup.mpr
    apply Multiset.mem_bind.mpr
    exact ⟨i, Multiset.mem_range.mpr (Finset.mem_range.mp hi),Multiset.mem_map.mpr ⟨d,hd,congrArg Fast.key e.symm⟩⟩
  have cnt : (blockKeys n S o p.cells).count (Fast.key s(u,v)) = 1 := Multiset.count_eq_one_of_mem (Multiset.nodup_dedup _) hit
  rw [← h.1,Multiset.count_map_eq_count' _ _ Fast.key_inj] at cnt
  simpa only [Fast.count_family, Multiset.filter_coe, Multiset.coe_card] using cnt

end TwoHams.JGraph
end

/- JGraph3Middle -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def bases : ℕ → List ClosedTile
  | 6 => [
    ⟨3,1,0,0, [[0,1,4,2,5,3], [1,2,3]]⟩,
    ⟨5,0,1,1, [[0,1,4,5,2,3], [1,2,4,3], [3,6,4,7,5]]⟩,
    ⟨6,0,3,0, [[0,1,4,5,2,3], [1,2,4,3], [3,6,8,5], [4,7,5,6]]⟩,
    ⟨7,0,0,3, [[0,1,4,5,2,3], [1,2,4,6,3], [3,4,7,6,5], [5,8,6,9,7]]⟩]
  | 7 => [
    ⟨5,0,2,0, [[0,1,2,5,4,6,3], [1,4,2,3], [3,4,7,5]]⟩,
    ⟨5,1,0,1, [[0,1,2,5,4,6,3], [1,4,3], [2,3,5,7,4]]⟩,
    ⟨7,0,1,2, [[0,1,4,6,5,2,3], [1,2,4,3], [4,5,8,6,7], [3,6,9,7,5]]⟩,
    ⟨9,0,0,4, [[0,1,4,6,5,2,3], [1,2,4,5,3], [3,4,7,8,6], [5,8,9,6,7], [7,10,8,11,9]]⟩]
  | 8 => [
    ⟨7,0,2,1, [[0,1,4,7,6,5,2,3], [1,2,4,3], [5,8,6,9,7], [3,6,4,5]]⟩,
    ⟨7,1,0,2, [[0,1,4,7,6,5,2,3], [1,2,4,6,3], [3,4,5], [5,8,6,9,7]]⟩,
    ⟨7,3,1,0, [[0,1,4,2,5,7,6,3], [1,2,3], [3,4,5], [4,7,9,6], [5,6,8]]⟩,
    ⟨8,0,4,0, [[0,1,4,7,6,5,2,3], [1,2,4,3], [3,6,4,5], [6,9,7,8], [5,8,10,7]]⟩,
    ⟨9,0,1,3, [[0,1,4,6,7,5,2,3], [1,2,4,3], [4,5,6,8,7], [3,6,9,8,5], [7,10,8,11,9]]⟩,
    ⟨11,0,0,5, [[0,1,4,6,7,5,2,3], [1,2,4,5,3], [3,4,7,8,6], [5,6,9,10,8], [7,10,11,8,9], [9,12,10,13,11]]⟩]
  | 9 => [
    ⟨8,0,0,3, [[0,1,4,6,7,8,5,2,3], [1,2,4,5,3], [3,4,7,5,6], [6,9,7,10,8]]⟩,
    ⟨8,1,3,0, [[0,1,4,7,8,6,5,2,3], [1,2,4,3], [3,6,4,5], [6,7,9], [5,8,10,7]]⟩,
    ⟨8,2,1,1, [[0,1,4,2,5,8,7,6,3], [1,2,3], [3,4,5], [4,7,5,6], [6,9,7,10,8]]⟩,
    ⟨8,5,0,0, [[0,1,2,4,7,5,8,6,3], [2,3,5], [1,4,3], [4,5,6], [6,7,9], [7,8,10]]⟩,
    ⟨9,0,2,2, [[0,1,4,6,8,7,5,2,3], [1,2,4,3], [4,5,6,7], [3,6,9,8,5], [7,10,8,11,9]]⟩,
    ⟨10,0,4,1, [[0,1,4,6,8,7,5,2,3], [1,2,4,5,3], [3,4,7,6], [5,6,9,8], [7,10,12,9], [8,11,9,10]]⟩,
    ⟨11,0,6,0, [[0,1,4,7,6,8,5,2,3], [1,2,4,3], [3,6,4,5], [5,6,9,7], [7,8,9,10], [8,11,13,10], [9,12,10,11]]⟩]
  | 10 => [
    ⟨9,0,3,1, [[0,1,4,6,9,8,7,5,2,3], [1,2,4,3], [4,5,6,7], [3,6,8,5], [7,10,8,11,9]]⟩,
    ⟨9,1,1,2, [[0,1,4,2,5,7,8,9,6,3], [1,2,3], [3,4,7,6,5], [4,5,8,6], [7,10,8,11,9]]⟩,
    ⟨9,3,2,0, [[0,1,4,2,5,8,9,7,6,3], [1,2,3], [3,4,7,5], [4,5,6], [7,8,10], [6,9,11,8]]⟩,
    ⟨9,4,0,1, [[0,1,4,2,5,7,8,9,6,3], [1,2,3], [3,4,5], [4,7,6], [5,6,8], [7,10,8,11,9]]⟩,
    ⟨10,0,0,4, [[0,1,4,6,9,7,8,5,2,3], [1,2,4,5,3], [3,4,7,5,6], [6,7,10,9,8], [8,11,9,12,10]]⟩,
    ⟨10,0,5,0, [[0,1,4,6,9,8,7,5,2,3], [1,2,4,3], [3,6,8,5], [4,5,6,7], [7,10,12,9], [8,11,9,10]]⟩,
    ⟨11,0,2,3, [[0,1,4,6,9,7,8,5,2,3], [1,2,4,5,3], [3,4,7,5,6], [6,7,10,9,8], [8,11,13,10], [9,12,10,11]]⟩]
  | 11 => [
    ⟨8,0,2,1, [[0,1,2,5,8,10,7,9,6,4,3], [1,4,7,6,3], [2,3,5,4], [5,6,8,7]]⟩,
    ⟨8,1,0,2, [[0,1,4,2,5,8,10,7,9,6,3], [1,2,3], [3,4,6,7,5], [4,5,6,8,7]]⟩,
    ⟨8,3,1,0, [[0,1,4,2,5,8,10,7,9,6,3], [1,2,3], [3,4,5], [4,7,5,6], [6,7,8]]⟩,
    ⟨9,0,4,0, [[1,2,4,6,9,11,8,10,7,5,3], [0,1,4,3], [2,3,6,5], [4,5,8,7], [6,7,9,8]]⟩,
    ⟨10,0,1,3, [[2,3,6,4,7,10,12,9,11,8,5], [0,1,2,4,3], [1,4,5,3], [5,6,9,8,7], [6,7,9,10,8]]⟩,
    ⟨12,0,0,5, [[4,5,8,6,9,12,14,11,13,10,7], [0,1,2,4,3], [1,4,6,5,3], [2,3,6,7,5], [7,8,10,11,9], [8,9,10,12,11]]⟩]
  | 12 => [
    ⟨9,0,0,3, [[0,1,2,4,6,9,11,8,10,7,5,3], [1,4,5,2,3], [3,4,7,8,6], [5,6,7,9,8]]⟩,
    ⟨9,1,3,0, [[0,1,4,7,10,8,11,9,6,5,2,3], [1,2,4,3], [3,6,4,5], [5,8,6,7], [7,8,9]]⟩,
    ⟨9,2,1,1, [[0,1,4,7,10,8,11,9,6,5,2,3], [1,2,4,5,3], [3,4,6], [5,8,6,7], [7,8,9]]⟩,
    ⟨9,5,0,0, [[0,1,2,4,5,7,10,8,11,9,6,3], [2,3,5], [1,4,3], [5,6,8], [4,7,6], [7,8,9]]⟩,
    ⟨10,0,2,2, [[1,2,5,8,11,9,12,10,7,4,6,3], [0,1,4,3], [2,3,5,4], [5,6,8,9,7], [6,7,8,10,9]]⟩,
    ⟨11,0,4,1, [[2,3,6,8,11,13,10,12,9,7,5,4], [0,1,4,3], [1,2,5,3], [4,7,8,5,6], [6,7,10,9], [8,9,11,10]]⟩,
    ⟨12,0,6,0, [[3,4,7,5,8,10,13,11,14,12,9,6], [0,1,2,3], [1,4,5,3], [2,5,6,4], [6,7,9,8], [7,8,11,10], [9,10,12,11]]⟩]
  | 13 => [
    ⟨10,0,3,1, [[0,1,4,6,8,11,9,12,10,7,5,2,3], [1,2,4,5,3], [3,4,7,6], [5,6,9,8], [7,8,10,9]]⟩,
    ⟨10,1,1,2, [[0,1,2,5,8,11,9,12,10,7,4,6,3], [1,4,2,3], [3,4,5], [5,6,8,9,7], [6,7,8,10,9]]⟩,
    ⟨10,3,2,0, [[0,1,2,5,8,11,9,12,10,7,4,6,3], [1,4,2,3], [3,4,5], [5,6,7], [6,9,7,8], [8,9,10]]⟩,
    ⟨10,4,0,1, [[0,1,2,4,7,10,12,9,11,8,5,6,3], [1,4,3], [2,3,5], [4,5,7,9,6], [6,7,8], [8,9,10]]⟩,
    ⟨11,0,0,4, [[1,2,4,7,5,8,11,13,10,12,9,6,3], [0,1,4,5,3], [2,3,4,6,5], [6,7,9,10,8], [7,8,9,11,10]]⟩,
    ⟨11,0,5,0, [[1,4,2,5,7,9,12,10,13,11,8,6,3], [0,1,2,3], [3,4,6,5], [4,5,8,7], [6,7,10,9], [8,9,11,10]]⟩,
    ⟨12,0,2,3, [[2,3,5,8,6,9,12,14,11,13,10,7,4], [1,2,5,6,3], [0,1,4,3], [4,5,7,6], [7,8,10,11,9], [8,9,10,12,11]]⟩]
  | 14 => [
    ⟨12,0,3,2, [[1,2,4,7,10,13,11,14,12,9,6,8,5,3], [0,1,4,3], [2,3,6,5], [4,5,7,6], [7,8,10,11,9], [8,9,10,12,11]]⟩,
    ⟨12,1,1,3, [[1,4,7,10,13,11,14,12,9,6,8,5,2,3], [0,1,2,4,3], [3,6,4,5], [5,6,7], [7,8,10,11,9], [8,9,10,12,11]]⟩,
    ⟨12,2,4,0, [[1,2,3,6,5,8,9,12,14,11,13,10,7,4], [0,1,3], [2,5,3,4], [4,5,7,6], [7,8,10,9], [6,9,11,8], [10,11,12]]⟩,
    ⟨12,3,2,1, [[1,4,7,10,13,11,14,12,9,6,8,5,2,3], [0,1,2,4,3], [3,6,4,5], [5,6,7], [7,8,9], [8,11,9,10], [10,11,12]]⟩,
    ⟨12,4,0,2, [[1,2,3,5,8,6,9,12,14,11,13,10,7,4], [0,1,3], [3,4,6], [2,5,4], [5,6,7], [7,8,11,10,9], [8,9,11,12,10]]⟩,
    ⟨12,6,1,0, [[1,2,3,5,8,6,9,12,14,11,13,10,7,4], [0,1,3], [2,5,4], [3,4,6], [5,6,7], [7,8,10,9], [8,9,11], [10,11,12]]⟩,
    ⟨13,0,0,5, [[2,3,6,8,10,13,15,12,14,11,9,7,4,5], [0,1,2,4,3], [1,4,6,5,3], [5,8,9,6,7], [7,8,11,12,10], [9,10,11,13,12]]⟩,
    ⟨13,0,5,1, [[2,5,8,10,13,15,12,14,11,9,7,6,3,4], [1,4,5,3], [0,1,2,3], [6,9,10,7,8], [4,7,5,6], [8,9,12,11], [10,11,13,12]]⟩,
    ⟨14,0,2,4, [[3,4,5,7,10,8,11,14,16,13,15,12,9,6], [0,1,4,2,3], [1,2,5,3], [4,7,8,5,6], [6,7,9,8], [9,10,12,13,11], [10,11,12,14,13]]⟩,
    ⟨14,0,7,0, [[3,4,7,5,8,10,12,15,13,16,14,11,9,6], [0,1,2,3], [1,4,5,3], [2,5,6,4], [6,7,9,8], [7,8,11,10], [9,10,13,12], [11,12,14,13]]⟩]
  | 15 => [
    ⟨12,0,4,1, [[0,1,4,7,9,12,14,11,13,10,8,6,5,2,3], [1,2,4,3], [5,8,9,6,7], [3,6,4,5], [7,8,11,10], [9,10,12,11]]⟩,
    ⟨12,1,2,2, [[0,1,4,7,10,13,11,14,12,9,6,8,5,2,3], [1,2,4,3], [3,6,7,5], [4,5,6], [7,8,10,11,9], [8,9,10,12,11]]⟩,
    ⟨12,2,0,3, [[0,1,4,7,10,13,11,14,12,9,6,8,5,2,3], [1,2,4,5,3], [3,4,6], [5,6,7], [7,8,10,11,9], [8,9,10,12,11]]⟩,
    ⟨12,3,3,0, [[0,1,4,7,10,13,11,14,12,9,6,8,5,2,3], [1,2,4,3], [3,6,4,5], [5,6,7], [7,8,9], [8,11,9,10], [10,11,12]]⟩,
    ⟨12,4,1,1, [[0,1,4,7,10,13,11,14,12,9,6,8,5,2,3], [1,2,4,5,3], [3,4,6], [5,6,7], [7,8,9], [8,11,9,10], [10,11,12]]⟩,
    ⟨12,7,0,0, [[0,1,2,4,5,7,8,10,13,11,14,12,9,6,3], [1,4,3], [2,3,5], [4,7,6], [5,6,8], [8,9,11], [7,10,9], [10,11,12]]⟩,
    ⟨13,0,1,4, [[1,2,5,8,11,14,12,15,13,10,7,9,6,4,3], [0,1,4,2,3], [3,6,8,7,5], [4,5,6,7], [8,9,11,12,10], [9,10,11,13,12]]⟩,
    ⟨13,0,6,0, [[1,2,5,8,10,13,15,12,14,11,9,7,4,6,3], [0,1,4,3], [2,3,5,4], [5,6,8,7], [6,7,10,9], [8,9,12,11], [10,11,13,12]]⟩,
    ⟨14,0,3,3, [[2,3,6,9,12,15,13,16,14,11,8,10,7,5,4], [0,1,4,3], [1,2,5,3], [4,7,8,5,6], [6,7,9,8], [9,10,12,13,11], [10,11,12,14,13]]⟩,
    ⟨15,0,0,6, [[3,6,4,7,10,13,16,14,17,15,12,9,11,8,5], [1,4,5,2,3], [0,1,2,4,3], [5,6,8,9,7], [6,7,8,10,9], [10,11,13,14,12], [11,12,13,15,14]]⟩]
  | 16 => [
    ⟨13,0,2,3, [[0,1,2,5,8,11,14,12,15,13,10,7,9,6,4,3], [1,4,2,3], [3,6,8,7,5], [4,5,6,7], [8,9,11,12,10], [9,10,11,13,12]]⟩,
    ⟨13,1,0,4, [[0,1,2,5,8,11,14,12,15,13,10,7,9,6,4,3], [2,3,5,7,4], [1,4,5,6,3], [6,7,8], [8,9,11,12,10], [9,10,11,13,12]]⟩,
    ⟨13,1,5,0, [[0,1,2,5,8,11,14,12,15,13,10,9,6,7,4,3], [2,3,5,4], [1,4,6,3], [5,6,8,7], [8,9,11,10], [7,10,12,9], [11,12,13]]⟩,
    ⟨13,2,3,1, [[0,1,2,5,8,11,14,12,15,13,10,9,7,4,6,3], [1,4,2,3], [3,4,5], [5,6,8,10,7], [6,7,8,9], [9,12,13,11], [10,11,12]]⟩,
    ⟨13,3,1,2, [[0,1,2,5,8,11,14,12,15,13,10,9,7,4,6,3], [1,4,2,3], [3,4,5], [5,6,7], [6,9,11,10,8], [7,8,9,12,10], [11,12,13]]⟩,
    ⟨13,5,2,0, [[0,1,2,5,8,11,14,12,15,13,10,9,7,4,6,3], [1,4,2,3], [3,4,5], [5,6,7], [6,9,8], [7,8,10], [9,12,10,11], [11,12,13]]⟩,
    ⟨13,6,0,1, [[0,1,4,2,5,7,10,13,15,12,14,11,8,9,6,3], [1,2,3], [3,4,5], [5,6,8], [4,7,6], [7,8,10,12,9], [9,10,11], [11,12,13]]⟩,
    ⟨14,0,4,2, [[1,4,2,5,7,10,8,11,14,16,13,15,12,9,6,3], [0,1,2,3], [3,4,6,5], [4,5,8,7], [6,7,9,8], [9,10,12,13,11], [10,11,12,14,13]]⟩,
    ⟨15,0,1,5, [[2,3,5,6,8,11,9,12,15,17,14,16,13,10,7,4], [1,2,5,4,3], [0,1,4,6,3], [6,7,8,10,9], [5,8,9,7], [10,11,13,14,12], [11,12,13,15,14]]⟩,
    ⟨15,0,6,1, [[2,5,8,10,12,15,17,14,16,13,11,9,7,6,3,4], [1,4,5,3], [0,1,2,3], [6,9,12,11,8], [4,7,5,6], [7,8,9,10], [10,11,14,13], [12,13,15,14]]⟩,
    ⟨16,0,8,0, [[3,4,7,5,8,10,12,14,17,15,18,16,13,11,9,6], [0,1,2,3], [1,4,5,3], [2,5,6,4], [6,7,9,8], [7,8,11,10], [9,10,13,12], [11,12,15,14], [13,14,16,15]]⟩,
    ⟨17,0,0,7, [[4,5,8,6,9,12,15,18,16,19,17,14,11,13,10,7], [0,1,2,4,3], [1,4,6,5,3], [2,3,6,7,5], [7,8,10,11,9], [8,9,10,12,11], [12,13,15,16,14], [13,14,15,17,16]]⟩]
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def windowBound : ℕ → ℕ
  | 6 => 10
  | 7 => 12
  | 8 => 14
  | 9 => 14
  | 10 => 14
  | 11 => 15
  | 12 => 15
  | 13 => 15
  | 14 => 17
  | 15 => 18
  | 16 => 20
  | _ => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem middleChecked (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 16) :
    ∀ p ∈ bases k, p.CheckedWith {k} 3 2 S o := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem selectRow (k n x y z : ℕ) (lo : 6 ≤ k) (hi : k ≤ 16)
    (kn : k ≤ n) (total : 3*x+4*y+5*z+k=3*n) : ∃ p ∈ bases k, p.Fits x y z := by
  apply choose_middle (X := 15) (Y := 12) (Z := 9) (bases k) _ _ n x y z kn total
  · intro n x y z eq small
    omega
  · interval_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem wrap15 (k : ℕ) (lo : 6≤k) (hi : k≤16) (kn : k≤15) :
    ∀ q ∈ bases k, 15 < q.cells+2+1 → q.cells ≤ 15 → q.CheckedMod {k} 15 S o := by
  interval_cases k <;> first | omega | decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem wrap16 (k : ℕ) (lo : 6≤k) (hi : k≤16) (kn : k≤16) :
    ∀ q ∈ bases k, 16 < q.cells+2+1 → q.cells ≤ 16 → q.CheckedMod {k} 16 S o := by
  interval_cases k <;> first | omega | decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem wrap17 (k : ℕ) (lo : 6≤k) (hi : k≤16) (kn : k≤17) :
    ∀ q ∈ bases k, 17 < q.cells+2+1 → q.cells ≤ 17 → q.CheckedMod {k} 17 S o := by
  interval_cases k <;> first | omega | decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem wrap18 (k : ℕ) (lo : 6≤k) (hi : k≤16) (kn : k≤18) :
    ∀ q ∈ bases k, 18 < q.cells+2+1 → q.cells ≤ 18 → q.CheckedMod {k} 18 S o := by
  interval_cases k <;> first | omega | decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem wrap19 (k : ℕ) (lo : 6≤k) (hi : k≤16) (kn : k≤19) :
    ∀ q ∈ bases k, 19 < q.cells+2+1 → q.cells ≤ 19 → q.CheckedMod {k} 19 S o := by
  interval_cases k <;> first | omega | decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem middle345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (k x y z : ℕ)
    (lo : 6≤k) (hi : k≤16) (kn : k≤n)
    (total : 3*x+4*y+5*z+k=3*n) : Realizes (Circulant n (jumps 3)) (parts x y z + {k}) := by
  rw [show jumps 3 = S by decide]
  obtain ⟨p,hp,hx,hy,hz⟩ := selectRow k n x y z lo hi kn total
  have fit : ∀ q ∈ bases k, q.cells+2+1 ≤ windowBound k := by
    interval_cases k <;> decide
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have cert := middleChecked k lo hi p hp
  by_cases room : p.cells+2+1 ≤ n
  · exact fill_middle hs (by decide) cert room hx hy hz total (pack345 (by omega))
  have bound : windowBound k ≤ 20 := by interval_cases k <;> decide
  have lim := fit p hp
  have upper : n < 20 := by omega
  have wt : 3*p.x+4*p.y+5*p.z+k=3*p.cells := by simpa using cert.2.2.2
  have lower : p.cells ≤ n := by omega
  have wrapped : p.CheckedMod {k} n S o := by
    interval_cases n
    · exact wrap15 k lo hi kn p hp (by omega) lower
    · exact wrap16 k lo hi kn p hp (by omega) lower
    · exact wrap17 k lo hi kn p hp (by omega) lower
    · exact wrap18 k lo hi kn p hp (by omega) lower
    · exact wrap19 k lo hi kn p hp (by omega) lower
  exact fill_available hs cert lower (ClosedTile.packMod hs wrapped)
    hx hy hz total (pack345 (by omega))

end TwoHams.JGraph.Width3
end

/- EvenMiddle18 -/
section
open SimpleGraph
namespace TwoHams.Cert18

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
local instance (S : Finset ℕ) : DecidableRel (Circulant 18 S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_0_3_5 : List (List (Fin 18)) := [[6,7,8,9],[1,4,5,3],[10,7,5,8],[3,4,6,5,2],[0,17,15,14,16],[12,14,11,10,13],[11,13,15,12,9],[1,0,2,17,16],[9,10,12,11,8,6,3,0,15,16,13,14,17,1,2,4,7]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_0_3_5 : Realizes (Circulant 18 (jumps 3)) (parts 0 3 5+{17}) := by
  apply Table.realizes _ rows_k17_0_3_5
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_0_8_1 : List (List (Fin 18)) := [[16,14,15,17],[10,9,6,8],[12,10,13,11],[7,8,11,9],[4,3,2,5],[4,6,5,7],[13,15,12,14],[17,0,1,2],[15,16,1,3,0],[0,16,13,12,9,8,5,3,6,7,10,11,14,17,1,4,2]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_0_8_1 : Realizes (Circulant 18 (jumps 3)) (parts 0 8 1+{17}) := by
  apply Table.realizes _ rows_k17_0_8_1
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_1_1_6 : List (List (Fin 18)) := [[15,16,0],[5,6,9,7],[2,5,3,1,0],[12,13,10,8,11],[9,12,14,11,10],[1,17,2,3,4],[6,8,5,4,7],[13,15,14,17,16],[10,7,8,9,11,13,14,16,1,2,4,6,3,0,17,15,12]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_1_1_6 : Realizes (Circulant 18 (jumps 3)) (parts 1 1 6+{17}) := by
  apply Table.realizes _ rows_k17_1_1_6
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_1_6_2 : List (List (Fin 18)) := [[4,6,3],[13,14,12,15],[17,15,16,0],[14,16,13,11],[7,9,8,10],[2,1,4,5],[8,6,5,7],[3,2,17,1,0],[11,9,12,13,10],[1,16,17,14,15,0,2,4,7,6,9,10,12,11,8,5,3]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_1_6_2 : Realizes (Circulant 18 (jumps 3)) (parts 1 6 2+{17}) := by
  apply Table.realizes _ rows_k17_1_6_2
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_2_4_3 : List (List (Fin 18)) := [[16,14,15],[12,9,11],[0,16,1,2],[14,11,10,13],[10,9,8,7],[5,4,7,6],[0,17,2,3,1],[14,12,13,15,17],[4,6,8,5,3],[4,2,5,7,9,6,3,0,15,12,10,8,11,13,16,17,1]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_2_4_3 : Realizes (Circulant 18 (jumps 3)) (parts 2 4 3+{17}) := by
  apply Table.realizes _ rows_k17_2_4_3
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_3_2_4 : List (List (Fin 18)) := [[0,17,2],[11,9,10],[5,3,6],[10,8,9,7],[1,4,2,3],[12,11,14,15,13],[17,1,0,15,16],[14,12,10,13,16],[5,4,6,8,7],[13,11,8,5,2,1,16,0,3,4,7,6,9,12,15,17,14]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_3_2_4 : Realizes (Circulant 18 (jumps 3)) (parts 3 2 4+{17}) := by
  apply Table.realizes _ rows_k17_3_2_4
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_3_7_0 : List (List (Fin 18)) := [[0,16,15],[10,13,11],[9,12,11],[8,10,7,5],[4,2,17,1],[13,12,14,15],[6,3,5,4],[2,0,1,3],[17,14,13,16],[9,7,8,6],[1,2,5,6,7,4,3,0,17,15,12,10,9,8,11,14,16]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_3_7_0 : Realizes (Circulant 18 (jumps 3)) (parts 3 7 0+{17}) := by
  apply Table.realizes _ rows_k17_3_7_0
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_4_0_5 : List (List (Fin 18)) := [[9,11,12],[8,7,10],[6,7,4],[10,13,11],[3,5,8,9,6],[2,17,1,0,3],[14,17,16,15,13],[2,5,4,3,1],[16,0,15,12,14],[13,16,1,4,2,0,17,15,14,11,8,6,5,7,9,10,12]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_4_0_5 : Realizes (Circulant 18 (jumps 3)) (parts 4 0 5+{17}) := by
  apply Table.realizes _ rows_k17_4_0_5
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_4_5_1 : List (List (Fin 18)) := [[3,2,1],[15,13,12],[14,11,13],[14,17,16],[7,8,9,10],[5,3,4,6],[9,12,10,11],[15,16,1,0],[5,8,6,7],[17,1,4,2,0],[11,8,10,13,16,0,3,6,9,7,4,5,2,17,15,14,12]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_4_5_1 : Realizes (Circulant 18 (jumps 3)) (parts 4 5 1+{17}) := by
  apply Table.realizes _ rows_k17_4_5_1
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_5_3_2 : List (List (Fin 18)) := [[11,10,9],[14,12,13],[2,1,3],[5,8,7],[0,2,17],[16,17,15,14],[3,4,5,6],[10,8,11,12],[0,15,13,16,1],[9,8,6,4,7],[3,5,2,4,1,17,14,11,13,10,7,6,9,12,15,16,0]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_5_3_2 : Realizes (Circulant 18 (jumps 3)) (parts 5 3 2+{17}) := by
  apply Table.realizes _ rows_k17_5_3_2
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_6_1_3 : List (List (Fin 18)) := [[3,4,6],[5,6,8],[15,16,14],[13,12,15],[5,4,7],[11,13,14],[9,10,11,8],[2,0,16,17,1],[17,2,3,1,0],[8,7,9,12,10],[12,14,17,15,0,3,5,2,4,1,16,13,10,7,6,9,11]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_6_1_3 : Realizes (Circulant 18 (jumps 3)) (parts 6 1 3+{17}) := by
  apply Table.realizes _ rows_k17_6_1_3
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_7_4_0 : List (List (Fin 18)) := [[16,15,13],[16,17,1],[0,1,2],[14,13,12],[9,12,11],[9,8,10],[5,6,8],[4,2,3,5],[3,6,7,4],[10,7,8,11],[17,14,15,0],[2,17,15,12,10,13,11,14,16,0,3,1,4,6,9,7,5]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_7_4_0 : Realizes (Circulant 18 (jumps 3)) (parts 7 4 0+{17}) := by
  apply Table.realizes _ rows_k17_7_4_0
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_8_2_1 : List (List (Fin 18)) := [[6,8,7],[15,13,16],[15,12,14],[3,2,1],[17,15,0],[16,14,17],[5,6,3],[4,7,5],[1,4,2,0],[10,9,12,11],[11,9,8,10,13],[13,14,11,8,5,2,17,1,16,0,3,4,6,9,7,10,12]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_8_2_1 : Realizes (Circulant 18 (jumps 3)) (parts 8 2 1+{17}) := by
  apply Table.realizes _ rows_k17_8_2_1
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_9_0_2 : List (List (Fin 18)) := [[8,9,7],[5,4,2],[6,4,3],[17,15,0],[10,9,11],[2,1,3],[14,12,11],[12,13,10],[13,16,15],[14,17,1,0,16],[8,10,7,5,6],[16,17,2,0,3,5,8,11,13,14,15,12,9,6,7,4,1]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_9_0_2 : Realizes (Circulant 18 (jumps 3)) (parts 9 0 2+{17}) := by
  apply Table.realizes _ rows_k17_9_0_2
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
private def rows_k17_11_1_0 : List (List (Fin 18)) := [[9,11,10],[0,1,16],[0,2,17],[7,8,9],[15,13,16],[11,12,14],[17,15,14],[2,3,1],[10,13,12],[6,5,8],[6,3,4],[7,4,2,5],[1,17,16,14,13,11,8,10,7,6,9,12,15,0,3,5,4]]

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17_11_1_0 : Realizes (Circulant 18 (jumps 3)) (parts 11 1 0+{17}) := by
  apply Table.realizes _ rows_k17_11_1_0
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 0 in
theorem k17 (x y z : ℕ) (wt : 3*x+4*y+5*z+17=3*18) :
    Realizes (Circulant 18 (jumps 3)) (parts x y z+{17}) := by
  have finite : ∀ i : Fin 13, ∀ j : Fin 10, ∀ l : Fin 8,
      3*i.val+4*j.val+5*l.val+17=54 → (i.val=0 ∧ j.val=3 ∧ l.val=5) ∨ (i.val=0 ∧ j.val=8 ∧ l.val=1) ∨ (i.val=1 ∧ j.val=1 ∧ l.val=6) ∨ (i.val=1 ∧ j.val=6 ∧ l.val=2) ∨ (i.val=2 ∧ j.val=4 ∧ l.val=3) ∨ (i.val=3 ∧ j.val=2 ∧ l.val=4) ∨ (i.val=3 ∧ j.val=7 ∧ l.val=0) ∨ (i.val=4 ∧ j.val=0 ∧ l.val=5) ∨ (i.val=4 ∧ j.val=5 ∧ l.val=1) ∨ (i.val=5 ∧ j.val=3 ∧ l.val=2) ∨ (i.val=6 ∧ j.val=1 ∧ l.val=3) ∨ (i.val=7 ∧ j.val=4 ∧ l.val=0) ∨ (i.val=8 ∧ j.val=2 ∧ l.val=1) ∨ (i.val=9 ∧ j.val=0 ∧ l.val=2) ∨ (i.val=11 ∧ j.val=1 ∧ l.val=0) := by decide +kernel
  have h := finite ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ wt
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k17_0_3_5
  · exact k17_0_8_1
  · exact k17_1_1_6
  · exact k17_1_6_2
  · exact k17_2_4_3
  · exact k17_3_2_4
  · exact k17_3_7_0
  · exact k17_4_0_5
  · exact k17_4_5_1
  · exact k17_5_3_2
  · exact k17_6_1_3
  · exact k17_7_4_0
  · exact k17_8_2_1
  · exact k17_9_0_2
  · exact k17_11_1_0

end TwoHams.Cert18
end

/- EvenWidth3 -/
section
namespace TwoHams.JGraph.Width3

theorem small_any {n : ℕ} [NeZero n] (hn : 15 ≤ n) (x y z : ℕ)
    (E : Multiset ℕ) (card : E.card ≤ 1) (bounds : ∀ k∈E, 6 ≤ k ∧ k<n)
    (total : (smallList n x y z 0 E).sum=3*n) :
    Realizes (Circulant n (jumps 3)) (smallList n x y z 0 E) := by
  by_cases empty : E=0
  · subst E
    simpa [smallList,rep] using closed345 (by omega) x y z (by simpa [smallList,rep] using total)
  obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card=1 by
    have : E.card≠0 := fun h => empty (Multiset.card_eq_zero.mp h)
    omega)
  obtain ⟨kl,kn⟩ := bounds k (by simp)
  have weight : 3*x+4*y+5*z+k=3*n := by simpa [smallList,rep] using total
  simp only [smallList,rep,Multiset.replicate_zero,add_zero]
  by_cases hi : k ≤ 16
  · exact middle345 hn k x y z kl hi kn.le weight
  · by_cases large : 19 ≤ n
    · exact large_middle large k x y z (by omega) kn.le weight
    have hn' : n=18 := by omega
    have hk : k=17 := by omega
    subst n k
    exact Cert18.k17 x y z weight

end TwoHams.JGraph.Width3
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem proofH1 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1]
  intro n ev hn inst w x y z l E rfl width room room7 mode card bounds ok total
  obtain rfl : w=3 := by omega
  exact JGraph.Width3.small_any (by omega) x y z E card bounds total

end Asm1

namespace Asm2

/-! Even-order cycle decompositions. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams
abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- EvenHamilton16 -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private abbrev G := Circulant 16 (jumps 3)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
local instance : DecidableRel G.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ jumps 3 ∨ _ ∈ jumps 3)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private structure HamiltonRow16 where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  cycles : List (List (Fin 16))
  deriving DecidableEq

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def cases16 : List HamiltonRow16 := [
  ⟨0,0,3,4,[[0,3,1,15,12,14,11,9,7,6,4,2,5,8,10,13],[0,1,14,15],[7,8,9,10],[10,11,13,12],[0,2,15,13,14],[1,2,3,5,4],[3,4,7,5,6],[6,8,11,12,9]]⟩,
  ⟨0,0,8,0,[[0,15,12,9,11,10,13,14,1,3,4,7,8,6,5,2],[0,1,2,3],[0,13,11,14],[1,4,2,15],[3,5,4,6],[5,7,9,8],[6,7,10,9],[8,10,12,11],[12,13,15,14]]⟩,
  ⟨0,1,1,5,[[0,14,15,2,4,7,10,8,11,13,12,9,6,5,3,1],[5,7,8],[6,7,9,8],[0,2,1,4,3],[0,13,14,1,15],[2,3,6,4,5],[9,10,12,14,11],[10,11,12,15,13]]⟩,
  ⟨0,1,6,1,[[0,15,12,9,8,5,2,1,3,6,4,7,10,11,14,13],[5,6,7],[0,1,4,3],[0,2,15,14],[2,3,5,4],[6,8,7,9],[8,10,9,11],[10,12,11,13],[1,14,12,13,15]]⟩,
  ⟨0,2,4,2,[[0,14,15,2,4,7,10,8,11,13,12,9,6,5,3,1],[0,13,15],[5,7,8],[1,14,12,15],[6,7,9,8],[9,10,12,11],[10,11,14,13],[0,2,1,4,3],[2,3,6,4,5]]⟩,
  ⟨0,3,2,3,[[0,14,15,2,4,7,10,8,11,13,12,9,6,5,3,1],[0,2,3],[3,4,6],[5,7,8],[1,2,5,4],[6,7,9,8],[0,13,14,1,15],[9,10,12,14,11],[10,11,12,15,13]]⟩,
  ⟨0,4,0,4,[[0,3,1,15,12,14,11,9,7,6,4,2,5,8,10,13],[0,1,14],[0,2,15],[6,8,9],[13,14,15],[1,2,3,5,4],[3,4,7,5,6],[7,8,11,12,10],[9,10,11,13,12]]⟩,
  ⟨0,4,5,0,[[0,14,15,2,4,7,10,8,11,13,12,9,6,5,3,1],[0,2,3],[0,13,15],[3,4,6],[5,7,8],[1,2,5,4],[1,14,12,15],[6,7,9,8],[9,10,12,11],[10,11,14,13]]⟩,
  ⟨0,5,3,1,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[3,5,8,6],[4,6,5,7],[9,10,12,11],[0,2,3],[0,13,15],[1,2,4],[1,14,15],[7,8,9],[10,11,14,12,13]]⟩,
  ⟨0,6,1,2,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[9,10,12,11],[0,2,3],[0,13,15],[1,2,4],[1,14,15],[3,5,6],[5,7,8],[4,6,8,9,7],[10,11,14,12,13]]⟩,
  ⟨0,8,2,0,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[3,5,8,6],[4,6,5,7],[0,2,3],[0,13,15],[1,2,4],[1,14,15],[7,8,9],[9,10,11],[10,12,13],[11,12,14]]⟩,
  ⟨0,9,0,1,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[0,2,3],[0,13,15],[1,2,4],[1,14,15],[3,5,6],[5,7,8],[9,10,11],[10,12,13],[11,12,14],[4,6,8,9,7]]⟩,
  ⟨6,0,4,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[3,5,7,6],[8,9,11,10],[10,12,11,13],[0,2,3,1,15],[2,4,6,8,5],[1,4,7,9,12,14]]⟩,
  ⟨6,1,2,3,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[10,11,12],[0,13,15,14],[3,5,7,6],[0,2,3,1,15],[2,4,6,8,5],[8,9,11,13,10],[1,4,7,9,12,14]]⟩,
  ⟨6,2,0,4,[[0,14,15,2,4,7,10,8,11,13,12,9,6,5,3,1],[0,2,3],[7,8,9],[0,13,14,1,15],[3,4,5,7,6],[9,10,12,14,11],[10,11,12,15,13],[1,2,5,8,6,4]]⟩,
  ⟨6,2,5,0,[[0,14,15,2,4,7,10,8,11,13,12,9,6,5,3,1],[0,13,15],[5,7,8],[1,2,3,4],[1,14,12,15],[6,7,9,8],[9,10,12,11],[10,11,14,13],[0,2,5,4,6,3]]⟩,
  ⟨6,3,3,1,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[3,5,8,6],[4,6,5,7],[9,10,12,11],[0,2,3],[1,2,4],[7,8,9],[0,13,12,14,15],[1,14,11,10,13,15]]⟩,
  ⟨6,4,1,2,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[9,10,12,11],[0,2,3],[0,13,15],[1,2,4],[1,14,15],[3,5,7,8,6],[10,11,14,12,13],[4,6,5,8,9,7]]⟩,
  ⟨6,6,2,0,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[3,5,8,6],[4,6,5,7],[0,2,3],[0,13,15],[1,2,4],[1,14,15],[7,8,9],[10,11,12],[9,10,13,12,14,11]]⟩,
  ⟨6,7,0,1,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[0,2,3],[0,13,15],[1,2,4],[1,14,15],[3,5,6],[5,7,8],[10,11,12],[4,6,8,9,7],[9,10,13,12,14,11]]⟩,
  ⟨7,0,0,5,[[0,14,15,2,4,7,10,8,11,13,12,9,6,5,3,1],[0,2,1,4,3],[0,13,14,1,15],[4,5,7,8,6],[9,10,12,14,11],[10,11,12,15,13],[2,3,6,7,9,8,5]]⟩,
  ⟨7,0,5,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[2,4,7,5],[3,5,8,6],[8,9,11,10],[10,12,11,13],[0,2,3,1,15],[1,4,6,7,9,12,14]]⟩,
  ⟨7,1,3,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[3,5,7,6],[8,9,11,10],[10,12,11,13],[0,2,3,1,14],[2,4,6,8,5],[1,4,7,9,12,14,15]]⟩,
  ⟨7,2,1,3,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[10,11,12],[3,5,7,6],[0,2,3,1,14],[2,4,6,8,5],[8,9,11,13,10],[1,4,7,9,12,14,15]]⟩,
  ⟨7,3,4,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[1,3,6,4],[5,7,6,8],[8,9,11,10],[10,12,11,13],[0,2,4,7,9,12,14]]⟩,
  ⟨7,4,2,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[10,11,12],[1,3,6,4],[5,7,6,8],[8,9,11,13,10],[0,2,4,7,9,12,14]]⟩,
  ⟨7,5,0,2,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[0,2,3],[1,2,4],[3,5,6],[5,7,8],[9,10,11],[0,13,12,14,15],[4,6,8,9,7],[1,14,11,12,10,13,15]]⟩,
  ⟨7,7,1,0,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[2,3,6,4],[0,13,15],[1,14,15],[5,6,8],[7,8,9],[9,10,11],[10,12,13],[11,12,14],[0,2,1,4,7,5,3]]⟩,
  ⟨8,0,1,4,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[0,2,4,1,15],[2,3,6,7,5],[4,6,8,9,7],[9,11,13,10,12],[1,3,5,8,10,11,12,14]]⟩,
  ⟨8,0,6,0,[[0,2,4,6,5,8,7,10,11,9,12,15,13,14,1,3],[0,1,2,15],[0,13,12,14],[2,3,4,5],[3,5,7,6],[6,8,10,9],[10,12,11,13],[1,4,7,9,8,11,14,15]]⟩,
  ⟨8,1,4,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[2,4,7,5],[3,5,8,6],[8,9,11,10],[10,12,11,13],[0,2,3,1,14],[1,4,6,7,9,12,14,15]]⟩,
  ⟨8,2,2,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[1,3,2,4],[3,5,7,6],[4,6,8,9,7],[9,11,13,10,12],[0,2,5,8,10,11,12,14]]⟩,
  ⟨8,3,0,3,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[10,11,12],[1,3,5,2,4],[4,6,8,5,7],[8,9,11,13,10],[0,2,3,6,7,9,12,14]]⟩,
  ⟨8,4,3,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[10,11,13],[1,3,6,4],[5,7,6,8],[8,9,12,10],[0,2,4,7,9,11,12,14]]⟩,
  ⟨8,5,1,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[9,11,12],[10,11,13],[5,7,9,8],[1,3,6,7,4],[0,2,4,6,8,10,12,14]]⟩,
  ⟨8,8,0,0,[[0,3,5,7,6,9,11,8,10,12,13,15,14,1,4,2],[0,1,15],[0,13,14],[1,2,3],[3,4,6],[5,6,8],[7,8,9],[10,11,13],[11,12,14],[2,5,4,7,10,9,12,15]]⟩,
  ⟨9,0,2,3,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[3,5,7,6],[0,2,3,1,15],[2,4,6,8,5],[8,9,12,11,10],[1,4,7,9,11,13,10,12,14]]⟩,
  ⟨9,1,0,4,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[0,2,4,1,14],[2,3,6,7,5],[4,6,8,9,7],[9,11,13,10,12],[1,3,5,8,10,11,12,14,15]]⟩,
  ⟨9,1,5,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[2,3,5],[0,13,15,14],[1,3,6,4],[5,7,6,8],[8,9,11,10],[10,12,11,13],[0,2,4,7,9,12,14,1,15]]⟩,
  ⟨9,2,3,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[1,3,2,4],[3,5,7,6],[9,11,10,12],[4,6,8,9,7],[0,2,5,8,10,13,11,12,14]]⟩,
  ⟨9,3,1,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[5,7,9,8],[1,3,6,7,4],[9,11,13,10,12],[0,2,4,6,8,10,11,12,14]]⟩,
  ⟨9,5,2,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[9,11,12],[10,11,13],[1,3,6,4],[5,7,6,8],[0,2,4,7,9,8,10,12,14]]⟩,
  ⟨9,6,0,1,[[0,14,13,11,8,10,7,6,9,12,15,2,5,4,3,1],[0,13,15],[1,14,15],[5,7,8],[9,10,11],[10,12,13],[11,12,14],[0,2,4,6,3],[1,2,3,5,6,8,9,7,4]]⟩,
  ⟨10,0,3,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[1,3,2,4],[3,5,7,6],[4,6,8,9,7],[9,11,13,10,12],[0,2,5,8,10,11,12,14,1,15]]⟩,
  ⟨10,1,1,3,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[3,5,7,6],[0,2,3,1,14],[2,4,6,8,5],[8,9,12,11,10],[1,4,7,9,11,13,10,12,14,15]]⟩,
  ⟨10,2,4,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[1,3,2,4],[3,5,7,6],[8,9,11,10],[10,12,11,13],[0,2,5,8,6,4,7,9,12,14]]⟩,
  ⟨10,3,2,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[1,3,6,4],[5,7,6,8],[8,9,12,11,10],[0,2,4,7,9,11,13,10,12,14]]⟩,
  ⟨10,4,0,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[10,11,12],[1,3,6,7,4],[8,9,11,13,10],[0,2,4,6,8,5,7,9,12,14]]⟩,
  ⟨10,6,1,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[4,6,7],[9,11,12],[10,11,13],[5,7,9,8],[0,2,4,1,3,6,8,10,12,14]]⟩,
  ⟨11,0,4,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[1,3,2,4],[3,5,7,6],[9,11,10,12],[4,6,8,9,7],[0,2,5,8,10,13,11,12,14,1,15]]⟩,
  ⟨11,1,2,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[2,4,7,5],[3,5,8,6],[0,2,3,1,14],[8,9,12,11,10],[1,4,6,7,9,11,13,10,12,14,15]]⟩,
  ⟨11,2,0,3,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[1,3,5,2,4],[4,6,8,5,7],[8,9,12,11,10],[0,2,3,6,7,9,11,13,10,12,14]]⟩,
  ⟨11,3,3,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[1,3,6,4],[5,7,6,8],[9,11,10,12],[0,2,4,7,9,8,10,13,11,12,14]]⟩,
  ⟨11,4,1,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[4,6,7],[5,7,9,8],[9,11,13,10,12],[0,2,4,1,3,6,8,10,11,12,14]]⟩,
  ⟨11,7,0,0,[[0,3,5,7,6,9,11,8,10,12,13,15,14,1,4,2],[0,1,15],[0,13,14],[1,2,3],[4,5,6],[7,8,9],[10,11,13],[11,12,14],[2,5,8,6,3,4,7,10,9,12,15]]⟩,
  ⟨12,0,0,4,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,2,3,1,14],[3,5,7,4,6],[8,9,12,11,10],[10,12,14,15,13],[0,13,11,9,7,6,8,5,2,4,1,15]]⟩,
  ⟨12,0,5,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[1,3,2,4],[3,5,7,6],[8,9,11,10],[10,12,11,13],[0,2,5,8,6,4,7,9,12,14,1,15]]⟩,
  ⟨12,1,3,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[2,4,7,5],[3,5,8,6],[9,11,10,12],[0,2,3,1,14],[1,4,6,7,9,8,10,13,11,12,14,15]]⟩,
  ⟨12,2,1,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[1,3,2,4],[3,5,7,4,6],[8,9,12,11,10],[0,2,5,8,6,7,9,11,13,10,12,14]]⟩,
  ⟨12,4,2,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[4,6,7],[5,7,9,8],[9,11,10,12],[0,2,4,1,3,6,8,10,13,11,12,14]]⟩,
  ⟨12,5,0,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[4,6,7],[10,11,12],[8,9,11,13,10],[0,2,4,1,3,6,8,5,7,9,12,14]]⟩,
  ⟨13,0,1,3,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[0,2,3,1,15],[3,5,7,4,6],[8,9,12,11,10],[1,4,2,5,8,6,7,9,11,13,10,12,14]]⟩,
  ⟨13,1,4,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,14,15],[1,3,2,4],[3,5,7,6],[8,9,11,10],[10,12,11,13],[0,2,5,8,6,4,7,9,12,14,1,15,13]]⟩,
  ⟨13,2,2,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[1,3,2,4],[3,5,7,6],[8,9,12,11,10],[0,2,5,8,6,4,7,9,11,13,10,12,14]]⟩,
  ⟨13,3,0,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[1,3,6,7,4],[8,9,12,11,10],[0,2,4,6,8,5,7,9,11,13,10,12,14]]⟩,
  ⟨13,5,1,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[4,6,7],[10,11,12],[5,7,9,8],[0,2,4,1,3,6,8,10,13,11,9,12,14]]⟩,
  ⟨14,0,2,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[1,3,2,4],[3,5,7,4,6],[8,9,12,11,10],[0,2,5,8,6,7,9,11,13,10,12,14,1,15]]⟩,
  ⟨14,1,0,3,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[0,2,3,1,14],[3,5,7,4,6],[8,9,12,11,10],[1,4,2,5,8,6,7,9,11,13,10,12,14,15]]⟩,
  ⟨14,2,3,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[1,3,2,4],[5,7,6,8],[9,11,10,12],[0,2,5,3,6,4,7,9,8,10,13,11,12,14]]⟩,
  ⟨14,3,1,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[9,11,10,12],[4,6,8,5,7],[0,2,4,1,3,6,7,9,8,10,13,11,12,14]]⟩,
  ⟨14,6,0,0,[[0,2,4,6,5,8,7,10,11,9,12,15,13,14,1,3],[0,1,15],[2,3,5],[4,5,7],[6,8,9],[10,12,13],[11,12,14],[0,13,11,8,10,9,7,6,3,4,1,2,15,14]]⟩,
  ⟨15,0,3,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15,14],[1,3,2,4],[3,5,7,6],[8,9,12,11,10],[0,2,5,8,6,4,7,9,11,13,10,12,14,1,15]]⟩,
  ⟨15,1,1,2,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[3,5,7,6],[0,2,4,1,14],[8,9,12,11,10],[1,3,2,5,8,6,4,7,9,11,13,10,12,14,15]]⟩,
  ⟨15,3,2,0,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[10,11,12],[2,3,6,4],[5,7,9,8],[0,2,5,3,1,4,7,6,8,10,13,11,9,12,14]]⟩,
  ⟨15,4,0,1,[[0,3,4,5,6,9,10,7,8,11,14,13,12,15,2,1],[0,13,15],[1,14,15],[2,3,5],[4,6,7],[8,9,12,11,10],[0,2,4,1,3,6,8,5,7,9,11,13,10,12,14]]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def HamiltonRow16.Valid (r : HamiltonRow16) : Prop :=
  let C := Table.cycles G r.cycles
  (∀ x y, G.Adj x y → (C.filter fun c => decide (s(x,y) ∈ c.edges)).length=1) ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = parts r.x r.y r.z + (if r.k=0 then 0 else {r.k}) + {16}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
local instance (r : HamiltonRow16) : Decidable r.Valid := by unfold HamiltonRow16.Valid; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked16 : ∀ r ∈ cases16, r.Valid := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem covers16 : ∀ k : Fin 16, ∀ x : Fin 11, ∀ y : Fin 9, ∀ z : Fin 7,
    (k.val=0 ∨ 6≤k.val) → 3*x.val+4*y.val+5*z.val+k.val=32 →
    ∃ r ∈ cases16, r.k=k.val ∧ r.x=x.val ∧ r.y=y.val ∧ r.z=z.val := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem hamilton16 (x y z : ℕ) (E : Multiset ℕ) (card : E.card≤1)
    (bounds : ∀ k∈E, 6≤k ∧ k<16) (total : (smallList 16 x y z 1 E).sum=3*16) :
    Realizes (Circulant 16 (jumps 3)) (smallList 16 x y z 1 E) := by
  have solve (k : ℕ) (hi : k<16) (lo : k=0 ∨ 6≤k)
      (sum : 3*x+4*y+5*z+k=32) :
      Realizes G (parts x y z + (if k=0 then 0 else {k}) + {16}) := by
    obtain ⟨r,hr,rk,rx,ry,rz⟩ := covers16 ⟨k,hi⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ lo sum
    have checked := checked16 r hr
    simpa only [rk,rx,ry,rz] using Table.realizes G r.cycles _ checked.1 checked.2
  by_cases empty : E=0
  · subst E
    have h : 3*x+4*y+5*z+16=48 := by simpa [smallList,rep] using total
    simpa [smallList,rep] using solve 0 (by decide) (Or.inl rfl) (by omega)
  obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card=1 by
    have : E.card≠0 := fun h => empty (Multiset.card_eq_zero.mp h)
    omega)
  obtain ⟨lo,hi⟩ := bounds k (by simp)
  have sum : 3*x+4*y+5*z+k+16=48 := by simpa [smallList,rep] using total
  simpa [smallList,rep,show k≠0 by omega] using solve k hi (Or.inr lo) (by omega)

end TwoHams.JGraph.Width3
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem proofH2 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2]
  intro n ev hn inst w x y z l E condition width room room7 mode card bounds ok total
  obtain ⟨eq,hl⟩ := condition
  subst l
  obtain rfl : w=3 := by omega
  subst n
  exact JGraph.Width3.hamilton16 x y z E card bounds total

end Asm2

namespace Asm3

/-! Even-order decompositions of C_n(1,2,3) with one Hamilton cycle, n at least 18.
The two-path (Hamilton plus middle cycle) machinery follows the odd-order sibling step. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]


end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _



end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _



end TwoHams
end

/- EmbeddedCycles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem realizes_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {m : Multiset ℕ} (h : Realizes G m) :
    Realizes (G.map f) m := by
  classical
  let hom := (Embedding.map f G).toHom
  let move (c : Cycle G) : Cycle (G.map f) :=
    ⟨f c.base,c.walk.map hom,c.isCycle.map f.injective⟩
  have edge (c : Cycle G) (e : Sym2 V) :
      f.sym2Map e ∈ (move c).edges ↔ e ∈ c.edges := by
    change _ ∈ (c.walk.map hom).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    exact ⟨fun ⟨d,hd,eq⟩ => f.sym2Map.injective eq ▸ hd,fun he => ⟨_,he,rfl⟩⟩
  obtain ⟨C,dec,rfl⟩ := h
  refine ⟨C.map move,?_,?_⟩
  · intro e he
    have mem : e ∈ (G.map f).edgeSet := by
      apply mem_edgeFinset.mp
      convert he using 0
      congr!
    rw [edgeSet_map] at mem
    obtain ⟨d,hd,rfl⟩ := mem
    rw [Multiset.filter_map,Multiset.card_map]
    simpa only [Function.comp_def,edge] using dec d (mem_edgeFinset.mpr hd)
  · change Multiset.map _ (Multiset.map move C) = Multiset.map _ C
    rw [Multiset.map_map]
    exact congrArg (fun g => Multiset.map g C) (funext fun c => c.walk.length_map hom)

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- JGraph -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def cell (n : ℕ) [NeZero n] (o : ℕ → ℕ) (i d : ℕ) :=
  stepEdge ((i + o d : ℕ) : Fin n) d

def block (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (a t : ℕ) :
    SimpleGraph (Fin n) :=
  fromEdgeSet {e | ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d}

theorem mem_block (hs : Short n S) (o : ℕ → ℕ) (a t : ℕ) (e) :
    e ∈ (block n S o a t).edgeSet ↔
    ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d := by
  rw [block,edgeSet_fromEdgeSet]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨i,d,_,_,hd,rfl⟩ := h
  have he := (circulant_edge_iff hs (cell n o i d)).mpr ⟨d,hd,_,rfl⟩
  exact (Circulant n S).not_isDiag_of_mem_edgeSet he

theorem full (hs : Short n S) (o : ℕ → ℕ) :
    block n S o 0 n = Circulant n S := by
  apply edgeSet_inj.mp
  ext e
  rw [mem_block hs,circulant_edge_iff hs]
  constructor
  · rintro ⟨i,d,_,_,hd,rfl⟩
    exact ⟨d,hd,_,rfl⟩
  · rintro ⟨d,hd,p,rfl⟩
    let i := p - (o d : Fin n)
    refine ⟨i.val,d,Nat.zero_le _,by simp,hd,?_⟩
    simp [cell,i]

theorem split_block (hs : Short n S) (o : ℕ → ℕ) {a t u : ℕ} (room : a+t+u ≤ n) :
    block n S o a (t+u) = block n S o a t ⊔ block n S o (a+t) u ∧
    Disjoint (block n S o a t).edgeSet (block n S o (a+t) u).edgeSet := by
  constructor
  · apply edgeSet_inj.mp
    ext e
    simp only [edgeSet_sup,Set.mem_union,mem_block hs]
    constructor
    · rintro ⟨i,d,lo,hi,hd,h⟩
      by_cases c : i < a+t
      · exact Or.inl ⟨i,d,lo,c,hd,h⟩
      · exact Or.inr ⟨i,d,by omega,by omega,hd,h⟩
    · rintro (⟨i,d,lo,hi,hd,h⟩|⟨i,d,lo,hi,hd,h⟩) <;>
        exact ⟨i,d,by omega,by omega,hd,h⟩
  · apply Set.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨j,f,jl,jh,hf,eq'⟩ := (mem_block hs o a t e).mp h₁
    obtain ⟨i,d,il,ih,hd,eq⟩ := (mem_block hs o (a+t) u e).mp h₂
    obtain ⟨p,rfl⟩ := step_unique (hs _ hd) (hs _ hf) (eq.symm.trans eq')
    push_cast at p
    have v := congrArg Fin.val (add_right_cancel p)
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i<n by omega),
      Nat.mod_eq_of_lt (show j<n by omega)] at v
    omega

theorem concat (hs : Short n S) (o : ℕ → ℕ) {a t u : ℕ}
    (room : a+t+u ≤ n) {m r : Multiset ℕ}
    (left : Realizes (block n S o a t) m)
    (right : Realizes (block n S o (a+t) u) r) :
    Realizes (block n S o a (t+u)) (m+r) := by
  obtain ⟨eq,dis⟩ := split_block hs o room
  rw [eq]
  apply join le_sup_left le_sup_right _ left right
  intro e he
  rw [edgeSet_sup,Set.mem_union] at he
  exact ⟨fun h₂ h₁ => Set.disjoint_left.mp dis h₁ h₂,he.resolve_left⟩

def forward (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Prop :=
  x < y ∧ y-x ∈ S ∧ o (y-x) ≤ x ∧ x < t+o (y-x)

instance (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Decidable (forward S o t x y) := by
  unfold forward; infer_instance

def window (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : SimpleGraph (Fin k) where
  Adj x y := forward S o t x.val y.val ∨ forward S o t y.val x.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> exact (lt_irrefl _ h.1)⟩

instance (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : DecidableRel (window k S o t).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def windowEmbedding {k n : ℕ} [NeZero n] (a : ℕ) (hk : k≤n) : Fin k ↪ Fin n := {
    toFun x := (a : Fin n) + (x.val : Fin n)
    inj' := by
      intro x y eq
      have v := congrArg Fin.val (add_left_cancel eq)
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (x.isLt.trans_le hk),
        Nat.mod_eq_of_lt (y.isLt.trans_le hk),Fin.val_inj] using v }

theorem map_window (hs : Short n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) :
    (window k S o t).map (windowEmbedding a hk) = block n S o a t := by
  let f := windowEmbedding a hk
  change (window k S o t).map f = _
  apply edgeSet_inj.mp
  ext e
  rw [edgeSet_map,Set.mem_image,mem_block hs]
  have next (x y : Fin k) (d : ℕ) (eq : x.val+d=y.val) :
      s(f x,f y) = stepEdge (f x) d := by
    change s((a:Fin n)+(x.val:Fin n),(a:Fin n)+(y.val:Fin n)) = s((a:Fin n)+(x.val:Fin n),((a:Fin n)+(x.val:Fin n))+(d:Fin n))
    rw [←eq,Nat.cast_add,add_assoc]
  have fwd (x y : Fin k) (hxy : forward S o t x.val y.val) :
      ∃ i d, a ≤ i ∧ i<a+t ∧ d∈S ∧ s(f x,f y) = cell n o i d := by
    let d := y.val-x.val
    obtain ⟨lt,hd,lo,hi⟩ := hxy
    refine ⟨a+(x.val-o d),d,by omega,by dsimp [d]; omega,hd,?_⟩
    rw [next x y d (by dsimp [d]; omega)]
    unfold cell
    congr 1
    change (a:Fin n)+(x.val:Fin n) = _
    rw [← Nat.cast_add]
    congr 1
    dsimp [d]
    omega
  constructor
  · rintro ⟨q,hq,rfl⟩
    induction q using Sym2.ind with
    | h x y =>
      rcases hq with hxy|hyx
      · exact fwd x y hxy
      · obtain ⟨i,d,lo,hi,hd,eq⟩ := fwd y x hyx
        exact ⟨i,d,lo,hi,hd,Sym2.eq_swap.trans eq⟩
  · rintro ⟨i,d,lo,hi,hd,rfl⟩
    have lim := bound d hd
    have pos := (hs d hd).1
    let x : Fin k := ⟨i-a+o d,by omega⟩
    let y : Fin k := ⟨x.val+d,by dsimp [x]; omega⟩
    refine ⟨s(x,y),Or.inl ?_,?_⟩
    · dsimp [forward,x,y]
      simpa only [Nat.add_sub_cancel_left] using
        (show i-a+o d < i-a+o d+d ∧ d∈S ∧ o d ≤ i-a+o d ∧ i-a+o d<t+o d from
          ⟨by omega,hd,by omega,by omega⟩)
    · change s(f x,f y) = _
      rw [next x y d rfl]
      unfold cell
      congr 1
      change (a:Fin n)+((i-a+o d : ℕ):Fin n) = _
      rw [← Nat.cast_add]
      congr 1
      omega

theorem place (hs : Short n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) {m : Multiset ℕ}
    (h : Realizes (window k S o t) m) : Realizes (block n S o a t) m := by
  exact map_window hs o hk bound a ▸ realizes_map (windowEmbedding a hk) h

end TwoHams.JGraph

open SimpleGraph
namespace TwoHams.JGraph.Fast

def key {n : ℕ} (e : Sym2 (Fin n)) := e.inf.val * n + e.sup.val

private theorem decode {n : ℕ} (a b : Fin n) :
    (a.val*n+b.val)/n = a.val ∧ (a.val*n+b.val)%n = b.val := by
  have pos : 0<n := Nat.zero_lt_of_lt a.isLt
  simp [Nat.mul_comm a.val n, Nat.mul_add_div pos, Nat.div_eq_of_lt b.isLt,
    Nat.mod_eq_of_lt b.isLt]

theorem key_inj {n : ℕ} : Function.Injective (key (n:=n)) := by
  intro e f eq
  apply Sym2.inf_eq_inf_and_sup_eq_sup.mp
  exact ⟨Fin.ext ((decode e.inf e.sup).1.symm.trans
    ((congrArg (·/n) eq).trans (decode f.inf f.sup).1)),
    Fin.ext ((decode e.inf e.sup).2.symm.trans
    ((congrArg (·%n) eq).trans (decode f.inf f.sup).2))⟩

def family {n : ℕ} {G : SimpleGraph (Fin n)} (C : Multiset (Cycle G)) : Multiset (Sym2 (Fin n)) :=
  C.bind fun c => (c.edges : Multiset _)

theorem count_family {n : ℕ} {G : SimpleGraph (Fin n)} (C : Multiset (Cycle G)) (e : Sym2 (Fin n)) :
    (family C).count e = (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp [family]
  | cons c C ih =>
    simp only [family,Multiset.cons_bind,Multiset.count_add] at ih ⊢
    by_cases h : e ∈ c.edges
    · simp [h,ih,Nat.add_comm]
      exact List.count_eq_one_of_mem c.isCycle.isTrail.edges_nodup h
    · simp [h,ih]

def expected (n : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  (List.range (n*n)).filter (fun z => decide (forward S o t (z/n) (z%n)))

def Valid {n : ℕ} (E : Multiset (Sym2 (Fin n))) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  E.map key = (expected n S o t : Multiset ℕ)

instance {n : ℕ} (E : Multiset (Sym2 (Fin n))) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :
    Decidable (Valid E S o t) := inferInstanceAs (Decidable (_ = _))

theorem expected_count {n : ℕ} {S o t} (i j : Fin n) :
    (expected n S o t : Multiset ℕ).count (key s(i,j)) =
      if (window n S o t).Adj i j then 1 else 0 := by
  rw [Multiset.coe_count]
  have count (a b : Fin n) :
      (expected n S o t).count (a.val*n+b.val) = if forward S o t a.val b.val then 1 else 0 := by
    have lt : a.val*n+b.val < n*n := calc
      _ < a.val*n+n := by omega
      _ = (a.val+1)*n := by simp [Nat.add_mul]
      _ ≤ n*n := Nat.mul_le_mul_right _ a.isLt
    by_cases hit : forward S o t a.val b.val
    · simp [expected,List.count_filter, (decode a b).1,(decode a b).2,hit,lt]
    · rw [if_neg hit,List.count_eq_zero]
      simp [expected,(decode a b).1,(decode a b).2,hit]
  rcases le_total i j with ij|ji
  · have rev : ¬ forward S o t j.val i.val := fun h => (not_lt_of_ge ij) h.1
    simpa [key,Sym2.inf_mk,Sym2.sup_mk,min_eq_left ij,max_eq_right ij,window,rev] using count i j
  · have rev : ¬ forward S o t i.val j.val := fun h => (not_lt_of_ge ji) h.1
    simpa [key,Sym2.inf_mk,Sym2.sup_mk,min_eq_right ji,max_eq_left ji,window,rev] using count j i

theorem valid_plus_count {n : ℕ} {E F : Multiset (Sym2 (Fin n))} {S o t}
    (h : E.map key = (expected n S o t : Multiset ℕ) + F.map key) (i j : Fin n) :
    E.count s(i,j) = (if (window n S o t).Adj i j then 1 else 0) + F.count s(i,j) := by
  rw [← Multiset.count_map_eq_count' key E key_inj s(i,j), h, Multiset.count_add,
      Multiset.count_map_eq_count' key F key_inj]
  exact congrArg (· + F.count s(i,j)) (expected_count i j)

theorem valid_count {n : ℕ} {E : Multiset (Sym2 (Fin n))} {S o t} (h : Valid E S o t)
    (i j : Fin n) : E.count s(i,j) = if (window n S o t).Adj i j then 1 else 0 := by
  rw [← Multiset.count_map_eq_count' key E key_inj s(i,j), h]
  exact expected_count i j

end TwoHams.JGraph.Fast
end

/- JGraphPaths -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

structure OpenPiece (G : SimpleGraph V) (u v : V) where
  cycles : Multiset (SimpleGraph.Cycle G)
  path : G.Walk u v
  simple : path.IsPath

structure Arms (G : SimpleGraph V) (a u v b : V) where
  cycles : Multiset (SimpleGraph.Cycle G)
  left : G.Walk a u
  right : G.Walk v b
  leftSimple : left.IsPath
  rightSimple : right.IsPath

def OpenPiece.uses {u v} (p : OpenPiece G u v) (e : Sym2 V) : ℕ :=
  (p.cycles.filter fun c => e ∈ c.edges).card + p.path.edges.count e

def Arms.uses {a u v b} (p : Arms G a u v b) (e : Sym2 V) : ℕ :=
  (p.cycles.filter fun c => e ∈ c.edges).card + p.left.edges.count e + p.right.edges.count e

omit [DecidableEq V] in
private theorem append_simple {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (sep : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  exact ⟨hp.support_nodup,hq.support_nodup.tail,sep⟩

def OpenPiece.extend {a u v b : V} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first : q.left.support.Disjoint p.path.support.tail)
    (last : (q.left.append p.path).support.Disjoint q.right.support.tail) : OpenPiece G a b where
  cycles := p.cycles+q.cycles
  path := (q.left.append p.path).append q.right
  simple := append_simple (append_simple q.leftSimple p.simple first) q.rightSimple last

theorem OpenPiece.extend_uses {a u v b} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first last) (e : Sym2 V) :
    (p.extend q first last).uses e = p.uses e + q.uses e := by
  simp only [OpenPiece.extend,OpenPiece.uses,Arms.uses,Multiset.filter_add,Multiset.card_add,
    Walk.edges_append,List.count_append]
  omega

omit [DecidableEq V] in
theorem OpenPiece.extend_length {a u v b} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first last) :
    (p.extend q first last).path.length = p.path.length + q.left.length + q.right.length := by
  simp [OpenPiece.extend,add_comm]

def OpenPiece.close {u v} (p : OpenPiece G u v) (q : G.Walk v u) (hq : q.IsPath)
    (sep : p.path.support.tail.Disjoint q.support.tail)
    (long : 1<p.path.length ∨ 1<q.length) : SimpleGraph.Cycle G :=
  ⟨u,p.path.append q,p.simple.isCycle_append hq sep long⟩

theorem OpenPiece.finish [Fintype V] {u v} (p : OpenPiece G u v) (q : G.Walk v u)
    (hq : q.IsPath) (sep : p.path.support.tail.Disjoint q.support.tail)
    (long : 1<p.path.length ∨ 1<q.length)
    (cover : ∀ e ∈ G.edgeSet, p.uses e + q.edges.count e = 1) :
    Realizes G (lengths p.cycles + {p.path.length+q.length}) := by
  classical
  let c := p.close q hq sep long
  refine ⟨p.cycles+{c},?_,?_⟩
  · intro e he
    have cov := cover e (mem_edgeFinset.mp he)
    have edges : c.edges = p.path.edges ++ q.edges := Walk.edges_append ..
    dsimp only [OpenPiece.uses] at cov
    rw [Multiset.filter_add,Multiset.card_add]
    by_cases hit : e ∈ c.edges
    · have nonzero := List.count_pos_iff.mpr hit
      rw [edges,List.count_append] at nonzero
      rw [Multiset.filter_singleton,if_pos hit,Multiset.card_singleton]
      omega
    · have zero := List.count_eq_zero.mpr hit
      rw [edges,List.count_append] at zero
      rw [Multiset.filter_singleton,if_neg hit]
      change _ + 0 = 1
      omega
  · simp [lengths,c,OpenPiece.close,SimpleGraph.Cycle.length]

end TwoHams.JGraph
end

/- JGraphSeam -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph

open Classical in
noncomputable def edgeCount {V : Type*} (B : SimpleGraph V) (e : Sym2 V) : ℕ :=
  if e ∈ B.edgeSet then 1 else 0

variable {V : Type*} [DecidableEq V] {K B T : SimpleGraph V}

structure Marked (K B : SimpleGraph V) (u v : V) where
  piece : OpenPiece K u v
  closing : K.Adj v u
  cover (e : Sym2 V) :
    piece.uses e + (if e=s(u,v) then 1 else 0) = edgeCount B e

structure Extension (K T : SimpleGraph V) (a u v b : V) where
  arms : Arms K a u v b
  closing : K.Adj b a
  cover (e : Sym2 V) :
    arms.uses e + (if e=s(a,b) then 1 else 0) =
      edgeCount T e + (if e=s(u,v) then 1 else 0)

def Marked.extend {a u v b : V} (p : Marked K B u v) (q : Extension K T a u v b)
    (separate : Disjoint B.edgeSet T.edgeSet)
    (first : q.arms.left.support.Disjoint p.piece.path.support.tail)
    (last : (q.arms.left.append p.piece.path).support.Disjoint q.arms.right.support.tail) :
    Marked K (B ⊔ T) a b where
  piece := p.piece.extend q.arms first last
  closing := q.closing
  cover e := by
    rw [OpenPiece.extend_uses]
    have left := p.cover e
    have right := q.cover e
    have total : edgeCount (B ⊔ T) e = edgeCount B e + edgeCount T e := by
      classical
      have dis : e ∈ B.edgeSet → e ∉ T.edgeSet := fun h => Set.disjoint_left.mp separate h
      simp only [edgeCount,edgeSet_sup,Set.mem_union]
      split_ifs <;> simp_all
    omega


theorem Marked.finish [Fintype V] {u v : V} (p : Marked K K u v)
    (long : 1<p.piece.path.length) :
    Realizes K (lengths p.piece.cycles+{p.piece.path.length+1}) := by
  refine p.piece.finish p.closing.toWalk p.closing.isPath_toWalk ?_ (Or.inl long) ?_
  · have nd := p.piece.simple.support_nodup
    have start := p.piece.path.cons_tail_support.symm
    rw [start] at nd
    have fresh := (List.nodup_cons.mp nd).1
    simpa [List.disjoint_singleton] using fresh
  · intro e he
    have h := p.cover e
    rw [SimpleGraph.Adj.edges_toWalk,Sym2.eq_swap (a := v) (b := u)]
    by_cases hit : e=s(u,v)
    · subst e; simpa [edgeCount,he,List.count_cons] using h
    · simpa [edgeCount,he,hit,Ne.symm hit,List.count_cons] using h

end TwoHams.JGraph
end

/- JGraphTransport -/
section
open SimpleGraph

namespace TwoHams.JGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

abbrev completeHom (f : V ↪ W) : completeGraph V →g completeGraph W where
  toFun := f
  map_rel' h eq := h (f.injective eq)

private def moveCycle (f : V ↪ W) (c : SimpleGraph.Cycle (completeGraph V)) :
    SimpleGraph.Cycle (completeGraph W) :=
  ⟨f c.base,c.walk.map (completeHom f),c.isCycle.map f.injective⟩

omit [DecidableEq V] [DecidableEq W] in
private theorem move_edges (f : V ↪ W) (c : SimpleGraph.Cycle (completeGraph V)) :
    (moveCycle f c).edges = c.edges.map f.sym2Map := c.walk.edges_map _

def Arms.map {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W) :
    Arms (completeGraph W) (f a) (f u) (f v) (f b) where
  cycles := q.cycles.map (moveCycle f)
  left := q.left.map (completeHom f)
  right := q.right.map (completeHom f)
  leftSimple := q.leftSimple.map f.injective
  rightSimple := q.rightSimple.map f.injective

theorem Arms.map_uses {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W) (e : Sym2 V) :
    (q.map f).uses (f.sym2Map e) = q.uses e := by
  simp only [Arms.uses,Arms.map,Multiset.filter_map,Multiset.card_map,Function.comp_def,
    move_edges,List.mem_map]
  rw [q.left.edges_map (completeHom f),q.right.edges_map (completeHom f)]
  change _ + ((q.left.edges.map f.sym2Map).count (f.sym2Map e)) +
    ((q.right.edges.map f.sym2Map).count (f.sym2Map e)) = _
  simp only [f.sym2Map.injective.eq_iff,exists_eq_right,List.count_map_of_injective _ _ f.sym2Map.injective]

omit [DecidableEq V] in
theorem Arms.outside {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W)
    (e : Sym2 W) (miss : ∀ z, f.sym2Map z ≠ e) : (q.map f).uses e = 0 := by
  have zero (L : List (Sym2 V)) : (L.map f.sym2Map).count e = 0 := by
    apply List.count_eq_zero.mpr
    rintro h
    obtain ⟨z,_,eq⟩ := List.mem_map.mp h
    exact miss z eq
  simp only [Arms.uses,Arms.map,Multiset.filter_map,Multiset.card_map,Function.comp_def,
    move_edges,List.mem_map]
  rw [q.left.edges_map (completeHom f),q.right.edges_map (completeHom f)]
  change _ + (q.left.edges.map f.sym2Map).count e + (q.right.edges.map f.sym2Map).count e = _
  simp only [miss,and_false,exists_false,Multiset.filter_false,Multiset.card_zero,zero,Nat.zero_add]

def Extension.map {T : SimpleGraph V} {a u v b} (q : Extension (completeGraph V) T a u v b)
    (f : V ↪ W) : Extension (completeGraph W) (T.map f) (f a) (f u) (f v) (f b) where
  arms := q.arms.map f
  closing := fun eq => q.closing (f.injective eq)
  cover e := by
    classical
    by_cases hit : ∃ z, f.sym2Map z=e
    · obtain ⟨z,rfl⟩ := hit
      rw [Arms.map_uses]
      have image (x y : V) : s(f x,f y) = f.sym2Map s(x,y) := rfl
      simpa only [image,edgeCount,edgeSet_map,Set.mem_image,f.sym2Map.injective.eq_iff,
        exists_eq_right] using q.cover z
    · push Not at hit
      have ab := hit s(a,b)
      have uv := hit s(u,v)
      change s(f a,f b) ≠ e at ab
      change s(f u,f v) ≠ e at uv
      have absent : e ∉ (T.map f).edgeSet := by
        rw [edgeSet_map,Set.mem_image]
        rintro ⟨z,_,eq⟩
        exact hit z eq
      simp [Arms.outside _ _ _ hit,ab.symm,uv.symm,edgeCount,absent]

private def OpenPiece.asArms {a b} (p : OpenPiece (completeGraph V) a b) :
    Arms (completeGraph V) a b b b :=
  ⟨p.cycles,p.path,.nil,p.simple,by simp⟩

def OpenPiece.map {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    OpenPiece (completeGraph W) (f a) (f b) :=
  let q := p.asArms.map f
  ⟨q.cycles,q.left,q.leftSimple⟩

theorem OpenPiece.map_uses {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) (e : Sym2 V) :
    (p.map f).uses (f.sym2Map e) = p.uses e := by
  simpa [OpenPiece.uses,Arms.uses,OpenPiece.map,OpenPiece.asArms,Arms.map] using p.asArms.map_uses f e

omit [DecidableEq V] [DecidableEq W] in
theorem Arms.map_lengths [Fintype V] [Fintype W] {a u v b}
    (q : Arms (completeGraph V) a u v b) (f : V ↪ W) :
    AlspachConjecture.lengths (q.map f).cycles = AlspachConjecture.lengths q.cycles := by
  simp [Arms.map,AlspachConjecture.lengths,Multiset.map_map,Function.comp_def,moveCycle,
    SimpleGraph.Cycle.length]
  rfl

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_lengths [Fintype V] [Fintype W] {a b}
    (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    AlspachConjecture.lengths (p.map f).cycles = AlspachConjecture.lengths p.cycles :=
  p.asArms.map_lengths f

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_support {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    (p.map f).path.support = p.path.support.map f := p.path.support_map _

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_length {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    (p.map f).path.length = p.path.length := p.path.length_map _

omit [DecidableEq V] in
theorem OpenPiece.outside {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) (e : Sym2 W)
    (miss : ∀ z, f.sym2Map z≠e) : (p.map f).uses e=0 := by
  simpa [OpenPiece.uses,Arms.uses,OpenPiece.map,OpenPiece.asArms,Arms.map] using
    p.asArms.outside f e miss

def Marked.map {T : SimpleGraph V} {a b} (p : Marked (completeGraph V) T a b) (f : V ↪ W) :
    Marked (completeGraph W) (T.map f) (f a) (f b) where
  piece := p.piece.map f
  closing := fun eq => p.closing (f.injective eq)
  cover e := by
    classical
    by_cases hit : ∃ z, f.sym2Map z=e
    · obtain ⟨z,rfl⟩ := hit
      rw [OpenPiece.map_uses]
      have image : s(f a,f b) = f.sym2Map s(a,b) := rfl
      simpa only [image,edgeCount,edgeSet_map,Set.mem_image,f.sym2Map.injective.eq_iff,
        exists_eq_right] using p.cover z
    · push Not at hit
      have ab := hit s(a,b)
      change s(f a,f b) ≠ e at ab
      have absent : e ∉ (T.map f).edgeSet := by
        rw [edgeSet_map,Set.mem_image]
        rintro ⟨z,_,eq⟩
        exact hit z eq
      have zero : (p.piece.map f).uses e=0 := by
        simpa [OpenPiece.uses,Arms.uses,OpenPiece.map,OpenPiece.asArms,Arms.map] using
          p.piece.asArms.outside f e hit
      simp [zero,ab.symm,edgeCount,absent]

def Extension.place {n k t : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    {a u v b : Fin k}
    (q : Extension (completeGraph (Fin k)) (window k S o t) a u v b)
    (hs : Short n S) (hk : k≤n) (bound : ∀ d∈S, t+o d+d≤k) (start : ℕ) :
    let f := windowEmbedding start hk
    Extension (completeGraph (Fin n)) (block n S o start t) (f a) (f u) (f v) (f b) :=
  map_window hs o hk bound start ▸ q.map (windowEmbedding start hk)

end TwoHams.JGraph
end

/- JGraphClose -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {K B : SimpleGraph V}

theorem realizes_counts (C : Multiset (SimpleGraph.Cycle K))
    (cover : ∀ e, (C.filter fun c => e ∈ c.edges).card = edgeCount B e) :
    Realizes B (lengths C) := by
  classical
  have inside (c : {c // c∈C}) (e : Sym2 V) (he : e ∈ c.val.edges) : e ∈ B.edgeSet := by
    by_contra outside
    have hit : 0 < (C.filter fun c => e ∈ c.edges).card := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c.val,Multiset.mem_filter.mpr ⟨c.property,he⟩⟩
    have h := cover e
    rw [edgeCount,if_neg outside] at h
    exact (Nat.ne_of_gt hit) h
  let move (c : {c // c∈C}) : SimpleGraph.Cycle B :=
    ⟨c.val.base,c.val.walk.transfer B (inside c),c.val.isCycle.transfer (inside c)⟩
  have edges (c : {c // c∈C}) : (move c).edges = c.val.edges := Walk.edges_transfer ..
  have len (c : {c // c∈C}) : (move c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map move,?_,?_⟩
  · intro e he
    rw [Multiset.filter_map,Multiset.card_map]
    simp only [Function.comp_def,edges]
    rw [Multiset.filter_attach C (fun c => e ∈ c.edges),Multiset.card_map,Multiset.card_attach,cover]
    exact if_pos (mem_edgeFinset.mp he)
  · simp only [lengths,Multiset.map_map,Function.comp_def,len,Multiset.attach_map_val']

theorem OpenPiece.finish_block {u v} (p : OpenPiece K u v) (q : K.Walk v u)
    (hq : q.IsPath) (sep : p.path.support.tail.Disjoint q.support.tail)
    (long : 1<p.path.length ∨ 1<q.length)
    (cover : ∀ e, p.uses e + q.edges.count e = edgeCount B e) :
    Realizes B (lengths p.cycles + {p.path.length+q.length}) := by
  classical
  let c := p.close q hq sep long
  have h := realizes_counts (B := B) (p.cycles+{c}) (by
    intro e
    rw [Multiset.filter_add,Multiset.card_add,Multiset.filter_singleton]
    have cov := cover e
    dsimp only [OpenPiece.uses] at cov
    have edges : c.edges = p.path.edges ++ q.edges := Walk.edges_append ..
    by_cases hit : e ∈ c.edges
    · have nonzero := List.count_pos_iff.mpr hit
      rw [edges,List.count_append] at nonzero
      have atMost : edgeCount B e ≤ 1 := by unfold edgeCount; split <;> decide
      rw [if_pos hit,Multiset.card_singleton]
      omega
    · have zero := List.count_eq_zero.mpr hit
      rw [edges,List.count_append] at zero
      rw [if_neg hit]
      change _ + 0 = _
      omega)
  simpa [lengths,c,OpenPiece.close,SimpleGraph.Cycle.length] using h

theorem Marked.finish_block {u v} (p : Marked K B u v) (long : 1<p.piece.path.length) :
    Realizes B (lengths p.piece.cycles+{p.piece.path.length+1}) := by
  refine p.piece.finish_block p.closing.toWalk p.closing.isPath_toWalk ?_ (Or.inl long) ?_
  · have nd := p.piece.simple.support_nodup
    rw [←p.piece.path.cons_tail_support] at nd
    simpa using (List.nodup_cons.mp nd).1
  · intro e
    rw [SimpleGraph.Adj.edges_toWalk,Sym2.eq_swap (a := v) (b := u)]
    by_cases hit : e=s(u,v)
    · subst e; simpa [List.count_cons] using p.cover s(u,v)
    · simpa [hit,Ne.symm hit,List.count_cons] using p.cover e

end TwoHams.JGraph
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)




@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]


end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other


end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n







end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w


end TwoHams
end

/- JGraphPacking -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}

def Pack (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) (m : Multiset ℕ) :=
  ∀ a, a+t ≤ n → Realizes (block n S o a t) m


theorem Pack.add {t u : ℕ} {m r : Multiset ℕ} (h : Pack n S o t m)
    (g : Pack n S o u r) (hs : Short n S) : Pack n S o (t+u) (m+r) := by
  intro a room
  exact concat hs o (by omega) (h a (by omega)) (g (a+t) (by omega))

theorem Pack.finish {m : Multiset ℕ} (h : Pack n S o n m) (hs : Short n S) :
    Realizes (Circulant n S) m := full hs o ▸ h 0 (by omega)

theorem parts_add (x y z i j k : ℕ) :
    parts (x+i) (y+j) (z+k) = parts x y z + parts i j k := by
  simp only [parts,rep,Multiset.replicate_add]
  ac_rfl


structure ClosedTile where
  cells : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  rows : List (List ℕ)
  deriving DecidableEq

def ClosedTile.vertices (p : ClosedTile) (k : ℕ) [NeZero k] : List (List (Fin k)) :=
  p.rows.map (List.map fun v : ℕ => (v : Fin k))

def ClosedTile.CheckedWith (p : ClosedTile) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  let k := p.cells+pad+1
  let G := window k S o p.cells
  let C := Table.cycles G (p.vertices k)
  Fast.Valid (Fast.family (G:=G) C) S o p.cells ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = parts p.x p.y p.z + extra ∧
    0 < p.cells ∧ 3*p.x+4*p.y+5*p.z+extra.sum=w*p.cells

instance (p : ClosedTile) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.CheckedWith extra w pad S o) := by unfold ClosedTile.CheckedWith; infer_instance

abbrev ClosedTile.Checked (p : ClosedTile) := p.CheckedWith 0

theorem ClosedTile.packWith {p : ClosedTile} {extra : Multiset ℕ} {w pad : ℕ} (hs : Short n S)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1) (room : p.cells+pad+1 ≤ n)
    (h : p.CheckedWith extra w pad S o) : Pack n S o p.cells (parts p.x p.y p.z + extra) := by
  intro a _
  apply place hs o room (fun d hd => by have := bound d hd; omega)
  apply Table.realizes _ (p.vertices _) _ _ h.2.1
  intro i j adj
  simpa only [if_pos adj, Fast.count_family, Multiset.filter_coe, Multiset.coe_card] using
    Fast.valid_count h.1 i j

def ClosedTile.Usable (p : ClosedTile) (P : ℕ → ℕ → ℕ → Prop) (x y z : ℕ) : Prop :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z ∧ P (x-p.x) (y-p.y) (z-p.z)

instance (p : ClosedTile) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] (x y z : ℕ) :
    Decidable (p.Usable P x y z) := by unfold ClosedTile.Usable; infer_instance





end TwoHams.JGraph
end

/- JGraph3 -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev S : Finset ℕ := {1,2,3}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def o : ℕ → ℕ
  | 2 => 1
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def tiles : List ClosedTile := [
  ⟨1,1,0,0,
    [[0,1,3]]⟩,
  ⟨3,0,1,1,
    [[0,1,4,2,3], [1,2,5,3]]⟩,
  ⟨4,0,3,0,
    [[0,1,2,3], [1,3,6,4], [2,4,3,5]]⟩,
  ⟨5,0,0,3,
    [[0,1,4,2,3], [1,2,5,4,3], [3,6,4,7,5]]⟩]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ p ∈ tiles, p.Checked 3 2 S o := by decide +kernel




end TwoHams.JGraph.Width3
end

/- JGraph3StarBases -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private structure Base (t : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  interior : List (Fin (t+3))
  rows : List (List (Fin (t+3)))
  deriving DecidableEq

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private def starBases : (t : ℕ) → List (Base t)
  | 11 => [
    ⟨0,3,2,[8,5,4,3,6,7,9,12,10], [[0,1,4,2,3],[1,2,5,3],[4,7,10,9,6],[5,6,8,7],[8,9,11,10]]⟩,
    ⟨1,1,3,[8,5,7,4,3,6,9,12,10], [[0,1,4,2,3],[1,2,5,3],[4,5,6],[6,7,9,10,8],[7,8,9,11,10]]⟩,
    ⟨2,4,0,[8,6,4,3,5,7,9,12,10], [[0,1,3],[1,2,4],[2,3,6,5],[4,5,8,7],[6,7,10,9],[8,9,11,10]]⟩,
    ⟨3,2,1,[8,5,4,3,6,7,9,12,10], [[0,1,3],[1,2,4],[2,3,5],[4,7,10,9,6],[5,6,8,7],[8,9,11,10]]⟩,
    ⟨4,0,2,[8,5,7,4,3,6,9,12,10], [[0,1,3],[1,2,4],[2,3,5],[4,5,6],[6,7,9,10,8],[7,8,9,11,10]]⟩,
    ⟨6,1,0,[8,5,7,4,3,6,9,12,10], [[0,1,3],[1,2,4],[2,3,5],[4,5,6],[6,7,8],[7,10,8,9],[9,10,11]]⟩]
  | 12 => [
    ⟨0,1,4,[9,7,5,4,3,6,8,10,13,11], [[0,1,4,2,3],[1,2,5,3],[4,7,8,5,6],[6,7,10,11,9],[8,9,10,12,11]]⟩,
    ⟨0,6,0,[9,6,3,4,7,5,8,10,13,11], [[0,1,2,3],[1,4,5,3],[2,5,6,4],[6,7,9,8],[7,8,11,10],[9,10,12,11]]⟩,
    ⟨1,4,1,[9,8,5,6,3,4,7,10,13,11], [[0,1,4,2,3],[1,2,5,3],[4,5,7,6],[6,9,7,8],[8,11,9,10],[10,11,12]]⟩,
    ⟨2,2,2,[9,8,5,6,3,4,7,10,13,11], [[0,1,4,2,3],[1,2,5,3],[4,5,7,8,6],[6,7,9],[8,11,9,10],[10,11,12]]⟩,
    ⟨3,0,3,[9,7,5,4,3,6,8,10,13,11], [[0,1,3],[1,2,4],[2,3,5],[4,7,8,5,6],[6,7,10,11,9],[8,9,10,12,11]]⟩,
    ⟨4,3,0,[9,8,5,6,3,4,7,10,13,11], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,6],[6,9,7,8],[8,11,9,10],[10,11,12]]⟩,
    ⟨5,1,1,[9,8,5,6,3,4,7,10,13,11], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,8,6],[6,7,9],[8,11,9,10],[10,11,12]]⟩,
    ⟨8,0,0,[9,6,3,4,5,7,8,10,13,11], [[0,1,3],[1,2,4],[2,3,5],[5,6,8],[4,7,6],[8,9,11],[7,10,9],[10,11,12]]⟩]
  | 13 => [
    ⟨0,4,2,[10,8,5,6,3,4,7,9,11,14,12], [[0,1,4,2,3],[1,2,5,3],[4,5,7,8,6],[6,7,10,9],[8,9,12,11],[10,11,13,12]]⟩,
    ⟨1,2,3,[10,7,9,6,3,4,5,8,11,14,12], [[0,1,4,2,3],[1,2,5,3],[4,7,5,6],[6,7,8],[8,9,11,12,10],[9,10,11,13,12]]⟩,
    ⟨2,0,4,[10,7,9,6,4,3,5,8,11,14,12], [[0,1,3],[1,2,4],[2,3,6,7,5],[4,5,6,8,7],[8,9,11,12,10],[9,10,11,13,12]]⟩,
    ⟨2,5,0,[10,8,5,3,6,4,7,9,11,14,12], [[0,1,3],[1,2,4],[2,3,4,5],[5,6,8,7],[6,7,10,9],[8,9,12,11],[10,11,13,12]]⟩,
    ⟨3,3,1,[10,8,5,6,3,4,7,9,11,14,12], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,8,6],[6,7,10,9],[8,9,12,11],[10,11,13,12]]⟩,
    ⟨4,1,2,[10,7,9,6,3,4,5,8,11,14,12], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,11,12,10],[9,10,11,13,12]]⟩,
    ⟨6,2,0,[10,7,9,6,3,4,5,8,11,14,12], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,10],[9,12,10,11],[11,12,13]]⟩,
    ⟨7,0,1,[10,7,5,4,3,6,9,8,11,14,12], [[0,1,3],[1,2,4],[2,3,5],[4,7,6],[5,6,8],[7,8,10,12,9],[9,10,11],[11,12,13]]⟩]
  | 14 => [
    ⟨0,2,4,[11,8,10,7,5,4,3,6,9,12,15,13], [[0,1,4,2,3],[1,2,5,3],[4,7,8,5,6],[6,7,9,8],[9,10,12,13,11],[10,11,12,14,13]]⟩,
    ⟨0,7,0,[11,9,6,3,4,7,5,8,10,12,15,13], [[0,1,2,3],[1,4,5,3],[2,5,6,4],[6,7,9,8],[7,8,11,10],[9,10,13,12],[11,12,14,13]]⟩,
    ⟨1,0,5,[11,9,7,4,3,6,5,8,10,12,15,13], [[0,1,3],[1,2,3,5,4],[2,5,7,6,4],[6,9,10,7,8],[8,9,12,13,11],[10,11,12,14,13]]⟩,
    ⟨1,5,1,[11,9,6,3,5,4,7,8,10,12,15,13], [[0,1,3],[2,5,6,4],[1,2,3,4],[7,10,11,8,9],[5,8,6,7],[9,10,13,12],[11,12,14,13]]⟩,
    ⟨2,3,2,[11,8,10,7,5,3,4,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,6,5],[4,5,8,7],[6,7,9,8],[9,10,12,13,11],[10,11,12,14,13]]⟩,
    ⟨3,1,3,[11,8,10,7,4,5,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,4,6,5],[5,8,6,7],[7,8,9],[9,10,12,13,11],[10,11,12,14,13]]⟩,
    ⟨4,4,0,[11,10,7,8,5,4,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,9,8],[9,10,12,11],[8,11,13,10],[12,13,14]]⟩,
    ⟨5,2,1,[11,8,10,7,4,5,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,4,6,5],[5,8,6,7],[7,8,9],[9,10,11],[10,13,11,12],[12,13,14]]⟩,
    ⟨6,0,2,[11,8,10,7,5,4,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,5],[5,6,8],[4,7,6],[7,8,9],[9,10,13,12,11],[10,11,13,14,12]]⟩,
    ⟨8,1,0,[11,8,10,7,5,4,3,6,9,12,15,13], [[0,1,3],[1,2,4],[2,3,5],[4,7,6],[5,6,8],[7,8,9],[9,10,12,11],[10,11,13],[12,13,14]]⟩]
  | 15 => [
    ⟨0,0,6,[12,9,11,8,5,3,6,4,7,10,13,16,14], [[1,4,5,2,3],[0,1,2,4,3],[5,6,8,9,7],[6,7,8,10,9],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨0,5,2,[12,10,7,4,3,6,5,8,9,11,13,16,14], [[0,1,4,2,3],[1,2,5,3],[4,5,7,6],[8,11,12,9,10],[6,9,7,8],[10,11,14,13],[12,13,15,14]]⟩,
    ⟨1,3,3,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,4,2,3],[1,2,5,3],[4,5,7,6],[6,9,10,8],[7,8,9],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨2,1,4,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,4,2,3],[1,2,5,3],[4,5,7,8,6],[6,7,9],[8,9,10],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨2,6,0,[12,10,7,4,3,5,8,6,9,11,13,16,14], [[0,1,3],[1,2,4],[2,3,6,5],[4,5,7,6],[7,8,10,9],[8,9,12,11],[10,11,14,13],[12,13,15,14]]⟩,
    ⟨3,4,1,[12,10,7,4,3,6,5,8,9,11,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,6],[8,11,12,9,10],[6,9,7,8],[10,11,14,13],[12,13,15,14]]⟩,
    ⟨4,2,2,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,6],[6,9,10,8],[7,8,9],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨5,0,3,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,8,6],[6,7,9],[8,9,10],[10,11,13,14,12],[11,12,13,15,14]]⟩,
    ⟨6,3,0,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,6],[6,9,7,8],[8,9,10],[10,11,12],[11,14,12,13],[13,14,15]]⟩,
    ⟨7,1,1,[12,9,11,8,5,6,3,4,7,10,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,5,7,8,6],[6,7,9],[8,9,10],[10,11,12],[11,14,12,13],[13,14,15]]⟩,
    ⟨10,0,0,[12,9,6,3,4,5,7,8,10,11,13,16,14], [[0,1,3],[1,2,4],[2,3,5],[4,7,6],[5,6,8],[7,10,9],[8,9,11],[11,12,14],[10,13,12],[13,14,15]]⟩]
  | 16 => [
    ⟨0,3,4,[13,10,12,9,7,6,3,4,5,8,11,14,17,15], [[0,1,4,2,3],[1,2,5,3],[4,7,5,6],[6,9,11,10,8],[7,8,9,10],[11,12,14,15,13],[12,13,14,16,15]]⟩,
    ⟨0,8,0,[13,11,9,6,3,4,7,5,8,10,12,14,17,15], [[0,1,2,3],[1,4,5,3],[2,5,6,4],[6,7,9,8],[7,8,11,10],[9,10,13,12],[11,12,15,14],[13,14,16,15]]⟩,
    ⟨1,1,5,[13,10,12,9,7,6,3,4,5,8,11,14,17,15], [[0,1,4,2,3],[1,2,5,3],[5,6,8,10,7],[4,7,8,9,6],[9,10,11],[11,12,14,15,13],[12,13,14,16,15]]⟩,
    ⟨1,6,1,[13,12,9,10,7,6,3,4,5,8,11,14,17,15], [[0,1,4,2,3],[1,2,5,3],[5,6,8,7],[4,7,9,6],[8,9,11,10],[11,12,14,13],[10,13,15,12],[14,15,16]]⟩,
    ⟨2,4,2,[13,12,10,7,9,6,3,4,5,8,11,14,17,15], [[0,1,4,2,3],[1,2,5,3],[4,7,5,6],[6,7,8],[8,9,11,13,10],[9,10,11,12],[12,15,16,14],[13,14,15]]⟩,
    ⟨3,2,3,[13,10,12,9,7,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,9,11,10,8],[7,8,9,10],[11,12,14,15,13],[12,13,14,16,15]]⟩,
    ⟨4,0,4,[13,10,12,9,7,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[5,6,8,10,7],[4,7,8,9,6],[9,10,11],[11,12,14,15,13],[12,13,14,16,15]]⟩,
    ⟨4,5,0,[13,12,9,10,7,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[5,6,8,7],[4,7,9,6],[8,9,11,10],[11,12,14,13],[10,13,15,12],[14,15,16]]⟩,
    ⟨5,3,1,[13,12,10,7,9,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,11,13,10],[9,10,11,12],[12,15,16,14],[13,14,15]]⟩,
    ⟨6,1,2,[13,12,10,7,9,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,10],[9,12,14,13,11],[10,11,12,15,13],[14,15,16]]⟩,
    ⟨8,2,0,[13,12,10,7,9,6,3,4,5,8,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,7,5,6],[6,7,8],[8,9,10],[9,12,11],[10,11,13],[12,15,13,14],[14,15,16]]⟩,
    ⟨9,0,1,[13,10,8,5,7,4,3,6,9,12,11,14,17,15], [[0,1,3],[1,2,4],[2,3,5],[4,5,6],[6,7,8],[8,9,11],[7,10,9],[10,11,13,15,12],[12,13,14],[14,15,16]]⟩]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private def Base.read {t : ℕ} (b : Base t) :
    Option (OpenPiece (completeGraph (Fin (t+3))) (t : Fin (t+3)) ((t+2 : ℕ) : Fin (t+3))) := do
  let G := completeGraph (Fin (t+3))
  let path ← Table.follow G (t : Fin (t+3)) ((t+2 : ℕ) : Fin (t+3)) b.interior
  if nd : path.support.Nodup then
    return ⟨(Table.cycles G b.rows : Multiset _),path,by simpa only [Walk.isPath_def] using nd⟩
  else none

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private def Base.Valid {t : ℕ} (b : Base t) : Prop :=
  match b.read with
  | none => False
  | some p =>
    Fast.Valid (Fast.family p.cycles + (p.path.edges : Multiset _) +
      {s((t : Fin (t+3)),((t+2 : ℕ) : Fin (t+3)))}) S o t ∧
    lengths p.cycles = parts b.x b.y b.z ∧ p.path.length+1=t ∧ ∀ v ∈ p.path.support, 3≤v.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
local instance {t : ℕ} (b : Base t) : Decidable b.Valid := by
  unfold Base.Valid
  split <;> infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem starBasesChecked (t : ℕ) (lo : 11≤t) (hi : t≤16) : ∀ b ∈ starBases t, b.Valid := by
  interval_cases t <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem cover (t : ℕ) (lo : 11≤t) (hi : t≤16) :
    ∀ x : Fin 11, ∀ y : Fin 9, ∀ z : Fin 7, 3*x.val+4*y.val+5*z.val=2*t →
      ∃ b ∈ starBases t, b.x=x.val ∧ b.y=y.val ∧ b.z=z.val := by
  interval_cases t <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem star_base (t x y z : ℕ) (lo : 11≤t) (hi : t≤16) (sum : 3*x+4*y+5*z=2*t) :
    ∃ p : Marked (completeGraph (Fin (t+3))) (window (t+3) S o t)
        (t : Fin (t+3)) ((t+2 : ℕ) : Fin (t+3)),
      lengths p.piece.cycles=parts x y z ∧ p.piece.path.length+1=t ∧
      ∀ v∈p.piece.path.support, 3≤v.val := by
  obtain ⟨b,hb,bx,by',bz⟩ := cover t lo hi ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ sum
  have good := starBasesChecked t lo hi b hb
  unfold Base.Valid at good
  split at good
  · contradiction
  next p h =>
    refine ⟨⟨p,?_,?_⟩,by simpa only [bx,by',bz] using good.2.1,good.2.2⟩
    · intro he
      have eq := congrArg Fin.val he
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show t+2<t+3 by omega),
        Nat.mod_eq_of_lt (show t<t+3 by omega)] at eq
      omega
    · intro e
      induction e using Sym2.ind with
      | h i j =>
        have eq := Fast.valid_count good.1 i j
        simp only [Multiset.count_add,Fast.count_family,Multiset.coe_count,Multiset.count_singleton] at eq
        by_cases adj : (window (t+3) S o t).Adj i j <;> simpa [edgeCount,adj,OpenPiece.uses,eq_comm] using eq

end TwoHams.JGraph.Width3
end

/- JGraph3Extensions -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 10000 in
private def readArm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (via : List V) : Option (G.Walk u v) :=
  if h : u=v ∧ via=[] then some (by rw [←h.1])
  else Table.follow G u v via

set_option maxRecDepth 10000 in
def makeArms {k : ℕ} (a u v b : Fin k)
    (left right : List (Fin k)) (rows : List (List (Fin k))) :
    Option (Arms (completeGraph (Fin k)) a u v b) := do
  let l ← readArm (completeGraph (Fin k)) a u left
  let r ← readArm (completeGraph (Fin k)) v b right
  if h : l.support.Nodup ∧ r.support.Nodup then
    return ⟨(Table.cycles (completeGraph (Fin k)) rows : Multiset _),l,r,by simpa only [Walk.isPath_def] using h.1,by simpa only [Walk.isPath_def] using h.2⟩
  else none

set_option maxRecDepth 10000 in
def certify {k t : ℕ} {a u v b : Fin k}
    (q : Arms (completeGraph (Fin k)) a u v b) (ne : b ≠ a)
    (cover : ∀ i j : Fin k,
      q.uses s(i,j) + (if s(i,j)=s(a,b) then 1 else 0) =
      (if (window k S o t).Adj i j then 1 else 0) + (if s(i,j)=s(u,v) then 1 else 0)) :
    Extension (completeGraph (Fin k)) (window k S o t) a u v b :=
  ⟨q,ne,by
    intro e
    induction e using Sym2.ind with
    | h i j =>
      have h := cover i j
      by_cases adj : (window k S o t).Adj i j
      · simpa [edgeCount,adj] using h
      · simpa [edgeCount,adj] using h⟩

set_option maxRecDepth 10000 in
private def five := (makeArms (7 : Fin 8) 0 2 5 [4,6,3] []
  [[0,1,4,3,2],[1,2,4,5,3]]).get (by decide)

set_option maxRecDepth 10000 in
private def triangles := (makeArms (6 : Fin 9) 0 2 8 [3] [4,7,5]
  [[0,1,2],[1,3,4],[2,3,5],[4,6,5]]).get (by decide)

set_option maxRecDepth 10000 in
private def squares := (makeArms (6 : Fin 9) 0 2 8 [3] [4,7,5]
  [[0,1,3,2],[1,2,5,4],[3,4,6,5]]).get (by decide)

set_option maxRecDepth 10000 in
theorem pentagon_extension :
    ∃ q : Extension (completeGraph (Fin 8)) (window 8 S o 5) 7 0 2 5,
      lengths q.arms.cycles = parts 0 0 2 ∧ q.arms.left.length+q.arms.right.length=5 ∧
      q.arms.left.support = [7,4,6,3,0] ∧ q.arms.right.support = [2,5] := by
  exact ⟨certify five (by decide) (by decide +kernel),by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 10000 in
theorem triangle_extension :
    ∃ q : Extension (completeGraph (Fin 9)) (window 9 S o 6) 6 0 2 8,
      lengths q.arms.cycles = parts 4 0 0 ∧ q.arms.left.length+q.arms.right.length=6 ∧
      q.arms.left.support = [6,3,0] ∧ q.arms.right.support = [2,4,7,5,8] := by
  exact ⟨certify triangles (by decide) (by decide +kernel),by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 10000 in
theorem square_extension :
    ∃ q : Extension (completeGraph (Fin 9)) (window 9 S o 6) 6 0 2 8,
      lengths q.arms.cycles = parts 0 3 0 ∧ q.arms.left.length+q.arms.right.length=6 ∧
      q.arms.left.support = [6,3,0] ∧ q.arms.right.support = [2,4,7,5,8] := by
  exact ⟨certify squares (by decide) (by decide +kernel),by decide,by decide,by decide,by decide⟩

end TwoHams.JGraph.Width3
end

/- JGraph3Star -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

def Band {n : ℕ} [NeZero n] (a b : ℕ) (v : Fin n) : Prop :=
  ∃ i, a ≤ i ∧ i<b ∧ (i : Fin n)=v

theorem band_disjoint {n a b c : ℕ} [NeZero n] {v : Fin n} (room : c ≤ a+n)
    (h : Band a b v) (g : Band b c v) : False := by
  obtain ⟨i,il,ih,eq⟩ := h
  obtain ⟨j,jl,jh,eq'⟩ := g
  have p : ((a+(i-a) : ℕ) : Fin n) = ((a+(j-a) : ℕ) : Fin n) := by
    simpa only [show a+(i-a)=i by omega,show a+(j-a)=j by omega] using eq.trans eq'.symm
  push_cast at p
  have e := congrArg Fin.val (add_left_cancel p)
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i-a<n by omega),
    Nat.mod_eq_of_lt (show j-a<n by omega)] at e
  omega

structure Star (n t x y z : ℕ) [NeZero n] (extra : Multiset ℕ := 0) where
  mark : Marked (completeGraph (Fin n)) (block n S o 0 t) (t : Fin n) ((t+2 : ℕ) : Fin n)
  sizes : lengths mark.piece.cycles = parts x y z + extra
  length : mark.piece.path.length+1=t
  vertices : ∀ v ∈ mark.piece.path.support, Band 3 (t+3) v

private theorem short {n : ℕ} (hn : 7 ≤ n) : Short n S := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

private theorem bound (t : ℕ) : ∀ d ∈ S, t+o d+d ≤ t+3 := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl <;> simp [o]

private theorem embed_nat {n k : ℕ} [NeZero n] [NeZero k] (start v : ℕ)
    (hk : k ≤ n) (hv : v<k) : windowEmbedding start hk (v : Fin k) = ((start+v : ℕ) : Fin n) := by
  change (start : Fin n)+(((v : Fin k).val : ℕ) : Fin n) = _
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt hv,Nat.cast_add]

private theorem base_in {n : ℕ} [NeZero n] (t x y z : ℕ)
    (lo : 11 ≤ t) (hi : t ≤ 16) (sum : 3*x+4*y+5*z=2*t) (space : t+3 ≤ n) : Nonempty (Star n t x y z) := by
  let f := windowEmbedding 0 space
  obtain ⟨p,size,len,verts⟩ := star_base t x y z lo hi sum
  have eq := map_window (short (by omega : 7 ≤ n)) o space (bound t) 0
  have e₁ : f (t : Fin (t+3))=(t : Fin n) := by simpa [f] using embed_nat 0 t space (by omega)
  have e₂ : f ((t+2 : ℕ) : Fin (t+3))=((t+2 : ℕ) : Fin n) := by
    simpa [f] using embed_nat 0 (t+2) space (by omega)
  have build {B : SimpleGraph (Fin n)} {u v : Fin n} (q : Marked (completeGraph (Fin n)) B u v)
      (hB : B=block n S o 0 t) (hu : u=(t:Fin n)) (hv : v=((t+2:ℕ):Fin n))
      (sz : lengths q.piece.cycles = parts x y z) (l : q.piece.path.length+1=t)
      (support : ∀ i∈q.piece.path.support, Band 3 (t+3) i) : Nonempty (Star n t x y z) := by
    subst B u v
    exact ⟨⟨q,by simpa using sz,l,support⟩⟩
  refine build (p.map f) eq e₁ e₂ ?_ ?_ ?_
  · exact (p.piece.map_lengths f).trans size
  · simpa only [Marked.map,OpenPiece.map_length] using len
  · intro i h
    change i∈(p.piece.map f).path.support at h
    rw [OpenPiece.map_support,List.mem_map] at h
    obtain ⟨j,hj,rfl⟩ := h
    refine ⟨j.val,verts j hj,j.isLt,?_⟩
    change (j.val:Fin n) = (0:Fin n)+(j.val:Fin n)
    simp

structure Bridge (d gain x y z : ℕ) where
  a : Fin (d+3)
  b : Fin (d+3)
  patch : Extension (completeGraph (Fin (d+3))) (window (d+3) S o d) a 0 2 b
  sizes : lengths patch.arms.cycles=parts x y z
  length : patch.arms.left.length+patch.arms.right.length=gain
  leftFresh : ∀ v∈patch.arms.left.support, v=0 ∨ 3 ≤ v.val
  rightFresh : ∀ v∈patch.arms.right.support.tail, 3 ≤ v.val
  separate : patch.arms.left.support.Disjoint patch.arms.right.support.tail

structure Growth (d x y z : ℕ) extends Bridge d d x y z where
  ends : (a.val=d ∧ b.val=d+2) ∨ (a.val=d+2 ∧ b.val=d)

private theorem growth5 : Nonempty (Growth 5 0 0 2) := by
  obtain ⟨q,sz,len,l,r⟩ := pentagon_extension
  exact ⟨⟨⟨7,5,q,sz,len,by rw [l]; decide,by rw [r]; decide,by rw [l,r]; change ∀ v, v ∈ _ → v ∈ _ → False; decide⟩,Or.inr ⟨rfl,rfl⟩⟩⟩

private theorem growth3 : Nonempty (Growth 6 4 0 0) := by
  obtain ⟨q,sz,len,l,r⟩ := triangle_extension
  exact ⟨⟨⟨6,8,q,sz,len,by rw [l]; decide,by rw [r]; decide,by rw [l,r]; change ∀ v, v ∈ _ → v ∈ _ → False; decide⟩,Or.inl ⟨rfl,rfl⟩⟩⟩

private theorem growth4 : Nonempty (Growth 6 0 3 0) := by
  obtain ⟨q,sz,len,l,r⟩ := square_extension
  exact ⟨⟨⟨6,8,q,sz,len,by rw [l]; decide,by rw [r]; decide,by rw [l,r]; change ∀ v, v ∈ _ → v ∈ _ → False; decide⟩,Or.inl ⟨rfl,rfl⟩⟩⟩

private def mixedArms := (makeArms (6 : Fin 9) 0 2 8 [3] [4,7,5]
  [[0,1,3,2],[1,2,5,3,4],[4,5,6]]).get (by decide)

private theorem growthMixed : Nonempty (Growth 6 1 1 1) := by
  let q := certify (t:=6) mixedArms (by decide) (by decide +kernel)
  exact ⟨⟨⟨6,8,q,by decide,by decide,by decide,by decide,by
    change ∀ v : Fin 9, v ∈ [6,3,0] → v ∈ [4,7,5,8] → False; decide⟩,Or.inl ⟨rfl,rfl⟩⟩⟩

private def flip {V : Type*} [DecidableEq V] {K B : SimpleGraph V} {u v : V}
    (p : Marked K B u v) : Marked K B v u where
  piece := ⟨p.piece.cycles,p.piece.path.reverse,p.piece.simple.reverse⟩
  closing := p.closing.symm
  cover e := by
    simpa only [OpenPiece.uses,Walk.edges_reverse,List.count_reverse,
      Sym2.eq_swap (a:=v) (b:=u)] using p.cover e

theorem Star.attach {n t x y z d gain i j l : ℕ} [NeZero n] {extra : Multiset ℕ} (p : Star n t x y z extra)
    (g : Bridge d gain i j l) (ht : 7 ≤ t) (room : t+d ≤ n) :
    ∃ R : Marked (completeGraph (Fin n)) (block n S o 0 (t+d))
        ((t+g.a.val:ℕ):Fin n) ((t+g.b.val:ℕ):Fin n),
      lengths R.piece.cycles=parts (x+i) (y+j) (z+l) + extra ∧ R.piece.path.length+1=t+gain ∧
      ∀ v∈R.piece.path.support, Band 3 (t+d+3) v := by
  have hk : d+3 ≤ n := by omega
  let f := windowEmbedding t hk
  have fv (s : Fin (d+3)) : f s = ((t+s.val : ℕ) : Fin n) := by
    change (t:Fin n)+(s.val:Fin n) = _
    rw [Nat.cast_add]
  have f₀ : f 0 = (t:Fin n) := by simp [fv]
  have f₂ : f 2 = ((t+2:ℕ):Fin n) := by
    exact embed_nat t 2 hk (by omega)
  have old : ∃ P : Marked (completeGraph (Fin n)) (block n S o 0 t) (f 0) (f 2),
      lengths P.piece.cycles = parts x y z + extra ∧ P.piece.path.length+1=t ∧
      ∀ v ∈ P.piece.path.support, Band 3 (t+3) v := by
    rw [f₀,f₂]
    exact ⟨p.mark,p.sizes,p.length,p.vertices⟩
  obtain ⟨P,sz,len,supp⟩ := old
  let Q := g.patch.map f
  have ls : Q.arms.left.support=g.patch.arms.left.support.map f :=
    g.patch.arms.left.support_map _
  have rs : Q.arms.right.support=g.patch.arms.right.support.map f :=
    g.patch.arms.right.support_map _
  have rst : Q.arms.right.support.tail=g.patch.arms.right.support.tail.map f := by
    rw [rs]; cases g.patch.arms.right.support <;> rfl
  have newBand (s : Fin (d+3)) (lo : 3 ≤ s.val) : Band (t+3) (t+d+3) (f s) :=
    ⟨t+s.val,by omega,by have := s.isLt; omega,(fv s).symm⟩
  have left : Q.arms.left.support.Disjoint P.piece.path.support.tail := by
    intro v hv hp
    rw [ls,List.mem_map] at hv
    obtain ⟨s,hs,rfl⟩ := hv
    rcases g.leftFresh s hs with rfl|fresh
    · have nd := P.piece.simple.support_nodup
      rw [←P.piece.path.cons_tail_support] at nd
      exact (List.nodup_cons.mp nd).1 hp
    · exact band_disjoint (by omega) (supp _ (List.mem_of_mem_tail hp)) (newBand s fresh)
  have right : (Q.arms.left.append P.piece.path).support.Disjoint Q.arms.right.support.tail := by
    intro v hv hr
    rw [rst,List.mem_map] at hr
    obtain ⟨s,hs,rfl⟩ := hr
    rcases (Walk.mem_support_append_iff ..).mp hv with h|h
    · rw [ls,List.mem_map] at h
      obtain ⟨s',h',he⟩ := h
      exact g.separate (f.injective he ▸ h') hs
    · exact band_disjoint (by omega) (supp _ h) (newBand s (g.rightFresh _ hs))
  have eqT := map_window (short (by omega : 7 ≤ n)) o hk (bound d) t
  obtain ⟨split,dis⟩ := split_block (short (by omega : 7 ≤ n)) o (a:=0) (t:=t) (u:=d) (by omega)
  simp only [Nat.zero_add] at split dis
  rw [←eqT] at split dis
  let R := P.extend Q dis left right
  have szR : lengths R.piece.cycles=parts (x+i) (y+j) (z+l) + extra := by
    change lengths (P.piece.cycles+Q.arms.cycles) = _
    rw [parts_add]
    change (P.piece.cycles+Q.arms.cycles).map _ = _
    rw [Multiset.map_add]
    change lengths P.piece.cycles + lengths Q.arms.cycles = _
    have qs : lengths Q.arms.cycles = parts i j l := (g.patch.arms.map_lengths f).trans g.sizes
    rw [sz,qs,add_right_comm]
  have lenR : R.piece.path.length+1=t+gain := by
    have both := P.piece.extend_length Q.arms left right
    have l₁ : Q.arms.left.length=g.patch.arms.left.length := Walk.length_map ..
    have l₂ : Q.arms.right.length=g.patch.arms.right.length := Walk.length_map ..
    change (P.piece.extend Q.arms left right).path.length+1=_
    rw [both,l₁,l₂]
    have := g.length
    omega
  have inside (s : Fin (d+3)) : Band 3 (t+d+3) (f s) :=
    ⟨t+s.val,by omega,by have := s.isLt; omega,(fv s).symm⟩
  have verts : ∀ v ∈ R.piece.path.support, Band 3 (t+d+3) v := by
    intro v hv
    change v∈((Q.arms.left.append P.piece.path).append Q.arms.right).support at hv
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,ls,rs] at hv
    rcases hv with (h|h)|h
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h; exact inside s
    · obtain ⟨s,lo,hi,e⟩ := supp _ h; exact ⟨s,lo,by omega,e⟩
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h; exact inside s
  rw [←fv g.a,←fv g.b,split]
  exact ⟨R,szR,lenR,verts⟩

theorem Star.grow {n t x y z d i j l : ℕ} [NeZero n] {extra : Multiset ℕ} (p : Star n t x y z extra)
    (g : Growth d i j l) (ht : 7 ≤ t) (room : t+d ≤ n) :
    Nonempty (Star n (t+d) (x+i) (y+j) (z+l) extra) := by
  obtain ⟨R,szR,lenR,verts⟩ := p.attach g.toBridge ht room
  have finish {B : SimpleGraph (Fin n)} {u v : Fin n} (R' : Marked (completeGraph (Fin n)) B u v)
      (hb : B=block n S o 0 (t+d)) (hu : u=((t+d:ℕ):Fin n)) (hv : v=((t+d+2:ℕ):Fin n))
      (hsize : lengths R'.piece.cycles=parts (x+i) (y+j) (z+l) + extra) (hlen : R'.piece.path.length+1=t+d)
      (hverts : ∀ v∈R'.piece.path.support, Band 3 (t+d+3) v) :
      Nonempty (Star n (t+d) (x+i) (y+j) (z+l) extra) := by
    subst B u v
    exact ⟨⟨R',hsize,hlen,hverts⟩⟩
  rcases g.ends with ⟨a,b⟩|⟨a,b⟩
  · exact finish R rfl (by rw [a]) (by rw [b,Nat.add_assoc]) szR lenR verts
  · refine finish (flip R) rfl (by rw [b]) (by rw [a,Nat.add_assoc]) szR ?_ ?_
    · simpa [flip] using lenR
    · simpa [flip] using verts

theorem star_with_room {n : ℕ} [NeZero n] (t x y z : ℕ) (lo : 11 ≤ t) (hi : t ≤ n)
    (weight : 3*x+4*y+5*z=2*t) (fits : t ≤ 16 → t+3 ≤ n) : Nonempty (Star n t x y z) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases base : t ≤ 16
    · exact base_in t x y z lo base weight (fits base)
    by_cases enough : 2 ≤ z
    · obtain ⟨s⟩ := ih (t-5) (by omega) x y (z-2) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨g⟩ := growth5
      simpa only [Nat.sub_add_cancel (by omega : 5 ≤ t),Nat.add_zero,Nat.sub_add_cancel enough]
        using s.grow g (by omega) (by omega)
    by_cases squares : 3 ≤ y
    · obtain ⟨s⟩ := ih (t-6) (by omega) x (y-3) z (by omega) (by omega) (by omega) (by omega)
      obtain ⟨g⟩ := growth4
      simpa only [Nat.sub_add_cancel (by omega : 6 ≤ t),Nat.add_zero,Nat.sub_add_cancel squares]
        using s.grow g (by omega) (by omega)
    have tri : 4 ≤ x := by omega
    obtain ⟨s⟩ := ih (t-6) (by omega) (x-4) y z (by omega) (by omega) (by omega) (by omega)
    obtain ⟨g⟩ := growth3
    simpa only [Nat.sub_add_cancel (by omega : 6 ≤ t),Nat.add_zero,Nat.sub_add_cancel tri]
      using s.grow g (by omega) (by omega)


theorem Star.finish {n t x y z : ℕ} [NeZero n] (s : Star n t x y z) (lo : 3 ≤ t) :
    Realizes (block n S o 0 t) (parts x y z+{t}) := by
  have len := s.length
  simpa only [s.sizes,len,add_zero] using s.mark.finish_block (by omega)

theorem hamilton_middle_of_near {n k : ℕ} [NeZero n] (hn : 15 ≤ n) (hk : 6 ≤ k) (kn : k<n)
    (near : ∀ t x y z, k<t → t ≤ k+6 → t ≤ n → 3*x+4*y+5*z+k=2*t →
      Nonempty (Star n t x y z {k}))
    (x y z : ℕ) (weight : 3*x+4*y+5*z+k=2*n) :
    Realizes (Circulant n (jumps 3)) (parts x y z+{k}+{n}) := by
  have solve (t i j l : ℕ) (kt : k<t) (room : t ≤ n) (wt : 3*i+4*j+5*l+k=2*t) :
      Nonempty (Star n t i j l {k}) := by
    induction t using Nat.strong_induction_on generalizing i j l with
    | h t ih =>
      by_cases close : t ≤ k+6
      · exact near t i j l kt close room wt
      have extend (d a b c : ℕ) (g : Nonempty (Growth d a b c))
          (dp : 0<d) (ds : d ≤ 6) (ai : a ≤ i) (bj : b ≤ j) (cl : c ≤ l)
          (sz : 3*a+4*b+5*c=2*d) : Nonempty (Star n t i j l {k}) := by
        obtain ⟨p⟩ := ih (t-d) (by omega) (i-a) (j-b) (l-c) (by omega) (by omega) (by
          rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]; omega)
        obtain ⟨G⟩ := g
        simpa only [Nat.sub_add_cancel (by omega : d ≤ t),Nat.sub_add_cancel ai,
          Nat.sub_add_cancel bj,Nat.sub_add_cancel cl] using p.grow G (by omega) (by omega)
      by_cases quint : 2 ≤ l
      · exact extend 5 0 0 2 growth5 (by decide) (by decide) (by omega) (by omega) quint rfl
      by_cases square : 3 ≤ j
      · exact extend 6 0 3 0 growth4 (by decide) (by decide) (by omega) square (by omega) rfl
      by_cases tri : 4 ≤ i
      · exact extend 6 4 0 0 growth3 (by decide) (by decide) tri (by omega) (by omega) rfl
      exact extend 6 1 1 1 growthMixed (by decide) (by decide) (by omega) (by omega) (by omega) rfl
  obtain ⟨p⟩ := solve n x y z kn le_rfl weight
  have len := p.length
  have h := p.mark.finish_block (by omega)
  simpa only [full (short (by omega : 7 ≤ n)),show jumps 3=S by decide,p.sizes,len] using h

end TwoHams.JGraph.Width3
end
/- JGraphMass -/
section
open SimpleGraph

namespace TwoHams.JGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def atom (u v : V) (e : Sym2 V) : ℕ := if e=s(u,v) then 1 else 0

open Classical in
noncomputable def pushMass (f : V ↪ W) (F : Sym2 V → ℕ) (e : Sym2 W) :=
  if h : ∃ z, f.sym2Map z=e then F h.choose else 0

omit [DecidableEq V] [DecidableEq W] in
theorem push_hit (f : V ↪ W) (F : Sym2 V → ℕ) (e : Sym2 V) :
    pushMass f F (f.sym2Map e)=F e := by
  have h : ∃ z, f.sym2Map z=f.sym2Map e := ⟨e,rfl⟩
  simp only [pushMass,dif_pos h,f.sym2Map.injective h.choose_spec]

omit [DecidableEq V] [DecidableEq W] in
theorem push_miss (f : V ↪ W) (F : Sym2 V → ℕ) (e : Sym2 W) (h : ∀z, f.sym2Map z≠e) :
    pushMass f F e=0 := dif_neg (by simpa using h)

omit [DecidableEq V] [DecidableEq W] in
theorem push_add (f : V ↪ W) (A B : Sym2 V → ℕ) :
    pushMass f (A+B) = pushMass f A + pushMass f B := by
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h; simp only [Pi.add_apply,push_hit]
  · push Not at h; simp only [Pi.add_apply,push_miss _ _ _ h,Nat.zero_add]

theorem push_atom (f : V ↪ W) (u v : V) : pushMass f (atom u v) = atom (f u) (f v) := by
  funext e
  have image : s(f u,f v)=f.sym2Map s(u,v) := rfl
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h
    simp only [push_hit,atom,image,f.sym2Map.injective.eq_iff]
  · push Not at h
    simp only [push_miss _ _ _ h,atom,image,if_neg (h s(u,v)).symm]

omit [DecidableEq V] [DecidableEq W] in
theorem push_graph (f : V ↪ W) (B : SimpleGraph V) :
    pushMass f (edgeCount B)=edgeCount (B.map f) := by
  classical
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h
    simp only [push_hit,edgeCount,edgeSet_map,Set.mem_image,f.sym2Map.injective.eq_iff,exists_eq_right]
  · push Not at h
    simp only [push_miss _ _ _ h,edgeCount,edgeSet_map,Set.mem_image,h,and_false,exists_false,if_false]

theorem push_piece (f : V ↪ W) {a b} (p : OpenPiece (completeGraph V) a b) :
    pushMass f p.uses = (p.map f).uses := by
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h; rw [push_hit,OpenPiece.map_uses]
  · push Not at h; rw [push_miss _ _ _ h,p.outside _ _ h]

theorem push_arms (f : V ↪ W) {a u v b} (q : Arms (completeGraph V) a u v b) :
    pushMass f q.uses = (q.map f).uses := by
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h; rw [push_hit,Arms.map_uses]
  · push Not at h; rw [push_miss _ _ _ h,q.outside _ _ h]

end TwoHams.JGraph
end

/- JGraphRoutes -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph
open Width3

structure Trace (V : Type*) where
  u : V
  v : V
  p : OpenPiece (completeGraph V) u v

def Trace.flip {V : Type*} (P : Trace V) : Trace V :=
  ⟨P.v,P.u,⟨P.p.cycles,P.p.path.reverse,P.p.simple.reverse⟩⟩

theorem Trace.flip_uses {V : Type*} [DecidableEq V] (P : Trace V) : P.flip.p.uses=P.p.uses := by
  funext e
  simp [flip,OpenPiece.uses]

structure Lane (s : ℕ) where
  a : Fin s
  i : Fin s
  j : Fin s
  b : Fin s
  arms : Arms (completeGraph (Fin s)) a i j b

def Lane.Fresh {s} (L : Lane s) (cut : ℕ := 3) : Prop :=
  (∀ v∈L.arms.left.support, v=L.i ∨ cut ≤ v.val) ∧
  (∀ v∈L.arms.right.support.tail, cut ≤ v.val) ∧
  (∀ v : Fin s, v∈L.arms.left.support → v∈L.arms.right.support.tail → False)

instance {s} (L : Lane s) (cut : ℕ) : Decidable (L.Fresh cut) := by unfold Lane.Fresh; infer_instance

def Lane.Within {s} (L : Lane s) (lo hi : ℕ) : Prop :=
  ∀ v ∈ L.arms.left.support ++ L.arms.right.support, lo ≤ v.val ∧ v.val<hi

instance {s} (L : Lane s) (lo hi : ℕ) : Decidable (L.Within lo hi) := by unfold Lane.Within; infer_instance

theorem window_val {n s : ℕ} [NeZero n] (t : ℕ) (fit : s ≤ n) (v : Fin s) :
    windowEmbedding t fit v=((t+v.val:ℕ):Fin n) := by
  change (t:Fin n)+(v.val:Fin n) = _
  rw [Nat.cast_add]

def Trace.InBand {n : ℕ} [NeZero n] (P : Trace (Fin n)) (lo hi : ℕ) :=
  ∀ v ∈ P.p.path.support, Band lo hi v

theorem Lane.route {n s : ℕ} [NeZero n] {t low lo hi cut : ℕ} (L : Lane s)
    (P : Trace (Fin n)) (fit : s ≤ n) (fresh : L.Fresh cut) (allowed : L.Within lo hi)
    (hu : P.u=windowEmbedding t fit L.i) (hv : P.v=windowEmbedding t fit L.j)
    (old : P.InBand low (t+cut)) (start : low ≤ t+lo) (room : t+hi ≤ low+n)
    (roomOld : cut ≤ hi) :
    ∃ R : Trace (Fin n), R.u=windowEmbedding t fit L.a ∧ R.v=windowEmbedding t fit L.b ∧
      R.p.uses = P.p.uses+(L.arms.map (windowEmbedding t fit)).uses ∧
      lengths R.p.cycles=lengths P.p.cycles+lengths L.arms.cycles ∧
      R.p.path.length=P.p.path.length+L.arms.left.length+L.arms.right.length ∧
      R.InBand low (t+hi) := by
  let f := windowEmbedding t fit
  obtain ⟨u,v,p⟩ := P
  dsimp only at hu hv
  subst u v
  let Q := L.arms.map f
  have ls : Q.left.support = L.arms.left.support.map f := L.arms.left.support_map _
  have rs : Q.right.support = L.arms.right.support.map f := L.arms.right.support_map _
  have rt : Q.right.support.tail = L.arms.right.support.tail.map f := by
    rw [rs]; cases L.arms.right.support <;> rfl
  have range (v : Fin s) (h : v∈L.arms.left.support ∨ v∈L.arms.right.support) :
      Band low (t+hi) (f v) ∧ (cut ≤ v.val → Band (t+cut) (t+hi) (f v)) := by
    obtain ⟨lb,ub⟩ := allowed v (List.mem_append.mpr h)
    exact ⟨⟨_,by omega,by omega,(window_val ..).symm⟩,
      fun h => ⟨_,by omega,by omega,(window_val ..).symm⟩⟩
  have first : Q.left.support.Disjoint p.path.support.tail := by
    intro v l h
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp (ls ▸ l)
    rcases fresh.1 i mem with e|gt
    · subst i
      have nd := p.simple.support_nodup
      rw [←p.path.cons_tail_support] at nd
      exact (List.nodup_cons.mp nd).1 h
    · exact band_disjoint room (old _ (List.mem_of_mem_tail h)) ((range i (.inl mem)).2 gt)
  have last : (Q.left.append p.path).support.Disjoint Q.right.support.tail := by
    intro v h r
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp (rt ▸ r)
    rcases (Walk.mem_support_append_iff ..).mp h with hl|hp
    · obtain ⟨j,hj,eq⟩ := List.mem_map.mp (ls ▸ hl)
      exact fresh.2.2 i (f.injective eq ▸ hj) mem
    · exact band_disjoint room (old _ hp) ((range i (.inr (List.mem_of_mem_tail mem))).2 (fresh.2.1 i mem))
  let R := p.extend Q first last
  refine ⟨⟨_,_,R⟩,rfl,rfl,funext (p.extend_uses Q first last),?_,?_,?_⟩
  · change (p.cycles+Q.cycles).map _ = _
    rw [Multiset.map_add]
    exact congrArg (lengths p.cycles + ·) (L.arms.map_lengths f)
  · exact (p.extend_length Q first last).trans (by
      change _+Q.left.length+Q.right.length=_
      rw [show Q.left.length=L.arms.left.length from Walk.length_map ..,
        show Q.right.length=L.arms.right.length from Walk.length_map ..])
  · intro v h
    change v∈((Q.left.append p.path).append Q.right).support at h
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,ls,rs] at h
    rcases h with (h|h)|h
    · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h; exact (range i (.inl mem)).1
    · obtain ⟨i,lb,ub,eq⟩ := old _ h; exact ⟨i,lb,by omega,eq⟩
    · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h; exact (range i (.inr mem)).1

theorem Trace.align {n : ℕ} [NeZero n] (P : Trace (Fin n)) (u v : Fin n)
    (ends : (P.u=u ∧ P.v=v) ∨ (P.u=v ∧ P.v=u)) (lo hi : ℕ) (inside : P.InBand lo hi) :
    ∃ R : Trace (Fin n), R.u=u ∧ R.v=v ∧ R.p.uses=P.p.uses ∧
      lengths R.p.cycles=lengths P.p.cycles ∧ R.p.path.length=P.p.path.length ∧ R.InBand lo hi := by
  rcases ends with ⟨a,b⟩|⟨b,a⟩
  · exact ⟨P,a,b,rfl,rfl,rfl,inside⟩
  · exact ⟨P.flip,a,b,P.flip_uses,rfl,Walk.length_reverse _,by simpa [flip,InBand] using inside⟩

theorem Trace.seal {V : Type*} [DecidableEq V] [Fintype V] (R : Trace V)
    (away : R.v≠R.u) (long : 1<R.p.path.length) :
    ∃ c : SimpleGraph.Cycle (completeGraph V), c.length=R.p.path.length+1 ∧
      ∀ e, (if e∈c.edges then 1 else 0) =
        R.p.path.edges.count e + (if e=s(R.u,R.v) then 1 else 0) := by
  have adj : (completeGraph V).Adj R.v R.u := away
  have sep : R.p.path.support.tail.Disjoint adj.toWalk.support.tail := by
    have nd := R.p.simple.support_nodup
    rw [←R.p.path.cons_tail_support] at nd
    simpa using (List.nodup_cons.mp nd).1
  let c := R.p.close adj.toWalk adj.isPath_toWalk sep (Or.inl long)
  refine ⟨c,by simp [c,OpenPiece.close,SimpleGraph.Cycle.length],?_⟩
  intro e
  have eq : c.edges = R.p.path.edges++[s(R.u,R.v)] := by
    rw [←Sym2.eq_swap (a:=R.v) (b:=R.u)]
    exact Walk.edges_append ..
  have counts : (if e∈c.edges then 1 else 0) = c.edges.count e := by
    by_cases mem : e∈c.edges
    · rw [if_pos mem]; exact (List.count_eq_one_of_mem c.isCycle.isTrail.edges_nodup mem).symm
    · simp [mem,List.count_eq_zero.mpr mem]
  rw [counts,eq,List.count_append]
  by_cases h : e=s(R.u,R.v) <;> simp_all [eq_comm]

def Lane.first {s : ℕ} (L : Lane s) := min L.a.val L.b.val
def Lane.last {s : ℕ} (L : Lane s) := max L.a.val L.b.val

theorem Lane.route_ordered {n s : ℕ} [NeZero n] {t low lo hi cut : ℕ} (L : Lane s)
    (P : Trace (Fin n)) (fit : s ≤ n) (fresh : L.Fresh cut) (allowed : L.Within lo hi)
    (hu : P.u=((t+L.i.val:ℕ):Fin n)) (hv : P.v=((t+L.j.val:ℕ):Fin n))
    (old : P.InBand low (t+cut)) (start : low ≤ t+lo) (room : t+hi ≤ low+n) (sz : cut ≤ hi) :
    ∃ R : Trace (Fin n), R.u=((t+L.first:ℕ):Fin n) ∧ R.v=((t+L.last:ℕ):Fin n) ∧
      R.p.uses=P.p.uses+(L.arms.map (windowEmbedding t fit)).uses ∧
      lengths R.p.cycles=lengths P.p.cycles+lengths L.arms.cycles ∧
      R.p.path.length=P.p.path.length+(L.arms.left.length+L.arms.right.length) ∧
      R.InBand low (t+hi) := by
  obtain ⟨T,ta,tb,use,size,len,band⟩ := L.route P fit fresh allowed
    (hu.trans (window_val ..).symm) (hv.trans (window_val ..).symm) old start room sz
  rw [window_val] at ta tb
  have ends : (T.u=((t+L.first:ℕ):Fin n) ∧ T.v=((t+L.last:ℕ):Fin n)) ∨
      (T.u=((t+L.last:ℕ):Fin n) ∧ T.v=((t+L.first:ℕ):Fin n)) := by
    rcases le_total L.a.val L.b.val with h|h
    · exact Or.inl (by simpa [first,last,min_eq_left h,max_eq_right h] using And.intro ta tb)
    · exact Or.inr (by simpa [first,last,min_eq_right h,max_eq_left h] using And.intro ta tb)
  obtain ⟨R,u,v,e,m,l,b⟩ := T.align _ _ ends _ _ band
  exact ⟨R,u,v,e.trans use,m.trans size,l.trans (by simpa only [add_assoc] using len),b⟩

end TwoHams.JGraph
end

/- JGraphTwin -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

def seam {n : ℕ} [NeZero n] (t : ℕ) : Sym2 (Fin n) → ℕ :=
  atom (t : Fin n) ((t+1:ℕ):Fin n) + atom ((t+1:ℕ):Fin n) ((t+2:ℕ):Fin n)

theorem block_mass {n t d : ℕ} [NeZero n] (hs : Short n S) (room : t+d ≤ n) :
    edgeCount (block n S o 0 (t+d)) = edgeCount (block n S o 0 t)+edgeCount (block n S o t d) := by
  obtain ⟨eq,dis⟩ := split_block hs o (a:=0) (t:=t) (u:=d) (by omega)
  simp only [Nat.zero_add] at eq dis
  classical
  funext e
  have ex : e∈(block n S o 0 t).edgeSet → e∉(block n S o t d).edgeSet :=
    fun h => Set.disjoint_left.mp dis h
  simp only [eq,edgeCount,edgeSet_sup,Set.mem_union,Pi.add_apply]
  split_ifs <;> simp_all

structure Twin (n t k : ℕ) [NeZero n] (m : Multiset ℕ) (B : SimpleGraph (Fin n)) where
  A : Trace (Fin n)
  H : Trace (Fin n)
  au : A.u=(t:Fin n)
  av : A.v=((t+1:ℕ):Fin n)
  hu : H.u=((t+1:ℕ):Fin n)
  hv : H.v=((t+2:ℕ):Fin n)
  size : lengths A.p.cycles+lengths H.p.cycles=m
  lengthA : A.p.path.length=k
  lengthH : H.p.path.length+1=t
  bandA : A.InBand 0 (t+3)
  bandH : H.InBand 3 (t+3)
  cover : A.p.uses+H.p.uses=edgeCount B+seam t

abbrev Prefix (n t k : ℕ) [NeZero n] (m : Multiset ℕ) := Twin n t k m (block n S o 0 t)

structure PairLanes (d hi : ℕ) where
  A : Lane (d+3)
  H : Lane (d+3)
  source : A.i.val=0 ∧ A.j.val=1 ∧ H.i.val=1 ∧ H.j.val=2
  freshA : A.Fresh
  freshH : H.Fresh
  rangeA : A.Within 0 hi
  rangeH : H.Within 1 (d+3)

def PairLanes.mass {d hi} (L : PairLanes d hi) := L.A.arms.uses+L.H.arms.uses
def PairLanes.sizes {d hi} (L : PairLanes d hi) := lengths L.A.arms.cycles+lengths L.H.arms.cycles
def _root_.Asm3.TwoHams.JGraph.Lane.gain {s} (L : Lane s) := L.arms.left.length+L.arms.right.length

structure Routed {n t d k hi : ℕ} [NeZero n] {m : Multiset ℕ}
    (P : Prefix n t k m) (L : PairLanes d hi) (fit : d+3 ≤ n) where
  A : Trace (Fin n)
  H : Trace (Fin n)
  au : A.u=((t+L.A.first:ℕ):Fin n)
  av : A.v=((t+L.A.last:ℕ):Fin n)
  hu : H.u=((t+L.H.first:ℕ):Fin n)
  hv : H.v=((t+L.H.last:ℕ):Fin n)
  size : lengths A.p.cycles+lengths H.p.cycles=m+L.sizes
  lengthA : A.p.path.length=k+L.A.gain
  lengthH : H.p.path.length+1=t+L.H.gain
  bandA : A.InBand 0 (t+hi)
  bandH : H.InBand 3 (t+(d+3))
  cover : A.p.uses+H.p.uses=edgeCount (block n S o 0 t)+seam t+pushMass (windowEmbedding t fit) L.mass

theorem route_pair {n t d k hi : ℕ} [NeZero n] {m : Multiset ℕ}
    (P : Prefix n t k m) (L : PairLanes d hi) (fit : d+3 ≤ n)
    (start : 2 ≤ t) (roomA : t+hi ≤ n) (roomH : t+d ≤ n) (enough : 3 ≤ hi) :
    Nonempty (Routed P L fit) := by
  obtain ⟨s₀,s₁,s₂,s₃⟩ := L.source
  obtain ⟨A,au,av,ac,am,al,ab⟩ := L.A.route_ordered P.A fit L.freshA L.rangeA
    (by simpa only [s₀,Nat.add_zero] using P.au) (by simpa only [s₁] using P.av)
    P.bandA (by omega) (by omega) enough
  obtain ⟨H,hu,hv,hc,hm,hl,hb⟩ := L.H.route_ordered P.H fit L.freshH L.rangeH
    (by simpa only [s₂] using P.hu) (by simpa only [s₃] using P.hv)
    P.bandH (by omega) (by omega) (by omega)
  refine ⟨⟨A,H,au,av,hu,hv,?_,?_,?_,ab,hb,?_⟩⟩
  · rw [am,hm,PairLanes.sizes]
    calc
      _ = (lengths P.A.p.cycles+lengths P.H.p.cycles)+(lengths L.A.arms.cycles+lengths L.H.arms.cycles) := by ac_rfl
      _ = _ := congrArg (· + _) P.size
  · simpa only [P.lengthA,Lane.gain] using al
  · change H.p.path.length+1=t+(L.H.arms.left.length+L.H.arms.right.length)
    have := P.lengthH
    omega
  · rw [ac,hc,←P.cover,PairLanes.mass,push_add,push_arms,push_arms]
    ac_rfl

theorem push_seam {n s : ℕ} [NeZero n] [NeZero s] (t j : ℕ) (fit : s ≤ n) (bound : j+2<s) :
    pushMass (windowEmbedding t fit) (seam (n:=s) j) = seam (n:=n) (t+j) := by
  simp only [seam,push_add,push_atom,window_val,Fin.val_natCast,Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt (show j<s by omega),Nat.mod_eq_of_lt (show j+1<s by omega),Nat.add_assoc]

structure Neutral (d x y z : ℕ) extends PairLanes d (d+3) where
  ends : A.first=d ∧ A.last=d+1 ∧ H.first=d+1 ∧ H.last=d+2
  sizes_eq : toPairLanes.sizes=parts x y z
  gainA : A.gain=d
  gainH : H.gain=d
  budget : toPairLanes.mass+seam 0 = edgeCount (window (d+3) S o d)+seam d

private theorem shortN {n : ℕ} (hn : 7 ≤ n) : Short n S := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

private theorem widthBound (d : ℕ) : ∀ j∈S, d+o j+j ≤ d+3 := by
  intro j hj
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl <;> simp [o]

theorem extend_prefix {n t k d x y z : ℕ} [NeZero n] {m : Multiset ℕ}
    (P : Prefix n t k m) (T : Neutral d x y z) (hn : 7 ≤ n) (st : 2 ≤ t) (room : t+d+3 ≤ n) :
    Nonempty (Prefix n (t+d) (k+d) (m+parts x y z)) := by
  have fit : d+3 ≤ n := by omega
  let f := windowEmbedding t fit
  obtain ⟨R⟩ := route_pair P T.toPairLanes fit st (by omega) (by omega) (by omega)
  obtain ⟨a,b,c,e⟩ := T.ends
  refine ⟨⟨R.A,R.H,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [a] using R.au
  · simpa only [b,Nat.add_assoc] using R.av
  · simpa only [c,Nat.add_assoc] using R.hu
  · simpa only [e,Nat.add_assoc] using R.hv
  · simpa only [T.sizes_eq] using R.size
  · simpa only [T.gainA] using R.lengthA
  · simpa only [T.gainH] using R.lengthH
  · simpa only [Nat.add_assoc] using R.bandA
  · simpa only [Nat.add_assoc] using R.bandH
  · have h := congrArg (pushMass f) T.budget
    simp only [f,push_add,push_graph,push_seam t 0 fit (by omega),Nat.add_zero,
      push_seam t d fit (by omega),map_window (shortN hn) o fit (widthBound d) t] at h
    rw [R.cover,block_mass (shortN hn) (by omega)]
    calc
      _ = edgeCount (block n S o 0 t)+(pushMass f T.toPairLanes.mass+seam t) := by ac_rfl
      _ = _ := by rw [h]; ac_rfl

end TwoHams.JGraph.Width3
end

/- JGraphTwinCap -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

structure EndTile (d x y z r : ℕ) extends PairLanes d d where
  positive : 4 ≤ d
  ends : H.first=d ∧ H.last=d+2
  orderA : A.first<A.last ∧ A.last<d
  sizes_eq : toPairLanes.sizes=parts x y z
  gainA : A.gain+1=r
  gainH : H.gain=d
  budget : toPairLanes.mass + seam 0 + atom (A.first : Fin (d+3)) (A.last : Fin (d+3)) +
    atom (d : Fin (d+3)) ((d+2:ℕ):Fin (d+3)) = edgeCount (window (d+3) S o d)

private theorem shortEnd {n : ℕ} (hn : 7 ≤ n) : Short n S := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

private theorem widthEnd (d : ℕ) : ∀ j∈S, d+o j+j ≤ d+3 := by
  intro j hj
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl <;> simp [o]

theorem close_prefix {n t k d x y z r X Y Z : ℕ} [NeZero n] {m : Multiset ℕ}
    (P : Prefix n t k m) (T : EndTile d x y z r) (hn : 15 ≤ n) (start : 2 ≤ t)
    (fit : d+3 ≤ n) (room : t+d ≤ n) (long : 3 ≤ k+r) (total : m+parts x y z=parts X Y Z) :
    Nonempty (Star n (t+d) X Y Z {k+r}) := by
  let f := windowEmbedding t fit
  have pos := T.positive
  obtain ⟨R⟩ := route_pair P T.toPairLanes fit start room room (by omega)
  obtain ⟨ha,hb⟩ := T.ends
  obtain ⟨ab,bd⟩ := T.orderA
  have au := R.au
  have av := R.av
  have hu : R.H.u=((t+d:ℕ):Fin n) := by simpa only [ha] using R.hu
  have hv : R.H.v=((t+d+2:ℕ):Fin n) := by simpa only [hb,Nat.add_assoc] using R.hv
  have away : R.A.v≠R.A.u := by
    intro bad
    rw [au,av] at bad
    have h := congrArg Fin.val bad
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show t+T.A.last<n by omega),
      Nat.mod_eq_of_lt (show t+T.A.first<n by omega)] at h
    omega
  have al : R.A.p.path.length+1=k+r := by have := T.gainA; have := R.lengthA; omega
  obtain ⟨c,cl,cc⟩ := R.A.seal away (by omega)
  have atomA : pushMass f (atom (T.A.first : Fin (d+3)) (T.A.last : Fin (d+3))) = atom R.A.u R.A.v := by
    rw [push_atom,au,av]
    simp only [f,window_val,Fin.val_natCast,Nat.mod_eq_of_lt (show T.A.last<d+3 by omega),
      Nat.mod_eq_of_lt (show T.A.first<d+3 by omega)]
  have atomH : pushMass f (atom (d : Fin (d+3)) ((d+2:ℕ):Fin (d+3)))=atom R.H.u R.H.v := by
    rw [push_atom,hu,hv]
    simp only [f,window_val,Fin.val_natCast,Nat.mod_eq_of_lt (show d<d+3 by omega),
      Nat.mod_eq_of_lt (show d+2<d+3 by omega),Nat.add_assoc]
  have mass := congrArg (pushMass f) T.budget
  simp only [push_add,push_graph,atomA,atomH] at mass
  have src : pushMass f (seam 0) = seam (n:=n) t := by simpa only [Nat.add_zero] using push_seam t 0 fit (by omega)
  rw [src,map_window (shortEnd (by omega : 7 ≤ n)) o fit (widthEnd d) t] at mass
  let cycles := R.A.p.cycles+R.H.p.cycles+{c}
  let piece : OpenPiece (completeGraph (Fin n)) R.H.u R.H.v :=
    ⟨cycles,R.H.p.path,R.H.p.simple⟩
  have adj : R.H.v≠R.H.u := by
    intro eq
    rw [hu,hv] at eq
    have cast : ((t+d:ℕ):Fin n)+(2:Fin n)=((t+d:ℕ):Fin n)+0 := by simpa only [Nat.cast_add,Nat.cast_ofNat,add_zero] using eq
    have h := congrArg Fin.val (add_left_cancel cast)
    change 2%n=0 at h
    rw [Nat.mod_eq_of_lt (by omega : 2<n)] at h
    omega
  let mark : Marked (completeGraph (Fin n)) (block n S o 0 (t+d)) R.H.u R.H.v := {
    piece := piece
    closing := adj
    cover e := by
      have all := congrFun R.cover e
      have tile := congrFun mass e
      have graph := congrFun (block_mass (shortEnd (by omega : 7 ≤ n)) room) e
      have cycle := cc e
      simp only [f,Pi.add_apply,OpenPiece.uses,atom] at all tile graph
      change (cycles.filter fun c => e∈c.edges).card+R.H.p.path.edges.count e+_ = _
      unfold cycles
      rw [Multiset.filter_add,Multiset.card_add,Multiset.filter_add,Multiset.card_add,Multiset.filter_singleton]
      by_cases hit : e∈c.edges
      · rw [if_pos hit,Multiset.card_singleton]; rw [if_pos hit] at cycle; omega
      · rw [if_neg hit]; rw [if_neg hit] at cycle; change _+0+_+_= _; omega }
  have size : lengths mark.piece.cycles=parts X Y Z+{k+r} := by
    change (R.A.p.cycles+R.H.p.cycles+{c}).map _=_
    rw [Multiset.map_add,Multiset.map_add,Multiset.map_singleton,cl,al]
    change (lengths R.A.p.cycles+lengths R.H.p.cycles)+_=_
    rw [R.size,T.sizes_eq,total]
  have hl : mark.piece.path.length+1=t+d := by simpa only [T.gainH] using R.lengthH
  have verts : ∀ v∈mark.piece.path.support, Band 3 (t+d+3) v := by
    change R.H.InBand 3 (t+d+3)
    simpa only [Nat.add_assoc] using R.bandH
  have finish {u v : Fin n} (M : Marked (completeGraph (Fin n)) (block n S o 0 (t+d)) u v)
      (eu : u=((t+d:ℕ):Fin n)) (ev : v=((t+d+2:ℕ):Fin n))
      (sz : lengths M.piece.cycles=parts X Y Z+{k+r}) (l : M.piece.path.length+1=t+d)
      (vs : ∀ v∈M.piece.path.support, Band 3 (t+d+3) v) : Nonempty (Star n (t+d) X Y Z {k+r}) := by
    subst u v; exact ⟨⟨M,sz,l,vs⟩⟩
  exact finish mark hu hv size hl verts

end TwoHams.JGraph.Width3
end

/- JGraphTwinTiles -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral3A : Lane 9 :=
  ⟨7,0,1,6,(makeArms (7:Fin 9) 0 1 6 [8,5,3] [4]
    [[2,3,4],[5,6,7]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral3H : Lane 9 :=
  ⟨8,1,2,7,(makeArms (8:Fin 9) 1 2 7 [6,3] [5,4]
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral3Pair : PairLanes 6 9 :=
  ⟨neutral3A,neutral3H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem neutral3Checked : ∀ i j : Fin 9,
    neutral3Pair.mass s(i,j)+seam 0 s(i,j) = (if (window 9 S o 6).Adj i j then 1 else 0)+seam 6 s(i,j) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def neutral3 : Neutral 6 2 0 0 := by
  refine ⟨neutral3Pair,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := neutral3Checked i j
    by_cases adj : (window 9 S o 6).Adj i j <;> simpa [edgeCount,adj] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral4A : Lane 7 :=
  ⟨5,0,1,4,(makeArms (5:Fin 7) 0 1 4 [6,3] []
    [[2,3,4,5]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral4H : Lane 7 :=
  ⟨5,1,2,6,(makeArms (5:Fin 7) 1 2 6 [3] [4]
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral4Pair : PairLanes 4 7 :=
  ⟨neutral4A,neutral4H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem neutral4Checked : ∀ i j : Fin 7,
    neutral4Pair.mass s(i,j)+seam 0 s(i,j) = (if (window 7 S o 4).Adj i j then 1 else 0)+seam 4 s(i,j) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def neutral4 : Neutral 4 0 1 0 := by
  refine ⟨neutral4Pair,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := neutral4Checked i j
    by_cases adj : (window 7 S o 4).Adj i j <;> simpa [edgeCount,adj] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral5A : Lane 8 :=
  ⟨5,0,1,6,(makeArms (5:Fin 8) 0 1 6 [3] [4,7]
    [[2,3,6,5,4]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral5H : Lane 8 :=
  ⟨6,1,2,7,(makeArms (6:Fin 8) 1 2 7 [4,3] [5]
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def neutral5Pair : PairLanes 5 8 :=
  ⟨neutral5A,neutral5H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem neutral5Checked : ∀ i j : Fin 8,
    neutral5Pair.mass s(i,j)+seam 0 s(i,j) = (if (window 8 S o 5).Adj i j then 1 else 0)+seam 5 s(i,j) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def neutral5 : Neutral 5 0 0 1 := by
  refine ⟨neutral5Pair,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := neutral5Checked i j
    by_cases adj : (window 8 S o 5).Adj i j <;> simpa [edgeCount,adj] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal0A : Lane 8 :=
  ⟨4,0,1,1,(makeArms (4:Fin 8) 0 1 1 [3] []
    [[2,4,5,3]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal0H : Lane 8 :=
  ⟨7,1,2,5,(makeArms (7:Fin 8) 1 2 5 [4,6,3] []
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal0Pair : PairLanes 5 5 :=
  ⟨terminal0A,terminal0H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem terminal0Checked : ∀ i j : Fin 8,
    terminal0Pair.mass s(i,j)+seam 0 s(i,j)+atom (terminal0Pair.A.first:Fin 8) (terminal0Pair.A.last:Fin 8) s(i,j)+atom (5:Fin 8) (7:Fin 8) s(i,j) = (if (window 8 S o 5).Adj i j then 1 else 0) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def terminal0 : EndTile 5 0 1 0 3 := by
  refine ⟨terminal0Pair,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := terminal0Checked i j
    by_cases adj : (window 8 S o 5).Adj i j <;> simpa [edgeCount,adj] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal1A : Lane 7 :=
  ⟨3,0,1,1,(makeArms (3:Fin 7) 0 1 1 [] []
    [[2,4,3]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal1H : Lane 7 :=
  ⟨4,1,2,6,(makeArms (4:Fin 7) 1 2 6 [] [5,3]
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal1Pair : PairLanes 4 4 :=
  ⟨terminal1A,terminal1H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem terminal1Checked : ∀ i j : Fin 7,
    terminal1Pair.mass s(i,j)+seam 0 s(i,j)+atom (terminal1Pair.A.first:Fin 7) (terminal1Pair.A.last:Fin 7) s(i,j)+atom (4:Fin 7) (6:Fin 7) s(i,j) = (if (window 7 S o 4).Adj i j then 1 else 0) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def terminal1 : EndTile 4 1 0 0 2 := by
  refine ⟨terminal1Pair,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := terminal1Checked i j
    by_cases adj : (window 7 S o 4).Adj i j <;> simpa [edgeCount,adj] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal2A : Lane 9 :=
  ⟨4,0,1,1,(makeArms (4:Fin 9) 0 1 1 [5,3] []
    [[2,5,6,4,3]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal2H : Lane 9 :=
  ⟨6,1,2,8,(makeArms (6:Fin 9) 1 2 8 [3] [4,7,5]
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal2Pair : PairLanes 6 6 :=
  ⟨terminal2A,terminal2H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem terminal2Checked : ∀ i j : Fin 9,
    terminal2Pair.mass s(i,j)+seam 0 s(i,j)+atom (terminal2Pair.A.first:Fin 9) (terminal2Pair.A.last:Fin 9) s(i,j)+atom (6:Fin 9) (8:Fin 9) s(i,j) = (if (window 9 S o 6).Adj i j then 1 else 0) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def terminal2 : EndTile 6 0 0 1 4 := by
  refine ⟨terminal2Pair,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := terminal2Checked i j
    by_cases adj : (window 9 S o 6).Adj i j <;> simpa [edgeCount,adj] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal3A : Lane 10 :=
  ⟨4,0,1,1,(makeArms (4:Fin 10) 0 1 1 [3] []
    [[2,5,6,3],[4,6,7,5]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal3H : Lane 10 :=
  ⟨9,1,2,7,(makeArms (9:Fin 10) 1 2 7 [6,8,5,3] [4]
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal3Pair : PairLanes 7 7 :=
  ⟨terminal3A,terminal3H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem terminal3Checked : ∀ i j : Fin 10,
    terminal3Pair.mass s(i,j)+seam 0 s(i,j)+atom (terminal3Pair.A.first:Fin 10) (terminal3Pair.A.last:Fin 10) s(i,j)+atom (7:Fin 10) (9:Fin 10) s(i,j) = (if (window 10 S o 7).Adj i j then 1 else 0) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def terminal3 : EndTile 7 0 2 0 3 := by
  refine ⟨terminal3Pair,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := terminal3Checked i j
    by_cases adj : (window 10 S o 7).Adj i j <;> simpa [edgeCount,adj] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal4A : Lane 10 :=
  ⟨3,0,1,1,(makeArms (3:Fin 10) 0 1 1 [] []
    [[2,5,4],[3,6,4],[5,7,6]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal4H : Lane 10 :=
  ⟨7,1,2,9,(makeArms (7:Fin 10) 1 2 9 [4] [3,5,8,6]
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal4Pair : PairLanes 7 7 :=
  ⟨terminal4A,terminal4H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem terminal4Checked : ∀ i j : Fin 10,
    terminal4Pair.mass s(i,j)+seam 0 s(i,j)+atom (terminal4Pair.A.first:Fin 10) (terminal4Pair.A.last:Fin 10) s(i,j)+atom (7:Fin 10) (9:Fin 10) s(i,j) = (if (window 10 S o 7).Adj i j then 1 else 0) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def terminal4 : EndTile 7 3 0 0 2 := by
  refine ⟨terminal4Pair,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := terminal4Checked i j
    by_cases adj : (window 10 S o 7).Adj i j <;> simpa [edgeCount,adj] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal5A : Lane 9 :=
  ⟨4,0,1,1,(makeArms (4:Fin 9) 0 1 1 [3] []
    [[2,5,3],[4,6,5]]).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal5H : Lane 9 :=
  ⟨6,1,2,8,(makeArms (6:Fin 9) 1 2 8 [3] [4,7,5]
    []).get (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal5Pair : PairLanes 6 6 :=
  ⟨terminal5A,terminal5H,by decide,by decide,by decide,by decide,by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem terminal5Checked : ∀ i j : Fin 9,
    terminal5Pair.mass s(i,j)+seam 0 s(i,j)+atom (terminal5Pair.A.first:Fin 9) (terminal5Pair.A.last:Fin 9) s(i,j)+atom (6:Fin 9) (8:Fin 9) s(i,j) = (if (window 9 S o 6).Adj i j then 1 else 0) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def terminal5 : EndTile 6 2 0 0 3 := by
  refine ⟨terminal5Pair,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    have h := terminal5Checked i j
    by_cases adj : (window 9 S o 6).Adj i j <;> simpa [edgeCount,adj] using h

end TwoHams.JGraph.Width3
end

/- JGraphTwinSeed -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

structure Ready (n t k x y z : ℕ) [NeZero n] where
  u : ℕ
  d : ℕ
  a : ℕ
  r : ℕ
  cx : ℕ
  cy : ℕ
  cz : ℕ
  m : Multiset ℕ
  head : Prefix n u a m
  cap : EndTile d cx cy cz r
  start : 2 ≤ u
  fit : d+3 ≤ n
  cells : u+d=t
  length : a+r=k
  sizes : m+parts cx cy cz=parts x y z

theorem Ready.close {n t k x y z : ℕ} [NeZero n] (R : Ready n t k x y z) (hn : 15 ≤ n)
    (room : t ≤ n) (long : 3 ≤ k) : Nonempty (Star n t x y z {k}) := by
  simpa only [R.cells,R.length] using close_prefix R.head R.cap hn R.start R.fit
    (by rwa [R.cells]) (by rwa [R.length]) R.sizes

theorem Ready.extend {n t k x y z d i j l : ℕ} [NeZero n] (R : Ready n t k x y z)
    (T : Neutral d i j l) (hn : 15 ≤ n) (room : t+d ≤ n) :
    Nonempty (Ready n (t+d) (k+d) (x+i) (y+j) (z+l)) := by
  have h := R.cap.positive
  have e := R.cells
  obtain ⟨head⟩ := extend_prefix R.head T (by omega) R.start (by omega)
  refine ⟨⟨R.u+d,R.d,R.a+d,R.r,R.cx,R.cy,R.cz,R.m+parts i j l,head,R.cap,
    by have := R.start; omega,R.fit,by omega,by have := R.length; omega,?_⟩⟩
  rw [parts_add,←R.sizes,add_right_comm]

private def transportTrace {V W : Type*} (f : V ↪ W) (p : Trace V) : Trace W :=
  ⟨f p.u,f p.v,p.p.map f⟩

theorem lift_start {n t k : ℕ} [NeZero n] {m : Multiset ℕ}
    (P : Twin (t+3) t k m (window (t+3) S o t)) (space : t+3 ≤ n) (hn : 15 ≤ n) :
    Nonempty (Prefix n t k m) := by
  let f := windowEmbedding 0 space
  have sh : Short n S := by
    intro d hd; simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd; omega
  have bound : ∀ d ∈ S, t+o d+d ≤ t+3 := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> simp [o]
  have val (i : ℕ) (h : i<t+3) : f (i : Fin (t+3)) = (i:Fin n) := by
    simp only [f,window_val,Fin.val_natCast,Nat.mod_eq_of_lt h,Nat.zero_add]
  have band (lo : ℕ) (T : Trace (Fin (t+3))) (b : T.InBand lo (t+3)) :
      (transportTrace f T).InBand lo (t+3) := by
    intro v h
    change v∈(T.p.map f).path.support at h
    rw [OpenPiece.map_support,List.mem_map] at h
    obtain ⟨w,hw,rfl⟩ := h
    obtain ⟨i,l,u,eq⟩ := b w hw
    exact ⟨i,l,u,(val i u).symm.trans (congrArg f eq)⟩
  refine ⟨⟨transportTrace f P.A,transportTrace f P.H,?_,?_,?_,?_,?_,?_,?_,
    band _ _ P.bandA,band _ _ P.bandH,?_⟩⟩
  · exact (congrArg f P.au).trans (val t (by omega))
  · exact (congrArg f P.av).trans (val (t+1) (by omega))
  · exact (congrArg f P.hu).trans (val (t+1) (by omega))
  · exact (congrArg f P.hv).trans (val (t+2) (by omega))
  · exact (congrArg₂ (·+·) (P.A.p.map_lengths f) (P.H.p.map_lengths f)).trans P.size
  · exact (P.A.p.map_length f).trans P.lengthA
  · exact (congrArg (·+1) (P.H.p.map_length f)).trans P.lengthH
  · have h := congrArg (pushMass f) P.cover
    simpa only [f,push_add,push_piece,push_graph,push_seam 0 t space (by omega),
      Nat.zero_add,map_window sh o space bound 0,transportTrace] using h

end TwoHams.JGraph.Width3
end

/- JGraphTwinHeads -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.Width3

structure HeadRow where
  t : ℕ
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  a : List ℕ
  h : List ℕ
  rows : List (List ℕ)
  deriving DecidableEq, Inhabited

private def HeadRow.read (b : HeadRow) :
    let V := Fin (b.t+3)
    Option (OpenPiece (completeGraph V) (b.t:V) ((b.t+1:ℕ):V) ×
      OpenPiece (completeGraph V) ((b.t+1:ℕ):V) ((b.t+2:ℕ):V)) := do
  let V := Fin (b.t+3)
  let G := completeGraph V
  let convert := fun l : List ℕ => l.map (fun j : ℕ => (j : Fin (b.t+3)))
  let A ← Table.follow G (b.t:V) ((b.t+1:ℕ):V) (convert b.a)
  let H ← Table.follow G ((b.t+1:ℕ):V) ((b.t+2:ℕ):V) (convert b.h)
  if good : A.support.Nodup ∧ H.support.Nodup then
    let cycles : Multiset (SimpleGraph.Cycle G) := Table.cycles G (b.rows.map convert)
    return (⟨cycles,A,by simpa only [Walk.isPath_def] using good.1⟩,
      ⟨0,H,by simpa only [Walk.isPath_def] using good.2⟩)
  else none

def HeadRow.Valid (b : HeadRow) : Prop :=
  match b.read with
  | none => False
  | some (a,h) =>
    2 ≤ b.t ∧ b.t+3 ≤ 17 ∧ a.path.length=b.k ∧ h.path.length+1=b.t ∧
    lengths a.cycles+lengths h.cycles=parts b.x b.y b.z ∧
    (∀ v∈h.path.support, 3 ≤ v.val) ∧
    ((Fast.family a.cycles + (a.path.edges : Multiset _)) +
      (Fast.family h.cycles + (h.path.edges : Multiset _))).map Fast.key =
      (Fast.expected (b.t+3) S o b.t : Multiset ℕ) +
        (({s((b.t : Fin (b.t+3)),((b.t+1 : ℕ) : Fin (b.t+3)))} : Multiset _) +
         {s(((b.t+1 : ℕ) : Fin (b.t+3)),((b.t+2 : ℕ) : Fin (b.t+3)))}).map Fast.key

instance (b : HeadRow) : Decidable b.Valid := by
  unfold HeadRow.Valid
  split <;> infer_instance

theorem HeadRow.build {n : ℕ} [NeZero n] (hn : 17 ≤ n) (b : HeadRow) (h : b.Valid) :
    2 ≤ b.t ∧ Nonempty (Prefix n b.t b.k (parts b.x b.y b.z)) := by
  unfold HeadRow.Valid at h
  split at h
  · contradiction
  next p q _ =>
    obtain ⟨lo,hi,la,lh,sz,hs,cover⟩ := h
    refine ⟨lo,lift_start (space := by omega) (hn := by omega) ?_⟩
    refine ⟨⟨_,_,p⟩,⟨_,_,q⟩,rfl,rfl,rfl,rfl,sz,la,lh,?_,?_,?_⟩
    · intro v _
      exact ⟨v.val,Nat.zero_le _,v.isLt,Fin.cast_val_eq_self _⟩
    · intro v hv
      exact ⟨v.val,hs _ hv,v.isLt,Fin.cast_val_eq_self _⟩
    · funext e
      induction e using Sym2.ind with
      | h i j =>
        have eq := Fast.valid_plus_count cover i j
        simp only [Multiset.count_add, Fast.count_family, Multiset.coe_count, Multiset.count_singleton] at eq
        by_cases adj : (window (b.t+3) S o b.t).Adj i j <;> simpa [OpenPiece.uses,edgeCount,adj,seam,atom,Pi.add_apply,eq_comm] using eq

def headRows : List HeadRow := [
  ⟨2,3,0,1,0,[1,0],[],[[1,4,2,3]]⟩,
  ⟨3,4,0,0,1,[0,1,2],[3],[[1,4,5,2,3]]⟩,
  ⟨2,2,0,0,1,[1],[],[[0,3,2,4,1]]⟩,
  ⟨4,4,1,1,0,[1,3,6],[3,4],[[0,3,2,1],[2,5,4]]⟩,
  ⟨4,3,0,2,0,[1,3],[4,3],[[0,3,2,1],[2,5,6,4]]⟩,
  ⟨5,4,0,1,1,[2,1,3],[4,3,5],[[0,3,2,4,1],[4,5,6,7]]⟩,
  ⟨5,4,3,0,0,[2,1,4],[3,5,4],[[0,3,1],[2,4,3],[5,7,6]]⟩,
  ⟨5,3,0,0,2,[4,7],[4,3,5],[[0,3,2,4,1],[1,3,6,5,2]]⟩,
  ⟨6,4,1,2,0,[3,1,4],[5,3,4,6],[[0,3,2,1],[2,5,4],[5,6,7,8]]⟩,
  ⟨6,4,2,0,1,[3,2,5],[4,3,5,6],[[0,3,1],[1,4,2],[4,5,8,7,6]]⟩,
  ⟨7,4,0,2,1,[4,2,5],[6,4,3,5,7],[[0,3,2,1],[1,4,5,6,3],[6,7,8,9]]⟩,
  ⟨5,2,2,0,1,[7],[3,5,4],[[0,3,1],[1,4,2],[2,5,6,4,3]]⟩,
  ⟨7,4,3,1,0,[4,6,5],[6,3,4,5,7],[[0,3,1],[1,4,2],[2,5,3],[6,7,8,9]]⟩,
  ⟨8,4,0,0,3,[5,4,7],[6,4,3,5,7,8],[[0,3,2,4,1],[1,3,6,5,2],[6,7,10,9,8]]⟩,
  ⟨8,4,1,3,0,[5,7,6],[7,4,5,3,6,8],[[0,3,1],[1,4,3,2],[2,5,6,4],[7,8,9,10]]⟩,
  ⟨8,4,2,1,1,[5,4,7],[6,4,3,5,7,8],[[0,3,1],[1,4,2],[2,5,6,3],[6,7,10,9,8]]⟩,
  ⟨4,5,2,0,0,[1,0,3,6],[3,4],[[1,3,2],[2,5,4]]⟩,
  ⟨5,5,1,0,1,[2,1,4,7],[3,4,5],[[0,3,1],[2,4,6,5,3]]⟩,
  ⟨6,5,0,0,2,[3,1,2,5],[4,3,5,6],[[0,3,2,4,1],[4,5,8,7,6]]⟩,
  ⟨8,5,0,1,2,[5,2,4,7],[6,4,3,5,7,8],[[0,3,2,1],[1,4,5,6,3],[6,7,10,9,8]]⟩,
  ⟨9,5,4,1,0,[7,4,5,8],[7,5,3,4,6,9,8],[[0,3,1],[1,4,2],[2,5,6,3],[6,7,8],[9,10,11]]⟩,
  ⟨5,5,0,2,0,[2,1,0,3],[4,3,5],[[1,4,2,3],[4,5,6,7]]⟩,
  ⟨8,6,3,1,0,[6,3,1,4,7],[6,4,3,5,8,7],[[0,3,2,1],[2,5,4],[5,6,7],[8,9,10]]⟩,
  ⟨9,6,0,0,3,[7,4,5,8,11],[8,7,5,3,4,6,9],[[0,3,2,4,1],[1,3,6,5,2],[6,7,10,9,8]]⟩,
  ⟨9,6,1,3,0,[6,3,1,4,7],[8,6,4,3,5,7,9],[[0,3,2,1],[2,5,4],[5,6,7,8],[8,9,10,11]]⟩,
  ⟨9,6,5,0,0,[7,4,6,5,8],[7,5,4,3,6,9,8],[[0,3,1],[1,4,2],[2,5,3],[6,7,8],[9,10,11]]⟩,
  ⟨7,5,0,3,0,[4,1,3,5],[6,3,4,5,7],[[0,3,2,1],[2,5,6,4],[6,7,8,9]]⟩,
  ⟨10,6,4,0,1,[8,5,6,9,12],[9,8,6,3,4,5,7,10],[[0,3,1],[1,4,2],[2,5,3],[4,7,6],[7,8,11,10,9]]⟩,
  ⟨6,7,0,2,0,[3,0,1,2,5,8],[5,3,4,6],[[1,4,2,3],[4,5,6,7]]⟩,
  ⟨7,7,2,1,0,[5,2,1,0,3,6],[5,3,4,7,6],[[1,4,2,3],[4,5,6],[7,8,9]]⟩,
  ⟨8,7,0,3,0,[5,2,1,0,3,6],[7,5,3,4,6,8],[[1,4,2,3],[4,5,6,7],[7,8,9,10]]⟩,
  ⟨8,7,1,1,1,[6,3,1,4,7,10],[7,6,4,3,5,8],[[0,3,2,1],[2,5,4],[5,6,9,8,7]]⟩,
  ⟨8,7,4,0,0,[6,3,2,5,7,10],[6,7,4,3,5,8],[[0,3,1],[1,4,2],[4,5,6],[7,8,9]]⟩,
  ⟨9,7,0,1,2,[6,3,1,2,5,8],[7,5,3,4,6,8,9],[[0,3,2,4,1],[4,5,6,7],[7,8,11,10,9]]⟩,
  ⟨9,7,3,0,1,[7,4,1,2,5,8],[7,5,3,4,6,9,8],[[0,3,1],[2,4,5,6,3],[6,7,8],[9,10,11]]⟩,
  ⟨10,7,1,2,1,[7,4,1,3,6,9],[8,6,4,3,5,7,9,10],[[0,3,2,1],[2,5,4],[5,6,7,8],[8,9,12,11,10]]⟩,
  ⟨10,7,2,0,2,[7,5,2,3,6,9],[8,6,5,3,4,7,9,10],[[0,3,1],[1,4,2],[4,5,8,7,6],[8,9,12,11,10]]⟩,
  ⟨10,6,0,3,1,[7,4,2,5,8],[9,7,5,3,4,6,8,10],[[0,3,2,1],[1,4,5,6,3],[6,7,8,9],[9,10,11,12]]⟩,
  ⟨11,7,0,2,2,[8,5,2,4,7,10],[9,7,5,3,4,6,8,10,11],[[0,3,2,1],[1,4,5,6,3],[6,7,8,9],[9,10,13,12,11]]⟩,
  ⟨7,8,0,1,1,[5,2,1,0,3,6,9],[6,5,3,4,7],[[1,4,2,3],[4,5,8,7,6]]⟩,
  ⟨7,8,3,0,0,[5,2,4,1,0,3,6],[5,3,4,7,6],[[1,3,2],[4,5,6],[7,8,9]]⟩,
  ⟨7,7,0,0,2,[5,2,1,3,6,9],[6,5,3,4,7],[[0,3,2,4,1],[4,5,8,7,6]]⟩,
  ⟨8,8,2,0,1,[6,3,1,2,5,7,10],[6,7,4,3,5,8],[[0,3,2,4,1],[4,5,6],[7,8,9]]⟩,
  ⟨10,8,0,0,3,[7,5,2,1,3,6,9],[8,6,5,3,4,7,9,10],[[0,3,2,4,1],[4,5,8,7,6],[8,9,12,11,10]]⟩,
  ⟨12,8,0,1,3,[9,7,4,2,5,8,11],[10,8,7,5,3,4,6,9,11,12],[[0,3,2,1],[1,4,5,6,3],[6,7,10,9,8],[10,11,14,13,12]]⟩,
  ⟨12,8,1,4,0,[9,6,3,1,4,7,10],[11,9,7,5,3,4,6,8,10,12],[[0,3,2,1],[2,5,4],[5,6,7,8],[8,9,10,11],[11,12,13,14]]⟩,
  ⟨12,8,5,1,0,[9,7,4,6,5,8,10],[11,8,9,6,3,4,5,7,10,12],[[0,3,1],[1,4,2],[2,5,3],[6,7,8],[9,10,11],[11,12,13,14]]⟩,
  ⟨8,9,0,0,2,[6,3,0,1,2,4,7,10],[7,6,4,3,5,8],[[1,4,5,2,3],[5,6,9,8,7]]⟩,
  ⟨9,9,0,3,0,[6,3,0,1,2,5,8,11],[8,6,4,3,5,7,9],[[1,4,2,3],[4,5,6,7],[7,8,9,10]]⟩,
  ⟨11,9,0,4,0,[8,5,2,1,0,3,6,9],[10,8,6,4,3,5,7,9,11],[[1,4,2,3],[4,5,6,7],[7,8,9,10],[10,11,12,13]]⟩,
  ⟨11,9,4,1,0,[8,6,3,2,5,7,10,13],[10,8,5,3,4,7,6,9,11],[[0,3,1],[1,4,2],[4,5,6],[7,8,9],[9,10,11,12]]⟩,
  ⟨11,8,0,3,1,[8,5,2,1,3,6,9],[10,8,6,4,3,5,7,9,11],[[0,3,2,4,1],[4,5,6,7],[7,8,9,10],[10,11,12,13]]⟩,
  ⟨12,9,3,1,1,[9,7,4,1,3,6,8,11],[10,7,8,5,3,4,6,9,11,12],[[0,3,2,1],[2,5,4],[5,6,7],[8,9,10],[10,11,14,13,12]]⟩,
  ⟨12,9,6,0,0,[10,7,5,2,3,6,8,11],[10,8,5,3,4,7,6,9,12,11],[[0,3,1],[1,4,2],[4,5,6],[7,8,9],[9,10,11],[12,13,14]]⟩,
  ⟨13,9,0,0,4,[11,8,5,4,7,9,12,15],[12,11,9,6,4,3,5,7,8,10,13],[[0,3,2,4,1],[1,3,6,5,2],[6,7,10,9,8],[10,11,14,13,12]]⟩,
  ⟨13,9,2,1,2,[10,8,5,2,3,6,9,12],[11,9,8,6,4,3,5,7,10,12,13],[[0,3,1],[1,4,2],[4,5,6,7],[7,8,11,10,9],[11,12,15,14,13]]⟩,
  ⟨13,9,5,0,1,[10,8,5,6,4,7,9,12],[11,8,9,6,3,4,5,7,10,12,13],[[0,3,1],[1,4,2],[2,5,3],[6,7,8],[9,10,11],[11,12,15,14,13]]⟩]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked_heads : ∀ b∈headRows, b.Valid := by decide +kernel

end TwoHams.JGraph.Width3
end

/- JGraphHamilton -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private structure Terminal where
  d : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  r : ℕ
  tile : EndTile d x y z r

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def terminal : ℕ → Terminal
  | 0 => ⟨5,0,1,0,3,terminal0⟩
  | 1 => ⟨4,1,0,0,2,terminal1⟩
  | 2 => ⟨6,0,0,1,4,terminal2⟩
  | 3 => ⟨7,0,2,0,3,terminal3⟩
  | 4 => ⟨7,3,0,0,2,terminal4⟩
  | _ => ⟨6,2,0,0,3,terminal5⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
local instance : NeZero headRows.length := ⟨by decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private abbrev Seed := Fin headRows.length × Fin 6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def pick : ℕ → ℕ → ℕ → ℕ → Seed
  | 6,1,0,2 => (0,0)
  | 6,1,1,0 => (1,1)
  | 6,2,0,0 => (2,2)
  | 6,2,2,1 => (3,1)
  | 6,3,0,3 => (4,0)
  | 6,3,1,1 => (5,1)
  | 6,3,4,0 => (6,1)
  | 6,4,0,1 => (7,0)
  | 6,4,2,2 => (8,1)
  | 6,4,3,0 => (9,1)
  | 6,5,0,4 => (4,3)
  | 6,5,1,2 => (10,1)
  | 6,5,2,0 => (11,2)
  | 6,5,4,1 => (12,1)
  | 6,6,0,2 => (7,3)
  | 6,6,1,0 => (13,1)
  | 6,6,2,3 => (14,1)
  | 6,6,3,1 => (15,1)
  | 6,6,6,0 => (6,4)
  | 7,1,0,1 => (1,0)
  | 7,1,3,0 => (16,1)
  | 7,2,1,2 => (3,0)
  | 7,2,2,0 => (17,1)
  | 7,3,0,2 => (5,0)
  | 7,3,1,0 => (18,1)
  | 7,3,3,1 => (6,0)
  | 7,4,0,0 => (7,2)
  | 7,4,1,3 => (8,0)
  | 7,4,2,1 => (9,0)
  | 7,4,5,0 => (16,4)
  | 7,5,0,3 => (10,0)
  | 7,5,1,1 => (19,1)
  | 7,5,3,2 => (12,0)
  | 7,5,4,0 => (17,4)
  | 7,6,0,1 => (13,0)
  | 7,6,1,4 => (14,0)
  | 7,6,2,2 => (15,0)
  | 7,6,3,0 => (18,4)
  | 7,6,5,1 => (20,1)
  | 8,1,0,0 => (1,2)
  | 8,1,2,1 => (16,0)
  | 8,2,0,3 => (21,0)
  | 8,2,1,1 => (17,0)
  | 8,2,4,0 => (16,5)
  | 8,3,0,1 => (18,0)
  | 8,3,2,2 => (21,5)
  | 8,3,3,0 => (17,5)
  | 8,4,0,4 => (21,3)
  | 8,4,1,2 => (8,2)
  | 8,4,2,0 => (18,5)
  | 8,4,4,1 => (22,1)
  | 8,5,0,2 => (19,0)
  | 8,5,1,0 => (23,1)
  | 8,5,2,3 => (24,1)
  | 8,5,3,1 => (12,2)
  | 8,5,6,0 => (25,1)
  | 8,6,0,0 => (13,2)
  | 8,6,0,5 => (26,3)
  | 8,6,1,3 => (14,2)
  | 8,6,2,1 => (19,5)
  | 8,6,4,2 => (20,0)
  | 8,6,5,0 => (27,1)
  | 9,1,1,2 => (28,1)
  | 9,1,2,0 => (16,2)
  | 9,2,0,2 => (21,2)
  | 9,2,1,0 => (17,2)
  | 9,2,3,1 => (29,1)
  | 9,3,0,0 => (18,2)
  | 9,3,1,3 => (30,1)
  | 9,3,2,1 => (31,1)
  | 9,3,5,0 => (32,1)
  | 9,4,0,3 => (26,2)
  | 9,4,1,1 => (33,1)
  | 9,4,3,2 => (22,0)
  | 9,4,4,0 => (34,1)
  | 9,5,0,1 => (23,0)
  | 9,5,1,4 => (24,0)
  | 9,5,2,2 => (35,1)
  | 9,5,3,0 => (36,1)
  | 9,5,5,1 => (25,0)
  | 9,6,0,4 => (37,0)
  | 9,6,1,2 => (38,1)
  | 9,6,2,0 => (23,5)
  | 9,6,3,3 => (24,5)
  | 9,6,4,1 => (27,0)
  | 9,6,7,0 => (25,5)
  | 10,1,0,3 => (28,0)
  | 10,1,1,1 => (39,1)
  | 10,1,4,0 => (40,1)
  | 10,2,0,1 => (41,0)
  | 10,2,2,2 => (29,0)
  | 10,2,3,0 => (42,1)
  | 10,3,0,4 => (30,0)
  | 10,3,1,2 => (31,0)
  | 10,3,2,0 => (41,5)
  | 10,3,4,1 => (32,0)
  | 10,4,0,2 => (33,0)
  | 10,4,1,0 => (43,1)
  | 10,4,2,3 => (30,5)
  | 10,4,3,1 => (34,0)
  | 10,4,6,0 => (32,5)
  | 10,5,0,0 => (23,2)
  | 10,5,0,5 => (30,3)
  | 10,5,1,3 => (35,0)
  | 10,5,2,1 => (36,0)
  | 10,5,4,2 => (32,3)
  | 10,5,5,0 => (34,5)
  | 10,6,0,3 => (38,0)
  | 10,6,1,1 => (44,1)
  | 10,6,2,4 => (45,1)
  | 10,6,3,2 => (35,5)
  | 10,6,4,0 => (36,5)
  | 10,6,6,1 => (46,1)
  | 11,1,0,2 => (39,0)
  | 11,1,1,0 => (47,1)
  | 11,1,3,1 => (40,0)
  | 11,2,0,0 => (41,2)
  | 11,2,1,3 => (48,1)
  | 11,2,2,1 => (42,0)
  | 11,2,5,0 => (40,5)
  | 11,3,0,3 => (30,2)
  | 11,3,1,1 => (31,2)
  | 11,3,3,2 => (40,3)
  | 11,3,4,0 => (42,5)
  | 11,4,0,1 => (43,0)
  | 11,4,1,4 => (49,1)
  | 11,4,2,2 => (42,3)
  | 11,4,3,0 => (34,2)
  | 11,4,5,1 => (50,1)
  | 11,5,0,4 => (51,0)
  | 11,5,1,2 => (35,2)
  | 11,5,2,0 => (43,5)
  | 11,5,3,3 => (48,4)
  | 11,5,4,1 => (52,1)
  | 11,5,7,0 => (53,1)
  | 11,6,0,2 => (44,0)
  | 11,6,1,0 => (54,1)
  | 11,6,1,5 => (45,0)
  | 11,6,2,3 => (51,5)
  | 11,6,3,1 => (55,1)
  | 11,6,5,2 => (46,0)
  | 11,6,6,0 => (56,1)
  | _,_,_,_ => (0,0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def Fits (s : Seed) (t k x y z : ℕ) : Prop :=
  let h := headRows[s.1]
  let c := terminal s.2
  h.t+c.d=t ∧ h.k+c.r=k ∧ h.x+c.x=x ∧ h.y+c.y=y ∧ h.z+c.z=z

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
local instance (s : Seed) (t k x y z : ℕ) : Decidable (Fits s t k x y z) := by
  unfold Fits; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem small_seeds : ∀ K : Fin 6, ∀ D : Fin 6, ∀ i : Fin 8, ∀ j : Fin 6, ∀ l : Fin 5,
    let k := K.val+6
    let t := k+(D.val+1)
    3*i.val+4*j.val+5*l.val+k=2*t → Fits (pick k (D.val+1) i j) t k i j l := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem base_ready {n : ℕ} [NeZero n] (hn : 17 ≤ n) (t k x y z : ℕ) (lo : 6 ≤ k)
    (hi : k ≤ 11) (lt : k<t) (gap : t ≤ k+6) (wt : 3*x+4*y+5*z+k=2*t) :
    Nonempty (Ready n t k x y z) := by
  have sel := small_seeds ⟨k-6,by omega⟩ ⟨t-k-1,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
  dsimp only at sel
  rw [show k-6+6=k by omega,show t-k-1+1=t-k by omega,show k+(t-k)=t by omega] at sel
  let s := pick k (t-k) x y
  have fits : Fits s t k x y z := sel wt
  let h := headRows[s.1]
  let c := terminal s.2
  obtain ⟨pos,⟨head⟩⟩ := h.build hn (checked_heads _ (List.getElem_mem ..))
  obtain ⟨cells,length,xx,yy,zz⟩ := fits
  have capBound : ∀ i : Fin 6, (terminal i).d+3 ≤ 17 := by decide
  refine ⟨⟨h.t,c.d,h.k,c.r,c.x,c.y,c.z,parts h.x h.y h.z,head,c.tile,pos,
    (capBound s.2).trans hn,cells,length,?_⟩⟩
  rw [←parts_add]
  change h.x+c.x=x at xx
  change h.y+c.y=y at yy
  change h.z+c.z=z at zz
  rw [xx,yy,zz]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem ready_all {n : ℕ} [NeZero n] (hn : 17 ≤ n) (t k x y z : ℕ) (lo : 6 ≤ k)
    (lt : k<t) (gap : t ≤ k+6) (room : t ≤ n) (wt : 3*x+4*y+5*z+k=2*t) :
    Nonempty (Ready n t k x y z) := by
  induction k using Nat.strong_induction_on generalizing t x y z with
  | h k ih =>
    by_cases small : k ≤ 11
    · exact base_ready hn t k x y z lo small lt gap wt
    have grow (d i j l : ℕ) (T : Neutral d i j l) (pos : 0<d) (maxd : d ≤ 6)
        (ix : i ≤ x) (jy : j ≤ y) (lz : l ≤ z) (eq : 3*i+4*j+5*l=d) :
        Nonempty (Ready n t k x y z) := by
      obtain ⟨R⟩ := ih (k-d) (by omega) (t-d) (x-i) (y-j) (z-l) (by omega) (by omega)
        (by omega) (by omega) (by
          rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]; omega)
      simpa only [Nat.sub_add_cancel (by omega : d ≤ t),Nat.sub_add_cancel (by omega : d ≤ k),
        Nat.sub_add_cancel ix,Nat.sub_add_cancel jy,Nat.sub_add_cancel lz] using R.extend T (by omega) (by omega)
    by_cases squares : 1 ≤ y
    · exact grow 4 0 1 0 neutral4 (by decide) (by decide) (by omega) squares (by omega) rfl
    by_cases quints : 1 ≤ z
    · exact grow 5 0 0 1 neutral5 (by decide) (by decide) (by omega) (by omega) quints rfl
    exact grow 6 2 0 0 neutral3 (by decide) (by decide) (by omega) (by omega) (by omega) rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem sizeThreeHamEven {n : ℕ} [NeZero n] (order : 17 ≤ n) (x y z : ℕ)
    (E : Multiset ℕ) (card : E.card ≤ 1) (bounds : ∀ k∈E, 6 ≤ k ∧ k<n)
    (total : (smallList n x y z 1 E).sum=3*n) :
    Realizes (Circulant n (jumps 3)) (smallList n x y z 1 E) := by
  have hn : 15 ≤ n := by omega
  by_cases empty : E=0
  · subst E
    have eq : 3*x+4*y+5*z+n=3*n := by simpa [smallList,rep] using total
    obtain ⟨s⟩ := star_with_room n x y z (by omega) le_rfl (by omega) (by omega)
    have h := s.finish (by omega)
    rw [full (o:=o) (n:=n) (S:=S) (by
      intro d hd
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
      omega)] at h
    simpa [smallList,rep,show jumps 3 = S by decide] using h
  obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card=1 by
    have : E.card≠0 := fun h => empty (Multiset.card_eq_zero.mp h)
    omega)
  obtain ⟨kl,kn⟩ := bounds k (by simp)
  have eq : 3*x+4*y+5*z+k+n=3*n := by simpa [smallList,rep] using total
  simp only [smallList,rep,Multiset.replicate_one]
  apply hamilton_middle_of_near hn kl kn _ x y z (by omega)
  intro t a b c low high room wt
  obtain ⟨R⟩ := ready_all order t k a b c kl low high room wt
  exact R.close hn room (by omega)

end TwoHams.JGraph.Width3
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem proofH3 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3]
  intro n ev hn inst w x y z l E ⟨big,hl⟩ width room room7 mode card bounds ok total
  subst hl
  obtain rfl : w = 3 := by omega
  exact JGraph.Width3.sizeThreeHamEven big x y z E card bounds total

end Asm3

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.main Asm1.proofH1 Asm2.proofH2 Asm3.proofH3
