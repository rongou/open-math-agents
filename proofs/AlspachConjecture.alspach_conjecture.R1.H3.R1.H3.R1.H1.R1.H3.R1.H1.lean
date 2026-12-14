import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! The odd-order two-Hamilton construction. -/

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

theorem choose_two_odd {n : ℕ} (hn : Odd n) : n.choose 2 = n * (n / 2) := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.choose_two_right]
  have h : 2 * k + 1 - 1 = k * 2 := by omega
  rw [h, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  congr 1
  omega

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- Selection -/
section
namespace TwoHams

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

/- JGraphWidth3 -/
section
namespace TwoHams.JGraph.Width3

theorem small {n : ℕ} [NeZero n] (odd : Odd n) (hn : 15 ≤ n) (x y z : ℕ)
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
  · obtain ⟨j,hj⟩ := odd
    exact large_middle (by omega) k x y z (by omega) kn.le weight

end TwoHams.JGraph.Width3
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1]
  intro n odd hn inst w x y z l E width _ rfl card bounds _ total
  obtain rfl : w = 3 := by omega
  exact JGraph.Width3.small odd hn x y z E card bounds total
