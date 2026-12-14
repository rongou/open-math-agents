import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1.H3 states the same proposition as OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3,
-- solved in proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3.lean (LTS 87f687e). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3.lean (via LTS Wiki)

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Even-order cycle decompositions. -/

namespace AlspachReuseR1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), 5 ≤ w ∧ w ≤ 5 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), 6 ≤ w ∧ w ≤ 6 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), 7 ≤ w ∧ w ≤ 7 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

theorem main : H1 → H2 → H3 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1.H3]
  intro a b c n ev hn inst w x y z l E width
  by_cases low : w ≤ 5
  · exact a n ev hn w x y z l E ⟨by omega,low⟩
  by_cases low : w ≤ 6
  · exact b n ev hn w x y z l E ⟨by omega,low⟩
  exact c n ev hn w x y z l E ⟨by omega,width.2⟩

end AlspachReuseR1


namespace OMACombCase1

-- adapted from proofs/AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.lean (merged on main; its author is not shown on the site page)

/-!
Cycle decompositions of the circulant with jumps 1, 2, 3, 4 and 6.
The block decomposition and marked-path lemmas are from
AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H3.R1.H2.R1.H3.R1.H2.
-/

/- Decompositions and disjoint unions -/
section
open SimpleGraph AlspachConjecture

namespace CirculantDecomposition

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

end CirculantDecomposition
end

/- Edges classified by their positive jump -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace CirculantDecomposition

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

end CirculantDecomposition
end

/- Transport along a vertex embedding -/
section
open SimpleGraph AlspachConjecture

namespace CirculantDecomposition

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

end CirculantDecomposition
end

/- Cycles specified by their vertex lists -/
section
open SimpleGraph AlspachConjecture

namespace CirculantDecomposition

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

end CirculantDecomposition
end

/- Blocks of consecutive edge starts -/
section
open SimpleGraph Fin.NatCast

namespace CirculantDecomposition.Blocks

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

end CirculantDecomposition.Blocks

open SimpleGraph
namespace CirculantDecomposition.Blocks.Fast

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

end CirculantDecomposition.Blocks.Fast
end

/- Lists of cycle lengths -/
section
namespace CirculantDecomposition
abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end CirculantDecomposition
end

/- The length list in the reduction -/
section
namespace CirculantDecomposition

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

end CirculantDecomposition
end

/- Jump sets -/
section
namespace CirculantDecomposition

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end CirculantDecomposition
end

/- Concatenation of closed blocks -/
section
open SimpleGraph Fin.NatCast

namespace CirculantDecomposition.Blocks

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

end CirculantDecomposition.Blocks
end

/- Blocks that cross the modular cut -/
section
open SimpleGraph Fin.NatCast

namespace CirculantDecomposition.Blocks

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

end CirculantDecomposition.Blocks
end

/- Extensions of simple paths -/
section
open SimpleGraph AlspachConjecture

namespace CirculantDecomposition.Blocks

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

end CirculantDecomposition.Blocks
end

/- The marked closing edge -/
section
open SimpleGraph AlspachConjecture

namespace CirculantDecomposition.Blocks

open Classical in
noncomputable def edgeCount {V : Type*} (B : SimpleGraph V) (e : Sym2 V) : ℕ :=
  if e ∈ B.edgeSet then 1 else 0

variable {V : Type*} [DecidableEq V] {K B : SimpleGraph V}

structure Marked (K B : SimpleGraph V) (u v : V) where
  piece : OpenPiece K u v
  closing : K.Adj v u
  cover (e : Sym2 V) :
    piece.uses e + (if e=s(u,v) then 1 else 0) = edgeCount B e

end CirculantDecomposition.Blocks
end

/- Marked paths from cycle tables -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace CirculantDecomposition.Blocks.ClosedTile

private def readRow (p : ClosedTile) (pad left right : ℕ) :=
  let s := p.cells+pad+1
  let a := p.cells+left
  let b := p.cells+right
  let cycle := p.rows.head!
  let tail := (cycle.rotateLeft (cycle.idxOf a)).tail
  let via := (if tail.head?=some b then tail.reverse else tail).dropLast
  let G := completeGraph (Fin s)
  (do
    let q ← Table.follow G (a:Fin s) (b:Fin s) (via.map fun i => (i:Fin s))
    if h : q.support.Nodup then
      return ⟨Table.cycles G (p.vertices s).tail,q,by simpa only [Walk.isPath_def] using h⟩
    else none : Option (OpenPiece G (a:Fin s) (b:Fin s)))

def MarkedRow (p : ClosedTile) (w pad left right k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  match readRow p pad left right with
  | none => False
  | some q =>
    Fast.Valid (Fast.family q.cycles + (q.path.edges : Multiset _) +
      {s(((p.cells+left:ℕ):Fin (p.cells+pad+1)),((p.cells+right:ℕ):Fin (p.cells+pad+1)))}) S o p.cells ∧
    lengths q.cycles=parts p.x p.y p.z ∧ q.path.length+1=k ∧
    (∀ v ∈ q.path.support, p.cells+pad+1 ≤ k+v.val) ∧ 3*p.x+4*p.y+5*p.z+k=w*p.cells

instance (p : ClosedTile) (w pad left right k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.MarkedRow w pad left right k S o) := by
  unfold MarkedRow; split <;> infer_instance

theorem read_mark {w pad left right k : ℕ} {S : Finset ℕ} {o : ℕ → ℕ} {r : ClosedTile}
    (lr : left < right) (inside : right ≤ pad) (h : r.MarkedRow w pad left right k S o) :
    ∃ p : Marked (completeGraph (Fin (r.cells+pad+1))) (window (r.cells+pad+1) S o r.cells)
        ((r.cells+left:ℕ):Fin (r.cells+pad+1)) ((r.cells+right:ℕ):Fin (r.cells+pad+1)),
      lengths p.piece.cycles=parts r.x r.y r.z ∧ p.piece.path.length+1=k ∧
      (∀ v∈p.piece.path.support, r.cells+pad+1 ≤ k+v.val) ∧ 3*r.x+4*r.y+5*r.z+k=w*r.cells := by
  unfold MarkedRow at h
  split at h
  · contradiction
  next q _ =>
    refine ⟨⟨q,?_,?_⟩,h.2⟩
    · intro eq
      have e := congrArg Fin.val eq
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show r.cells+left<r.cells+pad+1 by omega),
        Nat.mod_eq_of_lt (show r.cells+right<r.cells+pad+1 by omega)] at e
      omega
    · intro e
      induction e using Sym2.ind with
      | h i j =>
        have val := Fast.valid_count h.1 i j
        simp only [Multiset.count_add,Fast.count_family,Multiset.coe_count,
          Multiset.count_singleton] at val
        by_cases a : (window (r.cells+pad+1) S o r.cells).Adj i j <;> simpa [edgeCount,a,OpenPiece.uses,eq_comm] using val

end CirculantDecomposition.Blocks.ClosedTile
end

/- Transport of paths and cycles -/
section
open SimpleGraph

namespace CirculantDecomposition.Blocks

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

end CirculantDecomposition.Blocks
end

/- Closing a marked path -/
section
open SimpleGraph AlspachConjecture

namespace CirculantDecomposition.Blocks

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

end CirculantDecomposition.Blocks
end

/- Bands of vertices in modular coordinates -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace CirculantDecomposition.Blocks.PathTools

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

end CirculantDecomposition.Blocks.PathTools
end

/- Disjointness of an extended path -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace CirculantDecomposition.Blocks
open PathTools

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

end CirculantDecomposition.Blocks
end

/- Edge multiplicities under embeddings -/
section
open SimpleGraph

namespace CirculantDecomposition.Blocks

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

theorem push_arms (f : V ↪ W) {a u v b} (q : Arms (completeGraph V) a u v b) :
    pushMass f q.uses = (q.map f).uses := by
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h; rw [push_hit,Arms.map_uses]
  · push Not at h; rw [push_miss _ _ _ h,q.outside _ _ h]

end CirculantDecomposition.Blocks
end

/- Extension by a block -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace CirculantDecomposition.Blocks
open PathTools (Band)

structure Boundary where
  S : Finset ℕ
  o : ℕ → ℕ
  pad : ℕ
  left : ℕ
  right : ℕ
  ordered : left<right
  inside : right<pad
  bound (d : ℕ) : d∈S → o d+d ≤ pad

structure Boundary.State (J : Boundary) (n t k : ℕ) [NeZero n] (m : Multiset ℕ) where
  mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t)
    ((t+J.left:ℕ):Fin n) ((t+J.right:ℕ):Fin n)
  sizes : lengths mark.piece.cycles=m
  length : mark.piece.path.length+1=k
  vertices : ∀ v∈mark.piece.path.support, Band J.pad (t+J.pad) v

def Lane.smallEnd {s} (L : Lane s) : Fin s := min L.a L.b
def Lane.largeEnd {s} (L : Lane s) : Fin s := max L.a L.b

theorem Lane.smallEnd_val {s} (L : Lane s) : L.smallEnd.val=L.first := by
  rcases le_total L.a L.b with h|h
  · simp [smallEnd,first,min_eq_left h,min_eq_left (show L.a.val ≤ L.b.val from h)]
  · simp [smallEnd,first,min_eq_right h,min_eq_right (show L.b.val ≤ L.a.val from h)]
theorem Lane.largeEnd_val {s} (L : Lane s) : L.largeEnd.val=L.last := by
  rcases le_total L.a L.b with h|h
  · simp [largeEnd,last,max_eq_right h,max_eq_right (show L.a.val ≤ L.b.val from h)]
  · simp [largeEnd,last,max_eq_left h,max_eq_left (show L.b.val ≤ L.a.val from h)]

structure Boundary.Tile (J : Boundary) (d : ℕ) (m : Multiset ℕ) where
  L : Lane (d+J.pad)
  src : L.i.val=J.left ∧ L.j.val=J.right
  dest : L.first=d+J.left ∧ L.last=d+J.right
  fresh : L.Fresh J.pad
  sizes : lengths L.arms.cycles=m
  length : L.arms.left.length+L.arms.right.length=d
  cover : L.arms.uses + atom L.smallEnd L.largeEnd =
    edgeCount (window (d+J.pad) J.S J.o d)+atom L.i L.j

theorem mass_split {n t d : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    (hs : Short n S) (room : t+d ≤ n) :
    edgeCount (block n S o 0 (t+d))=edgeCount (block n S o 0 t)+edgeCount (block n S o t d) := by
  obtain ⟨eq,dis⟩ := split_block hs o (a:=0) (t:=t) (u:=d) (by omega)
  simp only [Nat.zero_add] at eq dis
  classical
  funext e
  have ex : e ∈ (block n S o 0 t).edgeSet → e ∉ (block n S o t d).edgeSet := fun h => Set.disjoint_left.mp dis h
  simp only [eq,edgeCount,edgeSet_sup,Set.mem_union,Pi.add_apply]; split_ifs <;> simp_all

theorem Boundary.State.grow {J : Boundary} {n t k d : ℕ} [NeZero n] {m r : Multiset ℕ}
    (p : J.State n t k m) (tile : J.Tile d r) (hs : Short n J.S)
    (lo : J.pad ≤ t) (room : t+d ≤ n) : Nonempty (J.State n (t+d) (k+d) (m+r)) := by
  let P : Trace (Fin n) := ⟨_,_,p.mark.piece⟩
  have fit : d+J.pad ≤ n := by omega
  let f := windowEmbedding t fit
  obtain ⟨su,sv⟩ := tile.src
  obtain ⟨du,dv⟩ := tile.dest
  have all : tile.L.Within 0 (d+J.pad) := fun v _ => ⟨Nat.zero_le _,v.isLt⟩
  obtain ⟨R,ru,rv,uses,size,len,band⟩ := tile.L.route_ordered P fit tile.fresh all
    (by change ((t+J.left:ℕ):Fin n)=_; rw [su]) (by change ((t+J.right:ℕ):Fin n)=_; rw [sv])
    p.vertices (by omega) (by omega) (by omega)
  have u : R.u=((t+d+J.left:ℕ):Fin n) := by simpa only [du,Nat.add_assoc] using ru
  have v : R.v=((t+d+J.right:ℕ):Fin n) := by simpa only [dv,Nat.add_assoc] using rv
  have src₁ : f tile.L.i=((t+J.left:ℕ):Fin n) := by rw [window_val,su]
  have src₂ : f tile.L.j=((t+J.right:ℕ):Fin n) := by rw [window_val,sv]
  have end₁ : f tile.L.smallEnd=R.u := by rw [window_val,Lane.smallEnd_val,ru]
  have end₂ : f tile.L.largeEnd=R.v := by rw [window_val,Lane.largeEnd_val,rv]
  have neq : R.v≠R.u := by
    rw [←end₁,←end₂]
    intro eq
    have h := congrArg Fin.val (f.injective eq)
    rw [Lane.largeEnd_val,Lane.smallEnd_val,du,dv] at h
    have := J.ordered; omega
  have tileMass := congrArg (pushMass f) tile.cover
  simp only [push_add,push_atom,push_graph,push_arms,src₁,src₂,end₁,end₂] at tileMass
  have graph : (window (d+J.pad) J.S J.o d).map f=block n J.S J.o t d :=
    map_window hs _ fit (fun a ha => by have := J.bound a ha; omega) t
  rw [graph] at tileMass
  let mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 (t+d)) R.u R.v := {
    piece := R.p
    closing := neq
    cover e := by
      have h₁ := p.mark.cover e
      have h₂ := congrFun tileMass e
      have h₃ := congrFun uses e
      have h₄ := congrFun (mass_split (o:=J.o) hs room) e
      change R.p.uses e+_=_
      change R.p.uses e=p.mark.piece.uses e+(tile.L.arms.map f).uses e at h₃
      simp only [Pi.add_apply,atom] at h₂ h₄
      omega }
  have sz : lengths mark.piece.cycles=m+r := size.trans (congrArg₂ (·+·) p.sizes tile.sizes)
  have l : mark.piece.path.length+1=k+d := by
    change R.p.path.length+1=_
    change R.p.path.length=p.mark.piece.path.length+_ at len
    have := p.length; have := tile.length; omega
  have vs : ∀ i∈mark.piece.path.support, Band J.pad (t+d+J.pad) i := by
    change R.InBand J.pad (t+d+J.pad); simpa only [Nat.add_assoc] using band
  have ret {a b : Fin n} (M : Marked (completeGraph (Fin n)) (block n J.S J.o 0 (t+d)) a b)
      (ha : a=((t+d+J.left:ℕ):Fin n)) (hb : b=((t+d+J.right:ℕ):Fin n))
      (ms : lengths M.piece.cycles=m+r) (ml : M.piece.path.length+1=k+d)
      (mv : ∀ i∈M.piece.path.support, Band J.pad (t+d+J.pad) i) :
      Nonempty (J.State n (t+d) (k+d) (m+r)) := by subst a b; exact ⟨⟨M,ms,ml,mv⟩⟩
  exact ret mark u v sz l vs

theorem Boundary.State.finish {J : Boundary} {n t k : ℕ} [NeZero n] {m : Multiset ℕ}
    (p : J.State n t k m) (hk : 3 ≤ k) : Realizes (block n J.S J.o 0 t) (m+{k}) := by
  have len := p.length
  simpa only [p.sizes,len] using p.mark.finish_block (by omega)

end CirculantDecomposition.Blocks
end

/- Verifying an extension block -/
section
open SimpleGraph AlspachConjecture

namespace CirculantDecomposition.Blocks

theorem count_pair {V : Type*} (B : SimpleGraph V) [DecidableRel B.Adj] (u v : V) :
    edgeCount B s(u,v) = if B.Adj u v then 1 else 0 := by
  classical
  by_cases h : B.Adj u v
  · rw [if_pos h]
    exact if_pos (show s(u,v)∈B.edgeSet from h)
  · rw [if_neg h]
    exact if_neg (show s(u,v)∉B.edgeSet from h)

def Boundary.tile_of_lane (J : Boundary) (d : ℕ) (m : Multiset ℕ) (L : Lane (d+J.pad))
    (src : L.i.val=J.left ∧ L.j.val=J.right)
    (dest : L.first=d+J.left ∧ L.last=d+J.right) (fresh : L.Fresh J.pad)
    (sizes : lengths L.arms.cycles=m) (len : L.arms.left.length+L.arms.right.length=d)
    (edges : ∀ i j, L.arms.uses s(i,j)+atom L.smallEnd L.largeEnd s(i,j) =
      (if (window (d+J.pad) J.S J.o d).Adj i j then 1 else 0)+atom L.i L.j s(i,j)) :
    J.Tile d m := by
  refine ⟨L,src,dest,fresh,sizes,len,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    change L.arms.uses s(i,j)+atom L.smallEnd L.largeEnd s(i,j) =
      edgeCount (window (d+J.pad) J.S J.o d) s(i,j)+atom L.i L.j s(i,j)
    rw [count_pair]
    exact edges i j

end CirculantDecomposition.Blocks
end

/- Paths specified by their vertex lists -/
section
open SimpleGraph AlspachConjecture

namespace CirculantDecomposition.Blocks.PathTools

private def readArm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (via : List V) : Option (G.Walk u v) :=
  if h : u=v ∧ via=[] then some (by rw [←h.1])
  else Table.follow G u v via

def makeArms {k : ℕ} (a u v b : Fin k)
    (left right : List (Fin k)) (rows : List (List (Fin k))) :
    Option (Arms (completeGraph (Fin k)) a u v b) := do
  let l ← readArm (completeGraph (Fin k)) a u left
  let r ← readArm (completeGraph (Fin k)) v b right
  if h : l.support.Nodup ∧ r.support.Nodup then
    return ⟨(Table.cycles (completeGraph (Fin k)) rows : Multiset _),l,r,by simpa only [Walk.isPath_def] using h.1,by simpa only [Walk.isPath_def] using h.2⟩
  else none

end CirculantDecomposition.Blocks.PathTools
end

/- Starting a marked path -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace CirculantDecomposition.Blocks

theorem closed_family {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V}
    {m : Multiset ℕ} (h : Realizes B m) :
    ∃ C : Multiset (Cycle (completeGraph V)), lengths C=m ∧
      ∀ e, (C.filter fun c => e ∈ c.edges).card=edgeCount B e := by
  classical
  obtain ⟨D,hD,rfl⟩ := h
  refine ⟨D.map (liftCycle (K:=completeGraph V) le_top), by simp [lengths,Multiset.map_map],?_⟩
  intro e
  have same (s : Multiset (Cycle B)) :
      ((s.map (liftCycle (K:=completeGraph V) le_top)).filter fun c => e ∈ c.edges).card =
        (s.filter fun c => e ∈ c.edges).card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => by_cases mem : e∈a.edges <;> simp [mem,ih]
  rw [same]
  by_cases mem : e∈B.edgeSet
  · simpa [edgeCount,mem] using hD e (mem_edgeFinset.mpr mem)
  · have zero : D.filter (fun c => e∈c.edges)=0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro c hc
      exact mem (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2)
    simp [edgeCount,mem,zero]

theorem Boundary.start {J : Boundary} {n t k b s : ℕ} [NeZero n] {m r : Multiset ℕ}
    {u v : Fin s} (p : Marked (completeGraph (Fin s)) (window s J.S J.o b) u v)
    (sz : s=b+J.pad) (src : u.val=b+J.left) (dest : v.val=b+J.right)
    (ml : lengths p.piece.cycles=m) (len : p.piece.path.length+1=k)
    (vs : ∀ i∈p.piece.path.support, b+J.pad ≤ k+i.val)
    (hs : Short n J.S) (space : s ≤ n) (kt : k ≤ t) (bt : b ≤ t) (tn : t ≤ n)
    (initial : Realizes (block n J.S J.o 0 (t-b)) r) : Nonempty (J.State n t k (r+m)) := by
  classical
  let f := windowEmbedding (t-b) space
  let q := p.map f
  obtain ⟨C,Csize,Ccount⟩ := closed_family initial
  have eq : (window s J.S J.o b).map f=block n J.S J.o (t-b) b :=
    map_window hs _ space (fun d hd => by have := J.bound d hd; omega) (t-b)
  have split := mass_split (S:=J.S) (o:=J.o) (t:=t-b) (d:=b) hs (by omega)
  rw [Nat.sub_add_cancel bt] at split
  let mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t) (f u) (f v) := {
    piece := ⟨C+q.piece.cycles,q.piece.path,q.piece.simple⟩
    closing := q.closing
    cover e := by
      have H := (q.cover e).trans (congrArg (fun G => edgeCount G e) eq)
      have M := congrFun split e
      dsimp only [OpenPiece.uses] at H ⊢
      rw [Multiset.filter_add,Multiset.card_add,Ccount]
      simp only [Pi.add_apply] at M
      omega }
  have sizes : lengths mark.piece.cycles=r+m := by
    change lengths (C+(p.piece.map f).cycles)=_
    simpa [lengths,Multiset.map_add] using congrArg₂ (·+·) Csize ((p.piece.map_lengths f).trans ml)
  have length : mark.piece.path.length+1=k := by
    change (p.piece.map f).path.length+1=k
    rwa [OpenPiece.map_length]
  have vertices : ∀ i∈mark.piece.path.support, PathTools.Band J.pad (t+J.pad) i := by
    intro i hi
    change i∈(p.piece.map f).path.support at hi
    rw [OpenPiece.map_support,List.mem_map] at hi
    obtain ⟨j,hj,rfl⟩ := hi
    have h := vs j hj
    exact ⟨t-b+j.val,by omega,by have := j.isLt; omega,(window_val ..).symm⟩
  have ret {a c : Fin n} (M : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t) a c)
      (ha : a=((t+J.left:ℕ):Fin n)) (hc : c=((t+J.right:ℕ):Fin n))
      (ms : lengths M.piece.cycles=r+m) (ll : M.piece.path.length+1=k)
      (mv : ∀ i∈M.piece.path.support, PathTools.Band J.pad (t+J.pad) i) :
      Nonempty (J.State n t k (r+m)) := by subst a c; exact ⟨⟨M,ms,ll,mv⟩⟩
  apply ret mark _ _ sizes length vertices
  · rw [window_val,src,←Nat.add_assoc,Nat.sub_add_cancel bt]
  · rw [window_val,dest,←Nat.add_assoc,Nat.sub_add_cancel bt]

end CirculantDecomposition.Blocks
end

open SimpleGraph AlspachConjecture Fin.NatCast CirculantDecomposition
open scoped Classical

namespace CirculantDecomposition.Blocks.WidthFive

private abbrev S : Finset ℕ := {1, 2, 3, 4, 6}

/-- For jump `d`, a block of length `t` takes the `t` edges starting at
`offset d, …, offset d + t - 1`. -/
private def offset : ℕ → ℕ
  | 1 | 2 => 2
  | 3 => 3
  | _ => 0

private theorem offset_bound (d : ℕ) (hd : d ∈ S) : offset d + d ≤ 6 := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem short {n : ℕ} (hn : 16 ≤ n) : Short n S := by
  intro d hd
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
  omega

/-- The extra small exception has total weight ten and cannot occur for the whole
circulant. Excluding it makes the same closed blocks usable for remainders. -/
private def Good (x y z : ℕ) : Prop :=
  (x % 10 ≠ 5 ∨ y ≠ 0 ∨ 2 ≤ z) ∧ (x ≠ 2 ∨ y ≠ 1 ∨ z ≠ 0)

private instance (x y z : ℕ) : Decidable (Good x y z) := by
  unfold Good
  infer_instance

private def smallTiles : List ClosedTile := [
    ⟨6, 10, 0, 0,
      [[0,4,6], [1,5,7], [4,7,10], [5,8,11], [3,4,5], [2,3,6], [2,4,8], [3,7,9], [5,6,9], [6,7,8]]⟩,
    ⟨4, 0, 5, 0, [[1,5,3,7], [4,6,5,7], [2,3,9,6], [0,4,3,6], [2,4,5,8]]⟩,
    ⟨1, 0, 0, 1, [[0,4,2,3,6]]⟩,
    ⟨3, 1, 3, 0, [[1,5,4,7], [2,3,5,8], [0,4,2,6], [3,4,6]]⟩,
    ⟨5, 5, 0, 2, [[1,5,3,4,7], [3,6,9], [2,3,7,10,4], [0,4,6], [2,6,8], [4,5,8], [5,6,7]]⟩,
    ⟨5, 7, 1, 0, [[1,5,3,7], [0,4,6], [2,3,4], [2,6,8], [3,6,9], [4,5,8], [4,7,10], [5,6,7]]⟩,
    ⟨6, 6, 3, 0, [[4,5,11,8], [3,4,10,7], [0,4,6], [2,4,7,8], [1,5,7], [2,3,6], [3,5,9], [5,6,8], [6,7,9]]⟩,
    ⟨3, 2, 1, 1, [[1,5,3,4,7], [2,4,5,8], [0,4,6], [2,3,6]]⟩,
    ⟨8, 12, 1, 0,
      [[4,7,13,10], [0,4,6], [1,5,7], [6,9,12], [2,3,4], [2,6,8], [4,5,8], [3,5,6], [3,7,9], [5,9,11],
       [6,7,10], [7,8,11], [8,9,10]]⟩,
    ⟨4, 4, 2, 0, [[1,5,3,7], [2,6,5,8], [0,4,6], [2,3,4], [3,6,9], [4,5,7]]⟩,
    ⟨7, 9, 2, 0,
      [[4,5,11,8], [0,4,6], [1,5,7], [6,9,12], [2,3,4], [4,7,6,10], [2,6,8], [3,5,6], [3,7,9], [5,8,9],
       [7,8,10]]⟩,
    ⟨5, 3, 4, 0, [[1,5,3,7], [2,3,9,6], [2,4,5,8], [4,7,10], [5,6,7], [0,4,3,6], [4,6,8]]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem smallChecked : ∀ p ∈ smallTiles, p.Checked 5 5 S offset := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem peel (x y z : ℕ) (ok : Good x y z) (pos : 0 < x+y+z)
    (wt : (3*x+4*y+5*z)%5=0) : ∃ p ∈ smallTiles, p.Usable Good x y z := by
  by_cases hx : 13 ≤ x
  · refine ⟨smallTiles[0], by decide, ?_⟩
    change 10 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ Good (x-10) y z
    unfold Good at ok ⊢
    omega
  by_cases hy : 7 ≤ y
  · refine ⟨smallTiles[1], by decide, ?_⟩
    change 0 ≤ x ∧ 5 ≤ y ∧ 0 ≤ z ∧ Good x (y-5) z
    unfold Good
    omega
  by_cases hz : 3 ≤ z
  · refine ⟨smallTiles[2], by decide, ?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 1 ≤ z ∧ Good x y (z-1)
    unfold Good
    omega
  have finite : ∀ i : Fin 13, ∀ j : Fin 7, ∀ l : Fin 3, Good i j l →
      0 < i.val+j.val+l.val → (3*i.val+4*j.val+5*l.val)%5=0 →
      ∃ p ∈ smallTiles, p.Usable Good i j l := by decide +kernel
  exact finite ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩ ok pos wt

private theorem packSmall {n : ℕ} [NeZero n] (hn : 16 ≤ n) (t x y z : ℕ)
    (wt : 3*x+4*y+5*z=5*t) (good : Good x y z) :
    Pack n S offset t (parts x y z) := by
  have room : ∀ p ∈ smallTiles, p.cells+5+1 ≤ 16 := by decide +kernel
  exact pack_tiles (short hn) (by decide) smallTiles Good offset_bound smallChecked
    (fun p hp => (room p hp).trans hn) peel t x y z wt good

/- The open path has endpoints at offsets 2 and 5 from the right boundary.
Each extension consumes a block of length `d`, adds `d` vertices to the path,
and accounts for the remaining `4*d` edges in small cycles. -/
private abbrev boundary : Boundary where
  S := S
  o := offset
  pad := 6
  left := 2
  right := 5
  ordered := by decide
  inside := by decide
  bound := offset_bound

private structure Growth where
  cells : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  tile : boundary.Tile cells (parts x y z)

private def Growth.Fits (g : Growth) (x y z : ℕ) : Prop :=
  g.x ≤ x ∧ g.y ≤ y ∧ g.z ≤ z

private def lane0 : Lane 15 :=
  ⟨14, 2, 5, 11, (PathTools.makeArms (14 : Fin 15) 2 5 11 [8] [6, 9, 12, 10, 13, 7]
    [[0, 4, 6], [1, 5, 7], [2, 3, 6], [2, 4, 5], [3, 4, 7], [3, 5, 9], [4, 8, 10], [5, 8, 11], [6, 7, 10], [6, 8, 12], [7, 8, 9], [9, 10, 11]]).get (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def growth0 : boundary.Tile 9 (parts 12 0 0) :=
  boundary.tile_of_lane _ _ lane0 (by decide) (by decide)
    (by change lane0.Fresh 6; decide) (by decide) (by decide) (by decide +kernel)

private def lane1 : Lane 13 :=
  ⟨12, 2, 5, 9, (PathTools.makeArms (12 : Fin 13) 2 5 9 [6] [11, 8, 10, 7]
    [[1, 5, 3, 7], [0, 4, 3, 6], [2, 3, 9, 5], [2, 4, 5, 8], [4, 7, 6, 10], [4, 6, 9, 8], [5, 6, 8, 7]]).get (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def growth1 : boundary.Tile 7 (parts 0 7 0) :=
  boundary.tile_of_lane _ _ lane1 (by decide) (by decide)
    (by change lane1.Fresh 6; decide) (by decide) (by decide) (by decide +kernel)

private def lane2 : Lane 16 :=
  ⟨12, 2, 5, 15, (PathTools.makeArms (12 : Fin 16) 2 5 15 [10, 13, 11, 14, 8, 7, 6] [9]
    [[3, 4, 7, 13, 9], [1, 5, 2, 3, 7], [0, 4, 2, 8, 6], [3, 5, 4, 10, 6], [4, 6, 5, 11, 8], [6, 9, 7, 11, 12], [5, 7, 10, 9, 8], [8, 10, 11, 9, 12]]).get (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def growth2 : boundary.Tile 10 (parts 0 0 8) :=
  boundary.tile_of_lane _ _ lane2 (by decide) (by decide)
    (by change lane2.Fresh 6; decide) (by decide) (by decide) (by decide +kernel)

private def lane3 : Lane 13 :=
  ⟨12, 2, 5, 9, (PathTools.makeArms (12 : Fin 13) 2 5 9 [6] [11, 8, 10, 7]
    [[0, 4, 2, 3, 6], [3, 4, 10, 6, 5], [1, 5, 2, 8, 7], [3, 7, 4, 5, 9], [4, 6, 7, 5, 8], [6, 8, 9]]).get (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def growth3 : boundary.Tile 7 (parts 1 0 5) :=
  boundary.tile_of_lane _ _ lane3 (by decide) (by decide)
    (by change lane3.Fresh 6; decide) (by decide) (by decide) (by decide +kernel)

private def growths : List Growth := [
  ⟨9, 12, 0, 0, growth0⟩,
  ⟨7, 0, 7, 0, growth1⟩,
  ⟨10, 0, 0, 8, growth2⟩,
  ⟨7, 1, 0, 5, growth3⟩]

private theorem growthWeight : ∀ g ∈ growths, 7 ≤ g.cells ∧ g.cells ≤ 10 ∧
    3*g.x+4*g.y+5*g.z=4*g.cells := by decide +kernel

private theorem growthFits (x y z : ℕ) (large : 80 ≤ 3*x+4*y+5*z) :
    ∃ g ∈ growths, g.Fits x y z := by
  by_cases hx : 12 ≤ x
  · exact ⟨growths[0], List.getElem_mem (l:=growths) (n:=0) (by decide), by change 12 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z; omega⟩
  by_cases hy : 7 ≤ y
  · exact ⟨growths[1], List.getElem_mem (l:=growths) (n:=1) (by decide), by change 0 ≤ x ∧ 7 ≤ y ∧ 0 ≤ z; omega⟩
  by_cases hz : 8 ≤ z
  · exact ⟨growths[2], List.getElem_mem (l:=growths) (n:=2) (by decide), by change 0 ≤ x ∧ 0 ≤ y ∧ 8 ≤ z; omega⟩
  exact ⟨growths[3], List.getElem_mem (l:=growths) (n:=3) (by decide), by change 1 ≤ x ∧ 0 ≤ y ∧ 5 ≤ z; omega⟩

/- A pure block of triangles, squares, or pentagons removes six, four, or one
cell. After these reductions the remaining weight determines the pentagon count
from the triangle and square counts. -/
private def Selection (rows : List ClosedTile) (k L : ℕ) : Prop :=
  ∀ i : Fin ((5*(L+5)-k)/3+1), ∀ j : Fin ((5*(L+5)-k)/4+1),
    let weight := 3*i.val+4*j.val+k
    weight ≤ 5*(L+5) → weight%5=0 →
    ∃ p ∈ rows, p.Usable Good i j (L-weight/5)

private theorem addCounts {rows : List ClosedTile} {x y z i j l : ℕ}
    (hi : i%10=0) (hj : j=0 ∨ 5≤j)
    (h : ∃ p ∈ rows, p.Usable Good x y z) :
    ∃ p ∈ rows, p.Usable Good (x+i) (y+j) (z+l) := by
  obtain ⟨p,hp,hx,hy,hz,hgood⟩ := h
  refine ⟨p,hp,by omega,by omega,by omega,?_⟩
  have ex : x+i-p.x=(x-p.x)+i := by omega
  have ey : y+j-p.y=(y-p.y)+j := by omega
  have ez : z+l-p.z=(z-p.z)+l := by omega
  rw [ex,ey,ez]
  unfold Good at *
  omega

private theorem chooseRow (rows : List ClosedTile) (k L : ℕ) (kL : k ≤ L)
    (large : 10 ≤ L) (finite : Selection rows k L)
    (t x y z : ℕ) (Lt : L ≤ t) (total : 3*x+4*y+5*z+k=5*t) :
    ∃ p ∈ rows, p.Usable Good x y z := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases tx : L+6 ≤ t ∧ 10 ≤ x
    · have h := ih (t-6) (by omega) (x-10) y z (by omega) (by omega)
      have h' := addCounts (i:=10) (j:=0) (l:=0) rfl (Or.inl rfl) h
      simpa only [Nat.sub_add_cancel tx.2, Nat.add_zero] using h'
    by_cases ty : L+4 ≤ t ∧ 5 ≤ y
    · have h := ih (t-4) (by omega) x (y-5) z (by omega) (by omega)
      have h' := addCounts (i:=0) (j:=5) (l:=0) rfl (Or.inr (by decide)) h
      simpa only [Nat.sub_add_cancel ty.2, Nat.add_zero] using h'
    by_cases tz : L < t ∧ 1 ≤ z
    · have h := ih (t-1) (by omega) x y (z-1) (by omega) (by omega)
      have h' := addCounts (i:=0) (j:=0) (l:=1) rfl (Or.inl rfl) h
      simpa only [Nat.sub_add_cancel tz.2, Nat.add_zero] using h'
    have lim : t < L+6 := by omega
    have reduce : L-(3*x+4*y+k)/5=z := by omega
    have q := finite ⟨x,by omega⟩ ⟨y,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at q
    rwa [reduce] at q

/- A row gives the cell count, the triangle, square and pentagon counts,
and the vertex lists of its cycles. The first cycle has the prescribed length.
From length ten onward it uses the closing edge at the right boundary, so the
same rows can start the path used for longer cycles. -/
private def rows : ℕ → List ClosedTile
  | 6 => [
    ⟨2, 0, 1, 0, [[1,5,3,2,4,7], [0,4,3,6]]⟩,
    ⟨3, 3, 0, 0, [[1,5,8,2,4,7], [0,4,6], [2,3,6], [3,4,5]]⟩,
    ⟨6, 8, 0, 0, [[0,4,2,8,7,6], [1,5,7], [2,3,6], [4,7,10], [3,4,5], [3,7,9], [4,6,8], [5,6,9], [5,8,11]]⟩]
  | 7 => [
    ⟨2, 1, 0, 0, [[0,4,7,1,5,3,6], [2,3,4]]⟩,
    ⟨3, 0, 2, 0, [[0,4,2,8,5,3,6], [1,5,4,7], [2,3,4,6]]⟩,
    ⟨5, 6, 0, 0, [[0,4,8,2,3,7,6], [1,5,7], [2,4,6], [3,4,5], [3,6,9], [4,7,10], [5,6,8]]⟩]
  | 8 => [
    ⟨3, 1, 1, 0, [[0,4,7,1,5,3,2,6], [2,4,5,8], [3,4,6]]⟩,
    ⟨4, 0, 3, 0, [[0,4,2,8,5,3,9,6], [1,5,4,7], [2,3,4,6], [3,6,5,7]]⟩,
    ⟨4, 4, 0, 0, [[0,4,2,8,5,3,9,6], [1,5,7], [2,3,6], [3,4,7], [4,5,6]]⟩,
    ⟨7, 9, 0, 0,
      [[0,4,2,3,5,9,12,6], [1,5,7], [2,6,8], [4,5,6], [3,4,7], [3,6,9], [4,8,10], [5,8,11], [6,7,10],
       [7,8,9]]⟩]
  | 9 => [
    ⟨3, 2, 0, 0, [[0,4,7,1,5,8,2,3,6], [2,4,6], [3,4,5]]⟩,
    ⟨4, 1, 2, 0, [[0,4,2,8,5,1,7,3,6], [2,3,4,6], [3,5,6,9], [4,5,7]]⟩,
    ⟨5, 0, 4, 0, [[0,4,2,3,7,1,5,8,6], [2,6,4,8], [3,5,6,9], [3,4,7,6], [4,5,7,10]]⟩,
    ⟨6, 7, 0, 0, [[0,4,2,3,5,11,8,7,6], [1,5,7], [2,6,8], [4,5,8], [3,4,6], [3,7,9], [4,7,10], [5,6,9]]⟩]
  | 10 => [
    ⟨4, 0, 0, 2, [[6,0,4,2,8,5,1,7,3,9], [2,3,4,5,6], [3,5,7,4,6]]⟩,
    ⟨5, 5, 0, 0, [[7,1,5,3,9,6,2,8,4,10], [0,4,6], [2,3,4], [3,6,7], [4,5,7], [5,6,8]]⟩,
    ⟨6, 0, 5, 0, [[8,2,3,4,10,7,6,9,5,11], [3,5,7,9], [1,5,4,7], [3,6,8,7], [0,4,2,6], [4,6,5,8]]⟩,
    ⟨8, 10, 0, 0,
      [[10,4,5,11,8,9,12,6,7,13], [0,4,6], [1,5,7], [5,6,8], [2,3,6], [2,4,8], [3,4,7], [3,5,9], [6,9,10],
       [7,8,10], [7,9,11]]⟩]
  | 11 => [
    ⟨5, 0, 1, 2, [[7,1,5,8,2,3,9,6,0,4,10], [2,4,3,5,6], [3,6,4,5,7], [4,7,6,8]]⟩,
    ⟨5, 3, 0, 1, [[7,1,5,8,2,3,9,6,0,4,10], [2,4,3,5,6], [3,6,7], [4,5,7], [4,6,8]]⟩,
    ⟨7, 0, 6, 0,
      [[9,3,2,4,5,11,8,7,10,6,12], [4,6,8,10], [0,4,3,6], [2,6,5,8], [4,7,9,8], [1,5,3,7], [5,7,6,9]]⟩,
    ⟨7, 8, 0, 0,
      [[9,3,2,4,5,11,8,7,10,6,12], [0,4,6], [1,5,7], [2,6,8], [3,4,7], [3,5,6], [4,8,10], [5,8,9], [6,7,9]]⟩,
    ⟨10, 13, 0, 0,
      [[12,6,5,11,14,8,10,13,7,9,15], [0,4,6], [1,5,7], [4,7,10], [3,6,7], [2,3,4], [2,6,8], [3,5,9], [4,5,8],
       [6,9,10], [7,8,11], [8,9,12], [9,11,13], [10,11,12]]⟩]
  | 12 => [
    ⟨6, 0, 2, 2, [[8,2,3,9,6,0,4,10,7,1,5,11], [2,4,3,5,6], [3,6,4,5,7], [4,7,6,8], [5,8,7,9]]⟩,
    ⟨6, 1, 0, 3, [[8,2,3,9,6,0,4,10,7,1,5,11], [2,4,3,5,6], [3,6,4,5,7], [4,7,8], [5,8,6,7,9]]⟩,
    ⟨6, 2, 3, 0, [[8,2,3,9,6,0,4,10,7,1,5,11], [2,4,3,6], [3,5,4,7], [4,6,5,8], [5,7,9], [6,7,8]]⟩,
    ⟨6, 6, 0, 0, [[8,2,3,9,6,0,4,10,7,1,5,11], [2,4,6], [5,7,9], [3,4,5], [3,6,7], [4,7,8], [5,6,8]]⟩,
    ⟨8, 0, 7, 0,
      [[10,4,2,3,5,6,12,9,8,11,7,13], [5,7,9,11], [1,5,4,7], [0,4,3,6], [3,7,6,9], [5,8,10,9], [2,6,4,8],
       [6,8,7,10]]⟩,
    ⟨9, 11, 0, 0,
      [[11,5,4,3,7,13,10,6,12,9,8,14], [0,4,6], [1,5,7], [2,3,6], [2,4,8], [3,5,9], [4,7,10], [5,6,8],
       [6,7,9], [7,8,11], [8,10,12], [9,10,11]]⟩]
  | 13 => [
    ⟨7, 0, 3, 2,
      [[9,3,2,8,11,5,1,7,10,4,0,6,12], [2,4,3,5,6], [3,6,4,5,7], [4,7,6,8], [5,8,7,9], [6,9,8,10]]⟩,
    ⟨7, 1, 1, 3,
      [[9,3,2,8,11,5,1,7,10,4,0,6,12], [2,4,3,5,6], [3,6,4,5,7], [4,7,6,8], [5,8,9], [6,9,7,8,10]]⟩,
    ⟨7, 2, 4, 0,
      [[9,3,2,8,11,5,1,7,10,4,0,6,12], [2,4,3,6], [3,5,4,7], [4,6,5,8], [5,7,6,9], [6,8,10], [7,8,9]]⟩,
    ⟨7, 4, 0, 2,
      [[9,3,2,8,11,5,1,7,10,4,0,6,12], [2,4,3,5,6], [3,6,4,5,7], [4,7,8], [5,8,9], [6,7,9], [6,8,10]]⟩,
    ⟨8, 9, 0, 0,
      [[10,4,2,3,6,12,9,8,11,5,1,7,13], [0,4,6], [2,6,8], [7,9,11], [3,5,9], [3,4,7], [4,5,8], [5,6,7],
       [6,9,10], [7,8,10]]⟩,
    ⟨9, 0, 8, 0,
      [[11,5,3,2,4,6,7,13,10,9,12,8,14], [6,8,10,12], [2,6,5,8], [0,4,3,6], [1,5,4,7], [4,8,7,10],
       [6,9,11,10], [3,7,5,9], [7,9,8,11]]⟩,
    ⟨11, 14, 0, 0,
      [[13,7,6,9,15,12,14,8,11,5,4,10,16], [0,4,6], [1,5,7], [10,11,14], [7,9,11], [3,4,7], [2,3,6], [2,4,8],
       [3,5,9], [5,6,8], [6,10,12], [7,8,10], [8,9,12], [9,10,13], [11,12,13]]⟩]
  | 14 => [
    ⟨8, 0, 4, 2,
      [[10,4,0,6,12,9,3,2,8,11,5,1,7,13], [2,4,3,5,6], [3,6,4,5,7], [4,7,6,8], [5,8,7,9], [6,9,8,10],
       [7,10,9,11]]⟩,
    ⟨8, 1, 2, 3,
      [[10,4,0,6,12,9,3,2,8,11,5,1,7,13], [2,4,3,5,6], [3,6,4,5,7], [4,7,6,8], [5,8,7,9], [6,9,10],
       [7,10,8,9,11]]⟩,
    ⟨8, 2, 0, 4,
      [[10,4,0,6,12,9,3,2,8,11,5,1,7,13], [2,4,3,5,6], [3,6,4,5,7], [4,7,6,9,8], [5,8,6,10,9], [7,8,10],
       [7,9,11]]⟩,
    ⟨8, 2, 5, 0,
      [[10,4,0,6,12,9,3,2,8,11,5,1,7,13], [2,4,3,6], [3,5,4,7], [4,6,5,8], [5,7,6,9], [6,8,7,10], [7,9,11],
       [8,9,10]]⟩,
    ⟨10, 0, 9, 0,
      [[12,6,2,3,4,5,7,8,14,11,10,13,9,15], [7,9,11,13], [2,4,6,8], [0,4,7,6], [1,5,3,7], [3,6,5,9],
       [5,8,12,11], [4,8,9,10], [6,9,12,10], [7,10,8,11]]⟩,
    ⟨10, 12, 0, 0,
      [[12,6,2,3,4,5,11,14,8,10,13,7,9,15], [0,4,6], [1,5,7], [2,4,8], [3,6,7], [3,5,9], [4,7,10], [5,6,8],
       [6,9,10], [7,8,11], [8,9,12], [9,11,13], [10,11,12]]⟩,
    ⟨13, 17, 0, 0,
      [[15,9,5,6,7,8,10,11,17,14,13,16,12,18], [0,4,6], [1,5,7], [3,4,5], [2,3,6], [2,4,8], [3,7,9], [4,7,10],
       [5,8,11], [7,11,13], [8,12,14], [6,8,9], [6,10,12], [9,10,13], [9,11,12], [10,14,16], [11,14,15],
       [12,13,15]]⟩]
  | 15 => [
    ⟨9, 0, 0, 6,
      [[11,5,1,7,13,10,4,0,6,2,3,9,12,8,14], [2,4,3,5,8], [3,6,12,10,7], [4,5,6,7,8], [4,6,9,5,7],
       [6,8,9,11,10], [7,9,10,8,11]]⟩,
    ⟨9, 0, 5, 2,
      [[11,5,1,7,13,10,4,0,6,2,3,9,12,8,14], [2,4,3,5,8], [3,6,12,10,7], [4,5,6,7], [4,6,9,8], [5,7,11,9],
       [6,8,11,10], [7,8,10,9]]⟩,
    ⟨9, 2, 1, 4,
      [[11,5,1,7,13,10,4,0,6,2,3,9,12,8,14], [2,4,3,5,8], [3,6,12,10,7], [4,5,6], [4,7,5,9,8], [6,7,8],
       [6,9,7,11,10], [8,10,9,11]]⟩,
    ⟨9, 2, 6, 0,
      [[11,5,1,7,13,10,4,0,6,2,3,9,12,8,14], [2,4,5,8], [6,7,10,12], [3,4,6], [3,5,7], [4,7,9,8], [5,6,10,9],
       [6,8,11,9], [7,8,10,11]]⟩,
    ⟨9, 10, 0, 0,
      [[11,5,1,7,13,10,4,0,6,12,9,3,2,8,14], [2,4,6], [8,10,12], [3,4,5], [3,6,7], [4,7,8], [5,7,9], [5,6,8],
       [6,9,10], [7,10,11], [8,9,11]]⟩,
    ⟨11, 0, 10, 0,
      [[13,7,3,2,4,5,6,8,9,15,12,11,14,10,16], [8,10,12,14], [0,4,3,6], [3,5,7,9], [1,5,8,7], [2,6,4,8],
       [4,7,6,10], [6,9,13,12], [5,9,10,11], [7,10,13,11], [8,11,9,12]]⟩,
    ⟨12, 15, 0, 0,
      [[14,8,4,5,3,9,15,12,6,10,16,13,7,11,17], [0,4,6], [1,5,7], [2,3,4], [2,6,8], [3,6,7], [4,7,10],
       [5,6,9], [5,8,11], [7,8,9], [8,10,12], [11,13,15], [9,10,11], [9,12,13], [10,13,14], [11,12,14]]⟩]
  | 16 => [
    ⟨10, 0, 1, 6,
      [[12,6,0,4,2,3,5,1,7,8,14,11,10,13,9,15], [3,7,13,11,9], [2,6,3,4,8], [4,5,8,12,10], [5,6,9,12,11],
       [4,6,8,9,7], [5,7,6,10,9], [7,10,8,11]]⟩,
    ⟨10, 0, 6, 2,
      [[12,6,0,4,2,3,5,1,7,8,14,11,10,13,9,15], [3,7,13,11,9], [2,6,3,4,8], [5,8,12,9], [7,10,12,11],
       [5,6,8,11], [4,5,7,6], [4,7,9,10], [6,9,8,10]]⟩,
    ⟨10, 1, 4, 3,
      [[12,6,0,4,2,3,5,1,7,8,14,11,10,13,9,15], [3,7,13,11,9], [2,6,3,4,8], [4,5,11,12,10], [4,6,5,7],
       [6,7,11,8], [5,8,9], [6,9,7,10], [8,10,9,12]]⟩,
    ⟨10, 2, 2, 4,
      [[12,6,0,4,2,3,5,1,7,8,14,11,10,13,9,15], [3,7,13,11,9], [2,6,3,4,8], [4,5,11,12,10], [4,6,5,7],
       [5,8,6,7,9], [7,10,8,11], [6,9,10], [8,9,12]]⟩,
    ⟨10, 2, 7, 0,
      [[12,6,0,4,2,3,5,1,7,8,14,11,10,13,9,15], [5,7,13,11], [2,6,4,8], [3,4,5,6], [4,7,6,10], [3,7,9],
       [7,10,8,11], [5,8,6,9], [8,9,10,12], [9,11,12]]⟩,
    ⟨10, 3, 0, 5,
      [[12,6,0,4,2,3,5,1,7,8,14,11,10,13,9,15], [3,7,13,11,9], [2,6,3,4,8], [4,5,11,12,10], [4,6,7],
       [5,6,8,11,7], [5,8,9], [6,9,10], [7,9,12,8,10]]⟩,
    ⟨11, 13, 0, 0,
      [[13,7,1,5,3,4,2,8,6,9,15,12,11,14,10,16], [0,4,6], [2,3,6], [3,7,9], [5,6,7], [4,5,8], [4,7,10],
       [5,9,11], [6,10,12], [7,8,11], [8,9,10], [8,12,14], [9,12,13], [10,11,13]]⟩,
    ⟨12, 0, 11, 0,
      [[14,8,2,3,4,5,6,7,9,10,16,13,12,15,11,17], [9,11,13,15], [0,4,2,6], [1,5,3,7], [3,6,8,9], [6,9,13,10],
       [4,6,12,8], [5,9,12,11], [10,11,14,12], [4,7,8,10], [5,7,11,8], [7,10,14,13]]⟩,
    ⟨14, 18, 0, 0,
      [[16,10,4,5,6,7,8,9,11,12,18,15,14,17,13,19], [0,4,6], [1,5,7], [3,5,9], [2,3,6], [2,4,8], [3,4,7],
       [5,8,11], [11,15,17], [6,8,10], [6,9,12], [8,12,14], [9,13,15], [7,9,10], [7,11,13], [10,11,14],
       [10,12,13], [12,15,16], [13,14,16]]⟩]
  | 17 => [
    ⟨11, 0, 2, 6,
      [[13,7,1,5,3,2,4,0,6,8,9,15,12,11,14,10,16], [2,6,12,14,8], [4,8,12,13,10], [3,7,11,13,9], [3,4,5,6],
       [4,6,9,5,7], [5,8,7,10,11], [6,7,9,10], [8,10,12,9,11]]⟩,
    ⟨11, 0, 7, 2,
      [[13,7,1,5,3,2,4,0,6,8,9,15,12,11,14,10,16], [2,6,12,14,8], [4,8,12,13,10], [6,9,12,10], [7,9,13,11],
       [8,10,9,11], [5,7,10,11], [3,4,6,7], [3,6,5,9], [4,5,8,7]]⟩,
    ⟨11, 1, 0, 7,
      [[13,7,1,5,3,2,4,0,6,8,9,15,12,11,14,10,16], [2,6,12,14,8], [4,8,12,13,10], [3,7,11,13,9], [3,4,5,7,6],
       [4,6,5,8,7], [5,9,6,10,11], [7,9,10], [8,10,12,9,11]]⟩,
    ⟨11, 2, 8, 0,
      [[13,7,1,5,3,2,4,0,6,8,9,15,12,11,14,10,16], [8,10,12,14], [2,6,4,8], [5,6,12,8], [9,10,13,12],
       [5,9,13,11], [3,4,5,7], [3,6,7,9], [6,9,11,10], [4,7,10], [7,8,11]]⟩,
    ⟨11, 3, 1, 5,
      [[13,7,1,5,3,2,4,0,6,8,9,15,12,11,14,10,16], [2,6,12,14,8], [4,8,12,13,10], [3,7,11,13,9], [3,4,5,6],
       [4,6,7], [5,7,10,6,9], [5,8,7,9,11], [8,10,11], [9,10,12]]⟩,
    ⟨11, 4, 4, 2,
      [[13,7,1,5,3,2,4,0,6,8,9,15,12,11,14,10,16], [2,6,12,14,8], [4,8,12,13,10], [6,9,12,10], [5,9,13,11],
       [3,4,7,9], [3,6,7], [4,5,6], [5,7,8], [7,10,8,11], [9,10,11]]⟩,
    ⟨11, 5, 2, 3,
      [[13,7,1,5,3,2,4,0,6,8,9,15,12,11,14,10,16], [2,6,12,14,8], [4,8,12,13,10], [3,7,11,13,9], [3,4,5,6],
       [4,6,7], [6,9,7,10], [5,7,8], [5,9,11], [8,10,11], [9,10,12]]⟩,
    ⟨11, 6, 5, 0,
      [[13,7,1,5,3,2,4,0,6,8,9,15,12,11,14,10,16], [8,10,12,14], [2,6,4,8], [5,6,12,8], [9,10,13,12],
       [9,11,13], [7,8,11], [4,5,11,10], [3,4,7], [3,6,9], [5,7,9], [6,7,10]]⟩,
    ⟨13, 0, 12, 0,
      [[15,9,3,2,4,5,6,7,8,10,11,17,14,13,16,12,18], [10,12,14,16], [0,4,3,6], [1,5,3,7], [2,6,4,8],
       [4,7,9,10], [7,10,14,11], [5,7,13,9], [6,10,13,12], [11,12,15,13], [5,8,9,11], [6,8,12,9],
       [8,11,15,14]]⟩,
    ⟨13, 16, 0, 0,
      [[15,9,3,2,4,5,8,7,13,11,17,14,16,10,6,12,18], [0,4,6], [1,5,7], [2,6,8], [3,4,7], [3,5,6], [4,8,10],
       [5,9,11], [6,7,9], [7,10,11], [8,9,12], [8,11,14], [9,10,13], [10,12,14], [11,12,15], [12,13,16],
       [13,14,15]]⟩,
    ⟨16, 21, 0, 0,
      [[18,12,6,5,8,9,13,7,11,10,14,20,17,16,19,15,21], [0,4,6], [1,5,7], [3,4,5], [2,3,6], [2,4,8], [3,7,9],
       [4,7,10], [5,9,11], [6,7,8], [6,9,10], [8,10,12], [8,11,14], [9,12,15], [10,13,16], [11,12,13],
       [11,15,17], [12,14,16], [13,14,15], [13,17,19], [14,17,18], [15,16,18]]⟩]
  | 18 => [
    ⟨12, 0, 3, 6,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [3,7,13,15,9], [2,4,5,3,6], [5,9,13,14,11],
       [4,7,11,13,10], [4,6,7,5,8], [6,8,7,10], [6,9,8,10,12], [8,11,9,12], [10,11,12,14]]⟩,
    ⟨12, 1, 1, 7,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [3,7,13,15,9], [2,4,5,3,6], [5,9,13,14,11],
       [4,7,11,13,10], [4,6,7,5,8], [6,8,7,10], [6,9,8,10,12], [8,11,10,14,12], [9,11,12]]⟩,
    ⟨12, 1, 6, 3,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [3,7,13,15,9], [2,4,5,3,6], [5,9,13,14,11],
       [7,10,13,11], [4,7,5,8], [4,6,8,10], [6,7,8,9], [6,10,11,12], [8,11,9,12], [10,12,14]]⟩,
    ⟨12, 2, 4, 4,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [3,7,13,15,9], [2,4,5,3,6], [5,9,13,14,11],
       [4,7,11,13,10], [5,7,6,8], [4,6,9,8], [7,8,10], [6,10,11,12], [8,11,9,12], [10,12,14]]⟩,
    ⟨12, 2, 9, 0,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [9,11,13,15], [2,4,6], [7,10,14,13], [6,9,13,10],
       [8,11,14,12], [6,8,10,12], [5,9,12,11], [4,7,11,10], [3,5,7,6], [3,7,8,9], [4,5,8]]⟩,
    ⟨12, 3, 2, 5,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [3,7,13,15,9], [2,4,5,3,6], [5,9,13,14,11],
       [4,7,11,13,10], [4,6,7,5,8], [6,8,7,10], [6,9,8,12], [8,10,11], [9,11,12], [10,12,14]]⟩,
    ⟨12, 3, 7, 1,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [3,7,13,15,9], [2,4,6], [3,5,7,6], [4,5,8], [4,7,8,10],
       [5,9,8,11], [6,8,12], [6,9,11,10], [7,10,12,11], [9,12,14,13], [10,13,11,14]]⟩,
    ⟨12, 4, 0, 6,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [2,4,5,3,6], [3,7,13,15,9], [5,9,13,14,11], [4,6,7,5,8],
       [4,7,8,6,10], [6,9,12], [7,10,8,9,11], [8,11,12], [10,11,13], [10,12,14]]⟩,
    ⟨12, 14, 0, 0,
      [[14,8,2,3,4,0,6,5,1,7,9,10,16,13,12,15,11,17], [2,4,6], [9,13,15], [3,5,7], [3,6,9], [4,5,8], [4,7,10],
       [5,9,11], [6,7,8], [6,10,12], [7,11,13], [8,9,12], [8,10,11], [10,13,14], [11,12,14]]⟩,
    ⟨14, 0, 13, 0,
      [[16,10,4,2,3,5,6,7,8,9,11,12,18,15,14,17,13,19], [11,13,15,17], [0,4,3,6], [1,5,4,7], [2,6,4,8],
       [3,7,5,9], [5,8,10,11], [8,11,15,12], [6,8,14,10], [7,11,14,13], [12,13,16,14], [6,9,10,12],
       [7,9,13,10], [9,12,16,15]]⟩,
    ⟨15, 19, 0, 0,
      [[17,11,5,3,6,7,4,10,8,9,12,13,19,16,15,18,14,20], [0,4,6], [1,5,7], [2,3,4], [2,6,8], [3,7,9], [4,5,8],
       [5,6,9], [6,10,12], [7,8,11], [7,10,13], [8,12,14], [9,10,11], [9,13,15], [10,14,16], [11,12,15],
       [11,13,14], [12,16,18], [13,16,17], [14,15,17]]⟩]
  | 19 => [
    ⟨13, 0, 4, 6,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [4,8,14,16,10], [2,6,3,5,8], [3,4,5,7], [4,6,8,9,7],
       [5,9,6,7,11], [6,10,7,13,12], [8,11,9,10,12], [9,12,11,13], [10,13,15,14], [11,14,12,15]]⟩,
    ⟨13, 0, 9, 2,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [4,8,14,16,10], [2,6,3,5,8], [3,4,5,7], [4,6,9,7],
       [5,9,8,11], [6,8,12,10], [6,7,11,12], [7,10,9,13], [9,11,13,12], [10,13,15,14], [11,14,12,15]]⟩,
    ⟨13, 1, 2, 7,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [4,8,14,16,10], [2,6,3,5,8], [3,4,5,7], [4,6,7],
       [5,9,6,8,11], [6,10,7,9,12], [7,11,9,10,13], [8,9,13,11,12], [10,12,13,15,14], [11,14,12,15]]⟩,
    ⟨13, 2, 0, 8,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [4,8,14,16,10], [2,6,3,5,8], [3,4,5,9,7], [4,6,7],
       [5,7,10,9,11], [7,11,8,9,13], [6,8,12], [6,9,12,13,10], [10,12,11,15,14], [11,13,15,12,14]]⟩,
    ⟨13, 2, 10, 0,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [10,12,14,16], [2,6,4,8], [6,8,14,10], [11,12,15,14],
       [7,11,15,13], [6,7,9,12], [3,5,9,6], [5,8,9,11], [8,11,13,12], [9,10,13], [3,4,5,7], [4,7,10]]⟩,
    ⟨13, 4, 1, 6,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [4,8,14,16,10], [2,6,3,5,8], [3,4,5,7], [4,6,7],
       [5,9,6,8,11], [6,10,7,9,12], [7,11,9,10,13], [8,9,13,11,12], [10,12,14], [11,14,15], [12,13,15]]⟩,
    ⟨13, 4, 6, 2,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [4,8,14,16,10], [2,6,3,5,8], [3,4,5,7], [4,6,7],
       [5,9,7,11], [7,10,9,13], [6,8,12,10], [6,9,12], [8,9,11], [10,13,11,14], [11,12,13,15], [12,14,15]]⟩,
    ⟨13, 5, 4, 3,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [4,8,14,16,10], [2,6,3,5,8], [3,4,5,7], [4,6,7],
       [5,9,6,8,11], [6,10,9,12], [8,9,11,12], [7,9,13], [7,10,13,11], [10,12,14], [11,14,15], [12,13,15]]⟩,
    ⟨13, 6, 2, 4,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [4,8,14,16,10], [2,6,3,5,8], [3,4,5,7], [4,6,7],
       [5,9,6,8,11], [6,10,7,9,12], [8,9,11,12], [7,11,13], [9,10,13], [10,12,14], [11,14,15], [12,13,15]]⟩,
    ⟨13, 6, 7, 0,
      [[15,9,3,2,4,0,6,5,1,7,8,10,11,17,14,13,16,12,18], [10,12,14,16], [2,6,4,8], [6,8,14,10], [11,12,15,14],
       [7,11,15,13], [6,9,8,12], [5,8,11], [3,6,7], [3,4,5], [4,7,10], [5,7,9], [9,10,13], [9,11,13,12]]⟩,
    ⟨14, 17, 0, 0,
      [[16,10,4,2,3,6,5,1,7,8,9,15,18,12,14,11,17,13,19], [0,4,6], [2,6,8], [4,5,8], [3,4,7], [3,5,9],
       [5,7,11], [8,10,14], [8,11,12], [11,13,15], [9,10,11], [12,15,16], [13,14,16], [14,15,17], [6,7,9],
       [6,10,12], [7,10,13], [9,12,13]]⟩,
    ⟨15, 0, 14, 0,
      [[17,11,5,3,2,4,6,7,8,9,10,12,13,19,16,15,18,14,20], [12,14,16,18], [1,5,4,7], [0,4,3,6], [2,6,5,8],
       [3,7,5,9], [4,8,6,10], [6,9,11,12], [9,12,16,13], [7,9,15,11], [8,12,15,14], [13,14,17,15],
       [7,10,11,13], [8,10,14,11], [10,13,17,16]]⟩,
    ⟨17, 22, 0, 0,
      [[19,13,7,4,5,6,9,10,14,8,12,11,15,21,18,17,20,16,22], [0,4,6], [1,5,7], [2,3,4], [2,6,8], [3,5,9],
       [3,6,7], [4,8,10], [5,8,11], [6,10,12], [7,8,9], [7,10,11], [9,11,13], [9,12,15], [10,13,16],
       [11,14,17], [12,13,14], [12,16,18], [13,15,17], [14,15,16], [14,18,20], [15,18,19], [16,17,19]]⟩]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem earlySelection (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 9) :
    Selection (rows k) k 16 := by
  interval_cases k <;> unfold Selection <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem seedSelection (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 19) :
    Selection (rows k) k k := by
  interval_cases k <;> unfold Selection <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem closedChecked (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 19) :
    ∀ r ∈ rows k, r.CheckedWith {k} 5 5 S offset := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem markedChecked (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 19) :
    ∀ r ∈ rows k, r.MarkedRow 5 5 2 5 k S offset := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem rowBound (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 19) :
    ∀ r ∈ rows k, r.cells+6 ≤ 23 := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrapChecks (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 19) :
    ∀ j : Fin 4, let n := 2*j.val+16
      ∀ r ∈ rows k, k<n → r.cells ≤ n → n<r.cells+6 → r.CheckedMod {k} n S offset := by
  interval_cases k <;> decide +kernel

private theorem closedMiddle {n : ℕ} [NeZero n] (ev : Even n) (hn : 16 ≤ n)
    (k x y z : ℕ) (lo : 6 ≤ k) (hi : k ≤ 19) (kn : k<n)
    (wt : 3*x+4*y+5*z+k=5*n) :
    Realizes (Circulant n S) (parts x y z+{k}) := by
  have avail : ∃ r ∈ rows k, r.Usable Good x y z := by
    by_cases small : k ≤ 9
    · exact chooseRow (rows k) k 16 (by omega) (by omega) (earlySelection k lo small)
        n x y z hn wt
    · exact chooseRow (rows k) k k le_rfl (by omega) (seedSelection k (by omega) hi)
        n x y z kn.le wt
  obtain ⟨r, hr, hx, hy, hz, good⟩ := avail
  have cert := closedChecked k lo hi r hr
  have rwgt : 3*r.x+4*r.y+5*r.z+k=5*r.cells := by simpa using cert.2.2.2
  have rn : r.cells ≤ n := by omega
  have packed : Pack n S offset r.cells (parts r.x r.y r.z+{k}) := by
    by_cases space : r.cells+6 ≤ n
    · exact ClosedTile.packWith (short hn) offset_bound space cert
    have ub := rowBound k lo hi r hr
    have parity : n%2=0 := by obtain ⟨j, hj⟩ := ev; omega
    obtain ⟨j, rfl⟩ : ∃ j : Fin 4, n = 2*j.val+16 := by
      refine ⟨⟨(n-16)/2, by omega⟩, ?_⟩
      change n = 2*((n-16)/2)+16
      omega
    exact ClosedTile.packMod (short hn) (wrapChecks k lo hi j r hr kn rn (by omega))
  have rest : Pack n S offset (n-r.cells) (parts (x-r.x) (y-r.y) (z-r.z)) :=
    packSmall hn _ _ _ _ (by omega) good
  have h := rest.add packed (short hn)
  rw [Nat.sub_add_cancel rn, ←add_assoc, ←parts_add, Nat.sub_add_cancel hx,
    Nat.sub_add_cancel hy, Nat.sub_add_cancel hz] at h
  exact h.finish (short hn)

private theorem startMiddle {n : ℕ} [NeZero n] (hn : 16 ≤ n)
    (t k x y z : ℕ) (lo : 10 ≤ k) (hi : k ≤ 19)
    (kt : k ≤ t) (space : t+6 ≤ n) (wt : 3*x+4*y+5*z+k=5*t) :
    Nonempty (boundary.State n t k (parts x y z)) := by
  obtain ⟨r, hr, hx, hy, hz, good⟩ := chooseRow (rows k) k k le_rfl lo
    (seedSelection k lo hi) t x y z kt wt
  obtain ⟨p,ml,len,vertices,weight⟩ := ClosedTile.read_mark (by decide)
    (by decide) (markedChecked k lo hi r hr)
  have bt : r.cells ≤ t := by omega
  have rest : 3*(x-r.x)+4*(y-r.y)+5*(z-r.z)=5*(t-r.cells) := by omega
  have initial := packSmall (n:=n) hn (t-r.cells) (x-r.x) (y-r.y) (z-r.z) rest good 0 (by omega)
  have h := boundary.start (t:=t) (k:=k) (b:=r.cells) p rfl
    (by change (r.cells+2)%(r.cells+5+1)=_; exact Nat.mod_eq_of_lt (by omega))
    (by change (r.cells+5)%(r.cells+5+1)=_; exact Nat.mod_eq_of_lt (by omega))
    ml len vertices (short hn) (by omega) kt bt (by omega) initial
  simpa only [←parts_add,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] using h

private theorem middleState {n : ℕ} [NeZero n] (hn : 16 ≤ n)
    (t k x y z : ℕ) (lo : 10 ≤ k) (kt : k ≤ t) (tn : t ≤ n)
    (space : k ≤ 19 → t+6 ≤ n) (wt : 3*x+4*y+5*z+k=5*t) :
    Nonempty (boundary.State n t k (parts x y z)) := by
  induction k using Nat.strong_induction_on generalizing t x y z with
  | h k ih =>
    by_cases small : k ≤ 19
    · exact startMiddle hn t k x y z lo small kt (space small) wt
    obtain ⟨g, hg, hx, hy, hz⟩ := growthFits x y z (by omega)
    obtain ⟨gd, gl, gw⟩ := growthWeight g hg
    obtain ⟨p⟩ := ih (k-g.cells) (by omega) (t-g.cells) (x-g.x) (y-g.y) (z-g.z)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := p.grow g.tile (short hn) (by change 6 ≤ t-g.cells; omega) (by omega)
    simpa only [←parts_add,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz,
      Nat.sub_add_cancel (by omega : g.cells ≤ t),Nat.sub_add_cancel (by omega : g.cells ≤ k)] using h

private theorem middle {n : ℕ} [NeZero n] (ev : Even n) (hn : 16 ≤ n)
    (k x y z : ℕ) (lo : 6 ≤ k) (kn : k<n) (wt : 3*x+4*y+5*z+k=5*n) :
    Realizes (Circulant n S) (parts x y z+{k}) := by
  by_cases small : k ≤ 19
  · exact closedMiddle ev hn k x y z lo small kn wt
  obtain ⟨p⟩ := middleState hn n k x y z (by omega) kn.le le_rfl (by omega) wt
  rw [←full (o:=offset) (short hn)]
  exact p.finish (by omega)

theorem realize {n : ℕ} [NeZero n] (ev : Even n) (hn : 16 ≤ n) (x y z : ℕ)
    (E : Multiset ℕ) (card : E.card ≤ 1) (bounds : ∀ k∈E, 6 ≤ k ∧ k<n)
    (ok : E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) (total : (smallList n x y z 0 E).sum=5*n) :
    Realizes (Circulant n (jumps 5)) (smallList n x y z 0 E) := by
  rw [show jumps 5 = S by decide]
  by_cases empty : E=0
  · subst E
    have wt : 3*x+4*y+5*z=5*n := by
      simp [smallList,parts,rep] at total
      omega
    have good : Good x y z := ⟨ok rfl, by omega⟩
    simpa only [smallList,rep,Multiset.replicate_zero,add_zero] using
      (packSmall hn n x y z wt good).finish (short hn)
  obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card=1 by
    have : E.card≠0 := fun h => empty (Multiset.card_eq_zero.mp h)
    omega)
  obtain ⟨kl,kn⟩ := bounds k (by simp)
  have wt : 3*x+4*y+5*z+k=5*n := by
    simp [smallList,parts,rep] at total
    omega
  simpa [smallList,rep] using middle ev hn k x y z kl kn wt

end CirculantDecomposition.Blocks.WidthFive

theorem AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_case1Proof :
    AlspachReuseR1.H1 := by
  dsimp only [AlspachReuseR1.H1]
  intro n ev hn inst w x y z l E width room room7 hl card bounds ok total
  obtain rfl : w=5 := by omega
  change (smallList n x y z l E).sum=5*n at total
  change Realizes (Circulant n (jumps 5)) (smallList n x y z l E)
  rcases hl with rfl | ⟨hw,rfl⟩
  · exact Blocks.WidthFive.realize ev hn x y z E card bounds (ok rfl) total
  · omega

end OMACombCase1


namespace OMACombCase2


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

end TwoHams.JGraph
end

/- JGraph6 -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev S : Finset ℕ := {1,2,3,4,5,7}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def o : ℕ → ℕ
  | 1 => 6
  | 2 => 5
  | 3 => 3
  | 4 => 3
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def tiles : List ClosedTile := [
  ⟨1,2,0,0,
    [[0,7,5], [6,3,7]]⟩,
  ⟨2,1,1,1,
    [[0,7,5], [3,7,8,1,6], [6,8,4,7]]⟩,
  ⟨3,0,2,2,
    [[0,7,6,8,5], [3,7,8,1,6], [5,9,2,7], [4,8,9,7]]⟩,
  ⟨3,1,0,3,
    [[0,7,6,8,5], [3,7,8,1,6], [4,8,9,2,7], [5,9,7]]⟩,
  ⟨3,2,3,0,
    [[0,7,8,5], [6,3,7], [1,8,6], [4,8,9,7], [5,9,2,7]]⟩,
  ⟨4,0,1,4,
    [[0,7,6,8,5], [3,7,8,1,6], [5,9,2,7], [8,3,10,6,9], [4,8,10,9,7]]⟩,
  ⟨4,0,6,0,
    [[0,7,8,5], [1,8,9,6], [5,9,2,7], [3,10,9,7], [6,8,4,7], [3,8,10,6]]⟩,
  ⟨4,1,4,1,
    [[0,7,6,8,5], [1,8,9,6], [5,9,2,7], [3,8,4,7], [3,10,6], [7,9,10,8]]⟩,
  ⟨5,0,0,6,
    [[0,7,6,8,5], [3,7,8,1,6], [2,9,8,10,7], [4,9,10,3,8], [5,9,11,4,7], [7,11,10,6,9]]⟩,
  ⟨5,0,5,2,
    [[0,7,6,8,5], [3,7,8,1,6], [5,9,2,7], [8,3,10,9], [4,8,10,7], [6,10,11,9], [7,11,4,9]]⟩,
  ⟨6,0,9,0,
    [[0,7,8,5], [1,8,9,6], [5,9,2,7], [3,10,11,8], [3,7,10,6], [6,8,4,7], [7,11,4,9], [9,11,12,10], [8,12,5,10]]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev Good (x y z : ℕ) : Prop :=
  x ≠ 0 ∨ y ≠ 3 ∨ z ≠ 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ p ∈ tiles, p.Checked 6 6 S o := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem peel (x y z : ℕ) (ok : Good x y z) (pos : 0 < x+y+z)
    (eq : (3*x+4*y+5*z)%6=0) : ∃ p ∈ tiles, p.Usable Good x y z := by
  by_cases large : 3 ≤ x
  · refine ⟨tiles[0],by decide,?_⟩
    change 2 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ Good (x-2) (y-0) (z-0)
    unfold Good at *
    omega
  by_cases large : 10 ≤ y
  · refine ⟨tiles[6],by decide,?_⟩
    change 0 ≤ x ∧ 6 ≤ y ∧ 0 ≤ z ∧ Good (x-0) (y-6) (z-0)
    unfold Good at *
    omega
  by_cases large : 7 ≤ z
  · refine ⟨tiles[8],by decide,?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 6 ≤ z ∧ Good (x-0) (y-0) (z-6)
    unfold Good at *
    omega
  have finite : ∀ i : Fin 3, ∀ j : Fin 10, ∀ k : Fin 7, Good i j k →
      0 < i.val+j.val+k.val → (3*i.val+4*j.val+5*k.val)%6=0 →
      ∃ p ∈ tiles, p.Usable Good i j k := by decide +kernel
  exact finite ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ok pos eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pack345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (t x y z : ℕ)
    (total : 3*x+4*y+5*z=6*t) (ok : x ≠ 0 ∨ y ≠ 3 ∨ z ≠ 0) : Pack n S o t (parts x y z) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fits : ∀ p ∈ tiles, p.cells+6+1 ≤ 15 := by decide
  exact pack_tiles hs (by decide) tiles Good (by decide) checked
    (fun p hp => (fits p hp).trans hn) peel t x y z total ok

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem closed345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (x y z : ℕ)
    (total : 3*x+4*y+5*z=6*n) (ok : x ≠ 0 ∨ y ≠ 3 ∨ z ≠ 0) : Realizes (Circulant n (jumps 6)) (parts x y z) := by
  rw [show jumps 6 = S by decide]
  apply (pack345 hn n x y z total ok).finish
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

end TwoHams.JGraph.Width6
end

/- JGraph6Data -/
section
namespace TwoHams.JGraph.Width6

def baseRows : ℕ → List ClosedTile
  | 6 => [
    ⟨4,6,0,0,[[6,9,5,8,4,7],[0,7,5],[1,8,6],[2,9,7],[3,8,7],[3,10,6],[8,10,9]]⟩,
    ⟨4,1,0,3,[[5,9,6,8,4,7],[0,7,3,8,5],[6,1,8,9,7],[7,2,9,10,8],[3,10,6]]⟩,
    ⟨4,3,1,1,[[5,9,6,8,4,7],[0,7,3,8,5],[6,1,8,7],[2,9,7],[3,10,6],[8,10,9]]⟩,
    ⟨4,0,2,2,[[5,9,6,8,4,7],[0,7,3,8,5],[3,10,8,1,6],[7,2,9,8],[6,10,9,7]]⟩,
    ⟨4,2,3,0,[[5,9,6,8,4,7],[0,7,8,5],[3,8,1,6],[2,9,7],[6,10,3,7],[8,10,9]]⟩,
    ⟨5,0,1,4,[[5,9,6,8,4,7],[0,7,3,8,5],[1,8,7,10,6],[2,9,4,11,7],[6,3,10,9,7],[8,10,11,9]]⟩,
    ⟨5,2,2,2,[[5,9,6,8,4,7],[0,7,3,8,5],[6,1,8,7],[3,10,6],[8,10,11,4,9],[2,9,11,7],[7,10,9]]⟩,
    ⟨5,1,4,1,[[5,9,6,8,4,7],[0,7,3,8,5],[6,1,8,7],[2,9,10,7],[3,10,6],[7,11,4,9],[8,10,11,9]]⟩,
    ⟨5,0,6,0,[[5,9,6,8,4,7],[0,7,8,5],[3,8,1,6],[2,9,10,7],[6,10,3,7],[7,11,4,9],[8,10,11,9]]⟩,
    ⟨6,0,0,6,[[5,9,6,8,4,7],[0,7,6,10,5],[3,7,8,1,6],[2,9,8,11,7],[7,10,11,4,9],[9,11,12,8,10],[5,12,10,3,8]]⟩,
    ⟨6,0,5,2,[[5,9,6,8,4,7],[0,7,6,10,5],[3,7,8,1,6],[2,9,10,7],[3,10,11,8],[7,11,4,9],[5,12,10,8],[8,12,11,9]]⟩,
    ⟨6,2,6,0,[[5,9,6,8,4,7],[0,7,8,5],[3,8,1,6],[2,9,7],[6,10,3,7],[9,4,11,10],[8,12,5,10],[7,11,12,10],[8,11,9]]⟩,
    ⟨7,0,9,0,[[5,9,6,8,4,7],[0,7,8,5],[3,8,1,6],[2,9,10,7],[6,10,3,7],[7,11,4,9],[10,5,12,11],[9,13,6,11],[8,12,13,11],[8,10,12,9]]⟩,
    ⟨9,0,12,0,[[5,9,6,8,4,7],[0,7,8,5],[3,8,1,6],[2,9,10,7],[6,10,3,7],[7,11,4,9],[10,5,12,11],[9,13,6,11],[12,7,14,13],[8,12,14,11],[8,10,12,9],[11,15,8,13],[10,14,15,13]]⟩]
  | 7 => [
    ⟨5,6,0,1,[[6,10,11,9,5,8,7],[0,7,5],[3,7,2,9,6],[1,8,6],[4,11,7],[7,10,9],[4,9,8],[3,10,8]]⟩,
    ⟨5,1,0,4,[[6,10,11,9,8,5,7],[0,7,4,9,5],[3,7,8,1,6],[2,9,7],[6,9,10,3,8],[4,11,7,10,8]]⟩,
    ⟨5,3,1,2,[[6,10,11,9,8,5,7],[0,7,4,9,5],[1,8,6],[3,7,2,9,6],[3,10,8],[7,11,4,8],[7,10,9]]⟩,
    ⟨5,5,2,0,[[6,10,11,9,5,8,7],[0,7,5],[3,8,10,7],[2,9,7],[4,9,8],[1,8,6],[3,10,9,6],[4,11,7]]⟩,
    ⟨5,0,2,3,[[6,10,11,9,8,5,7],[0,7,4,9,5],[1,8,7,9,6],[2,9,10,7],[3,8,4,11,7],[3,10,8,6]]⟩,
    ⟨5,2,3,1,[[6,10,11,9,8,5,7],[0,7,4,9,5],[1,8,6],[2,9,7],[3,8,10,7],[3,10,9,6],[7,11,4,8]]⟩,
    ⟨5,1,5,0,[[6,10,11,9,8,5,7],[0,7,9,5],[1,8,6],[4,9,2,7],[3,10,9,6],[7,11,4,8],[3,8,10,7]]⟩,
    ⟨6,0,1,5,[[6,8,9,10,12,11,7],[0,7,3,8,5],[3,10,8,1,6],[7,9,4,11,8],[2,9,5,10,7],[5,12,8,4,7],[6,10,11,9]]⟩,
    ⟨6,2,2,3,[[6,8,9,10,12,11,7],[0,7,3,8,5],[1,8,7,9,6],[5,9,2,7],[3,10,6],[4,9,11,10,7],[4,11,8],[8,12,5,10]]⟩,
    ⟨6,1,4,2,[[6,8,9,10,12,11,7],[0,7,3,8,5],[1,8,7,9,6],[5,9,2,7],[3,10,6],[4,11,10,7],[4,9,11,8],[8,12,5,10]]⟩,
    ⟨6,0,6,1,[[6,8,9,10,12,11,7],[0,7,3,10,5],[3,8,1,6],[4,11,10,8],[5,12,8,7],[7,10,6,9],[4,9,2,7],[5,9,11,8]]⟩,
    ⟨7,0,0,7,[[7,9,10,11,13,12,8],[0,7,6,8,5],[1,8,4,9,6],[3,8,9,2,7],[3,10,8,11,6],[5,9,11,4,7],[7,11,12,5,10],[6,13,9,12,10]]⟩,
    ⟨7,0,5,3,[[7,9,10,11,13,12,8],[0,7,6,8,5],[1,8,4,11,6],[4,9,2,7],[3,10,5,7],[3,8,9,13,6],[8,11,7,10],[6,10,12,9],[5,12,11,9]]⟩,
    ⟨7,1,8,0,[[7,9,10,11,13,12,8],[0,7,5],[3,8,1,6],[6,10,3,7],[5,10,12,9],[6,11,4,9],[6,13,9,8],[2,9,11,7],[4,8,10,7],[5,12,11,8]]⟩,
    ⟨8,0,9,1,[[8,10,11,12,14,13,9],[0,7,6,8,5],[3,8,1,6],[5,9,2,7],[3,10,9,7],[7,4,11,8],[6,11,7,10],[6,13,11,9],[4,9,12,8],[10,14,7,12],[5,12,13,10]]⟩,
    ⟨9,1,11,0,[[9,11,12,13,15,14,10],[0,7,5],[6,1,8,7],[4,9,2,7],[6,10,3,8],[3,7,9,6],[4,11,10,8],[8,5,12,9],[7,12,8,11],[7,14,12,10],[5,10,13,9],[11,15,8,13],[6,13,14,11]]⟩,
    ⟨10,0,12,1,[[10,12,13,14,16,15,11],[0,7,6,8,5],[1,8,9,6],[5,9,2,7],[3,10,8,7],[3,8,13,6],[4,8,12,7],[7,11,4,9],[9,16,12,11],[6,11,13,10],[9,13,15,12],[9,14,7,10],[8,15,14,11],[5,12,14,10]]⟩]
  | 8 => [
    ⟨5,4,0,2,[[6,10,8,5,9,11,4,7],[0,7,5],[3,7,8,1,6],[2,9,7],[4,9,10,3,8],[6,9,8],[10,7,11]]⟩,
    ⟨5,6,1,0,[[6,10,8,5,9,11,4,7],[0,7,5],[1,8,6],[2,9,7],[3,10,9,6],[4,9,8],[3,8,7],[10,7,11]]⟩,
    ⟨5,1,1,3,[[6,10,8,5,9,11,4,7],[0,7,5],[3,7,8,1,6],[2,9,10,11,7],[8,3,10,7,9],[4,9,6,8]]⟩,
    ⟨5,3,2,1,[[6,10,8,5,9,11,4,7],[0,7,5],[3,7,8,1,6],[2,9,7],[8,3,10,9],[4,9,6,8],[10,7,11]]⟩,
    ⟨5,0,3,2,[[5,8,6,10,9,11,4,7],[0,7,8,9,5],[3,8,1,6],[6,9,2,7],[3,10,11,7],[4,9,7,10,8]]⟩,
    ⟨5,2,4,0,[[6,10,8,5,9,11,4,7],[0,7,5],[1,8,6],[2,9,10,7],[3,8,9,6],[7,9,4,8],[3,10,11,7]]⟩,
    ⟨6,1,0,5,[[6,8,9,11,10,12,5,7],[0,7,3,8,5],[1,8,7,9,6],[2,9,5,10,7],[3,10,6],[9,4,11,8,10],[4,8,12,11,7]]⟩,
    ⟨6,0,2,4,[[6,8,9,11,10,12,5,7],[0,7,3,8,5],[1,8,7,10,6],[3,10,5,9,6],[4,11,12,8],[4,9,2,7],[7,11,8,10,9]]⟩,
    ⟨6,2,3,2,[[6,8,9,11,10,12,5,7],[0,7,3,8,5],[1,8,7,9,6],[4,9,2,7],[3,10,6],[5,10,9],[8,11,7,10],[4,11,12,8]]⟩,
    ⟨6,1,5,1,[[6,8,9,11,10,12,5,7],[0,7,3,8,5],[1,8,10,6],[4,9,2,7],[3,10,9,6],[4,11,12,8],[5,10,7,9],[7,11,8]]⟩,
    ⟨6,0,7,0,[[6,8,9,11,10,12,5,7],[0,7,8,5],[3,8,1,6],[4,9,2,7],[3,10,9,7],[4,11,12,8],[5,10,6,9],[8,11,7,10]]⟩,
    ⟨7,0,1,6,[[6,13,11,12,10,9,8,7],[0,7,3,8,5],[1,8,4,9,6],[4,11,9,2,7],[3,10,11,8,6],[5,10,8,12,9],[6,11,7,10],[5,12,13,9,7]]⟩,
    ⟨7,0,6,2,[[6,13,11,12,10,9,8,7],[0,7,3,8,5],[1,8,4,11,6],[3,10,8,6],[5,10,11,7],[7,10,6,9],[4,9,2,7],[9,12,8,11],[5,12,13,9]]⟩,
    ⟨7,2,7,0,[[6,13,11,12,10,9,8,7],[0,7,5],[1,8,6],[4,9,2,7],[5,10,3,8],[4,11,10,8],[5,12,13,9],[3,7,9,6],[6,11,7,10],[9,12,8,11]]⟩,
    ⟨8,0,0,8,[[7,14,12,13,11,10,9,8],[0,7,6,8,5],[1,8,4,9,6],[2,9,5,10,7],[3,8,12,5,7],[3,10,14,13,6],[6,11,9,13,10],[8,11,7,12,10],[4,11,12,9,7]]⟩,
    ⟨8,0,10,0,[[7,14,12,13,11,10,9,8],[0,7,9,5],[3,8,1,6],[6,9,2,7],[3,10,5,7],[4,11,6,8],[4,9,11,7],[5,12,11,8],[8,12,7,10],[10,13,9,12],[6,13,14,10]]⟩]
  | 9 => [
    ⟨5,7,0,0,[[6,3,10,8,5,9,11,4,7],[0,7,5],[1,8,6],[2,9,7],[3,8,7],[4,9,8],[9,6,10],[10,7,11]]⟩,
    ⟨5,2,0,3,[[6,3,10,8,5,9,11,4,7],[0,7,5],[1,8,7,9,6],[3,8,9,2,7],[4,9,10,6,8],[10,7,11]]⟩,
    ⟨5,4,1,1,[[6,3,10,8,5,9,11,4,7],[0,7,5],[1,8,4,9,6],[2,9,7],[6,10,9,8],[3,8,7],[10,7,11]]⟩,
    ⟨5,1,2,2,[[6,3,10,8,5,9,11,4,7],[0,7,5],[1,8,7,10,6],[3,8,9,2,7],[4,9,6,8],[7,11,10,9]]⟩,
    ⟨5,3,3,0,[[6,10,3,8,5,9,11,4,7],[0,7,5],[2,9,10,7],[4,9,8],[3,7,9,6],[1,8,6],[7,11,10,8]]⟩,
    ⟨5,0,4,1,[[3,8,5,7,4,11,9,10,6],[0,7,2,9,5],[1,8,9,6],[7,9,4,8],[6,8,10,7],[3,10,11,7]]⟩,
    ⟨6,1,1,4,[[6,8,4,9,11,10,12,5,7],[0,7,3,8,5],[1,8,9,10,6],[2,9,7],[3,10,5,9,6],[7,4,11,12,8],[8,11,7,10]]⟩,
    ⟨6,0,3,3,[[6,8,4,9,11,10,12,5,7],[0,7,3,8,5],[3,10,8,1,6],[5,10,6,9],[8,12,11,7,9],[2,9,10,7],[7,4,11,8]]⟩,
    ⟨6,2,4,1,[[6,8,4,9,11,10,12,5,7],[0,7,3,8,5],[1,8,10,6],[3,10,9,6],[5,10,7,9],[7,2,9,8],[4,11,7],[11,8,12]]⟩,
    ⟨6,1,6,0,[[6,8,4,11,9,10,12,5,7],[4,9,2,7],[1,8,10,6],[3,8,9,6],[7,9,5,8],[0,7,10,5],[3,10,11,7],[11,8,12]]⟩,
    ⟨7,1,0,6,[[6,13,11,12,10,9,8,5,7],[0,7,3,10,5],[1,8,7,9,6],[2,9,4,11,7],[3,8,10,11,6],[4,8,6,10,7],[5,12,8,11,9],[12,9,13]]⟩,
    ⟨7,0,2,5,[[6,13,11,12,10,9,8,5,7],[0,7,3,10,5],[1,8,7,9,6],[2,9,4,11,7],[3,8,11,10,6],[4,8,10,7],[5,12,13,9],[6,11,9,12,8]]⟩,
    ⟨7,0,7,1,[[6,13,11,12,10,9,8,5,7],[0,7,3,10,5],[3,8,1,6],[4,9,2,7],[4,11,10,8],[5,12,13,9],[7,10,6,8],[7,11,6,9],[9,12,8,11]]⟩,
    ⟨8,0,1,7,[[6,8,9,10,11,13,12,14,7],[0,7,3,8,5],[1,8,7,9,6],[2,9,5,10,7],[3,10,8,11,6],[4,11,7,12,8],[5,12,9,4,7],[6,13,14,10],[9,13,10,12,11]]⟩,
    ⟨8,1,9,0,[[6,8,9,10,11,13,12,14,7],[0,7,5],[3,8,1,6],[4,9,2,7],[3,10,8,7],[4,11,12,8],[5,9,11,8],[6,13,14,10],[7,11,6,9],[10,13,9,12],[7,12,5,10]]⟩,
    ⟨9,0,0,9,[[7,9,10,11,12,14,13,15,8],[0,7,6,8,5],[1,8,4,9,6],[3,8,9,2,7],[3,10,8,11,6],[5,9,11,4,7],[5,12,8,13,10],[6,13,9,12,10],[12,7,14,11,13],[7,11,15,14,10]]⟩]
  | 10 => [
    ⟨6,7,0,1,[[6,3,8,4,9,11,10,12,5,7],[0,7,3,10,5],[1,8,6],[2,9,7],[4,11,7],[7,10,8],[8,5,9],[9,6,10],[11,8,12]]⟩,
    ⟨6,2,0,4,[[6,3,8,4,9,11,10,12,5,7],[0,7,3,10,5],[1,8,7,9,6],[2,9,8,10,7],[4,11,7],[6,10,9,5,8],[11,8,12]]⟩,
    ⟨6,4,1,2,[[6,3,8,4,9,11,10,12,5,7],[0,7,3,10,5],[1,8,7,9,6],[2,9,10,7],[4,11,7],[6,10,8],[8,5,9],[11,8,12]]⟩,
    ⟨6,6,2,0,[[6,3,8,4,9,11,10,12,5,7],[0,7,8,5],[1,8,6],[2,9,7],[3,10,7],[4,11,7],[8,10,5,9],[9,6,10],[11,8,12]]⟩,
    ⟨6,1,2,3,[[6,3,8,4,9,11,10,12,5,7],[0,7,3,10,5],[1,8,6],[2,9,8,11,7],[7,4,11,12,8],[5,9,10,8],[7,10,6,9]]⟩,
    ⟨6,3,3,1,[[6,3,8,4,9,11,10,12,5,7],[0,7,3,10,5],[1,8,6],[7,2,9,8],[4,11,7],[5,9,10,8],[7,10,6,9],[11,8,12]]⟩,
    ⟨6,0,4,2,[[6,3,8,4,9,11,10,12,5,7],[0,7,3,10,5],[1,8,10,6],[4,11,8,9,7],[6,9,5,8],[2,9,10,7],[7,11,12,8]]⟩,
    ⟨6,2,5,0,[[6,3,8,4,9,11,10,12,5,7],[0,7,9,5],[3,10,8,7],[4,11,7],[2,9,10,7],[6,10,5,8],[1,8,9,6],[11,8,12]]⟩,
    ⟨7,1,1,5,[[6,13,11,12,10,9,4,8,5,7],[0,7,3,10,5],[1,8,7,9,6],[2,9,8,10,7],[3,8,11,10,6],[4,11,7],[5,12,13,9],[6,11,9,12,8]]⟩,
    ⟨7,0,3,4,[[6,13,11,12,10,9,4,8,5,7],[0,7,3,10,5],[1,8,7,9,6],[2,9,8,11,7],[4,11,10,7],[5,12,13,9],[3,8,10,6],[6,11,9,12,8]]⟩,
    ⟨7,2,4,2,[[6,13,11,12,10,9,4,8,5,7],[0,7,3,10,5],[1,8,7,9,6],[2,9,11,7],[3,8,6],[4,11,10,7],[8,12,5,9],[6,11,8,10],[12,9,13]]⟩,
    ⟨7,1,6,1,[[6,13,11,12,10,9,4,8,5,7],[0,7,3,10,5],[1,8,6],[7,2,9,8],[3,8,10,6],[4,11,10,7],[7,11,6,9],[9,12,8,11],[5,12,13,9]]⟩,
    ⟨7,0,8,0,[[6,13,11,12,10,9,4,8,5,7],[0,7,10,5],[7,4,11,8],[3,8,9,7],[2,9,11,7],[1,8,10,6],[3,10,11,6],[6,9,12,8],[5,12,13,9]]⟩,
    ⟨8,1,0,7,[[6,8,9,5,10,11,13,12,14,7],[0,7,3,8,5],[1,8,7,9,6],[2,9,10,12,7],[3,10,14,13,6],[5,12,9,4,7],[4,11,8],[8,12,11,7,10],[6,11,9,13,10]]⟩,
    ⟨8,0,2,6,[[6,8,9,5,10,11,13,12,14,7],[0,7,3,8,5],[1,8,7,9,6],[2,9,10,12,7],[3,10,8,11,6],[4,11,9,12,8],[4,9,13,10,7],[5,12,11,7],[6,13,14,10]]⟩,
    ⟨8,0,7,2,[[6,8,9,5,10,11,13,12,14,7],[0,7,3,8,5],[1,8,7,9,6],[4,9,2,7],[5,12,10,7],[6,11,8,10],[3,10,13,6],[4,11,12,8],[7,12,9,11],[9,13,14,10]]⟩,
    ⟨8,2,8,0,[[6,8,9,5,10,11,13,12,14,7],[0,7,5],[3,8,1,6],[2,9,7],[3,10,8,7],[4,8,12,7],[5,12,11,8],[6,11,4,9],[9,11,7,10],[10,13,9,12],[6,13,14,10]]⟩,
    ⟨9,0,1,8,[[6,9,10,11,12,14,13,15,8,7],[0,7,3,8,5],[1,8,4,11,6],[2,9,8,10,7],[3,10,12,8,6],[5,12,9,4,7],[5,10,6,13,9],[7,12,13,8,11],[7,14,15,11,9],[11,14,10,13]]⟩,
    ⟨9,0,11,0,[[6,9,10,11,12,14,13,15,8,7],[0,7,9,5],[3,8,1,6],[4,9,2,7],[3,10,5,7],[4,11,6,8],[8,5,12,9],[6,13,12,10],[8,12,7,10],[9,13,8,11],[11,14,10,13],[7,14,15,11]]⟩,
    ⟨10,0,0,10,[[7,10,11,12,13,15,14,16,9,8],[0,7,6,8,5],[1,8,4,9,6],[2,9,5,12,7],[3,7,5,10,6],[3,10,9,11,8],[4,11,13,9,7],[7,14,13,6,11],[8,12,9,14,10],[10,13,8,15,12],[12,16,15,11,14]]⟩]
  | 11 => [
    ⟨6,5,0,2,[[3,8,4,11,10,12,5,7,2,9,6],[0,7,6,10,5],[1,8,6],[5,9,11,12,8],[4,9,7],[7,11,8],[3,10,7],[8,10,9]]⟩,
    ⟨6,0,0,5,[[3,8,4,11,10,12,5,7,2,9,6],[0,7,6,8,5],[1,8,7,10,6],[3,10,9,4,7],[8,12,11,7,9],[5,10,8,11,9]]⟩,
    ⟨6,7,1,0,[[3,10,12,5,8,11,4,7,2,9,6],[0,7,5],[6,10,7],[1,8,6],[3,8,7],[4,9,8],[5,10,9],[7,11,9],[8,12,11,10]]⟩,
    ⟨6,2,1,3,[[3,8,4,11,10,12,5,7,2,9,6],[0,7,6,8,5],[1,8,7,10,6],[3,10,9,4,7],[7,11,9],[8,10,5,9],[11,8,12]]⟩,
    ⟨6,4,2,1,[[3,8,4,11,10,12,5,7,2,9,6],[0,7,6,8,5],[1,8,10,6],[3,10,7],[5,10,9],[7,4,9,8],[7,11,9],[11,8,12]]⟩,
    ⟨6,1,3,2,[[3,8,4,11,10,12,5,7,2,9,6],[0,7,6,8,5],[1,8,7,10,6],[3,10,9,7],[4,9,11,7],[8,10,5,9],[11,8,12]]⟩,
    ⟨6,3,4,0,[[3,8,4,11,10,12,5,7,2,9,6],[0,7,8,5],[1,8,6],[3,10,9,7],[6,10,7],[4,9,11,7],[8,10,5,9],[11,8,12]]⟩,
    ⟨6,0,5,1,[[3,8,4,11,10,12,5,7,2,9,6],[0,7,3,10,5],[1,8,10,6],[4,9,10,7],[7,9,5,8],[6,8,11,7],[8,12,11,9]]⟩,
    ⟨7,2,0,5,[[6,13,11,12,10,5,9,4,8,3,7],[0,7,5],[1,8,7,9,6],[2,9,10,11,7],[3,10,6],[4,11,8,10,7],[6,11,9,12,8],[8,5,12,13,9]]⟩,
    ⟨7,1,2,4,[[6,13,11,12,10,5,9,4,8,3,7],[0,7,5],[1,8,7,9,6],[2,9,10,11,7],[3,10,8,6],[4,11,6,10,7],[8,5,12,13,9],[9,12,8,11]]⟩,
    ⟨7,0,4,3,[[6,13,11,12,10,5,9,4,8,3,7],[0,7,8,5],[1,8,9,10,6],[3,10,8,11,6],[5,12,13,9,7],[6,9,12,8],[2,9,11,7],[4,11,10,7]]⟩,
    ⟨7,2,5,1,[[6,13,11,12,10,5,9,4,8,3,7],[0,7,5],[1,8,6],[4,11,10,7],[3,10,9,6],[6,11,8,10],[7,9,12,5,8],[2,9,11,7],[8,12,13,9]]⟩,
    ⟨7,1,7,0,[[6,13,11,12,10,5,9,4,8,3,7],[0,7,8,5],[3,10,8,6],[1,8,11,6],[4,11,7],[2,9,10,7],[5,12,9,7],[6,10,11,9],[8,12,13,9]]⟩,
    ⟨8,0,3,5,[[6,8,4,9,5,10,11,13,12,14,7],[0,7,3,8,5],[1,8,7,9,6],[2,9,8,10,7],[3,10,9,11,6],[5,12,11,4,7],[6,13,14,10],[7,12,8,11],[10,13,9,12]]⟩,
    ⟨8,0,8,1,[[6,8,4,9,5,10,11,13,12,14,7],[0,7,3,8,5],[1,8,9,6],[2,9,11,7],[3,10,13,6],[6,11,12,10],[7,4,11,8],[5,12,9,7],[8,12,7,10],[9,13,14,10]]⟩,
    ⟨9,1,10,0,[[6,9,5,10,11,12,14,13,15,8,7],[0,7,5],[3,8,1,6],[2,9,10,7],[3,10,12,7],[4,8,9,7],[7,14,15,11],[5,12,13,8],[9,12,8,11],[4,11,13,9],[6,13,10,8],[6,11,14,10]]⟩,
    ⟨10,0,1,9,[[6,10,11,12,13,15,14,16,9,8,7],[0,7,3,8,5],[1,8,4,9,6],[2,9,5,10,7],[3,10,12,8,6],[4,11,9,14,7],[5,12,9,7],[8,11,6,13,10],[13,8,15,12,14],[9,13,11,14,10],[7,12,16,15,11]]⟩]
  | 12 => [
    ⟨7,10,0,0,[[3,7,2,9,10,5,12,8,4,11,13,6],[3,10,8],[1,8,6],[0,7,5],[4,9,7],[7,11,8],[6,10,7],[8,5,9],[6,11,9],[10,12,11],[12,9,13]]⟩,
    ⟨7,5,0,3,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,5],[3,7,8,1,6],[4,9,7],[6,10,11,9,8],[5,10,8],[9,6,11,7,10],[11,8,12],[12,9,13]]⟩,
    ⟨7,0,0,6,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,8,10,5],[1,8,9,10,6],[3,7,5,8,6],[4,9,11,10,7],[7,11,8,12,9],[6,11,12,13,9]]⟩,
    ⟨7,7,1,1,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,5],[3,7,8,1,6],[4,9,7],[6,10,9,8],[5,10,8],[6,11,9],[10,7,11],[11,8,12],[12,9,13]]⟩,
    ⟨7,2,1,4,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,5],[3,7,8,1,6],[4,9,7],[6,10,11,9,8],[5,10,7,11,8],[9,13,12,8,10],[6,11,12,9]]⟩,
    ⟨7,4,2,2,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,5],[3,7,8,1,6],[4,9,7],[6,10,9,8],[6,11,12,13,9],[5,10,8],[10,7,11],[9,12,8,11]]⟩,
    ⟨7,6,3,0,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,5],[1,8,6],[3,7,9,6],[7,4,9,8],[5,10,8],[9,11,6,10],[10,7,11],[11,8,12],[12,9,13]]⟩,
    ⟨7,1,3,3,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,5],[3,7,8,1,6],[4,9,8,10,7],[6,10,5,8],[7,11,12,13,9],[9,12,8,11],[9,6,11,10]]⟩,
    ⟨7,3,4,1,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,5],[3,7,8,1,6],[4,9,7],[6,9,8],[5,10,11,8],[6,11,7,10],[9,12,8,10],[9,13,12,11]]⟩,
    ⟨7,0,5,2,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,8,10,5],[1,8,9,6],[4,9,10,7],[3,7,11,6],[5,8,12,9,7],[6,10,11,8],[9,13,12,11]]⟩,
    ⟨7,2,6,0,[[6,13,11,4,8,3,10,12,5,9,2,7],[0,7,5],[1,8,6],[3,7,9,6],[7,4,9,8],[5,10,11,8],[6,11,7,10],[9,12,8,10],[9,13,12,11]]⟩,
    ⟨8,2,0,6,[[6,3,8,4,9,5,10,11,13,12,14,7],[0,7,5],[1,8,7,9,6],[2,9,8,10,7],[3,10,9,11,7],[4,11,8,12,7],[6,11,12,5,8],[6,13,9,12,10],[13,10,14]]⟩,
    ⟨8,1,2,5,[[6,3,8,4,9,5,10,11,13,12,14,7],[0,7,5],[1,8,7,9,6],[2,9,8,10,7],[3,10,9,11,7],[4,11,8,12,7],[6,11,12,5,8],[6,13,14,10],[10,13,9,12]]⟩,
    ⟨8,0,4,4,[[6,3,8,4,9,5,10,11,13,12,14,7],[0,7,8,12,5],[1,8,9,10,6],[4,11,9,2,7],[5,8,11,7],[6,11,12,9],[6,13,14,10,8],[3,10,12,7],[7,10,13,9]]⟩,
    ⟨8,2,5,2,[[6,3,8,4,9,5,10,11,13,12,14,7],[0,7,5],[1,8,7,9,6],[3,10,9,2,7],[4,11,7],[5,12,11,8],[6,11,9,8],[10,13,9,12],[8,12,7,10],[6,13,14,10]]⟩,
    ⟨8,1,7,1,[[6,3,8,4,9,5,10,11,13,12,14,7],[0,7,5],[1,8,7,11,6],[4,11,9,7],[3,10,12,7],[2,9,10,7],[6,9,12,8],[5,12,11,8],[8,10,13,9],[6,13,14,10]]⟩,
    ⟨8,0,9,0,[[6,3,8,4,9,5,10,11,13,12,14,7],[0,7,8,5],[1,8,11,6],[5,12,11,7],[2,9,10,7],[4,11,9,7],[3,10,12,7],[6,9,12,8],[8,10,13,9],[6,13,14,10]]⟩,
    ⟨9,0,3,6,[[6,9,4,11,10,5,12,14,13,15,8,7],[0,7,3,8,5],[1,8,9,10,6],[5,9,2,7],[3,10,8,11,6],[4,8,13,9,7],[6,13,11,12,8],[7,14,15,11],[7,12,13,10],[9,12,10,14,11]]⟩,
    ⟨9,0,8,2,[[6,9,4,11,10,5,12,14,13,15,8,7],[0,7,3,8,5],[1,8,9,10,6],[5,9,2,7],[3,10,8,6],[4,8,12,7],[7,10,12,9],[11,6,13,12],[11,14,10,13],[9,13,8,11],[7,14,15,11]]⟩,
    ⟨9,2,9,0,[[6,9,4,11,10,5,12,14,13,15,8,7],[0,7,5],[1,8,6],[2,9,10,7],[3,8,4,7],[3,10,13,6],[6,11,8,10],[7,14,15,11],[5,9,13,8],[8,12,7,9],[11,14,10,12],[9,12,13,11]]⟩,
    ⟨10,0,12,0,[[6,10,5,12,11,13,15,14,16,9,8,7],[0,7,9,5],[3,8,1,6],[2,9,10,7],[3,10,11,7],[5,8,4,7],[6,13,10,8],[6,11,4,9],[8,13,14,11],[12,14,9,13],[10,14,7,12],[9,12,15,11],[8,15,16,12]]⟩,
    ⟨11,0,1,10,[[6,11,12,13,14,16,15,17,10,9,8,7],[0,7,3,8,5],[1,8,4,9,6],[2,9,5,10,7],[3,10,8,13,6],[4,11,10,12,7],[5,12,8,11,7],[6,10,13,15,8],[7,14,15,11,9],[9,14,10,15,12],[11,14,12,16,13],[9,16,17,13]]⟩]
  | _ => []

end TwoHams.JGraph.Width6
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

/- JGraphMarkedRow -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.ClosedTile

private def readRow (p : ClosedTile) (pad left right : ℕ) :=
  let s := p.cells+pad+1
  let a := p.cells+left
  let b := p.cells+right
  let cycle := p.rows.head!
  let tail := (cycle.rotateLeft (cycle.idxOf a)).tail
  let via := (if tail.head?=some b then tail.reverse else tail).dropLast
  let G := completeGraph (Fin s)
  (do
    let q ← Table.follow G (a:Fin s) (b:Fin s) (via.map fun i => (i:Fin s))
    if h : q.support.Nodup then
      return ⟨Table.cycles G (p.vertices s).tail,q,by simpa only [Walk.isPath_def] using h⟩
    else none : Option (OpenPiece G (a:Fin s) (b:Fin s)))

def MarkedRow (p : ClosedTile) (w pad left right k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  match readRow p pad left right with
  | none => False
  | some q =>
    Fast.Valid (Fast.family q.cycles + (q.path.edges : Multiset _) +
      {s(((p.cells+left:ℕ):Fin (p.cells+pad+1)),((p.cells+right:ℕ):Fin (p.cells+pad+1)))}) S o p.cells ∧
    lengths q.cycles=parts p.x p.y p.z ∧ q.path.length+1=k ∧
    (∀ v ∈ q.path.support, p.cells+pad+1 ≤ k+v.val) ∧ 3*p.x+4*p.y+5*p.z+k=w*p.cells

instance (p : ClosedTile) (w pad left right k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.MarkedRow w pad left right k S o) := by
  unfold MarkedRow; split <;> infer_instance

theorem read_mark {w pad left right k : ℕ} {S : Finset ℕ} {o : ℕ → ℕ} {r : ClosedTile}
    (lr : left < right) (inside : right ≤ pad) (h : r.MarkedRow w pad left right k S o) :
    ∃ p : Marked (completeGraph (Fin (r.cells+pad+1))) (window (r.cells+pad+1) S o r.cells)
        ((r.cells+left:ℕ):Fin (r.cells+pad+1)) ((r.cells+right:ℕ):Fin (r.cells+pad+1)),
      lengths p.piece.cycles=parts r.x r.y r.z ∧ p.piece.path.length+1=k ∧
      (∀ v∈p.piece.path.support, r.cells+pad+1 ≤ k+v.val) ∧ 3*r.x+4*r.y+5*r.z+k=w*r.cells := by
  unfold MarkedRow at h
  split at h
  · contradiction
  next q _ =>
    refine ⟨⟨q,?_,?_⟩,h.2⟩
    · intro eq
      have e := congrArg Fin.val eq
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show r.cells+left<r.cells+pad+1 by omega),
        Nat.mod_eq_of_lt (show r.cells+right<r.cells+pad+1 by omega)] at e
      omega
    · intro e
      induction e using Sym2.ind with
      | h i j =>
        have val := Fast.valid_count h.1 i j
        simp only [Multiset.count_add,Fast.count_family,Multiset.coe_count,
          Multiset.count_singleton] at val
        by_cases a : (window (r.cells+pad+1) S o r.cells).Adj i j <;> simpa [edgeCount,a,OpenPiece.uses,eq_comm] using val

end TwoHams.JGraph.ClosedTile
end

/- JGraph6Marks -/
section
namespace TwoHams.JGraph.Width6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked_marks (k : ℕ) (lo : 7 ≤ k) (hi : k ≤ 12) :
    ∀ r∈baseRows k, r.MarkedRow 6 6 4 6 k S o := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem marks_fit (k : ℕ) (lo : 7 ≤ k) (hi : k ≤ 12) : ∀ r∈baseRows k, r.cells+7 ≤ 18 := by
  interval_cases k <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_fit (k : ℕ) (lo : 7 ≤ k) (hi : k ≤ 12) :
    ∀ a : Fin 24, ∀ b : Fin 18, ∀ c : Fin 15,
    let s := 3*a.val+4*b.val+5*c.val+k
    6*(k+1) ≤ s → s%6=0 → s ≤ 78 →
    ∃ r∈baseRows k, r.Usable Good a b c ∧ r.cells+7 ≤ max 15 (s/6+4) := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem choose_small_mark {n t k x y z : ℕ} (hn : 15 ≤ n) (top : n < 18)
    (lo : 7 ≤ k) (hi : k ≤ 12) (kt : k<t) (space : t+4 ≤ n) (wt : 3*x+4*y+5*z+k=6*t) :
    ∃ r∈baseRows k, r.Usable Good x y z ∧ r.cells+7 ≤ n := by
  have sel := small_fit k lo hi ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
  dsimp only at sel
  rw [wt] at sel
  obtain ⟨r,hr,ok,fit⟩ := sel (by omega) (by omega) (by omega)
  exact ⟨r,hr,ok,by omega⟩

end TwoHams.JGraph.Width6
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

end TwoHams.JGraph.Width3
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

theorem push_arms (f : V ↪ W) {a u v b} (q : Arms (completeGraph V) a u v b) :
    pushMass f q.uses = (q.map f).uses := by
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h; rw [push_hit,Arms.map_uses]
  · push Not at h; rw [push_miss _ _ _ h,q.outside _ _ h]

end TwoHams.JGraph
end

/- JGraphMiddle -/
section
namespace TwoHams.JGraph

def ClosedTile.Fits (p : ClosedTile) (x y z : ℕ) :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z

instance (p : ClosedTile) (x y z : ℕ) : Decidable (p.Fits x y z) := by
  unfold ClosedTile.Fits; infer_instance

end TwoHams.JGraph
end

/- JGraphSingle -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph
open Width3 (Band)

structure Boundary where
  S : Finset ℕ
  o : ℕ → ℕ
  pad : ℕ
  left : ℕ
  right : ℕ
  ordered : left<right
  inside : right<pad
  bound (d : ℕ) : d∈S → o d+d ≤ pad

structure Boundary.State (J : Boundary) (n t k : ℕ) [NeZero n] (m : Multiset ℕ) where
  mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t)
    ((t+J.left:ℕ):Fin n) ((t+J.right:ℕ):Fin n)
  sizes : lengths mark.piece.cycles=m
  length : mark.piece.path.length+1=k
  vertices : ∀ v∈mark.piece.path.support, Band J.pad (t+J.pad) v

def Lane.smallEnd {s} (L : Lane s) : Fin s := min L.a L.b
def Lane.largeEnd {s} (L : Lane s) : Fin s := max L.a L.b

theorem Lane.smallEnd_val {s} (L : Lane s) : L.smallEnd.val=L.first := by
  rcases le_total L.a L.b with h|h
  · simp [smallEnd,first,min_eq_left h,min_eq_left (show L.a.val ≤ L.b.val from h)]
  · simp [smallEnd,first,min_eq_right h,min_eq_right (show L.b.val ≤ L.a.val from h)]
theorem Lane.largeEnd_val {s} (L : Lane s) : L.largeEnd.val=L.last := by
  rcases le_total L.a L.b with h|h
  · simp [largeEnd,last,max_eq_right h,max_eq_right (show L.a.val ≤ L.b.val from h)]
  · simp [largeEnd,last,max_eq_left h,max_eq_left (show L.b.val ≤ L.a.val from h)]

structure Boundary.Tile (J : Boundary) (d : ℕ) (m : Multiset ℕ) where
  L : Lane (d+J.pad)
  src : L.i.val=J.left ∧ L.j.val=J.right
  dest : L.first=d+J.left ∧ L.last=d+J.right
  fresh : L.Fresh J.pad
  sizes : lengths L.arms.cycles=m
  length : L.arms.left.length+L.arms.right.length=d
  cover : L.arms.uses + atom L.smallEnd L.largeEnd =
    edgeCount (window (d+J.pad) J.S J.o d)+atom L.i L.j

theorem mass_split {n t d : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    (hs : Short n S) (room : t+d ≤ n) :
    edgeCount (block n S o 0 (t+d))=edgeCount (block n S o 0 t)+edgeCount (block n S o t d) := by
  obtain ⟨eq,dis⟩ := split_block hs o (a:=0) (t:=t) (u:=d) (by omega)
  simp only [Nat.zero_add] at eq dis
  classical
  funext e
  have ex : e ∈ (block n S o 0 t).edgeSet → e ∉ (block n S o t d).edgeSet := fun h => Set.disjoint_left.mp dis h
  simp only [eq,edgeCount,edgeSet_sup,Set.mem_union,Pi.add_apply]; split_ifs <;> simp_all

theorem Boundary.State.grow {J : Boundary} {n t k d : ℕ} [NeZero n] {m r : Multiset ℕ}
    (p : J.State n t k m) (tile : J.Tile d r) (hs : Short n J.S)
    (lo : J.pad ≤ t) (room : t+d ≤ n) : Nonempty (J.State n (t+d) (k+d) (m+r)) := by
  let P : Trace (Fin n) := ⟨_,_,p.mark.piece⟩
  have fit : d+J.pad ≤ n := by omega
  let f := windowEmbedding t fit
  obtain ⟨su,sv⟩ := tile.src
  obtain ⟨du,dv⟩ := tile.dest
  have all : tile.L.Within 0 (d+J.pad) := fun v _ => ⟨Nat.zero_le _,v.isLt⟩
  obtain ⟨R,ru,rv,uses,size,len,band⟩ := tile.L.route_ordered P fit tile.fresh all
    (by change ((t+J.left:ℕ):Fin n)=_; rw [su]) (by change ((t+J.right:ℕ):Fin n)=_; rw [sv])
    p.vertices (by omega) (by omega) (by omega)
  have u : R.u=((t+d+J.left:ℕ):Fin n) := by simpa only [du,Nat.add_assoc] using ru
  have v : R.v=((t+d+J.right:ℕ):Fin n) := by simpa only [dv,Nat.add_assoc] using rv
  have src₁ : f tile.L.i=((t+J.left:ℕ):Fin n) := by rw [window_val,su]
  have src₂ : f tile.L.j=((t+J.right:ℕ):Fin n) := by rw [window_val,sv]
  have end₁ : f tile.L.smallEnd=R.u := by rw [window_val,Lane.smallEnd_val,ru]
  have end₂ : f tile.L.largeEnd=R.v := by rw [window_val,Lane.largeEnd_val,rv]
  have neq : R.v≠R.u := by
    rw [←end₁,←end₂]
    intro eq
    have h := congrArg Fin.val (f.injective eq)
    rw [Lane.largeEnd_val,Lane.smallEnd_val,du,dv] at h
    have := J.ordered; omega
  have tileMass := congrArg (pushMass f) tile.cover
  simp only [push_add,push_atom,push_graph,push_arms,src₁,src₂,end₁,end₂] at tileMass
  have graph : (window (d+J.pad) J.S J.o d).map f=block n J.S J.o t d :=
    map_window hs _ fit (fun a ha => by have := J.bound a ha; omega) t
  rw [graph] at tileMass
  let mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 (t+d)) R.u R.v := {
    piece := R.p
    closing := neq
    cover e := by
      have h₁ := p.mark.cover e
      have h₂ := congrFun tileMass e
      have h₃ := congrFun uses e
      have h₄ := congrFun (mass_split (o:=J.o) hs room) e
      change R.p.uses e+_=_
      change R.p.uses e=p.mark.piece.uses e+(tile.L.arms.map f).uses e at h₃
      simp only [Pi.add_apply,atom] at h₂ h₄
      omega }
  have sz : lengths mark.piece.cycles=m+r := size.trans (congrArg₂ (·+·) p.sizes tile.sizes)
  have l : mark.piece.path.length+1=k+d := by
    change R.p.path.length+1=_
    change R.p.path.length=p.mark.piece.path.length+_ at len
    have := p.length; have := tile.length; omega
  have vs : ∀ i∈mark.piece.path.support, Band J.pad (t+d+J.pad) i := by
    change R.InBand J.pad (t+d+J.pad); simpa only [Nat.add_assoc] using band
  have ret {a b : Fin n} (M : Marked (completeGraph (Fin n)) (block n J.S J.o 0 (t+d)) a b)
      (ha : a=((t+d+J.left:ℕ):Fin n)) (hb : b=((t+d+J.right:ℕ):Fin n))
      (ms : lengths M.piece.cycles=m+r) (ml : M.piece.path.length+1=k+d)
      (mv : ∀ i∈M.piece.path.support, Band J.pad (t+d+J.pad) i) :
      Nonempty (J.State n (t+d) (k+d) (m+r)) := by subst a b; exact ⟨⟨M,ms,ml,mv⟩⟩
  exact ret mark u v sz l vs

theorem Boundary.State.finish {J : Boundary} {n t k : ℕ} [NeZero n] {m : Multiset ℕ}
    (p : J.State n t k m) (hk : 3 ≤ k) : Realizes (block n J.S J.o 0 t) (m+{k}) := by
  have len := p.length
  simpa only [p.sizes,len] using p.mark.finish_block (by omega)

end TwoHams.JGraph
end

/- JGraphTile -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph

theorem count_pair {V : Type*} (B : SimpleGraph V) [DecidableRel B.Adj] (u v : V) :
    edgeCount B s(u,v) = if B.Adj u v then 1 else 0 := by
  classical
  by_cases h : B.Adj u v
  · rw [if_pos h]
    exact if_pos (show s(u,v)∈B.edgeSet from h)
  · rw [if_neg h]
    exact if_neg (show s(u,v)∉B.edgeSet from h)

def Boundary.tile_of_lane (J : Boundary) (d : ℕ) (m : Multiset ℕ) (L : Lane (d+J.pad))
    (src : L.i.val=J.left ∧ L.j.val=J.right)
    (dest : L.first=d+J.left ∧ L.last=d+J.right) (fresh : L.Fresh J.pad)
    (sizes : lengths L.arms.cycles=m) (len : L.arms.left.length+L.arms.right.length=d)
    (edges : ∀ i j, L.arms.uses s(i,j)+atom L.smallEnd L.largeEnd s(i,j) =
      (if (window (d+J.pad) J.S J.o d).Adj i j then 1 else 0)+atom L.i L.j s(i,j)) :
    J.Tile d m := by
  refine ⟨L,src,dest,fresh,sizes,len,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    change L.arms.uses s(i,j)+atom L.smallEnd L.largeEnd s(i,j) =
      edgeCount (window (d+J.pad) J.S J.o d) s(i,j)+atom L.i L.j s(i,j)
    rw [count_pair]
    exact edges i j

end TwoHams.JGraph
end

/- JGraph3Extensions -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph.Width3

private def readArm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (via : List V) : Option (G.Walk u v) :=
  if h : u=v ∧ via=[] then some (by rw [←h.1])
  else Table.follow G u v via

def makeArms {k : ℕ} (a u v b : Fin k)
    (left right : List (Fin k)) (rows : List (List (Fin k))) :
    Option (Arms (completeGraph (Fin k)) a u v b) := do
  let l ← readArm (completeGraph (Fin k)) a u left
  let r ← readArm (completeGraph (Fin k)) v b right
  if h : l.support.Nodup ∧ r.support.Nodup then
    return ⟨(Table.cycles (completeGraph (Fin k)) rows : Multiset _),l,r,by simpa only [Walk.isPath_def] using h.1,by simpa only [Walk.isPath_def] using h.2⟩
  else none

end TwoHams.JGraph.Width3
end

/- JGraph6Growth -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width6

abbrev boundary : Boundary where
  S := S
  o := o
  pad := 7
  left := 4
  right := 6
  ordered := by decide
  inside := by decide
  bound d hd := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private def lane3 : Lane 13 :=
  ⟨12,4,6,10,(Width3.makeArms (12:Fin 13) 4 6 10 [11,9,8,7] []
    [[0,5,7],[1,6,8],[3,6,7],[4,8,11],[5,9,10],[2,7,9],[5,8,12],[3,8,10],[4,6,9],[7,10,11]]).get (by decide)⟩

def grow3 : boundary.Tile 6 (parts 10 0 0) :=
  boundary.tile_of_lane _ _ lane3 (by decide) (by decide) (by change lane3.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

private def lane4 : Lane 11 :=
  ⟨8,4,6,10,(Width3.makeArms (8:Fin 11) 4 6 10 [9,7] []
    [[0,5,8,7],[3,7,6,8],[2,7,5,9],[3,6,9,10],[1,6,4,8]]).get (by decide)⟩

def grow4 : boundary.Tile 4 (parts 0 5 0) :=
  boundary.tile_of_lane _ _ lane4 (by decide) (by decide) (by change lane4.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

private def lane5 : Lane 11 :=
  ⟨8,4,6,10,(Width3.makeArms (8:Fin 11) 4 6 10 [7] [9]
    [[1,6,10,3,8],[3,6,8,5,7],[4,6,7,9,8],[0,5,9,2,7]]).get (by decide)⟩

def grow5 : boundary.Tile 4 (parts 0 0 4) :=
  boundary.tile_of_lane _ _ lane5 (by decide) (by decide) (by change lane5.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

end TwoHams.JGraph.Width6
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

/- JGraph6Rows -/
section
namespace TwoHams.JGraph.Width6

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem base_checked (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 12) :
    ∀ r∈baseRows k, r.CheckedWith {k} 6 6 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrap15 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 12) :
    ∀ r∈baseRows k, 15 < r.cells+7 → r.cells ≤ 15 → r.CheckedMod {k} 15 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrap16 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 12) :
    ∀ r∈baseRows k, 16 < r.cells+7 → r.cells ≤ 16 → r.CheckedMod {k} 16 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrap17 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 12) :
    ∀ r∈baseRows k, 17 < r.cells+7 → r.cells ≤ 17 → r.CheckedMod {k} 17 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem base_pack {n k : ℕ} [NeZero n] (hn : 15 ≤ n) (lo : 6 ≤ k) (hi : k ≤ 12)
    (r : ClosedTile) (hr : r∈baseRows k) (lower : r.cells ≤ n) :
    Pack n S o r.cells (parts r.x r.y r.z+{k}) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  by_cases room : r.cells+7 ≤ n
  · exact ClosedTile.packWith hs (by decide) room (base_checked k lo hi r hr)
  have all : ∀ p∈baseRows k, p.cells+7 ≤ 18 := by interval_cases k <;> decide
  have lim := all r hr
  have upper : n < 18 := by omega
  apply ClosedTile.packMod hs
  interval_cases n
  · exact wrap15 k lo hi r hr (by omega) lower
  · exact wrap16 k lo hi r hr (by omega) lower
  · exact wrap17 k lo hi r hr (by omega) lower

end TwoHams.JGraph.Width6
end

/- JGraphMiddleSelect -/
section
namespace TwoHams.JGraph

theorem choose_with_remainder {w k floor X Y Z : ℕ} (B : List ClosedTile)
    (P : ℕ → ℕ → ℕ → Prop)
    (extend : ∀ a b c, P a b c →
      P (a+2*w) b c ∧ P a (b+2*w) c ∧ P a b (c+2*w))
    (bounds : ∀ n x y z, 3*x+4*y+5*z+k=w*n →
      (n<floor+10 ∨ (x<2*w ∧ y<2*w ∧ z<2*w)) → x<X ∧ y<Y ∧ z<Z)
    (finite : ∀ i : Fin X, ∀ j : Fin Y, ∀ l : Fin Z,
      let s := 3*i.val+4*j.val+5*l.val+k
      w*floor ≤ s → s%w=0 → ∃ p∈B, p.Usable P i j l)
    (n x y z : ℕ) (kn : floor ≤ n) (wt : 3*x+4*y+5*z+k=w*n) :
    ∃ p∈B, p.Usable P x y z := by
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_cases small : n<floor+10 ∨ (x<2*w ∧ y<2*w ∧ z<2*w)
    · obtain ⟨Xb,Yb,Zb⟩ := bounds n x y z wt small
      apply finite ⟨x,Xb⟩ ⟨y,Yb⟩ ⟨z,Zb⟩
      · change w*floor ≤ 3*x+4*y+5*z+k; rw [wt]; exact Nat.mul_le_mul_left w kn
      · change (3*x+4*y+5*z+k)%w=0; simp [wt]
    by_cases big : 2*w ≤ x
    · obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-6) (by omega) (x-2*w) y z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 6]; omega)
      exact ⟨p,hp,by omega,hy,hz,by
        simpa only [show x-2*w-p.x+2*w=x-p.x by omega] using (extend _ _ _ hP).1⟩
    by_cases big : 2*w ≤ y
    · obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-8) (by omega) x (y-2*w) z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 8]; omega)
      exact ⟨p,hp,hx,by omega,hz,by
        simpa only [show y-2*w-p.y+2*w=y-p.y by omega] using (extend _ _ _ hP).2.1⟩
    obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-10) (by omega) x y (z-2*w) (by omega) (by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 10]; omega)
    exact ⟨p,hp,hx,hy,by omega,by
      simpa only [show z-2*w-p.z+2*w=z-p.z by omega] using (extend _ _ _ hP).2.2⟩

theorem fill_remainder {n x y z k : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    {p : ClosedTile} (hs : Short n S) (lower : p.cells ≤ n)
    (row : Pack n S o p.cells (parts p.x p.y p.z+{k}))
    (hx : p.x ≤ x) (hy : p.y ≤ y) (hz : p.z ≤ z)
    (rest : Pack n S o (n-p.cells) (parts (x-p.x) (y-p.y) (z-p.z))) :
    Realizes (Circulant n S) (parts x y z+{k}) := by
  have both := rest.add row hs
  rw [Nat.sub_add_cancel lower,←add_assoc,←parts_add,Nat.sub_add_cancel hx,
    Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] at both
  exact both.finish hs

end TwoHams.JGraph
end

/- JGraph6Select -/
section
namespace TwoHams.JGraph.Width6

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem choose_base {k t x y z : ℕ} (lo : 6 ≤ k) (hi : k ≤ 12) (kt : k ≤ t)
    (wt : 3*x+4*y+5*z+k=6*t) : ∃ r∈baseRows k, r.Usable Good x y z := by
  apply choose_with_remainder (floor:=k) (X:=((6-1)*k+9*6)/3+1) (Y:=((6-1)*k+9*6)/4+1)
    (Z:=((6-1)*k+9*6)/5+1) (baseRows k) Good _ _ _ t x y z kt wt
  · intro a b c h
    unfold Good at *
    omega
  · intro n a b c eq small
    omega
  · interval_cases k <;> decide +kernel

end TwoHams.JGraph.Width6
end

/- JGraph6Middle -/
section
namespace TwoHams.JGraph.Width6

theorem middle345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (k x y z : ℕ)
    (lo : 6 ≤ k) (hi : k ≤ 12) (kn : k ≤ n) (wt : 3*x+4*y+5*z+k=6*n) :
    Realizes (Circulant n (jumps 6)) (parts x y z+{k}) := by
  rw [show jumps 6=S by decide]
  obtain ⟨r,hr,hx,hy,hz,rest⟩ := choose_base lo hi kn wt
  have eq : 3*r.x+4*r.y+5*r.z+k=6*r.cells := by simpa using (base_checked k lo hi r hr).2.2.2
  have lower : r.cells ≤ n := by omega
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  apply fill_remainder hs lower (base_pack hn lo hi r hr lower) hx hy hz
  apply pack345 hn _ _ _ _ _ rest
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
  omega

end TwoHams.JGraph.Width6
end

/- JGraphSingleStart -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph

theorem closed_family {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V}
    {m : Multiset ℕ} (h : Realizes B m) :
    ∃ C : Multiset (Cycle (completeGraph V)), lengths C=m ∧
      ∀ e, (C.filter fun c => e ∈ c.edges).card=edgeCount B e := by
  classical
  obtain ⟨D,hD,rfl⟩ := h
  refine ⟨D.map (liftCycle (K:=completeGraph V) le_top), by simp [lengths,Multiset.map_map],?_⟩
  intro e
  have same (s : Multiset (Cycle B)) :
      ((s.map (liftCycle (K:=completeGraph V) le_top)).filter fun c => e ∈ c.edges).card =
        (s.filter fun c => e ∈ c.edges).card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => by_cases mem : e∈a.edges <;> simp [mem,ih]
  rw [same]
  by_cases mem : e∈B.edgeSet
  · simpa [edgeCount,mem] using hD e (mem_edgeFinset.mpr mem)
  · have zero : D.filter (fun c => e∈c.edges)=0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro c hc
      exact mem (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2)
    simp [edgeCount,mem,zero]

theorem Boundary.start {J : Boundary} {n t k b s : ℕ} [NeZero n] {m r : Multiset ℕ}
    {u v : Fin s} (p : Marked (completeGraph (Fin s)) (window s J.S J.o b) u v)
    (sz : s=b+J.pad) (src : u.val=b+J.left) (dest : v.val=b+J.right)
    (ml : lengths p.piece.cycles=m) (len : p.piece.path.length+1=k)
    (vs : ∀ i∈p.piece.path.support, b+J.pad ≤ k+i.val)
    (hs : Short n J.S) (space : s ≤ n) (kt : k ≤ t) (bt : b ≤ t) (tn : t ≤ n)
    (initial : Realizes (block n J.S J.o 0 (t-b)) r) : Nonempty (J.State n t k (r+m)) := by
  classical
  let f := windowEmbedding (t-b) space
  let q := p.map f
  obtain ⟨C,Csize,Ccount⟩ := closed_family initial
  have eq : (window s J.S J.o b).map f=block n J.S J.o (t-b) b :=
    map_window hs _ space (fun d hd => by have := J.bound d hd; omega) (t-b)
  have split := mass_split (S:=J.S) (o:=J.o) (t:=t-b) (d:=b) hs (by omega)
  rw [Nat.sub_add_cancel bt] at split
  let mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t) (f u) (f v) := {
    piece := ⟨C+q.piece.cycles,q.piece.path,q.piece.simple⟩
    closing := q.closing
    cover e := by
      have H := (q.cover e).trans (congrArg (fun G => edgeCount G e) eq)
      have M := congrFun split e
      dsimp only [OpenPiece.uses] at H ⊢
      rw [Multiset.filter_add,Multiset.card_add,Ccount]
      simp only [Pi.add_apply] at M
      omega }
  have sizes : lengths mark.piece.cycles=r+m := by
    change lengths (C+(p.piece.map f).cycles)=_
    simpa [lengths,Multiset.map_add] using congrArg₂ (·+·) Csize ((p.piece.map_lengths f).trans ml)
  have length : mark.piece.path.length+1=k := by
    change (p.piece.map f).path.length+1=k
    rwa [OpenPiece.map_length]
  have vertices : ∀ i∈mark.piece.path.support, Width3.Band J.pad (t+J.pad) i := by
    intro i hi
    change i∈(p.piece.map f).path.support at hi
    rw [OpenPiece.map_support,List.mem_map] at hi
    obtain ⟨j,hj,rfl⟩ := hi
    have h := vs j hj
    exact ⟨t-b+j.val,by omega,by have := j.isLt; omega,(window_val ..).symm⟩
  have ret {a c : Fin n} (M : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t) a c)
      (ha : a=((t+J.left:ℕ):Fin n)) (hc : c=((t+J.right:ℕ):Fin n))
      (ms : lengths M.piece.cycles=r+m) (ll : M.piece.path.length+1=k)
      (mv : ∀ i∈M.piece.path.support, Width3.Band J.pad (t+J.pad) i) :
      Nonempty (J.State n t k (r+m)) := by subst a c; exact ⟨⟨M,ms,ll,mv⟩⟩
  apply ret mark _ _ sizes length vertices
  · rw [window_val,src,←Nat.add_assoc,Nat.sub_add_cancel bt]
  · rw [window_val,dest,←Nat.add_assoc,Nat.sub_add_cancel bt]

end TwoHams.JGraph
end

/- JGraphMarkedStart -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

theorem Boundary.start_row {n k t x y z w pad : ℕ} [NeZero n] (J : Boundary)
    (r : ClosedTile) (padding : J.pad=pad+1) (cert : r.MarkedRow w pad J.left J.right k J.S J.o)
    (hs : Short n J.S) (fit : r.cells+pad+1 ≤ n) (kt : k ≤ t) (tn : t ≤ n)
    (hx : r.x ≤ x) (hy : r.y ≤ y) (hz : r.z ≤ z) (wt : 3*x+4*y+5*z+k=w*t)
    (pos : 0<w)
    (rest : ∀ b, 3*(x-r.x)+4*(y-r.y)+5*(z-r.z)=w*b →
      Pack n J.S J.o b (parts (x-r.x) (y-r.y) (z-r.z))) :
    Nonempty (J.State n t k (parts x y z)) := by
  have left := J.ordered
  have right := J.inside
  obtain ⟨p,ml,len,vs,weight⟩ := ClosedTile.read_mark left (by omega) cert
  have bt : r.cells ≤ t := by
    by_contra! lt
    have := Nat.mul_lt_mul_of_pos_left lt pos
    omega
  have eq : 3*(x-r.x)+4*(y-r.y)+5*(z-r.z)=w*(t-r.cells) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]; omega
  have initial := rest (t-r.cells) eq 0 (by omega)
  have h := J.start (t:=t) (k:=k) (b:=r.cells) p (by omega)
    (by change (r.cells+J.left)%(r.cells+pad+1)=_; exact Nat.mod_eq_of_lt (by omega))
    (by change (r.cells+J.right)%(r.cells+pad+1)=_; exact Nat.mod_eq_of_lt (by omega))
    ml len (by simpa only [padding,Nat.add_assoc] using vs) hs fit kt bt tn initial
  simpa only [←parts_add,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] using h

end TwoHams.JGraph
end

/- JGraphInduction -/
section
namespace TwoHams.JGraph

structure Boundary.Step (J : Boundary) (x y z : ℕ) where
  d : ℕ
  i : ℕ
  j : ℕ
  l : ℕ
  tile : J.Tile d (parts i j l)
  hx : i ≤ x
  hy : j ≤ y
  hz : l ≤ z

theorem Boundary.induct_length {n w first last margin : ℕ} [NeZero n] (J : Boundary)
    (hs : Short n J.S) (pad : J.pad ≤ first)
    (base : ∀ t k x y z, first ≤ k → k ≤ last → k<t → t+margin ≤ n →
      3*x+4*y+5*z+k=w*t → Nonempty (J.State n t k (parts x y z)))
    (choose : ∀ t k x y z, last<k → k<t → 3*x+4*y+5*z+k=w*t →
      ∃ s : J.Step x y z, 0<s.d ∧ margin ≤ s.d ∧ first+s.d ≤ k ∧
        3*s.i+4*s.j+5*s.l+s.d=w*s.d)
    (t k x y z : ℕ) (lo : first ≤ k) (kt : k<t) (tn : t ≤ n)
    (space : k ≤ last → t+margin ≤ n) (wt : 3*x+4*y+5*z+k=w*t) :
    Nonempty (J.State n t k (parts x y z)) := by
  induction k using Nat.strong_induction_on generalizing t x y z with
  | h k ih =>
    by_cases small : k ≤ last
    · exact base t k x y z lo small kt (space small) wt
    obtain ⟨s,pos,low,high,budget⟩ := choose t k x y z (by omega) kt wt
    have hx := s.hx
    have hy := s.hy
    have hz := s.hz
    obtain ⟨q⟩ := ih (k-s.d) (by omega) (t-s.d) (x-s.i) (y-s.j) (z-s.l) (by omega)
      (by omega) (by omega) (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]; omega)
    have H := q.grow s.tile hs (by omega) (by omega)
    simpa only [←parts_add,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz,
      Nat.sub_add_cancel (by omega : s.d ≤ t),Nat.sub_add_cancel (by omega : s.d ≤ k)] using H

end TwoHams.JGraph
end

/- JGraphWidth6 -/
section
namespace TwoHams.JGraph.Width6

private theorem short {n : ℕ} (hn : 15 ≤ n) : Short n S := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

private theorem base {n : ℕ} [NeZero n] (hn : 15 ≤ n) (t k x y z : ℕ) (lo : 7 ≤ k)
    (hi : k ≤ 12) (kt : k<t) (space : t+4 ≤ n) (wt : 3*x+4*y+5*z+k=6*t) :
    Nonempty (boundary.State n t k (parts x y z)) := by
  obtain ⟨r,hr,⟨hx,hy,hz,good⟩,fit⟩ :
      ∃ r∈baseRows k, r.Usable Good x y z ∧ r.cells+7 ≤ n := by
    by_cases big : 18 ≤ n
    · obtain ⟨r,hr,ok⟩ := choose_base (by omega) hi kt.le wt
      exact ⟨r,hr,ok,(marks_fit k lo hi r hr).trans big⟩
    exact choose_small_mark hn (by omega) lo hi kt space wt
  exact boundary.start_row r rfl (checked_marks k lo hi r hr) (short hn) fit kt.le (by omega)
    hx hy hz wt (by decide) (fun _ eq => pack345 hn _ _ _ _ eq good)

private theorem select_step (t k x y z : ℕ) (lo : 12<k) (kt : k<t) (wt : 3*x+4*y+5*z+k=6*t) :
    ∃ s : boundary.Step x y z, 0<s.d ∧ 4 ≤ s.d ∧ 7+s.d ≤ k ∧
      3*s.i+4*s.j+5*s.l+s.d=6*s.d := by
  by_cases triangles : 10 ≤ x
  · exact ⟨⟨6,10,0,0,grow3,triangles,by omega,by omega⟩,by change 0 < 6; decide,by change 4 ≤ 6; decide,by dsimp; omega,rfl⟩
  by_cases squares : 5 ≤ y
  · exact ⟨⟨4,0,5,0,grow4,by omega,squares,by omega⟩,by change 0 < 4; decide,by change 4 ≤ 4; decide,by dsimp; omega,rfl⟩
  exact ⟨⟨4,0,0,4,grow5,by omega,by omega,by omega⟩,by change 0 < 4; decide,by change 4 ≤ 4; decide,by dsimp; omega,rfl⟩

theorem all_middle {n : ℕ} [NeZero n] (hn : 15 ≤ n) (k x y z : ℕ) (lo : 6 ≤ k)
    (hi : k<n) (wt : 3*x+4*y+5*z+k=6*n) :
    Realizes (Circulant n (jumps 6)) (parts x y z+{k}) := by
  by_cases small : k ≤ 12
  · exact middle345 hn k x y z lo small hi.le wt
  obtain ⟨q⟩ := boundary.induct_length (short hn) (by decide) (base hn) select_step n k x y z
    (by omega) hi le_rfl (by omega) wt
  rw [show jumps 6=S by decide,←full (o:=o) (short hn)]
  exact q.finish (by omega)

end TwoHams.JGraph.Width6
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_case2Proof : AlspachReuseR1.H2 := by
  dsimp only [AlspachReuseR1.H2]
  intro n ev hn inst w x y z l E width room room7 hl card bounds ok total
  obtain rfl : w=6 := by omega
  change (TwoHams.smallList n x y z l E).sum=6*n at total
  change Realizes (Circulant n (jumps 6)) (TwoHams.smallList n x y z l E)
  rcases hl with rfl | ⟨hw,rfl⟩
  · exact by
      by_cases empty : E=0
      · subst E
        have eq : 3*x+4*y+5*z=6*n := by simpa [TwoHams.smallList,rep,Nat.mul_comm] using total
        simpa [TwoHams.smallList,rep] using JGraph.Width6.closed345 (by omega) x y z eq (by omega)
      · obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card=1 by have nz : E.card≠0 := fun h => empty (Multiset.card_eq_zero.mp h); omega)
        obtain ⟨kl,ku⟩ := bounds k (by simp)
        have eq : 3*x+4*y+5*z+k=6*n := by simpa [TwoHams.smallList,rep] using total
        simpa [TwoHams.smallList,rep] using JGraph.Width6.all_middle (by omega) k x y z kl ku eq
  · omega

end OMACombCase2


namespace OMACombCase3


-- Transparently adapted from the Apache-2.0 open PR #155795 by @aliuyar1234.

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

/- JGraph7 -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev S : Finset ℕ := {1,2,3,4,5,6,7}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def o : ℕ → ℕ
  | 1 => 3
  | 2 => 5
  | 3 => 3
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def tiles : List ClosedTile := [
  ⟨1,1,1,0,
    [[0,6,3,4], [0,5,7]]⟩,
  ⟨2,0,1,2,
    [[0,5,7,4], [0,6,8,1,7], [3,4,5,1,6]]⟩,
  ⟨2,3,0,1,
    [[0,7,4], [1,6,8], [0,6,3,4,5], [5,1,7]]⟩,
  ⟨3,0,4,1,
    [[0,6,3,4], [1,6,8,5], [1,7,9,2,8], [0,5,4,7], [5,6,2,7]]⟩,
  ⟨3,2,0,3,
    [[0,5,6,3,4], [0,6,1,5,7], [1,7,4,5,8], [6,2,8], [2,7,9]]⟩,
  ⟨4,0,7,0,
    [[0,7,3,4], [0,6,1,5], [3,10,8,6], [2,8,3,9], [5,8,1,7], [4,5,6,7], [2,7,9,6]]⟩,
  ⟨4,1,0,5,
    [[0,7,9,3,4], [5,0,6,3,7], [1,7,2,6,8], [1,6,7,4,5], [2,8,5,6,9], [3,8,10]]⟩,
  ⟨5,0,0,7,
    [[0,7,9,3,4], [5,0,6,3,7], [1,7,4,8,5], [1,6,2,7,8], [6,7,10,3,8], [2,8,10,4,9], [4,11,9,6,5]]⟩,
  ⟨6,14,0,0,
    [[0,7,4], [0,6,5], [1,8,5], [2,9,6], [1,7,6], [3,8,6], [3,9,4], [5,9,7], [2,8,7], [3,10,7], [5,10,12], [8,4,10], [9,8,11], [4,11,5]]⟩,
  ⟨9,21,0,0,
    [[0,7,4], [0,6,5], [1,6,8], [2,8,7], [2,9,6], [3,8,4], [3,7,6], [3,9,10], [4,9,11], [5,1,7], [4,10,5], [5,11,12], [7,12,9], [7,14,11], [6,11,13], [7,13,10], [5,9,8], [8,11,10], [8,13,15], [10,6,12], [12,8,14]]⟩,
  
  ⟨4,8,1,0, [[3,8,10],[1,6,2,8],[1,5,7],[2,7,9],[3,4,7],[0,4,5],[0,6,7],[3,6,9],[5,6,8]]⟩,
  ⟨5,10,0,1, [[0,4,11,9,6],[0,5,7],[2,7,9],[2,6,8],[3,6,7],[1,5,6],[1,7,8],[3,4,9],[3,8,10],[4,5,8],[4,7,10]]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev Good (x y z : ℕ) : Prop :=
  x ≠ 7 ∨ y ≠ 0 ∨ z ≠ 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ p ∈ tiles, p.Checked 7 6 S o := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem peel (x y z : ℕ) (ok : Good x y z) (pos : 0 < x+y+z)
    (eq : (3*x+4*y+5*z)%7=0) : ∃ p ∈ tiles, p.Usable Good x y z := by
  by_cases large : 22 ≤ x
  · refine ⟨tiles[8],by decide,?_⟩
    change 14 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ Good (x-14) (y-0) (z-0)
    unfold Good at *
    omega
  by_cases large : 8 ≤ y
  · refine ⟨tiles[5],by decide,?_⟩
    change 0 ≤ x ∧ 7 ≤ y ∧ 0 ≤ z ∧ Good (x-0) (y-7) (z-0)
    unfold Good at *
    omega
  by_cases large : 8 ≤ z
  · refine ⟨tiles[7],by decide,?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 7 ≤ z ∧ Good (x-0) (y-0) (z-7)
    unfold Good at *
    omega
  have finite : ∀ i : Fin 22, ∀ j : Fin 8, ∀ k : Fin 8, Good i j k →
      0 < i.val+j.val+k.val → (3*i.val+4*j.val+5*k.val)%7=0 →
      ∃ p ∈ tiles, p.Usable Good i j k := by decide +kernel
  exact finite ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ok pos eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem wrapped : ∀ q ∈ tiles, 15<q.cells+6+1 → q.CheckedMod 0 15 S o := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pack345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (t x y z : ℕ)
    (total : 3*x+4*y+5*z=7*t) (ok : x ≠ 7 ∨ y ≠ 0 ∨ z ≠ 0) : Pack n S o t (parts x y z) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fits : ∀ p ∈ tiles, p.cells+6+1 ≤ 16 := by decide
  apply pack_available hs (by decide) tiles Good checked _ peel t x y z total ok
  intro p hp
  by_cases room : p.cells+6+1 ≤ n
  · simpa using ClosedTile.packWith hs (by decide) room (checked p hp)
  have lim := fits p hp
  obtain rfl : n=15 := by omega
  simpa using ClosedTile.packMod hs (wrapped p hp (by omega))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem closed345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (x y z : ℕ)
    (total : 3*x+4*y+5*z=7*n) (ok : x ≠ 7 ∨ y ≠ 0 ∨ z ≠ 0) : Realizes (Circulant n (jumps 7)) (parts x y z) := by
  rw [show jumps 7 = S by decide]
  apply (pack345 hn n x y z total ok).finish
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

end TwoHams.JGraph.Width7
end

/- JGraph7Data -/
section
namespace TwoHams.JGraph.Width7

def baseRows : ℕ → List ClosedTile
  | 6 => [
    ⟨7,11,0,2,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,2,7],[7,3,9],[1,7,8],[9,5,11],[4,11,8],[6,10,7],[6,11,13],[2,8,9],[3,8,10],[5,10,12],[4,10,9],[6,12,9]]⟩,
    ⟨7,6,0,5,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,7],[4,10,5,11,8],[10,6,12],[3,9,10],[6,11,13],[4,9,11],[5,12,9]]⟩,
    ⟨7,1,0,8,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,4,9,10],[3,9,11,8,7],[4,10,12,5,11],[5,10,6,12,9],[6,11,13]]⟩,
    ⟨7,13,1,0,[[5,8,6,3,4,7],[0,6,2,7],[0,5,4],[4,11,8],[1,6,5],[3,8,10],[1,7,8],[2,8,9],[6,12,9],[9,5,11],[5,10,12],[6,11,13],[6,10,7],[7,3,9],[4,10,9]]⟩,
    ⟨7,8,1,3,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,3,10,8],[5,10,12],[2,9,12,6],[6,11,13],[2,8,7],[4,11,8],[3,9,8],[6,10,7],[4,10,9],[9,5,11]]⟩,
    ⟨7,3,1,6,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,4,9,10],[3,9,11,8,7],[4,10,5,11],[5,12,9],[6,11,13],[10,6,12]]⟩,
    ⟨7,10,2,1,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,7],[2,7,10,6],[4,10,9],[1,7,8],[2,8,9],[7,3,9],[9,5,11],[5,10,12],[3,8,10],[6,12,9],[6,11,13],[4,11,8]]⟩,
    ⟨7,5,2,4,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,7],[4,10,5,11],[5,12,9],[3,9,10],[4,9,11,8],[10,6,12],[6,11,13]]⟩,
    ⟨7,0,2,7,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,4,9,10],[3,9,11,8,7],[4,10,6,13,11],[5,10,12,9],[5,11,6,12]]⟩,
    ⟨7,7,3,2,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,8],[2,9,12,6],[3,8,7],[3,9,8,10],[5,10,12],[6,10,7],[4,10,9],[6,11,13],[4,11,8],[9,5,11]]⟩,
    ⟨7,2,3,5,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,4,10],[3,9,11,8,7],[5,10,12],[6,12,9,10],[4,9,5,11],[6,11,13]]⟩,
    ⟨7,9,4,0,[[5,8,6,3,4,7],[0,6,1,7],[0,5,4],[1,8,10,5],[2,8,3,9],[2,7,6],[5,11,13,6],[3,10,7],[7,8,9],[6,11,9],[4,11,8],[5,12,9],[4,10,9],[10,6,12]]⟩,
    ⟨7,4,4,3,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,7,6],[3,8,10],[3,9,10,7],[4,10,5,11],[4,9,11,8],[5,12,9],[6,11,13],[10,6,12]]⟩,
    ⟨7,6,5,1,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,9,7],[1,7,2,8],[2,9,6],[3,10,6,7],[3,9,11,8],[4,10,5,11],[4,9,8],[5,12,6],[6,11,13],[8,7,10],[10,9,12]]⟩,
    ⟨7,1,5,4,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,3,7,6],[4,10,7,8],[6,11,13],[4,9,5,11],[8,11,9,10],[3,9,12,10],[5,10,6,12]]⟩,
    ⟨7,3,6,2,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,8],[2,9,12,6],[4,9,5,11],[5,10,12],[6,11,13],[7,8,9,10],[3,9,11,8],[8,4,10],[3,10,6,7]]⟩,
    ⟨7,5,7,0,[[5,8,6,3,4,7],[0,6,1,7],[0,5,4],[1,8,10,5],[2,8,3,9],[2,7,9,6],[3,10,7],[4,10,9,8],[4,9,11],[6,11,8,7],[5,11,13,6],[10,6,12],[5,12,9]]⟩,
    ⟨7,0,7,3,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,8],[2,9,11,13,6],[4,9,5,11],[3,8,4,10],[6,11,8,7],[3,9,10,7],[8,9,12,10],[5,10,6,12]]⟩,
    ⟨7,2,8,1,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,9,7],[1,7,2,8],[2,9,6],[3,10,6,7],[3,9,4,8],[5,11,13,6],[9,12,6,11],[8,11,4,10],[7,8,9,10],[5,10,12]]⟩,
    ⟨7,1,10,0,[[5,8,6,3,4,7],[0,6,1,7],[0,5,4],[1,8,10,5],[2,8,3,9],[2,7,9,6],[3,10,6,7],[4,10,7,8],[4,9,8,11],[5,12,10,9],[5,11,13,6],[9,12,6,11]]⟩,
    ⟨8,15,0,1,[[5,8,6,3,4,7],[0,6,9,11,7],[0,5,4],[7,12,14],[4,11,8],[2,8,9],[1,7,8],[3,8,10],[1,6,5],[5,11,10],[2,7,6],[10,6,12],[6,11,13],[7,3,9],[5,12,9],[4,10,9],[7,13,10]]⟩,
    ⟨8,10,0,4,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,3,7,6],[8,4,10],[3,9,10],[6,11,13],[10,6,12],[7,13,10],[7,11,8],[7,12,14],[5,12,9],[4,9,11],[5,11,10]]⟩,
    ⟨8,5,0,7,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,4,11,7],[3,9,12,5,10],[7,13,6,11,8],[9,5,11],[4,10,9],[10,6,12],[7,12,14],[11,10,13]]⟩,
    ⟨8,0,0,10,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,4,11,7],[3,9,12,5,10],[6,12,14,7,13],[7,12,10,11,8],[5,11,13,10,9],[9,4,10,6,11]]⟩,
    ⟨8,0,5,6,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,9,8],[2,8,10,7,6],[3,8,4,9,10],[5,11,7,14,12],[3,9,12,7],[4,10,6,11],[10,13,6,12],[7,13,11,8],[9,5,10,11]]⟩,
    ⟨8,0,10,2,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,6,9,7],[1,7,2,8],[2,9,11,6],[3,9,4,10],[3,8,10,7],[4,11,7,8],[5,11,8,9],[5,10,9,12],[6,13,11,10],[6,12,14,7],[10,13,7,12]]⟩,
    ⟨9,19,0,0,[[3,7,4,8,5,6],[0,5,4],[0,6,7],[1,6,8],[5,1,7],[2,8,7],[2,9,6],[7,12,9],[5,11,12],[10,6,12],[8,13,15],[3,8,10],[12,8,14],[3,9,4],[9,8,11],[4,10,11],[5,10,9],[7,13,10],[6,11,13],[7,14,11]]⟩,
    ⟨9,0,13,1,[[5,8,6,3,4,7],[0,6,1,5,4],[0,5,9,7],[1,7,2,8],[2,9,11,6],[3,9,6,7],[3,8,4,10],[4,9,8,11],[5,12,10,6],[5,11,13,10],[6,12,8,13],[7,13,15,8],[7,12,9,10],[8,14,11,10],[7,14,12,11]]⟩,
    ⟨10,0,16,0,[[5,8,6,3,4,7],[0,6,1,7],[0,5,9,4],[1,8,10,5],[2,8,3,9],[2,7,9,6],[3,10,12,7],[4,11,6,5],[4,10,7,8],[9,12,5,11],[6,13,9,10],[6,12,11,7],[11,14,7,13],[12,15,9,14],[8,15,13,12],[8,14,16,9],[8,13,10,11]]⟩,
    ⟨12,26,0,0,[[3,7,4,8,5,6],[0,5,4],[5,1,7],[1,6,8],[0,6,7],[2,8,7],[2,9,6],[3,9,8],[4,9,11],[5,10,9],[9,14,16],[13,9,15],[3,10,4],[10,16,13],[10,15,17],[5,11,12],[8,15,11],[11,17,14],[8,14,10],[7,11,10],[11,16,18],[10,6,12],[7,12,9],[12,15,14],[8,13,12],[6,11,13],[7,13,14]]⟩]
  | 7 => [
    ⟨8,13,0,2,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,7],[1,7,10,13,6],[6,2,8],[7,12,14],[2,7,9],[4,9,11],[3,8,7],[5,12,9],[3,9,10],[4,10,5],[5,11,6],[10,6,12],[8,11,10],[11,7,13]]⟩,
    ⟨8,8,0,5,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,2,9,7],[6,1,7,2,8],[3,10,12,6,7],[8,3,9,11,10],[4,11,5],[4,10,9],[5,12,9],[5,10,6],[6,11,13],[7,13,10],[7,11,8],[7,12,14]]⟩,
    ⟨8,3,0,8,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,2,9,7],[6,1,7,2,8],[3,10,12,6,7],[8,3,9,11,10],[4,9,12,5,11],[4,10,13,6,5],[5,10,9],[7,8,11,6,10],[7,12,14],[11,7,13]]⟩,
    ⟨8,15,1,0,[[5,8,9,6,3,4,7],[0,5,4],[1,7,3,8],[1,6,5],[6,2,8],[0,6,7],[7,11,8],[8,4,10],[6,11,13],[7,13,10],[7,12,14],[2,7,9],[4,9,11],[5,11,10],[3,9,10],[10,6,12],[5,12,9]]⟩,
    ⟨8,10,1,3,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[2,9,7,10,6],[3,8,10],[4,10,5],[3,9,5,11,7],[6,13,7],[5,12,6],[2,8,7],[7,12,14],[6,11,8],[10,9,12],[4,9,11],[11,10,13]]⟩,
    ⟨8,5,1,6,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,4,11,8],[4,10,7,6,5],[5,10,12],[6,12,9,10,11],[9,5,11],[6,13,10],[11,7,13],[7,12,14]]⟩,
    ⟨8,0,1,9,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,4,11,8],[4,10,7,6,5],[9,5,12,10,11],[5,11,13,6,10],[6,12,14,7,11],[9,10,13,7,12]]⟩,
    ⟨8,12,2,1,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[2,7,9],[6,2,8],[3,8,11,7],[3,9,10],[5,11,6],[4,10,5],[8,7,10],[7,12,14],[5,12,9],[10,6,12],[4,9,11],[11,10,13],[6,13,7]]⟩,
    ⟨8,7,2,4,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,4,11,8],[4,10,5],[7,14,12,10],[5,12,9],[6,12,7],[9,10,11],[11,7,13],[5,11,6],[6,13,10]]⟩,
    ⟨8,2,2,7,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,4,11,8],[4,10,7,6,5],[9,5,12,10,11],[5,11,6,10],[11,7,13],[6,12,9,10,13],[7,12,14]]⟩,
    ⟨8,9,3,2,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,3,7],[3,9,10],[4,10,5],[6,12,14,7],[4,9,11],[5,12,9],[7,12,10],[5,11,6],[11,7,13],[6,13,10],[8,11,10]]⟩,
    ⟨8,4,3,5,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,4,11,8],[4,10,7,6,5],[5,12,10,9],[5,11,10],[6,13,10],[11,7,13],[7,12,14],[9,12,6,11]]⟩,
    ⟨8,11,4,0,[[5,8,9,6,3,4,7],[0,5,1,7],[0,6,5,4],[1,6,8],[2,9,7,6],[2,8,3,7],[3,9,10],[4,9,11],[5,11,10],[5,12,9],[6,11,13],[7,13,10],[7,12,14],[8,4,10],[7,11,8],[10,6,12]]⟩,
    ⟨8,6,4,3,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,11,8],[4,9,5,11],[4,10,5],[6,11,10,7],[5,12,6],[7,12,14],[11,7,13],[10,9,12],[6,13,10]]⟩,
    ⟨8,1,4,6,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,4,11,8],[4,10,7,6,5],[9,5,12,10,11],[5,11,13,10],[6,11,7,13],[7,12,14],[6,12,9,10]]⟩,
    ⟨8,8,5,1,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[2,9,7,6],[2,8,3,7],[3,9,4,10],[4,11,9,5],[5,11,10],[6,11,13],[5,12,6],[6,10,8],[7,11,8],[7,13,10],[7,12,14],[10,9,12]]⟩,
    ⟨8,3,5,4,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,4,11,8],[4,10,6,5],[5,12,10,9],[9,12,6,11],[5,11,13,10],[6,13,7],[7,11,10],[7,12,14]]⟩,
    ⟨8,5,6,2,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,3,7],[3,9,4,10],[4,11,6,5],[5,10,12],[6,13,10],[6,12,14,7],[7,12,9,10],[9,5,11],[8,11,10],[11,7,13]]⟩,
    ⟨8,0,6,5,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,4,11,8],[4,10,13,6,5],[9,10,6,11],[5,10,12,9],[6,12,14,7],[5,11,7,12],[7,13,11,10]]⟩,
    ⟨8,7,7,0,[[5,8,9,6,3,4,7],[0,5,1,7],[0,6,5,4],[1,6,8],[2,9,7,6],[2,8,3,7],[3,9,4,10],[4,11,8],[5,12,10,9],[9,12,6,11],[5,11,10],[6,13,10],[7,12,14],[8,7,10],[11,7,13]]⟩,
    ⟨8,2,7,3,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,11,8],[4,9,5,11],[4,10,6,5],[5,10,12],[6,12,14,7],[6,11,13],[7,12,9,10],[7,13,10,11]]⟩,
    ⟨8,4,8,1,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[2,9,7,6],[2,8,3,7],[3,9,4,10],[4,11,6,5],[5,10,12],[9,5,11],[6,13,7,8],[6,12,9,10],[7,12,14],[7,11,13,10],[8,11,10]]⟩,
    ⟨8,1,9,2,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,3,7],[3,9,4,10],[4,11,6,5],[5,12,10,9],[6,12,14,7],[6,13,11,10],[7,13,10],[8,11,5,10],[9,12,7,11]]⟩,
    ⟨8,3,10,0,[[5,8,9,6,3,4,7],[0,5,1,7],[0,6,5,4],[1,6,8],[2,9,7,6],[2,8,3,7],[3,9,4,10],[4,11,8],[5,12,10,9],[9,12,6,11],[5,11,13,10],[7,13,6,10],[8,7,11,10],[7,12,14]]⟩,
    ⟨8,0,11,1,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[2,9,7,6],[2,8,3,7],[3,9,4,10],[4,11,6,5],[5,10,6,12],[7,14,12,10],[6,13,10,8],[9,12,7,11],[5,11,10,9],[7,13,11,8]]⟩,
    ⟨9,17,0,1,[[5,8,9,6,3,4,7],[0,5,4],[6,2,8],[0,6,7],[2,7,13,11,9],[6,13,10],[1,7,8],[1,6,5],[8,13,15],[4,10,9],[5,12,9],[5,11,10],[6,12,11],[7,3,9],[3,8,10],[4,11,8],[12,8,14],[7,12,10],[7,14,11]]⟩,
    ⟨9,12,0,4,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,2,9,7],[6,1,7,2,8],[3,8,12,6,7],[8,13,15],[3,9,10],[4,9,11],[4,10,5],[5,12,9],[5,11,6],[11,7,13],[6,13,10],[8,14,11],[8,7,10],[7,12,14],[10,11,12]]⟩,
    ⟨9,7,0,7,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,2,9,7],[6,1,7,2,8],[3,10,12,6,7],[8,3,9,11,10],[4,11,5],[7,14,11,13,10],[5,10,6],[4,10,9],[7,11,8],[6,11,12,7,13],[12,8,14],[8,13,15],[5,12,9]]⟩,
    ⟨9,2,0,10,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,2,9,7],[6,1,7,2,8],[3,10,12,6,7],[8,3,9,11,10],[4,9,12,5,11],[4,10,13,6,5],[5,10,9],[7,8,11,6,10],[11,12,14,7,13],[7,12,8,14,11],[8,13,15]]⟩,
    ⟨9,0,4,8,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,11,12,8],[4,9,12,5,11],[4,10,9,5],[5,10,7,12,6],[10,11,7,14,12],[6,10,13,7],[11,14,8,15,13],[8,13,6,11]]⟩,
    ⟨9,0,9,4,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[6,2,9,7,8],[2,8,10,3,7],[3,9,11,12,8],[4,9,5,11],[4,10,6,5],[5,10,9,12],[6,13,10,7],[7,13,8,14],[8,15,13,11],[10,11,6,12],[7,12,14,11]]⟩,
    ⟨9,0,14,0,[[5,8,9,6,3,4,7],[0,5,1,7],[0,6,5,4],[1,6,2,8],[2,7,3,9],[3,8,4,10],[4,9,5,11],[5,10,6,12],[6,7,10,8],[6,11,7,13],[7,14,11,9],[8,15,13,11],[10,13,8,12],[9,10,11,12],[7,12,14,8]]⟩,
    ⟨10,21,0,0,[[3,4,8,5,9,7,6],[0,7,4],[0,6,5],[2,9,6],[2,8,7],[5,1,7],[1,6,8],[3,9,8],[3,10,7],[9,14,16],[12,8,14],[7,14,11],[4,9,11],[5,11,12],[6,11,13],[7,13,12],[10,6,12],[8,13,15],[8,11,10],[9,13,10],[4,10,5],[9,15,12]]⟩,
    ⟨10,1,0,12,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,2,9,7],[6,1,7,2,8],[3,10,12,6,7],[8,3,9,11,10],[4,9,12,5,11],[4,10,13,6,5],[5,10,9],[7,8,11,6,10],[11,7,14,12,13],[7,13,15,8,12],[8,14,16,9,13],[11,12,15,9,14]]⟩,
    ⟨11,0,0,14,[[5,8,9,6,3,4,7],[0,5,1,8,4],[0,6,2,9,7],[6,1,7,2,8],[3,10,12,6,7],[8,3,9,11,10],[4,9,12,5,11],[4,10,13,6,5],[7,13,9,5,10],[6,11,14,9,10],[7,14,12,11,8],[11,7,12,8,13],[8,14,16,13,15],[9,15,17,10,16],[12,13,14,10,15]]⟩,
    ⟨13,28,0,0,[[3,4,8,5,9,7,6],[0,6,5],[0,7,4],[5,1,7],[1,6,8],[2,8,7],[2,9,6],[3,9,8],[3,10,7],[4,10,9],[9,14,13],[4,11,5],[5,10,12],[6,12,11],[6,13,10],[7,13,12],[12,8,14],[8,13,11],[8,15,10],[12,17,19],[10,17,11],[16,12,18],[9,16,11],[13,16,15],[14,10,16],[7,14,11],[9,15,12],[11,18,15],[15,14,17]]⟩]
  | 8 => [
    ⟨6,8,0,2,[[5,12,10,8,11,9,6,7],[0,6,2,8,5],[1,7,8],[1,6,5],[2,7,9],[0,7,4],[3,10,4],[3,8,6],[4,11,5],[4,9,8],[3,9,5,10,7]]⟩,
    ⟨6,3,0,5,[[5,12,10,8,11,9,6,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,8],[2,7,10,5,9],[4,8,2,6,5],[3,10,4],[5,11,4,9,8],[3,8,7]]⟩,
    ⟨6,10,1,0,[[6,7,10,12,5,9,11,8],[0,6,5],[3,8,1,6],[2,9,6],[3,10,4],[4,11,5],[0,7,4],[5,1,7],[5,10,8],[2,8,7],[4,9,8],[7,3,9]]⟩,
    ⟨6,5,1,3,[[5,12,10,8,11,9,6,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,8],[2,7,10,5,9],[2,8,5,6],[3,10,4],[4,11,5],[4,9,8],[3,8,7]]⟩,
    ⟨6,0,1,6,[[5,12,10,8,11,9,6,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,8],[3,7,2,9,4],[4,10,3,8,5],[6,5,11,4,8],[7,8,9,5,10]]⟩,
    ⟨6,7,2,1,[[5,12,10,8,11,9,6,7],[0,5,1,8,4],[4,11,5],[0,6,1,7],[3,10,5,6],[4,10,7],[3,8,7],[2,7,9],[5,9,8],[3,9,4],[6,2,8]]⟩,
    ⟨6,2,2,4,[[5,12,10,8,11,9,6,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,8],[3,7,2,9,4],[4,8,2,6,5],[3,8,7,10],[4,10,5,11],[5,9,8]]⟩,
    ⟨6,4,3,2,[[5,12,10,8,11,9,6,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,8],[2,8,3,7],[2,9,5,6],[3,10,4],[4,11,5],[4,9,8],[5,10,7,8]]⟩,
    ⟨6,6,4,0,[[5,12,10,8,11,9,6,7],[0,5,1,7],[0,6,3,4],[1,6,8],[2,9,5,6],[2,8,7],[4,10,5,11],[3,10,7],[4,8,5],[4,9,7],[3,9,8]]⟩,
    ⟨6,1,4,3,[[5,12,10,8,11,9,6,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,8],[3,7,2,9,4],[2,8,5,6],[3,8,7,10],[4,10,5,11],[4,8,9,5]]⟩,
    ⟨6,3,5,1,[[5,12,10,8,11,9,6,7],[0,5,1,7,4],[0,6,3,7],[1,6,8],[2,9,5,6],[2,8,7],[7,10,3,9],[5,11,4,8],[4,10,5],[3,8,9,4]]⟩,
    ⟨6,0,6,2,[[5,12,10,8,11,9,6,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,8],[2,7,8,9],[5,10,3,8],[3,7,10,4],[4,9,5,11],[6,5,4,8]]⟩,
    ⟨6,2,7,0,[[5,12,10,8,11,9,6,7],[0,5,1,7],[0,6,3,4],[1,6,8],[2,9,5,6],[2,8,3,7],[3,9,4,10],[5,11,4,8],[4,5,10,7],[7,8,9]]⟩,
    ⟨7,12,0,1,[[6,13,11,8,7,10,12,9],[2,8,9],[4,11,6,2,7],[7,3,9],[5,1,7],[0,6,7],[0,5,4],[5,12,6],[9,5,11],[1,6,8],[3,8,4],[5,10,8],[3,10,6],[4,10,9]]⟩,
    ⟨7,7,0,4,[[6,13,11,9,12,10,7,8],[0,6,3,7,4],[0,5,7],[1,6,2,8,5],[1,7,2,9,8],[5,12,6,10,9],[7,6,9],[3,9,4],[5,11,6],[4,11,8],[4,10,5],[3,8,10]]⟩,
    ⟨7,2,0,7,[[6,13,11,9,12,10,7,8],[0,6,3,7,4],[0,5,7],[1,6,2,8,5],[1,7,9,10,8],[2,7,6,5,9],[3,8,11,5,10],[3,9,4],[6,11,4,8,9],[4,10,6,12,5]]⟩,
    ⟨7,0,4,5,[[6,13,11,9,12,10,7,8],[0,6,3,7,4],[0,5,8,1,7],[5,1,6,2,7],[2,8,10,3,9],[3,8,11,5,4],[4,10,9,8],[6,11,4,9],[5,10,6,12],[7,6,5,9]]⟩,
    ⟨7,0,9,1,[[6,13,11,9,12,10,7,8],[0,6,3,7,4],[0,5,1,7],[1,6,2,8],[2,7,6,9],[3,10,5,4],[8,11,4,10],[3,9,4,8],[5,11,6,12],[5,8,9,7],[5,9,10,6]]⟩,
    ⟨8,16,0,0,[[8,9,12,14,7,13,10,11],[3,8,6],[2,8,7],[3,9,4],[0,6,5],[0,7,4],[4,11,5],[1,7,6],[6,11,13],[7,11,9],[1,8,5],[2,9,6],[8,4,10],[5,10,9],[10,6,12],[5,12,7],[3,10,7]]⟩,
    ⟨8,1,0,9,[[7,14,12,10,13,11,8,9],[0,7,6,3,4],[5,0,6,8,7],[1,6,2,8,5],[1,7,4,10,8],[2,7,10,3,9],[3,8,4,11,7],[4,9,11,6,5],[5,12,6,10,9],[5,11,10],[6,13,7,12,9]]⟩,
    ⟨8,0,12,0,[[7,14,12,10,13,11,8,9],[0,7,3,4],[0,6,8,5],[1,6,2,8],[2,7,6,9],[3,10,5,6],[3,9,4,8],[4,11,9,5],[5,11,10,7],[1,7,12,5],[4,10,8,7],[6,11,7,13],[6,12,9,10]]⟩,
    ⟨9,0,0,11,[[8,15,13,11,14,12,9,10],[0,7,9,3,4],[5,0,6,3,7],[1,7,4,8,5],[1,6,9,2,8],[2,7,10,5,6],[3,8,11,4,10],[4,9,11,12,5],[6,11,5,9,8],[10,6,13,7,12],[6,12,8,14,7],[7,11,10,13,8]]⟩,
    ⟨11,23,0,0,[[10,17,15,13,16,14,11,12],[0,7,4],[0,6,5],[1,8,5],[3,9,4],[4,10,5],[5,12,7],[1,7,6],[2,8,7],[3,8,6],[6,11,10],[2,9,6],[11,7,13],[9,5,11],[3,10,7],[4,11,8],[9,16,10],[10,14,13],[7,14,9],[12,8,14],[6,12,13],[8,13,9],[9,15,12],[8,15,10]]⟩]
  | 9 => [
    ⟨7,10,0,2,[[6,13,11,9,7,10,12,5,8],[1,6,10,4,5],[0,6,2,7,4],[1,7,8],[0,5,7],[3,7,6],[5,10,9],[6,12,9],[5,11,6],[2,8,9],[3,9,4],[3,8,10],[4,11,8]]⟩,
    ⟨7,5,0,5,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,7,8],[2,8,10,6,9],[3,10,4],[3,8,11,6,7],[4,11,5],[4,9,8],[5,12,6],[5,10,9]]⟩,
    ⟨7,0,0,8,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,7,8],[2,8,10,6,9],[5,10,3,7,6],[4,11,6,12,5],[3,8,9,10,4],[4,9,5,11,8]]⟩,
    ⟨7,12,1,0,[[6,13,11,9,7,10,12,5,8],[5,1,7],[2,7,6],[3,8,7],[0,7,4],[0,6,5],[1,6,11,8],[2,8,9],[3,10,6],[4,11,5],[8,4,10],[3,9,4],[6,12,9],[5,10,9]]⟩,
    ⟨7,7,1,3,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,5,10,8],[5,11,6,12],[4,9,5],[6,10,9],[2,8,9],[3,10,4],[2,7,6],[3,8,7],[4,11,8]]⟩,
    ⟨7,2,1,6,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,7,8],[2,8,10,6,9],[3,8,11,4,10],[3,7,6,5,4],[4,9,8],[5,11,6,12],[5,10,9]]⟩,
    ⟨7,9,2,1,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,2,7],[4,11,5],[1,6,11,8],[2,8,9],[5,12,6],[3,8,7],[8,4,10],[3,9,4],[7,6,9],[5,10,9],[3,10,6]]⟩,
    ⟨7,4,2,4,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,7,8],[2,8,11,6,9],[3,10,6,7],[3,8,4],[4,10,5,11],[5,12,6],[4,9,5],[8,9,10]]⟩,
    ⟨7,6,3,2,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,8],[2,7,6,9],[3,10,4],[3,8,7],[4,11,8],[5,10,6,12],[5,11,6],[8,9,10],[4,9,5]]⟩,
    ⟨7,1,3,5,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,7,8],[2,8,10,6,9],[3,8,4,10],[3,7,6,5,4],[5,11,6,12],[5,10,9],[4,9,8,11]]⟩,
    ⟨7,8,4,0,[[5,8,6,13,11,9,12,10,7],[0,5,1,7],[0,6,3,4],[1,6,10,8],[2,7,6],[4,10,5],[3,9,10],[4,9,7],[5,11,6,12],[4,11,8],[5,9,6],[2,8,9],[3,8,7]]⟩,
    ⟨7,3,4,3,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,7,8],[2,8,4,9],[3,8,11,4],[3,10,6,7],[6,11,5,9],[5,12,6],[8,9,10],[4,10,5]]⟩,
    ⟨7,5,5,1,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,7],[1,6,2,8],[2,7,9],[3,10,5,4],[3,9,8],[6,12,5,9],[5,11,6],[8,7,6,10],[4,11,8],[4,10,9]]⟩,
    ⟨7,0,5,4,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,7,8],[3,8,2,9,4],[3,10,6,7],[8,11,4,10],[5,11,6,12],[4,8,9,5],[5,10,9,6]]⟩,
    ⟨7,2,6,2,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,9,7],[1,6,2,8],[2,7,6,9],[3,10,5,4],[3,8,7],[4,9,5,11],[5,12,6],[8,11,6,10],[4,10,9,8]]⟩,
    ⟨7,4,7,0,[[5,8,6,13,11,9,12,10,7],[0,5,1,7],[0,6,3,4],[1,6,2,8],[2,7,9],[3,9,6,7],[3,8,10],[4,10,5],[4,11,8,7],[5,11,6,12],[5,9,10,6],[4,9,8]]⟩,
    ⟨7,1,8,1,[[5,8,6,13,11,9,12,10,7],[0,5,1,7,4],[0,6,3,7],[1,6,2,8],[2,7,9],[3,10,5,4],[3,9,4,8],[8,11,4,10],[5,11,6,12],[5,9,10,6],[6,7,8,9]]⟩,
    ⟨7,0,10,0,[[5,8,6,13,11,9,12,10,7],[0,5,1,7],[0,6,3,4],[1,6,2,8],[2,7,3,9],[3,8,4,10],[4,9,5,11],[4,5,6,7],[5,10,6,12],[7,8,10,9],[6,11,8,9]]⟩,
    ⟨8,14,0,1,[[6,13,10,12,14,7,9,11,8],[0,7,4],[3,9,6],[3,8,4],[5,0,6,12,7],[3,10,7],[1,7,8],[1,6,5],[2,8,9],[2,7,6],[5,12,9],[4,10,9],[5,10,8],[4,11,5],[6,11,10],[11,7,13]]⟩,
    ⟨8,9,0,4,[[6,9,7,14,12,10,13,11,8],[0,6,3,7,4],[0,5,7],[1,6,2,8,5],[1,7,2,9,8],[3,8,4],[4,9,11],[5,11,7,12,9],[3,9,10],[5,12,6],[4,10,5],[6,13,7],[6,11,10],[8,7,10]]⟩,
    ⟨8,4,0,7,[[6,9,7,14,12,10,13,11,8],[0,6,3,7,4],[0,5,7],[1,6,2,8,5],[1,7,2,9,8],[3,10,6,5,4],[3,9,11,4,8],[8,7,11,5,10],[4,10,9],[5,12,9],[7,12,6,11,10],[6,13,7]]⟩,
    ⟨8,0,3,7,[[6,9,7,14,12,10,13,11,8],[0,6,3,7,4],[0,5,8,1,7],[5,1,6,2,7],[2,8,10,3,9],[3,8,7,11,4],[4,9,12,6,5],[4,10,9,8],[6,11,5,12,7],[7,13,6,10],[9,5,10,11]]⟩,
    ⟨8,0,8,3,[[6,9,7,14,12,10,13,11,8],[0,6,3,7,4],[0,5,8,1,7],[5,1,6,2,7],[2,8,3,9],[3,10,5,4],[4,9,5,11],[5,12,7,6],[7,13,6,10],[9,12,6,11],[8,7,11,10],[4,10,9,8]]⟩,
    ⟨9,18,0,0,[[8,15,13,7,14,11,9,12,10],[3,9,6],[4,9,8],[3,8,7],[0,7,4],[0,6,5],[6,2,8],[1,8,5],[1,7,6],[12,8,14],[2,7,9],[3,10,4],[5,10,9],[6,13,10],[8,13,11],[4,11,5],[6,12,11],[5,12,7],[7,11,10]]⟩,
    ⟨11,1,0,13,[[9,12,10,17,15,13,16,14,11],[0,7,9,3,4],[5,0,6,3,7],[1,7,4,8,5],[1,6,8],[4,9,2,6,5],[2,8,10,6,7],[3,8,11,4,10],[5,12,6,13,9],[7,13,11,5,10],[6,11,7,8,9],[7,12,13,8,14],[10,16,9,14,13],[9,15,12,11,10],[12,8,15,10,14]]⟩,
    ⟨12,25,0,0,[[11,18,16,14,12,15,17,10,13],[5,1,7],[0,6,7],[0,5,4],[1,6,8],[2,9,6],[7,3,9],[3,10,6],[3,8,4],[2,8,7],[4,10,9],[4,11,7],[5,10,8],[5,11,6],[5,12,9],[11,17,14],[9,16,13],[10,16,11],[6,12,13],[7,12,10],[8,12,11],[8,13,15],[7,13,14],[10,15,14],[8,14,9],[9,15,11]]⟩]
  | 10 => [
    ⟨3,2,0,1,[[0,5,8,1,7,9,2,6,3,4],[0,6,8,2,7],[1,6,5],[5,4,7]]⟩,
    ⟨3,1,2,0,[[0,5,1,7,9,2,8,6,3,4],[1,6,5,8],[0,6,2,7],[5,4,7]]⟩,
    ⟨4,6,0,0,[[5,4,3,10,8,2,9,6,1,7],[0,7,4],[2,7,6],[7,3,9],[0,6,5],[1,8,5],[3,8,6]]⟩,
    ⟨4,1,0,3,[[3,10,8,2,9,7,4,5,1,6],[0,5,7,3,4],[0,6,8,1,7],[2,7,6],[5,6,9,3,8]]⟩,
    ⟨4,0,2,2,[[3,10,8,2,9,7,4,5,1,6],[0,5,7,3,4],[0,6,2,7],[5,6,9,3,8],[1,7,6,8]]⟩,
    ⟨5,0,0,5,[[5,6,3,4,11,9,2,8,10,7],[0,5,1,7,4],[0,6,1,8,7],[4,10,3,8,5],[2,7,3,9,6],[6,7,9,4,8]]⟩,
    ⟨5,0,5,1,[[5,6,3,4,11,9,2,8,10,7],[0,5,1,8,4],[1,7,2,6],[3,9,4,10],[4,5,8,7],[6,7,3,8],[0,6,9,7]]⟩,
    ⟨6,0,8,0,[[5,12,10,8,11,9,6,3,4,7],[0,5,1,7],[0,6,5,4],[1,6,2,8],[2,7,3,9],[3,8,4,10],[4,9,5,11],[6,7,9,8],[5,10,7,8]]⟩,
    ⟨7,13,0,0,[[4,10,7,8,11,13,6,12,5,9],[2,7,6],[5,1,7],[0,7,4],[7,3,9],[0,6,5],[1,6,8],[2,8,9],[3,8,4],[4,11,5],[6,11,9],[10,9,12],[5,10,8],[3,10,6]]⟩]
  | 11 => [
    ⟨4,4,0,1,[[0,6,3,10,8,2,9,7,1,5,4],[0,5,7],[1,6,8],[2,7,6],[5,6,9,3,8],[3,7,4]]⟩,
    ⟨4,1,1,2,[[0,6,3,10,8,2,9,7,1,5,4],[0,5,7],[1,6,5,8],[3,9,6,7,4],[6,2,7,3,8]]⟩,
    ⟨4,3,2,0,[[0,6,3,10,8,2,9,7,1,5,4],[0,5,7],[1,6,5,8],[6,9,3,8],[2,7,6],[3,7,4]]⟩,
    ⟨4,0,3,1,[[0,5,1,6,3,10,8,2,9,7,4],[1,7,2,6,8],[3,8,5,4],[3,9,6,7],[0,6,5,7]]⟩,
    ⟨5,8,0,0,[[3,10,7,2,9,11,4,5,8,1,6],[5,1,7],[0,6,5],[0,7,4],[3,9,4],[8,4,10],[7,6,9],[6,2,8],[3,8,7]]⟩,
    ⟨5,3,0,3,[[5,1,6,3,4,11,9,2,8,10,7],[0,7,1,8,4],[0,6,9,4,5],[4,10,3,8,7],[6,5,8],[2,7,6],[7,3,9]]⟩,
    ⟨5,0,1,4,[[5,1,6,3,4,11,9,2,8,10,7],[0,7,1,8,4],[0,6,9,4,5],[4,10,3,9,7],[6,2,7,3,8],[5,6,7,8]]⟩,
    ⟨5,0,6,0,[[5,1,6,3,4,11,9,2,8,10,7],[0,5,4,7],[0,6,8,4],[1,7,3,8],[2,7,9,6],[3,9,4,10],[5,6,7,8]]⟩,
    ⟨6,2,0,5,[[5,12,10,8,11,9,2,6,3,4,7],[0,5,1,8,4],[0,6,8,9,7],[1,7,6],[5,11,4,9,6],[4,10,5],[5,9,3,7,8],[2,8,3,10,7]]⟩,
    ⟨7,1,0,7,[[5,8,10,12,9,11,13,6,3,4,7],[0,5,1,8,4],[0,6,8,9,7],[1,7,2,9,6],[2,8,3,7,6],[4,9,3,10,5],[4,10,9,5,11],[5,12,6],[7,8,11,6,10]]⟩,
    ⟨8,15,0,0,[[5,4,11,8,9,10,13,6,12,14,7],[1,8,5],[9,5,11],[3,9,4],[2,9,6],[2,8,7],[8,4,10],[0,7,4],[3,8,6],[0,6,5],[7,12,9],[5,10,12],[1,7,6],[11,7,13],[3,10,7],[6,11,10]]⟩,
    ⟨8,0,0,9,[[5,4,8,6,9,11,13,10,12,14,7],[0,5,8,1,7],[0,6,3,7,4],[1,6,2,9,5],[7,2,8,10,9],[3,9,8,7,10],[3,8,11,10,4],[4,9,12,6,11],[5,11,7,13,6],[6,10,5,12,7]]⟩]
  | 12 => [
    ⟨5,6,0,1,[[0,7,5,1,8,10,3,6,2,9,11,4],[0,6,9,4,5],[4,10,7],[3,8,4],[6,5,8],[1,7,6],[2,8,7],[7,3,9]]⟩,
    ⟨5,1,0,4,[[0,7,5,1,8,10,3,6,2,9,11,4],[0,6,8,4,5],[1,7,4,9,6],[2,8,5,6,7],[3,8,7,10,4],[7,3,9]]⟩,
    ⟨5,3,1,2,[[0,7,5,1,8,10,3,6,2,9,11,4],[0,6,8,4,5],[1,7,9,6],[3,9,4],[2,8,5,6,7],[3,8,7],[4,10,7]]⟩,
    ⟨5,5,2,0,[[0,7,5,1,8,10,3,6,2,9,11,4],[0,6,8,5],[1,7,6],[3,8,4],[2,8,7],[4,9,6,5],[4,10,7],[7,3,9]]⟩,
    ⟨5,0,2,3,[[0,7,5,1,8,10,3,6,2,9,11,4],[0,6,8,4,5],[1,7,4,9,6],[2,8,5,6,7],[7,8,3,9],[3,7,10,4]]⟩,
    ⟨5,2,3,1,[[0,7,5,1,8,10,3,6,2,9,11,4],[0,6,8,4,5],[1,7,9,6],[2,8,3,7],[3,9,4],[4,10,7],[5,6,7,8]]⟩,
    ⟨5,1,5,0,[[0,7,5,1,8,10,3,6,2,9,11,4],[0,6,8,5],[1,7,9,6],[2,8,3,7],[3,9,4],[4,5,6,7],[4,10,7,8]]⟩,
    ⟨6,10,0,0,[[5,12,10,3,6,2,9,4,11,8,1,7],[0,5,4],[1,6,5],[9,5,11],[0,6,7],[2,8,7],[5,10,8],[4,10,7],[3,8,4],[6,9,8],[7,3,9]]⟩,
    ⟨6,5,0,3,[[5,12,10,3,4,11,9,2,6,8,1,7],[0,5,1,6,7],[0,6,3,7,4],[7,2,8,3,9],[5,11,8],[5,9,6],[4,9,8],[4,10,5],[8,7,10]]⟩,
    ⟨6,0,0,6,[[5,12,10,3,4,11,9,2,6,8,1,7],[0,5,1,6,7],[0,6,3,7,4],[7,2,8,5,9],[8,3,9,4,10],[4,8,9,6,5],[7,8,11,5,10]]⟩,
    ⟨6,0,5,2,[[5,12,10,3,4,11,9,2,6,8,1,7],[0,5,1,6,7],[0,6,3,7,4],[2,8,10,7],[5,10,4,8],[7,8,3,9],[4,9,6,5],[5,11,8,9]]⟩,
    ⟨7,0,8,1,[[5,12,10,8,2,9,11,13,6,3,4,7],[0,5,1,8,4],[0,6,1,7],[3,9,4,10],[4,11,8,5],[6,11,5,9],[6,2,7,8],[5,10,7,6],[6,12,9,10],[7,3,8,9]]⟩,
    ⟨8,0,11,0,[[5,4,3,6,8,10,13,11,9,12,14,7],[0,6,1,7],[0,5,8,4],[1,8,11,5],[2,8,3,9],[2,7,9,6],[3,10,6,7],[5,12,10,9],[6,12,7,13],[5,10,11,6],[4,10,7,11],[4,9,8,7]]⟩,
    ⟨9,17,0,0,[[6,12,10,9,4,5,11,14,7,13,15,8],[0,7,4],[0,6,5],[8,13,10],[6,11,13],[3,10,6],[1,7,6],[2,9,6],[7,3,9],[3,8,4],[1,8,5],[2,8,7],[12,8,14],[5,12,9],[7,12,11],[9,8,11],[4,10,11],[5,10,7]]⟩]
  | 13 => [
    ⟨6,8,0,1,[[0,7,5,12,10,3,6,1,8,2,9,11,4],[1,7,4,9,5],[0,6,5],[6,9,8],[2,7,6],[7,3,9],[3,8,4],[4,10,5],[5,11,8],[8,7,10]]⟩,
    ⟨6,3,0,4,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,7,1,5],[3,4,7,8,6],[2,8,5,10,7],[7,3,9],[4,10,8,11,5],[4,9,8],[5,9,6]]⟩,
    ⟨6,5,1,2,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,7,1,5],[3,4,7,8,6],[2,8,10,7],[4,10,5],[5,11,8],[4,9,8],[5,9,6],[7,3,9]]⟩,
    ⟨6,0,1,5,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,7,1,5],[3,4,7,8,6],[7,2,8,5,9],[3,9,4,10,7],[4,8,9,6,5],[8,11,5,10]]⟩,
    ⟨6,7,2,0,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,5],[3,4,7,6],[2,8,7],[7,3,9],[1,7,10,5],[8,4,10],[5,11,8],[4,9,5],[6,9,8]]⟩,
    ⟨6,2,2,3,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,7,1,5],[3,4,7,8,6],[2,8,5,10,7],[7,3,9],[4,9,6,5],[5,11,8,9],[8,4,10]]⟩,
    ⟨6,4,3,1,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,7,1,5],[3,9,7,4],[2,8,10,7],[3,7,8,6],[4,10,5],[5,11,8],[4,9,8],[5,9,6]]⟩,
    ⟨6,1,4,2,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,7,1,5],[3,4,7,8,6],[2,8,10,7],[5,10,4,8],[4,9,6,5],[5,11,8,9],[7,3,9]]⟩,
    ⟨6,3,5,0,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,8,5],[1,7,4,5],[2,8,7],[3,7,10,4],[8,11,5,10],[4,9,8],[5,9,6],[3,9,7,6]]⟩,
    ⟨6,0,6,1,[[0,7,5,12,10,3,8,1,6,2,9,11,4],[0,6,7,1,5],[3,9,7,4],[2,8,10,7],[3,7,8,6],[5,10,4,8],[4,9,6,5],[5,11,8,9]]⟩,
    ⟨7,12,0,0,[[3,4,10,9,12,5,1,7,2,8,11,13,6],[0,5,4],[10,6,12],[3,10,7],[5,10,8],[0,6,7],[1,6,8],[2,9,6],[4,9,11],[5,11,6],[5,9,7],[3,9,8],[4,8,7]]⟩,
    ⟨7,7,0,3,[[3,4,7,1,5,12,10,8,2,9,11,13,6],[0,7,9,5,4],[5,0,6,8,7],[1,6,10,5,8],[3,10,7],[2,7,6],[4,10,9],[5,11,6],[4,11,8],[6,12,9],[3,9,8]]⟩,
    ⟨7,2,0,6,[[3,4,7,1,5,12,10,8,2,9,11,13,6],[0,7,9,5,4],[5,0,6,8,7],[1,6,5,11,8],[2,7,3,10,6],[6,11,4,10,7],[5,10,9,3,8],[6,12,9],[4,9,8]]⟩,
    ⟨7,0,4,4,[[3,4,7,1,5,12,10,8,2,9,11,13,6],[0,7,9,5,4],[5,0,6,8,7],[1,6,5,11,8],[2,7,10,6],[4,9,12,6,11],[3,9,6,7],[4,10,9,8],[5,10,3,8]]⟩,
    ⟨7,0,9,0,[[3,4,7,1,5,12,10,8,2,9,11,13,6],[0,7,5,4],[0,6,8,5],[1,6,9,8],[2,7,10,6],[7,3,10,9],[4,10,5,11],[5,9,12,6],[3,9,4,8],[6,11,8,7]]⟩,
    ⟨8,1,0,8,[[5,4,3,6,8,2,9,11,13,10,12,14,7],[0,6,1,7,4],[0,5,1,8,7],[2,7,9,5,6],[3,9,6,10,7],[3,8,9,4,10],[6,13,7],[5,12,6,11,8],[9,10,11,7,12],[8,4,11,5,10]]⟩,
    ⟨9,0,0,10,[[5,9,11,14,12,10,13,15,8,6,3,4,7],[0,6,1,5,4],[0,5,8,1,7],[2,9,12,5,6],[7,2,8,10,9],[3,10,4,8,7],[3,9,6,11,8],[4,9,8,13,11],[7,12,11,5,10],[6,13,7,11,10],[6,12,8,14,7]]⟩,
    ⟨10,19,0,0,[[5,4,11,6,10,12,15,13,8,14,16,9,7],[0,7,4],[0,6,5],[1,8,5],[3,8,6],[3,10,7],[3,9,4],[1,7,6],[8,15,9],[8,4,10],[2,9,6],[2,8,7],[9,13,10],[5,11,10],[6,12,13],[5,12,9],[11,7,13],[9,14,11],[7,12,14],[8,12,11]]⟩]
  | 14 => [
    ⟨7,10,0,1,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,8,7,2,6],[4,9,7],[5,11,6],[4,11,8],[4,10,5],[6,12,9],[3,9,10],[5,9,8],[6,10,7]]⟩,
    ⟨7,5,0,4,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,7,2,6],[4,10,5,9,7],[4,9,3,8,5],[4,11,8],[5,11,6],[6,12,9,8,7],[6,10,9]]⟩,
    ⟨7,0,0,7,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,8,4,7],[1,6,9,3,8],[3,10,4,5,6],[5,11,4,9,7],[2,7,8,11,6],[6,10,5,9,8],[6,12,9,10,7]]⟩,
    ⟨7,7,1,2,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,7,2,6],[4,10,5,8,7],[3,9,8],[4,9,5],[7,6,12,9],[6,10,9],[4,11,8],[5,11,6]]⟩,
    ⟨7,2,1,5,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,7,2,6],[4,10,5,9,7],[5,6,9,3,8],[6,11,4,8,7],[4,9,8,11,5],[6,12,9,10]]⟩,
    ⟨7,9,2,0,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,5,6],[2,7,6],[5,11,8],[4,10,6,11],[6,12,9],[4,8,7],[3,9,8],[7,10,9],[4,9,5]]⟩,
    ⟨7,4,2,3,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,7,2,6],[4,10,5,9,7],[5,6,9,3,8],[4,11,5],[4,9,8],[6,11,8,7],[6,12,9,10]]⟩,
    ⟨7,6,3,1,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,7,2,6],[5,10,4,8],[3,9,8],[4,9,7],[6,12,9,10],[5,9,6],[4,11,5],[6,11,8,7]]⟩,
    ⟨7,1,3,4,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,9,5,8],[3,10,4,8,6],[4,5,6,2,7],[3,9,10,7,8],[4,9,8,11],[5,11,6,10],[7,6,12,9]]⟩,
    ⟨7,3,4,2,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,7,2,6],[4,10,5,9,7],[3,9,4,8],[4,11,5],[5,6,7,8],[6,11,8,9],[6,12,9,10]]⟩,
    ⟨7,5,5,0,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,5,6],[2,7,9,6],[3,9,4,8],[4,11,5],[4,10,7],[6,12,9,10],[5,9,8],[6,11,8,7]]⟩,
    ⟨7,0,5,3,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,8,4,7],[1,6,9,3,8],[3,10,4,5,6],[4,9,5,11],[5,10,9,7],[2,7,10,6],[6,12,9,8],[6,11,8,7]]⟩,
    ⟨7,2,6,1,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,8],[3,10,7,2,6],[5,10,4,8],[7,8,3,9],[4,9,5,11],[4,5,6,7],[6,11,8,9],[6,12,9,10]]⟩,
    ⟨7,1,8,0,[[0,6,13,11,9,2,8,10,12,5,1,7,3,4],[0,5,7],[1,6,5,8],[3,8,4,10],[3,9,8,6],[2,7,9,6],[4,9,5,11],[4,5,10,7],[6,11,8,7],[6,12,9,10]]⟩,
    ⟨8,14,0,0,[[1,7,14,12,10,13,6,2,8,3,9,11,4,5],[0,7,4],[0,6,5],[3,7,6],[3,10,4],[6,12,9],[1,6,8],[5,12,7],[2,7,9],[11,7,13],[5,11,8],[4,9,8],[8,7,10],[5,10,9],[6,11,10]]⟩,
    ⟨8,9,0,3,[[5,1,8,6,2,9,3,4,11,13,10,12,14,7],[0,5,6,1,7],[0,6,3,7,4],[2,8,5,12,7],[6,13,7],[6,12,9],[7,11,8],[4,9,8],[3,8,10],[9,5,11],[4,10,5],[6,11,10],[7,10,9]]⟩,
    ⟨8,4,0,6,[[5,1,8,6,2,9,3,4,11,13,10,12,14,7],[0,5,6,1,7],[0,6,3,7,4],[7,2,8,5,9],[3,8,10],[4,10,7,12,5],[4,9,11,7,8],[6,13,7],[8,9,10,6,11],[5,11,10],[6,12,9]]⟩,
    ⟨8,0,3,6,[[5,1,8,6,2,9,3,4,11,13,10,12,14,7],[0,5,6,1,7],[0,6,3,7,4],[7,2,8,5,9],[3,8,9,4,10],[4,8,7,12,5],[6,13,7,11,9],[8,11,5,10],[6,12,9,10],[6,11,10,7]]⟩,
    ⟨8,0,8,2,[[5,1,8,6,2,9,3,4,11,13,10,12,14,7],[0,5,6,1,7],[0,6,3,7,4],[2,8,10,7],[3,8,4,10],[4,9,8,5],[5,10,6,12],[6,11,7,13],[6,7,12,9],[7,8,11,9],[5,11,10,9]]⟩,
    ⟨9,0,11,1,[[3,4,7,2,9,11,14,12,5,10,13,15,8,6],[0,6,1,5,4],[0,5,9,7],[5,8,1,7],[2,8,9,6],[3,9,4,10],[3,8,10,7],[4,11,7,8],[5,11,13,6],[7,13,8,14],[6,11,12,7],[10,11,8,12],[6,12,9,10]]⟩,
    ⟨10,0,14,0,[[5,4,3,6,8,10,12,15,13,11,14,16,9,7],[0,6,1,7],[0,5,8,4],[1,8,11,5],[2,7,3,9],[2,8,7,6],[3,8,9,10],[4,10,7,11],[4,9,14,7],[9,5,12,11],[5,10,11,6],[6,10,13,9],[6,12,7,13],[9,15,8,12],[12,13,8,14]]⟩,
    ⟨11,21,0,0,[[5,4,11,14,16,9,15,17,10,8,6,13,12,7],[0,7,4],[0,6,5],[2,9,6],[1,7,6],[1,8,5],[3,10,6],[3,8,4],[7,3,9],[2,8,7],[4,10,9],[5,11,10],[5,12,9],[7,14,10],[6,12,11],[11,7,13],[12,8,14],[9,8,11],[9,14,13],[10,16,13],[10,15,12],[8,13,15]]⟩,
    ⟨11,1,0,12,[[5,6,8,10,17,15,13,16,14,12,9,11,4,7],[0,5,1,8,4],[0,6,3,9,7],[1,7,2,9,6],[2,8,5,10,6],[3,8,9,4,10],[3,7,11,5,4],[5,12,10,13,9],[7,12,6,13,8],[6,11,14,10,7],[8,14,7,13,11],[10,15,8,12,11],[9,16,10],[9,15,12,13,14]]⟩]
  | 15 => [
    ⟨8,12,0,1,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,2,7],[8,4,10],[6,13,7],[4,11,7],[4,9,5],[1,7,8],[3,10,7],[6,10,9],[3,9,8],[5,11,10],[5,12,6],[7,12,9],[6,11,8]]⟩,
    ⟨8,7,0,4,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,11,5,6],[3,9,8],[4,9,7,12,5],[6,13,7],[3,10,7],[4,11,8],[6,12,9],[5,10,9],[6,11,10]]⟩,
    ⟨8,2,0,7,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,5,6],[3,8,4,11,7],[4,9,3,10,5],[5,11,8,9,12],[7,12,6,11,10],[6,13,7],[6,10,9]]⟩,
    ⟨8,9,1,2,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,6],[3,9,8],[6,11,7,13],[4,11,8],[4,9,5],[5,11,10],[3,10,7],[7,12,9],[5,12,6],[6,10,9]]⟩,
    ⟨8,4,1,5,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,5,6],[3,8,4,11,7],[3,9,10],[4,9,8,11,5],[6,13,7],[7,12,5,10],[6,11,10],[6,12,9]]⟩,
    ⟨8,11,2,0,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[0,6,5],[1,7,6,8],[2,7,13,6],[6,12,9],[5,10,9],[3,8,10],[4,11,5],[6,11,10],[4,10,7],[5,12,7],[7,3,9],[4,9,8],[7,11,8]]⟩,
    ⟨8,6,2,3,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,5,6],[3,8,11,7],[4,11,5],[6,13,7],[6,11,10],[7,12,5,10],[3,9,10],[4,9,8],[6,12,9]]⟩,
    ⟨8,1,2,6,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,5,6],[3,8,4,11,7],[3,9,6,7,10],[4,9,8,11,5],[5,10,9,12],[6,12,7,13],[6,11,10]]⟩,
    ⟨8,8,3,1,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,8],[2,7,9,6],[3,9,8],[3,10,7],[6,11,7,13],[5,10,6],[6,12,7],[8,11,10],[4,11,5],[4,10,9],[5,12,9]]⟩,
    ⟨8,3,3,4,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,5,6],[3,8,4,11,7],[3,9,10],[4,9,12,5],[6,12,7,13],[6,10,7],[5,11,10],[6,11,8,9]]⟩,
    ⟨8,5,4,2,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,6],[3,9,4,8],[3,10,7],[4,11,5],[5,12,9],[6,11,7,13],[5,10,6],[6,12,7],[8,9,10,11]]⟩,
    ⟨8,0,4,5,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,5,6],[3,8,4,11,7],[3,9,6,7,10],[4,9,12,5],[5,11,6,10],[6,12,7,13],[8,9,10,11]]⟩,
    ⟨8,7,5,0,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[0,6,5],[1,7,6,8],[2,7,9,6],[4,9,3,7],[3,8,10],[4,11,5],[6,12,7,13],[5,12,9],[5,10,7],[4,10,9,8],[6,11,10],[7,11,8]]⟩,
    ⟨8,2,5,3,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,5,6],[3,9,4,8],[3,10,6,7],[4,11,5],[5,10,9,12],[6,12,7,13],[6,11,8,9],[7,11,10]]⟩,
    ⟨8,4,6,1,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,8],[2,7,9,6],[3,9,4,10],[3,8,10,7],[4,11,5],[5,12,9],[6,12,7,11],[6,13,7],[5,10,6],[8,9,10,11]]⟩,
    ⟨8,1,7,2,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,10,8],[2,7,9,6],[3,9,4,8],[3,10,6,7],[4,11,5],[7,12,5,10],[5,9,12,6],[6,11,7,13],[8,9,10,11]]⟩,
    ⟨8,3,8,0,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[0,6,5],[1,7,6,8],[2,7,9,6],[4,9,3,7],[3,8,10],[4,10,5,11],[5,4,8,7],[5,12,9],[7,12,6,10],[6,11,7,13],[8,9,10,11]]⟩,
    ⟨8,0,9,1,[[0,7,14,12,10,13,11,9,2,8,5,1,6,3,4],[5,0,6,8,7],[1,7,4,8],[2,7,9,6],[3,9,4,10],[3,8,10,7],[4,11,6,5],[5,10,9,12],[6,12,7,13],[6,10,11,7],[5,11,8,9]]⟩,
    ⟨9,16,0,0,[[5,1,8,15,13,6,3,4,10,12,14,11,9,2,7],[0,7,4],[0,6,5],[1,7,6],[7,14,8],[11,7,13],[6,2,8],[3,9,8],[3,10,7],[8,13,10],[5,12,8],[4,11,8],[5,11,10],[6,12,11],[4,9,5],[6,10,9],[7,12,9]]⟩,
    ⟨9,11,0,3,[[5,1,8,15,13,10,12,14,11,9,2,6,3,4,7],[0,5,6,1,7],[0,6,9,5,4],[7,14,8,3,9],[5,10,8],[3,10,7],[6,11,10],[4,10,9],[6,12,7],[2,8,7],[11,7,13],[4,11,8],[5,11,12],[6,13,8],[8,12,9]]⟩,
    ⟨9,6,0,6,[[5,1,8,15,13,10,12,14,11,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[7,2,8,10,9],[3,10,4,11,7],[4,9,5,12,8],[3,9,8],[7,12,11,5,10],[6,12,9],[6,13,7],[7,14,8],[8,13,11],[6,11,10]]⟩,
    ⟨9,1,0,9,[[5,1,8,15,13,10,12,14,11,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[7,2,8,10,9],[3,10,4,8,7],[3,9,6,11,8],[4,9,5,10,11],[5,11,13,6,12],[6,10,7],[7,13,8,12,11],[8,14,7,12,9]]⟩,
    ⟨9,0,2,8,[[5,1,8,15,13,10,12,14,11,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[7,2,8,10,9],[3,10,4,8,7],[3,9,6,11,8],[4,9,5,10,11],[6,12,5,11,7],[7,13,6,10],[8,14,7,12,9],[11,12,8,13]]⟩,
    ⟨9,0,7,4,[[5,1,8,15,13,10,12,14,11,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[7,2,8,10,9],[3,10,4,8,7],[3,9,12,8],[4,9,5,11],[5,10,6,12],[6,13,8,9],[6,11,10,7],[8,14,7,11],[11,12,7,13]]⟩,
    ⟨9,0,12,0,[[5,1,8,15,13,10,12,14,11,9,2,6,3,4,7],[0,6,1,7],[0,5,8,4],[3,10,8,7],[4,9,5,11],[4,10,6,5],[5,10,9,12],[6,9,3,8],[6,12,7,13],[7,2,8,9],[8,14,7,11],[6,11,10,7],[11,12,8,13]]⟩,
    ⟨10,0,0,11,[[5,8,10,12,15,13,11,14,16,9,2,6,3,4,7],[0,5,1,8,4],[0,6,8,9,7],[1,7,3,9,6],[2,8,3,10,7],[4,10,5,9,11],[4,9,12,6,5],[5,11,8,14,12],[6,13,7,11,10],[6,11,12,8,7],[7,12,13,9,14],[9,15,8,13,10]]⟩,
    ⟨12,23,0,0,[[5,8,10,6,13,12,15,17,14,9,16,18,11,4,7],[0,5,4],[6,2,8],[0,6,7],[2,7,9],[1,7,8],[1,6,5],[3,8,4],[3,9,6],[3,10,7],[8,14,13],[4,10,9],[9,5,11],[5,10,12],[10,16,13],[11,7,13],[13,9,15],[8,12,9],[10,15,14],[8,15,11],[10,17,11],[6,12,11],[11,16,14],[7,12,14]]⟩]
  | 16 => [
    ⟨9,14,0,1,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,5],[6,1,7,14,8],[3,9,8],[8,4,10],[2,8,7],[3,10,7],[6,13,7],[4,11,7],[8,13,11],[4,9,5],[7,12,9],[5,12,8],[6,12,11],[6,10,9],[5,11,10]]⟩,
    ⟨9,9,0,4,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[2,8,5,10,7],[7,14,8],[3,8,13,6,10],[5,11,6],[6,12,7],[7,3,9],[11,7,13],[4,10,11],[8,9,10],[5,12,9],[8,12,11]]⟩,
    ⟨9,4,0,7,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[3,8,10,6,7],[5,11,7,12,6],[4,10,5,12,11],[7,14,8,11,10],[3,9,10],[7,13,8],[8,12,9],[6,11,13]]⟩,
    ⟨9,11,1,2,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[2,8,7],[6,11,13],[7,13,8,14],[7,3,9],[5,12,6],[4,10,11],[6,10,7],[5,11,8],[3,8,10],[5,10,9],[8,12,9],[7,12,11]]⟩,
    ⟨9,6,1,5,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[3,8,12,6,7],[5,11,6],[4,10,11],[3,9,12,5,10],[7,14,8],[7,12,11],[7,13,6,10],[8,9,10],[8,13,11]]⟩,
    ⟨9,1,1,8,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[5,10,3,7,6],[3,9,8],[4,10,7,8,11],[5,11,13,6,12],[8,12,11,6,10],[7,13,8,14],[9,10,11,7,12]]⟩,
    ⟨9,13,2,0,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,5],[1,7,6],[2,8,14,7],[7,12,9],[5,12,6],[6,11,13],[6,10,9],[4,9,5],[3,9,8],[3,10,7],[4,11,7],[7,13,8],[8,4,10],[5,11,10],[8,12,11]]⟩,
    ⟨9,8,2,3,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[3,8,10,7],[4,10,5,11],[5,12,6],[7,14,8],[7,12,11],[8,13,11],[6,13,7],[6,11,10],[8,12,9],[3,9,10]]⟩,
    ⟨9,3,2,6,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[5,10,3,7,6],[3,9,8],[4,10,7,8,11],[5,11,13,6,12],[6,11,10],[7,13,8,14],[7,12,11],[8,12,9,10]]⟩,
    ⟨9,10,3,1,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,9,6],[2,8,3,7],[3,9,10],[7,14,8],[4,9,5,11],[4,10,7],[5,10,8],[5,12,6],[6,13,7],[8,12,9],[6,11,10],[7,12,11],[8,13,11]]⟩,
    ⟨9,5,3,4,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[5,10,3,7,6],[3,9,8],[8,11,4,10],[5,11,12],[7,13,8,14],[7,11,10],[7,12,8],[6,12,9,10],[6,11,13]]⟩,
    ⟨9,0,3,7,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[5,10,3,7,6],[3,9,12,7,8],[4,10,9,8,11],[5,11,13,6,12],[7,11,6,10],[7,13,8,14],[8,12,11,10]]⟩,
    ⟨9,7,4,2,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[2,8,10,7],[5,10,3,8],[4,10,6,11],[5,12,6],[5,11,10,9],[7,3,9],[7,14,8],[6,13,7],[8,12,9],[7,12,11],[8,13,11]]⟩,
    ⟨9,2,4,5,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[5,10,3,7,6],[3,9,8],[4,10,7,8,11],[5,11,6,12],[6,13,11,10],[7,13,8,14],[7,12,11],[8,12,9,10]]⟩,
    ⟨9,9,5,0,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,5],[1,7,9,6],[2,8,10,7],[4,10,3,7],[3,9,4,8],[4,11,5],[5,12,6],[5,10,9],[6,13,7],[6,11,10],[7,14,8],[8,12,9],[7,12,11],[8,13,11]]⟩,
    ⟨9,4,5,3,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[3,10,6,7],[3,9,8],[4,10,5,11],[5,12,6],[6,11,13],[8,13,7,10],[8,14,7,11],[7,12,8],[9,10,11,12]]⟩,
    ⟨9,6,6,1,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,9,6],[2,8,10,7],[4,10,3,7],[5,9,3,8],[4,9,10,11],[5,11,6,10],[5,12,6],[7,14,8],[6,13,7],[8,12,9],[7,12,11],[8,13,11]]⟩,
    ⟨9,1,6,4,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[5,10,3,7,6],[3,9,8],[8,11,4,10],[5,11,6,12],[6,13,11,10],[7,13,8,14],[7,12,9,10],[7,11,12,8]]⟩,
    ⟨9,3,7,2,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[2,8,10,7],[5,10,3,8],[4,10,6,11],[5,12,6],[5,11,8,9],[6,13,11,7],[7,3,9],[7,13,8,14],[7,12,8],[9,10,11,12]]⟩,
    ⟨9,5,8,0,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,5],[1,7,9,6],[2,8,10,7],[4,10,3,7],[3,9,4,8],[4,11,5],[5,12,6],[5,10,9],[6,13,8,7],[8,14,7,11],[8,12,9],[11,12,7,13],[6,11,10]]⟩,
    ⟨9,0,8,3,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,4,9,6],[7,2,8,5,9],[3,10,6,7],[3,9,12,8],[4,10,5,11],[5,12,11,6],[6,12,7,13],[8,14,7,10],[7,11,13,8],[8,9,10,11]]⟩,
    ⟨9,2,9,1,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,4,5],[1,7,9,6],[2,8,10,7],[4,10,3,7],[5,9,3,8],[4,9,8,11],[5,10,6,12],[5,11,7,6],[6,11,13],[7,13,8,14],[7,12,8],[9,10,11,12]]⟩,
    ⟨9,1,11,0,[[0,7,5,1,8,15,13,10,12,14,11,9,2,6,3,4],[0,6,8,5],[1,7,9,6],[2,8,10,7],[4,10,3,7],[3,9,4,8],[4,11,5],[5,12,8,9],[6,13,11,7],[5,10,11,6],[7,13,8,14],[7,12,11,8],[6,12,9,10]]⟩,
    ⟨10,18,0,0,[[3,4,7,1,5,8,15,13,11,10,12,14,16,9,2,6],[5,10,6],[0,5,4],[1,6,8],[0,6,7],[2,8,7],[7,13,10],[7,3,9],[6,13,9],[8,14,9],[7,14,11],[5,12,7],[3,8,10],[8,13,12],[4,10,9],[9,5,11],[9,15,12],[4,11,8],[6,12,11]]⟩,
    ⟨10,13,0,3,[[5,1,8,10,12,15,13,11,14,16,9,2,6,3,4,7],[0,7,2,8,4],[4,10,5,12,11],[0,6,5],[4,9,13,8,5],[3,8,7],[1,7,6],[8,15,9],[7,14,9],[3,9,10],[12,8,14],[6,11,8],[6,12,9],[7,13,12],[9,5,11],[6,13,10],[7,11,10]]⟩,
    ⟨10,8,0,6,[[5,1,8,10,12,15,13,11,14,16,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[7,2,8,3,9],[3,10,4,8,7],[4,9,11],[5,12,6,10,9],[5,11,10],[6,13,9],[6,11,8,14,7],[7,13,10],[8,15,9],[9,14,12],[8,13,12],[7,12,11]]⟩,
    ⟨10,3,0,9,[[5,1,8,10,12,15,13,11,14,16,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[7,2,8,3,9],[3,10,4,8,7],[4,9,11],[5,12,6,10,9],[5,11,8,13,10],[6,13,7,12,9],[6,11,7],[7,14,12,11,10],[8,14,9,13,12],[8,15,9]]⟩,
    ⟨10,0,1,10,[[5,1,8,10,12,15,13,11,14,16,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[7,2,8,3,9],[3,10,4,8,7],[4,9,12,5,11],[6,13,7,11,9],[5,10,13,8,9],[6,11,10,7],[6,12,14,9,10],[8,14,7,12,11],[8,15,9,13,12]]⟩,
    ⟨10,0,6,6,[[5,1,8,10,12,15,13,11,14,16,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[7,2,8,3,9],[3,10,4,8,7],[4,9,12,5,11],[6,13,7,10,9],[6,12,13,10],[9,5,10,11],[8,13,9,15],[8,12,14,9],[8,14,7,11],[6,11,12,7]]⟩,
    ⟨10,0,11,2,[[5,1,8,10,12,15,13,11,14,16,9,2,6,3,4,7],[0,5,6,1,7],[0,6,8,5,4],[2,8,3,7],[3,9,4,10],[4,11,7,8],[6,12,5,9],[7,13,6,10],[9,10,5,11],[7,14,8,9],[6,11,12,7],[9,15,8,12],[8,13,10,11],[12,13,9,14]]⟩,
    ⟨11,2,0,11,[[5,4,11,13,16,14,12,15,17,10,3,6,8,2,9,7],[0,6,1,7,4],[0,5,1,8,7],[2,7,3,9,6],[3,8,4],[5,6,7,10,8],[9,4,10,12,11],[5,12,6,10,9],[5,11,8,13,10],[6,11,7,12,13],[7,13,15,8,14],[8,12,9],[9,15,10,14,13],[10,16,9,14,11]]⟩,
    ⟨11,0,14,1,[[5,4,11,13,16,14,12,15,17,10,3,6,8,2,9,7],[0,6,1,7,4],[0,5,8,7],[1,8,9,5],[2,7,10,6],[3,9,6,7],[3,8,10,4],[4,9,11,8],[5,11,6,12],[5,10,13,6],[7,12,8,14],[7,13,14,11],[8,13,9,15],[9,14,10,16],[9,10,11,12],[10,15,13,12]]⟩,
    ⟨12,1,0,13,[[5,8,6,3,4,11,18,16,14,17,15,13,10,12,9,7],[0,6,1,7,4],[0,5,1,8,7],[2,7,3,9,6],[2,8,10,11,9],[3,8,9,4,10],[4,8,11,6,5],[5,12,6,10,9],[7,13,11,5,10],[6,13,8,14,7],[7,12,13,14,11],[12,11,16,9,14],[8,15,12],[10,17,11,15,14],[9,15,10,16,13]]⟩,
    ⟨12,0,17,0,[[5,8,6,3,4,11,18,16,14,17,15,13,10,12,9,7],[0,6,1,7],[0,5,9,4],[1,8,10,5],[2,8,3,9],[2,7,10,6],[4,10,3,7],[4,8,12,5],[5,11,9,6],[6,13,8,7],[6,12,14,11],[8,14,7,11],[11,12,7,13],[8,15,10,9],[9,14,13,16],[10,16,11,17],[10,14,15,11],[9,15,12,13]]⟩,
    ⟨13,25,0,0,[[5,12,19,17,14,8,13,9,16,18,15,10,6,11,4,7],[0,5,4],[1,6,5],[0,6,7],[3,10,7],[3,9,6],[3,8,4],[6,2,8],[2,7,9],[1,7,8],[9,5,11],[5,10,8],[4,10,9],[11,18,12],[6,12,13],[7,12,14],[12,17,15],[10,17,11],[11,7,13],[10,14,13],[8,15,11],[8,12,9],[9,15,14],[13,16,15],[11,16,14],[10,16,12]]⟩,
    ⟨13,0,0,15,[[5,12,19,17,15,18,16,14,10,13,11,9,6,8,4,7],[0,5,1,6,7],[0,6,3,9,4],[1,7,9,2,8],[2,7,3,10,6],[3,8,10,5,4],[4,10,9,5,11],[5,6,13,7,8],[7,14,12,11,10],[8,9,12,6,11],[7,12,8,14,11],[8,13,16,9,15],[9,14,15,12,13],[10,15,16,12,17],[10,16,11,18,12],[13,14,17,11,15]]⟩]
  | 17 => [
    ⟨10,16,0,1,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,8,2,7],[1,7,6],[7,14,9],[8,15,9],[12,8,14],[3,9,10],[3,8,6],[4,9,5],[9,13,12],[6,11,9],[6,13,10],[5,11,10],[4,10,7],[7,13,8],[4,11,8],[7,12,11],[5,12,6]]⟩,
    ⟨10,11,0,4,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,4,11,8],[5,12,9],[6,11,9],[8,15,9],[9,13,10],[6,10,7],[7,13,8],[12,8,14],[7,14,9],[5,11,10],[6,12,13],[7,12,11]]⟩,
    ⟨10,6,0,7,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,12,6,10,9],[5,11,8,13,10],[7,13,6,11,10],[7,14,9],[7,12,11],[8,15,9],[9,13,12],[12,8,14]]⟩,
    ⟨10,1,0,10,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,12,6,10,9],[5,11,8,13,10],[7,13,6,11,10],[7,11,12,8,9],[7,12,13,9,14],[9,15,8,14,12]]⟩,
    ⟨10,13,1,2,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,9,6],[2,8,7],[3,9,15,8],[4,8,5],[6,13,8],[6,10,7],[4,11,7],[9,13,10],[5,11,10],[7,13,12],[6,12,11],[9,8,11],[12,8,14],[5,12,9],[7,14,9]]⟩,
    ⟨10,8,1,5,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,12,6,10,9],[5,11,10],[8,13,6,11],[8,15,9],[7,13,10],[9,13,12],[7,14,9],[7,12,11],[12,8,14]]⟩,
    ⟨10,3,1,8,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,12,6,10,9],[5,11,8,13,10],[7,13,6,11,10],[7,11,12,8,9],[7,12,14],[8,14,9,15],[9,13,12]]⟩,
    ⟨10,15,2,0,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,4,7],[1,7,6],[5,11,10],[2,8,7],[5,9,15,8],[3,9,8],[3,10,6],[4,10,9],[7,13,10],[4,11,8],[5,12,6],[7,12,11],[6,11,9],[9,13,12],[6,13,8],[12,8,14],[7,14,9]]⟩,
    ⟨10,10,2,3,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[7,8,3,9],[4,9,11],[5,12,9],[5,11,10],[6,11,7],[8,14,9,15],[7,12,14],[8,12,11],[8,13,9],[6,10,9],[7,13,10],[6,12,13]]⟩,
    ⟨10,5,2,6,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,12,6,10,9],[5,11,8,13,10],[6,11,7,13],[7,14,9],[7,12,11,10],[8,15,9],[12,8,14],[9,13,12]]⟩,
    ⟨10,0,2,9,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,12,5,11],[7,13,6,10,9],[9,14,12,6,11],[5,10,13,8,9],[8,14,7,11],[7,12,11,10],[8,15,9,13,12]]⟩,
    ⟨10,12,3,1,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,8,4,10],[3,9,6],[7,2,8,9],[9,15,8,11],[4,11,7],[6,10,7],[4,9,5],[9,13,10],[5,11,10],[6,12,11],[7,13,12],[6,13,8],[5,12,8],[9,14,12],[7,14,8]]⟩,
    ⟨10,7,3,4,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,10,6,12],[5,11,10,9],[7,13,10],[8,13,6,11],[8,15,9],[7,14,9],[12,8,14],[9,13,12],[7,12,11]]⟩,
    ⟨10,2,3,7,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,12,6,10,9],[5,11,8,13,10],[7,13,6,11,10],[7,14,8,9],[7,12,11],[9,15,8,12],[12,13,9,14]]⟩,
    ⟨10,9,4,2,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[2,8,7],[4,11,8,5],[3,9,8],[4,9,7],[6,12,5,9],[7,13,6,10],[5,11,10],[6,11,7],[8,14,9,15],[7,12,14],[9,12,11],[9,13,10],[8,13,12]]⟩,
    ⟨10,4,4,5,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,12,6,10,9],[7,11,5,10],[6,11,10,13],[7,13,8,9],[7,12,14],[8,14,9,15],[8,12,11],[9,13,12]]⟩,
    ⟨10,11,5,0,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,4,7],[1,7,9,6],[6,7,2,8],[3,8,4,10],[3,9,13,6],[5,10,9],[5,12,6],[5,11,8],[6,11,10],[4,9,11],[7,12,11],[8,15,9],[9,14,12],[7,14,8],[8,13,12],[7,13,10]]⟩,
    ⟨10,6,5,3,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[7,8,3,9],[4,9,11],[6,12,5,9],[5,11,6,10],[6,13,7],[7,14,9,10],[8,13,10,11],[8,15,9],[9,13,12],[7,12,11],[12,8,14]]⟩,
    ⟨10,1,5,6,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,12,6,10,9],[5,11,8,13,10],[6,11,7,13],[7,14,8,9],[7,12,11,10],[9,15,8,12],[12,13,9,14]]⟩,
    ⟨10,8,6,1,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,8,4,10],[3,9,8,6],[2,8,7],[4,11,8,5],[4,9,7],[6,12,5,9],[7,13,6,10],[5,11,10],[6,11,7],[8,14,9,15],[7,12,14],[9,12,11],[9,13,10],[8,13,12]]⟩,
    ⟨10,3,6,4,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,11],[5,10,6,12],[5,11,8,9],[6,11,7,13],[7,14,9,10],[7,12,9],[8,13,9,15],[10,11,12,13],[12,8,14]]⟩,
    ⟨10,5,7,2,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[2,8,7],[4,11,8,5],[3,9,8],[4,9,7],[6,12,5,9],[7,13,6,10],[9,10,5,11],[6,11,7],[7,12,14],[9,14,8,12],[8,13,9,15],[10,11,12,13]]⟩,
    ⟨10,0,7,5,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[3,9,6,7,8],[4,9,12,5,11],[7,13,6,10],[9,5,10,11],[8,14,9,15],[8,13,10,9],[7,12,13,9],[8,12,6,11],[7,14,12,11]]⟩,
    ⟨10,7,8,0,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,4,7],[1,7,9,6],[6,7,2,8],[3,8,4,10],[3,9,5,6],[4,9,11],[5,10,6,12],[5,11,8],[9,15,8,12],[6,11,12,13],[7,11,10],[9,13,10],[7,13,8],[8,14,9],[7,12,14]]⟩,
    ⟨10,2,8,3,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[4,5,8,2,7],[7,8,3,9],[4,9,11],[6,12,5,9],[5,11,6,10],[6,13,7],[7,14,9,10],[8,12,7,11],[8,13,9,15],[8,14,12,9],[10,11,12,13]]⟩,
    ⟨10,4,9,1,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,8,4,10],[3,9,8,6],[2,8,7],[4,11,8,5],[4,9,7],[6,12,5,9],[7,13,6,10],[9,10,5,11],[6,11,7],[7,12,14],[9,14,8,12],[8,13,9,15],[10,11,12,13]]⟩,
    ⟨10,1,10,2,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,10,4,8,6],[2,8,7],[4,11,8,5],[3,9,12,8],[4,9,6,7],[5,10,6,12],[6,11,7,13],[7,12,13,10],[5,11,10,9],[8,13,9,15],[7,14,8,9],[9,14,12,11]]⟩,
    ⟨10,3,11,0,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,4,7],[1,7,9,6],[6,7,2,8],[3,8,4,10],[3,9,5,6],[4,9,11],[5,10,6,12],[5,11,7,8],[6,11,10,13],[7,13,8,14],[7,12,9,10],[8,15,9],[8,12,11],[12,13,9,14]]⟩,
    ⟨10,0,12,1,[[0,6,2,9,16,14,11,13,15,12,10,8,1,5,7,3,4],[0,5,6,1,7],[3,8,4,10],[3,9,8,6],[2,8,11,7],[4,5,8,7],[4,9,5,11],[5,10,6,12],[7,13,6,9],[6,11,10,7],[7,12,8,14],[8,13,9,15],[9,14,12,11],[9,10,13,12]]⟩,
    ⟨11,20,0,0,[[3,10,17,15,13,16,14,12,5,11,4,9,2,7,8,1,6],[0,7,4],[5,1,7],[0,6,5],[6,2,8],[7,3,9],[7,12,11],[3,8,4],[10,6,12],[7,14,10],[8,15,10],[5,9,8],[4,10,5],[9,14,13],[8,14,11],[9,15,12],[9,16,10],[6,11,9],[6,13,7],[8,13,12],[11,10,13]]⟩,
    ⟨11,15,0,3,[[5,1,8,6,3,10,17,15,12,14,16,13,11,4,9,2,7],[0,6,1,7,4],[0,5,4,3,7],[2,8,15,9,6],[3,9,8],[9,16,10],[5,12,9],[8,4,10],[5,10,6],[5,11,8],[10,11,12],[10,15,13],[9,14,11],[6,11,7],[7,13,9],[7,14,10],[7,12,8],[6,12,13],[8,14,13]]⟩,
    ⟨11,10,0,6,[[5,1,8,6,3,10,17,15,12,14,16,13,11,4,9,2,7],[0,6,1,7,4],[0,5,4,3,7],[2,8,10,5,6],[4,10,7,11,8],[5,12,9,3,8],[10,6,13,7,12],[8,13,12],[7,6,9],[9,16,10],[9,5,11],[10,15,13],[8,15,9],[9,14,13],[6,12,11],[10,14,11],[7,14,8]]⟩,
    ⟨11,5,0,9,[[5,1,8,6,3,10,17,15,12,14,16,13,11,4,9,2,7],[0,6,1,7,4],[0,5,4,3,7],[2,8,10,5,6],[4,10,7,11,8],[5,12,9,3,8],[6,13,7,8,9],[7,14,8,15,9],[6,11,10,12,7],[8,13,12],[9,16,10],[6,12,11,14,10],[9,5,11],[9,14,13],[10,15,13]]⟩,
    ⟨11,0,0,12,[[5,1,8,6,3,10,17,15,12,14,16,13,11,4,9,2,7],[0,6,1,7,4],[0,5,4,3,7],[2,8,10,5,6],[4,10,7,11,8],[5,12,9,3,8],[6,13,7,8,9],[7,14,8,13,9],[6,10,13,12,7],[9,15,8,12,11],[5,11,10,16,9],[10,14,11,6,12],[9,14,13,15,10]]⟩,
    ⟨11,0,5,8,[[5,1,8,6,3,10,17,15,12,14,16,13,11,4,9,2,7],[0,6,1,7,4],[0,5,4,3,7],[2,8,10,5,6],[4,10,7,11,8],[5,12,9,3,8],[6,13,7,8,9],[7,14,8,13,9],[6,11,12,7],[5,11,14,10,9],[6,12,13,10],[10,15,8,12],[9,16,10,11],[13,14,9,15]]⟩,
    ⟨11,0,10,4,[[5,1,8,6,3,10,17,15,12,14,16,13,11,4,9,2,7],[0,6,1,7,4],[0,5,4,3,7],[2,8,10,5,6],[4,10,7,11,8],[5,9,3,8],[5,11,10,12],[7,13,6,9],[6,12,8,7],[9,10,6,11],[7,12,11,14],[8,14,9,15],[8,13,12,9],[10,16,9,13],[13,14,10,15]]⟩,
    ⟨11,0,15,0,[[5,1,8,6,3,10,17,15,12,14,16,13,11,4,9,2,7],[0,6,1,7],[0,5,8,4],[2,8,9,6],[3,8,7,4],[4,10,6,5],[5,12,10,9],[6,11,7,13],[7,6,12,9],[3,9,14,7],[8,12,7,10],[5,11,14,10],[8,14,13,15],[9,13,8,11],[9,15,10,16],[10,11,12,13]]⟩,
    ⟨14,27,0,0,[[6,13,20,18,16,19,17,12,9,15,14,7,11,4,5,10,8],[0,7,4],[3,8,4],[0,6,5],[2,9,6],[1,7,6],[1,8,5],[7,3,9],[3,10,6],[2,8,7],[4,10,9],[9,5,11],[5,12,7],[11,18,13],[6,12,11],[12,18,15],[13,16,15],[9,14,16],[10,15,17],[8,15,11],[8,13,9],[10,16,12],[12,8,14],[7,13,10],[12,19,13],[10,14,11],[13,17,14],[11,17,16]]⟩]
  | _ => []

end TwoHams.JGraph.Width7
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

/- JGraphMarkedRow -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph.ClosedTile

private def readRow (p : ClosedTile) (pad left right : ℕ) :=
  let s := p.cells+pad+1
  let a := p.cells+left
  let b := p.cells+right
  let cycle := p.rows.head!
  let tail := (cycle.rotateLeft (cycle.idxOf a)).tail
  let via := (if tail.head?=some b then tail.reverse else tail).dropLast
  let G := completeGraph (Fin s)
  (do
    let q ← Table.follow G (a:Fin s) (b:Fin s) (via.map fun i => (i:Fin s))
    if h : q.support.Nodup then
      return ⟨Table.cycles G (p.vertices s).tail,q,by simpa only [Walk.isPath_def] using h⟩
    else none : Option (OpenPiece G (a:Fin s) (b:Fin s)))

def MarkedRow (p : ClosedTile) (w pad left right k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  match readRow p pad left right with
  | none => False
  | some q =>
    Fast.Valid (Fast.family q.cycles + (q.path.edges : Multiset _) +
      {s(((p.cells+left:ℕ):Fin (p.cells+pad+1)),((p.cells+right:ℕ):Fin (p.cells+pad+1)))}) S o p.cells ∧
    lengths q.cycles=parts p.x p.y p.z ∧ q.path.length+1=k ∧
    (∀ v ∈ q.path.support, p.cells+pad+1 ≤ k+v.val) ∧ 3*p.x+4*p.y+5*p.z+k=w*p.cells

instance (p : ClosedTile) (w pad left right k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.MarkedRow w pad left right k S o) := by
  unfold MarkedRow; split <;> infer_instance

theorem read_mark {w pad left right k : ℕ} {S : Finset ℕ} {o : ℕ → ℕ} {r : ClosedTile}
    (lr : left < right) (inside : right ≤ pad) (h : r.MarkedRow w pad left right k S o) :
    ∃ p : Marked (completeGraph (Fin (r.cells+pad+1))) (window (r.cells+pad+1) S o r.cells)
        ((r.cells+left:ℕ):Fin (r.cells+pad+1)) ((r.cells+right:ℕ):Fin (r.cells+pad+1)),
      lengths p.piece.cycles=parts r.x r.y r.z ∧ p.piece.path.length+1=k ∧
      (∀ v∈p.piece.path.support, r.cells+pad+1 ≤ k+v.val) ∧ 3*r.x+4*r.y+5*r.z+k=w*r.cells := by
  unfold MarkedRow at h
  split at h
  · contradiction
  next q _ =>
    refine ⟨⟨q,?_,?_⟩,h.2⟩
    · intro eq
      have e := congrArg Fin.val eq
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show r.cells+left<r.cells+pad+1 by omega),
        Nat.mod_eq_of_lt (show r.cells+right<r.cells+pad+1 by omega)] at e
      omega
    · intro e
      induction e using Sym2.ind with
      | h i j =>
        have val := Fast.valid_count h.1 i j
        simp only [Multiset.count_add,Fast.count_family,Multiset.coe_count,
          Multiset.count_singleton] at val
        by_cases a : (window (r.cells+pad+1) S o r.cells).Adj i j <;> simpa [edgeCount,a,OpenPiece.uses,eq_comm] using val

end TwoHams.JGraph.ClosedTile
end

/- JGraph7Marks -/
section
namespace TwoHams.JGraph.Width7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked_marks (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 17) :
    ∀ r∈baseRows k, r.MarkedRow 7 6 4 6 k S o := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem marks_fit (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 17) : ∀ r∈baseRows k, r.cells+7 ≤ 21 := by
  interval_cases k <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_fit (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 17) :
    ∀ a : Fin 32, ∀ b : Fin 24, ∀ c : Fin 20,
    let s := 3*a.val+4*b.val+5*c.val+k
    7*(k+1) ≤ s → s%7=0 → s ≤ 105 →
    ∃ r∈baseRows k, r.Usable Good a b c ∧ r.cells+7 ≤ max 19 (s/7+5) := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem choose_small_mark {n t k x y z : ℕ} (hn : 19 ≤ n) (top : n < 21)
    (lo : 10 ≤ k) (hi : k ≤ 17) (kt : k<t) (space : t+5 ≤ n) (wt : 3*x+4*y+5*z+k=7*t) :
    ∃ r∈baseRows k, r.Usable Good x y z ∧ r.cells+7 ≤ n := by
  have sel := small_fit k lo hi ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
  dsimp only at sel
  rw [wt] at sel
  obtain ⟨r,hr,ok,fit⟩ := sel (by omega) (by omega) (by omega)
  exact ⟨r,hr,ok,by omega⟩

end TwoHams.JGraph.Width7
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

end TwoHams.JGraph.Width3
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

/- JGraphSingle -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph
open Width3 (Band)

structure Boundary where
  S : Finset ℕ
  o : ℕ → ℕ
  pad : ℕ
  left : ℕ
  right : ℕ
  ordered : left<right
  inside : right<pad
  bound (d : ℕ) : d∈S → o d+d ≤ pad

structure Boundary.State (J : Boundary) (n t k : ℕ) [NeZero n] (m : Multiset ℕ) where
  mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t)
    ((t+J.left:ℕ):Fin n) ((t+J.right:ℕ):Fin n)
  sizes : lengths mark.piece.cycles=m
  length : mark.piece.path.length+1=k
  vertices : ∀ v∈mark.piece.path.support, Band J.pad (t+J.pad) v

def Lane.smallEnd {s} (L : Lane s) : Fin s := min L.a L.b
def Lane.largeEnd {s} (L : Lane s) : Fin s := max L.a L.b

theorem Lane.smallEnd_val {s} (L : Lane s) : L.smallEnd.val=L.first := by
  rcases le_total L.a L.b with h|h
  · simp [smallEnd,first,min_eq_left h,min_eq_left (show L.a.val ≤ L.b.val from h)]
  · simp [smallEnd,first,min_eq_right h,min_eq_right (show L.b.val ≤ L.a.val from h)]
theorem Lane.largeEnd_val {s} (L : Lane s) : L.largeEnd.val=L.last := by
  rcases le_total L.a L.b with h|h
  · simp [largeEnd,last,max_eq_right h,max_eq_right (show L.a.val ≤ L.b.val from h)]
  · simp [largeEnd,last,max_eq_left h,max_eq_left (show L.b.val ≤ L.a.val from h)]

structure Boundary.Tile (J : Boundary) (d : ℕ) (m : Multiset ℕ) where
  L : Lane (d+J.pad)
  src : L.i.val=J.left ∧ L.j.val=J.right
  dest : L.first=d+J.left ∧ L.last=d+J.right
  fresh : L.Fresh J.pad
  sizes : lengths L.arms.cycles=m
  length : L.arms.left.length+L.arms.right.length=d
  cover : L.arms.uses + atom L.smallEnd L.largeEnd =
    edgeCount (window (d+J.pad) J.S J.o d)+atom L.i L.j

theorem mass_split {n t d : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    (hs : Short n S) (room : t+d ≤ n) :
    edgeCount (block n S o 0 (t+d))=edgeCount (block n S o 0 t)+edgeCount (block n S o t d) := by
  obtain ⟨eq,dis⟩ := split_block hs o (a:=0) (t:=t) (u:=d) (by omega)
  simp only [Nat.zero_add] at eq dis
  classical
  funext e
  have ex : e ∈ (block n S o 0 t).edgeSet → e ∉ (block n S o t d).edgeSet := fun h => Set.disjoint_left.mp dis h
  simp only [eq,edgeCount,edgeSet_sup,Set.mem_union,Pi.add_apply]; split_ifs <;> simp_all

theorem Boundary.State.grow {J : Boundary} {n t k d : ℕ} [NeZero n] {m r : Multiset ℕ}
    (p : J.State n t k m) (tile : J.Tile d r) (hs : Short n J.S)
    (lo : J.pad ≤ t) (room : t+d ≤ n) : Nonempty (J.State n (t+d) (k+d) (m+r)) := by
  let P : Trace (Fin n) := ⟨_,_,p.mark.piece⟩
  have fit : d+J.pad ≤ n := by omega
  let f := windowEmbedding t fit
  obtain ⟨su,sv⟩ := tile.src
  obtain ⟨du,dv⟩ := tile.dest
  have all : tile.L.Within 0 (d+J.pad) := fun v _ => ⟨Nat.zero_le _,v.isLt⟩
  obtain ⟨R,ru,rv,uses,size,len,band⟩ := tile.L.route_ordered P fit tile.fresh all
    (by change ((t+J.left:ℕ):Fin n)=_; rw [su]) (by change ((t+J.right:ℕ):Fin n)=_; rw [sv])
    p.vertices (by omega) (by omega) (by omega)
  have u : R.u=((t+d+J.left:ℕ):Fin n) := by simpa only [du,Nat.add_assoc] using ru
  have v : R.v=((t+d+J.right:ℕ):Fin n) := by simpa only [dv,Nat.add_assoc] using rv
  have src₁ : f tile.L.i=((t+J.left:ℕ):Fin n) := by rw [window_val,su]
  have src₂ : f tile.L.j=((t+J.right:ℕ):Fin n) := by rw [window_val,sv]
  have end₁ : f tile.L.smallEnd=R.u := by rw [window_val,Lane.smallEnd_val,ru]
  have end₂ : f tile.L.largeEnd=R.v := by rw [window_val,Lane.largeEnd_val,rv]
  have neq : R.v≠R.u := by
    rw [←end₁,←end₂]
    intro eq
    have h := congrArg Fin.val (f.injective eq)
    rw [Lane.largeEnd_val,Lane.smallEnd_val,du,dv] at h
    have := J.ordered; omega
  have tileMass := congrArg (pushMass f) tile.cover
  simp only [push_add,push_atom,push_graph,push_arms,src₁,src₂,end₁,end₂] at tileMass
  have graph : (window (d+J.pad) J.S J.o d).map f=block n J.S J.o t d :=
    map_window hs _ fit (fun a ha => by have := J.bound a ha; omega) t
  rw [graph] at tileMass
  let mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 (t+d)) R.u R.v := {
    piece := R.p
    closing := neq
    cover e := by
      have h₁ := p.mark.cover e
      have h₂ := congrFun tileMass e
      have h₃ := congrFun uses e
      have h₄ := congrFun (mass_split (o:=J.o) hs room) e
      change R.p.uses e+_=_
      change R.p.uses e=p.mark.piece.uses e+(tile.L.arms.map f).uses e at h₃
      simp only [Pi.add_apply,atom] at h₂ h₄
      omega }
  have sz : lengths mark.piece.cycles=m+r := size.trans (congrArg₂ (·+·) p.sizes tile.sizes)
  have l : mark.piece.path.length+1=k+d := by
    change R.p.path.length+1=_
    change R.p.path.length=p.mark.piece.path.length+_ at len
    have := p.length; have := tile.length; omega
  have vs : ∀ i∈mark.piece.path.support, Band J.pad (t+d+J.pad) i := by
    change R.InBand J.pad (t+d+J.pad); simpa only [Nat.add_assoc] using band
  have ret {a b : Fin n} (M : Marked (completeGraph (Fin n)) (block n J.S J.o 0 (t+d)) a b)
      (ha : a=((t+d+J.left:ℕ):Fin n)) (hb : b=((t+d+J.right:ℕ):Fin n))
      (ms : lengths M.piece.cycles=m+r) (ml : M.piece.path.length+1=k+d)
      (mv : ∀ i∈M.piece.path.support, Band J.pad (t+d+J.pad) i) :
      Nonempty (J.State n (t+d) (k+d) (m+r)) := by subst a b; exact ⟨⟨M,ms,ml,mv⟩⟩
  exact ret mark u v sz l vs

theorem Boundary.State.finish {J : Boundary} {n t k : ℕ} [NeZero n] {m : Multiset ℕ}
    (p : J.State n t k m) (hk : 3 ≤ k) : Realizes (block n J.S J.o 0 t) (m+{k}) := by
  have len := p.length
  simpa only [p.sizes,len] using p.mark.finish_block (by omega)

end TwoHams.JGraph
end

/- JGraphTile -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph

theorem count_pair {V : Type*} (B : SimpleGraph V) [DecidableRel B.Adj] (u v : V) :
    edgeCount B s(u,v) = if B.Adj u v then 1 else 0 := by
  classical
  by_cases h : B.Adj u v
  · rw [if_pos h]
    exact if_pos (show s(u,v)∈B.edgeSet from h)
  · rw [if_neg h]
    exact if_neg (show s(u,v)∉B.edgeSet from h)

def Boundary.tile_of_lane (J : Boundary) (d : ℕ) (m : Multiset ℕ) (L : Lane (d+J.pad))
    (src : L.i.val=J.left ∧ L.j.val=J.right)
    (dest : L.first=d+J.left ∧ L.last=d+J.right) (fresh : L.Fresh J.pad)
    (sizes : lengths L.arms.cycles=m) (len : L.arms.left.length+L.arms.right.length=d)
    (edges : ∀ i j, L.arms.uses s(i,j)+atom L.smallEnd L.largeEnd s(i,j) =
      (if (window (d+J.pad) J.S J.o d).Adj i j then 1 else 0)+atom L.i L.j s(i,j)) :
    J.Tile d m := by
  refine ⟨L,src,dest,fresh,sizes,len,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    change L.arms.uses s(i,j)+atom L.smallEnd L.largeEnd s(i,j) =
      edgeCount (window (d+J.pad) J.S J.o d) s(i,j)+atom L.i L.j s(i,j)
    rw [count_pair]
    exact edges i j

end TwoHams.JGraph
end

/- JGraph3Extensions -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams.JGraph.Width3

private def readArm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (via : List V) : Option (G.Walk u v) :=
  if h : u=v ∧ via=[] then some (by rw [←h.1])
  else Table.follow G u v via

def makeArms {k : ℕ} (a u v b : Fin k)
    (left right : List (Fin k)) (rows : List (List (Fin k))) :
    Option (Arms (completeGraph (Fin k)) a u v b) := do
  let l ← readArm (completeGraph (Fin k)) a u left
  let r ← readArm (completeGraph (Fin k)) v b right
  if h : l.support.Nodup ∧ r.support.Nodup then
    return ⟨(Table.cycles (completeGraph (Fin k)) rows : Multiset _),l,r,by simpa only [Walk.isPath_def] using h.1,by simpa only [Walk.isPath_def] using h.2⟩
  else none

end TwoHams.JGraph.Width3
end

/- JGraph7Growth -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width7

abbrev boundary : Boundary where
  S := S
  o := o
  pad := 7
  left := 4
  right := 6
  ordered := by decide
  inside := by decide
  bound d hd := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private def lane3 : Lane 14 :=
  ⟨11,4,6,13,(Width3.makeArms (11:Fin 14) 4 6 13 [8,9,12,10,7] []
    [[5,6,12],[0,4,5],[0,6,7],[1,6,8],[1,5,7],[5,8,10],[2,6,9],[3,7,9],[2,7,8],[3,4,8],[3,6,10],[4,9,10],[5,9,11],[4,6,11]]).get (by decide)⟩

def grow3 : boundary.Tile 7 (parts 14 0 0) :=
  boundary.tile_of_lane _ _ lane3 (by decide) (by decide) (by change lane3.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

private def lane4 : Lane 15 :=
  ⟨14,4,6,12,(Width3.makeArms (14:Fin 15) 4 6 12 [7] [13,11,10,8,9]
    [[3,7,13,10],[4,5,12,10],[0,4,3,6],[0,5,1,7],[1,6,2,8],[2,7,5,9],[3,8,4,9],[4,6,5,11],[5,8,6,10],[6,7,8,11],[6,9,7,12],[7,10,9,11]]).get (by decide)⟩

def grow4 : boundary.Tile 8 (parts 0 12 0) :=
  boundary.tile_of_lane _ _ lane4 (by decide) (by decide) (by change lane4.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

private def lane5 : Lane 12 :=
  ⟨11,4,6,9,(Width3.makeArms (11:Fin 12) 4 6 9 [] [8,10,7]
    [[0,4,10,3,6],[0,5,1,6,7],[1,7,3,4,8],[2,6,4,5,7],[2,8,7,4,9],[3,8,5,6,9]]).get (by decide)⟩

def grow5 : boundary.Tile 5 (parts 0 0 6) :=
  boundary.tile_of_lane _ _ lane5 (by decide) (by decide) (by change lane5.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

end TwoHams.JGraph.Width7
end

/- JGraph7Short -/
section
namespace TwoHams.JGraph.Width7

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem checked_short (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 9) :
    ∀ r∈baseRows k, r.CheckedWith {k} 7 6 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem base_weight (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 17) :
    ∀ r∈baseRows k, 3*r.x+4*r.y+5*r.z+k=7*r.cells := by
  interval_cases k <;> decide

end TwoHams.JGraph.Width7
end

/- JGraph7Wrap -/
section
namespace TwoHams.JGraph.Width7

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem wrap15 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 17) (kn : k ≤ 15) :
    ∀ r∈baseRows k, 15 < r.cells+7 → r.cells ≤ 15 → r.CheckedMod {k} 15 S o := by
  interval_cases k <;> first | omega | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem wrap17 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 17) (kn : k ≤ 17) :
    ∀ r∈baseRows k, 17 < r.cells+7 → r.cells ≤ 17 → r.CheckedMod {k} 17 S o := by
  interval_cases k <;> first | omega | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem wrap19 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 17) (kn : k ≤ 19) :
    ∀ r∈baseRows k, 19 < r.cells+7 → r.cells ≤ 19 → r.CheckedMod {k} 19 S o := by
  interval_cases k <;> first | omega | decide +kernel

end TwoHams.JGraph.Width7
end

/- JGraph7Rows -/
section
namespace TwoHams.JGraph.Width7

theorem base_pack {n k : ℕ} [NeZero n] (hn : 15 ≤ n) (odd : Odd n) (lo : 6 ≤ k) (hi : k ≤ 17) (kn : k ≤ n)
    (r : ClosedTile) (hr : r∈baseRows k) (lower : r.cells ≤ n) :
    Pack n S o r.cells (parts r.x r.y r.z+{k}) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  by_cases room : r.cells+7 ≤ n
  · by_cases small : k ≤ 9
    · exact ClosedTile.packWith hs (by decide) room (checked_short k lo small r hr)
    obtain ⟨p,sizes,len,_,_⟩ := ClosedTile.read_mark (by decide) (by decide)
      (checked_marks k (by omega) hi r hr)
    intro a _
    apply place hs o room (fun d hd => by
      have maxJump : ∀ e∈S, o e+e ≤ 7 := by decide
      have := maxJump d hd; omega) a
    simpa only [sizes,len] using p.finish_block (by omega)
  have all : ∀ p∈baseRows k, p.cells+7 ≤ 21 := by interval_cases k <;> decide
  have lim := all r hr
  have upper : n < 21 := by omega
  apply ClosedTile.packMod hs
  obtain ⟨v,hv⟩ := odd
  interval_cases n <;> first
    | omega
    | exact wrap15 k lo hi kn r hr (by omega) lower
    | exact wrap17 k lo hi kn r hr (by omega) lower
    | exact wrap19 k lo hi kn r hr (by omega) lower

end TwoHams.JGraph.Width7
end

/- JGraphMiddleSelect -/
section
namespace TwoHams.JGraph

theorem choose_with_span {w k floor U : ℕ} (B : List ClosedTile)
    (P : ℕ → ℕ → ℕ → Prop)
    (extend : ∀ a b c, P a b c →
      P (a+2*w) b c ∧ P a (b+2*w) c ∧ P a b (c+2*w))
    (bounds : ∀ n x y z, 3*x+4*y+5*z+k=w*n →
      (n<floor+10 ∨ (x<2*w ∧ y<2*w ∧ z<2*w)) → n ≤ U)
    (finite : ∀ j : Fin (U+1-floor),
      let n := floor+j.val
      ∀ x : Fin ((w*n-k)/3+1), ∀ y : Fin ((w*n-k-3*x.val)/4+1),
      let d := w*n-k-3*x.val-4*y.val
      d%5=0 → ∃ p∈B, p.Usable P x y (d/5))
    (n x y z : ℕ) (kn : floor ≤ n) (wt : 3*x+4*y+5*z+k=w*n) :
    ∃ p∈B, p.Usable P x y z := by
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_cases small : n<floor+10 ∨ (x<2*w ∧ y<2*w ∧ z<2*w)
    · have top := bounds n x y z wt small
      let j : Fin (U+1-floor) := ⟨n-floor,by omega⟩
      have eq : floor+j.val=n := by dsimp [j]; omega
      have pick := finite j
      dsimp only at pick
      rw [eq] at pick
      have sx : x < (w*n-k)/3+1 := by omega
      have sy : y < (w*n-k-3*x)/4+1 := by omega
      have rem : w*n-k-3*x-4*y=5*z := by omega
      have get := pick ⟨x,sx⟩ ⟨y,sy⟩
      dsimp only at get
      rw [rem] at get
      simpa using get (by omega)
    by_cases big : 2*w ≤ x
    · obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-6) (by omega) (x-2*w) y z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 6]; omega)
      exact ⟨p,hp,by omega,hy,hz,by
        simpa only [show x-2*w-p.x+2*w=x-p.x by omega] using (extend _ _ _ hP).1⟩
    by_cases big : 2*w ≤ y
    · obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-8) (by omega) x (y-2*w) z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 8]; omega)
      exact ⟨p,hp,hx,by omega,hz,by
        simpa only [show y-2*w-p.y+2*w=y-p.y by omega] using (extend _ _ _ hP).2.1⟩
    obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-10) (by omega) x y (z-2*w) (by omega) (by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 10]; omega)
    exact ⟨p,hp,hx,hy,by omega,by
      simpa only [show z-2*w-p.z+2*w=z-p.z by omega] using (extend _ _ _ hP).2.2⟩

theorem fill_remainder {n x y z k : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    {p : ClosedTile} (hs : Short n S) (lower : p.cells ≤ n)
    (row : Pack n S o p.cells (parts p.x p.y p.z+{k}))
    (hx : p.x ≤ x) (hy : p.y ≤ y) (hz : p.z ≤ z)
    (rest : Pack n S o (n-p.cells) (parts (x-p.x) (y-p.y) (z-p.z))) :
    Realizes (Circulant n S) (parts x y z+{k}) := by
  have both := rest.add row hs
  rw [Nat.sub_add_cancel lower,←add_assoc,←parts_add,Nat.sub_add_cancel hx,
    Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] at both
  exact both.finish hs

end TwoHams.JGraph
end

/- JGraph7Select -/
section
namespace TwoHams.JGraph.Width7

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem choose_base {k t x y z : ℕ} (lo : 6 ≤ k) (hi : k ≤ 17) (kt : k ≤ t)
    (small : k ≤ 7 → 15 ≤ t) (wt : 3*x+4*y+5*z+k=7*t) : ∃ r∈baseRows k, r.Usable Good x y z := by
  let f := if k ≤ 7 then 15 else k
  have floor_le : f ≤ t := by dsimp [f]; split <;> omega
  apply choose_with_span (floor:=f) (U:=max (f+9) 30) (baseRows k) Good _ _ _ t x y z floor_le wt
  · intro a b c h
    unfold Good at *
    omega
  · intro n a b c eq small
    rcases small with below|⟨_,_,_⟩
    · exact le_trans (by omega : n ≤ f+9) (le_max_left _ _)
    · exact le_trans (by omega : n ≤ 30) (le_max_right _ _)
  · have cases : k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.JGraph.Width7
end

/- JGraph7Middle -/
section
namespace TwoHams.JGraph.Width7

theorem middle345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (odd : Odd n) (k x y z : ℕ)
    (lo : 6 ≤ k) (hi : k ≤ 17) (kn : k ≤ n) (wt : 3*x+4*y+5*z+k=7*n) :
    Realizes (Circulant n (jumps 7)) (parts x y z+{k}) := by
  rw [show jumps 7=S by decide]
  obtain ⟨r,hr,hx,hy,hz,rest⟩ := choose_base lo hi kn (fun _ => hn) wt
  have eq : 3*r.x+4*r.y+5*r.z+k=7*r.cells := base_weight k lo hi r hr
  have lower : r.cells ≤ n := by omega
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  apply fill_remainder hs lower (base_pack hn odd lo hi kn r hr lower) hx hy hz
  apply pack345 hn _ _ _ _ _ rest
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
  omega

end TwoHams.JGraph.Width7
end

/- JGraphSingleStart -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams.JGraph

theorem closed_family {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V}
    {m : Multiset ℕ} (h : Realizes B m) :
    ∃ C : Multiset (Cycle (completeGraph V)), lengths C=m ∧
      ∀ e, (C.filter fun c => e ∈ c.edges).card=edgeCount B e := by
  classical
  obtain ⟨D,hD,rfl⟩ := h
  refine ⟨D.map (liftCycle (K:=completeGraph V) le_top), by simp [lengths,Multiset.map_map],?_⟩
  intro e
  have same (s : Multiset (Cycle B)) :
      ((s.map (liftCycle (K:=completeGraph V) le_top)).filter fun c => e ∈ c.edges).card =
        (s.filter fun c => e ∈ c.edges).card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => by_cases mem : e∈a.edges <;> simp [mem,ih]
  rw [same]
  by_cases mem : e∈B.edgeSet
  · simpa [edgeCount,mem] using hD e (mem_edgeFinset.mpr mem)
  · have zero : D.filter (fun c => e∈c.edges)=0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro c hc
      exact mem (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2)
    simp [edgeCount,mem,zero]

theorem Boundary.start {J : Boundary} {n t k b s : ℕ} [NeZero n] {m r : Multiset ℕ}
    {u v : Fin s} (p : Marked (completeGraph (Fin s)) (window s J.S J.o b) u v)
    (sz : s=b+J.pad) (src : u.val=b+J.left) (dest : v.val=b+J.right)
    (ml : lengths p.piece.cycles=m) (len : p.piece.path.length+1=k)
    (vs : ∀ i∈p.piece.path.support, b+J.pad ≤ k+i.val)
    (hs : Short n J.S) (space : s ≤ n) (kt : k ≤ t) (bt : b ≤ t) (tn : t ≤ n)
    (initial : Realizes (block n J.S J.o 0 (t-b)) r) : Nonempty (J.State n t k (r+m)) := by
  classical
  let f := windowEmbedding (t-b) space
  let q := p.map f
  obtain ⟨C,Csize,Ccount⟩ := closed_family initial
  have eq : (window s J.S J.o b).map f=block n J.S J.o (t-b) b :=
    map_window hs _ space (fun d hd => by have := J.bound d hd; omega) (t-b)
  have split := mass_split (S:=J.S) (o:=J.o) (t:=t-b) (d:=b) hs (by omega)
  rw [Nat.sub_add_cancel bt] at split
  let mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t) (f u) (f v) := {
    piece := ⟨C+q.piece.cycles,q.piece.path,q.piece.simple⟩
    closing := q.closing
    cover e := by
      have H := (q.cover e).trans (congrArg (fun G => edgeCount G e) eq)
      have M := congrFun split e
      dsimp only [OpenPiece.uses] at H ⊢
      rw [Multiset.filter_add,Multiset.card_add,Ccount]
      simp only [Pi.add_apply] at M
      omega }
  have sizes : lengths mark.piece.cycles=r+m := by
    change lengths (C+(p.piece.map f).cycles)=_
    simpa [lengths,Multiset.map_add] using congrArg₂ (·+·) Csize ((p.piece.map_lengths f).trans ml)
  have length : mark.piece.path.length+1=k := by
    change (p.piece.map f).path.length+1=k
    rwa [OpenPiece.map_length]
  have vertices : ∀ i∈mark.piece.path.support, Width3.Band J.pad (t+J.pad) i := by
    intro i hi
    change i∈(p.piece.map f).path.support at hi
    rw [OpenPiece.map_support,List.mem_map] at hi
    obtain ⟨j,hj,rfl⟩ := hi
    have h := vs j hj
    exact ⟨t-b+j.val,by omega,by have := j.isLt; omega,(window_val ..).symm⟩
  have ret {a c : Fin n} (M : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t) a c)
      (ha : a=((t+J.left:ℕ):Fin n)) (hc : c=((t+J.right:ℕ):Fin n))
      (ms : lengths M.piece.cycles=r+m) (ll : M.piece.path.length+1=k)
      (mv : ∀ i∈M.piece.path.support, Width3.Band J.pad (t+J.pad) i) :
      Nonempty (J.State n t k (r+m)) := by subst a c; exact ⟨⟨M,ms,ll,mv⟩⟩
  apply ret mark _ _ sizes length vertices
  · rw [window_val,src,←Nat.add_assoc,Nat.sub_add_cancel bt]
  · rw [window_val,dest,←Nat.add_assoc,Nat.sub_add_cancel bt]

end TwoHams.JGraph
end

/- JGraphMarkedStart -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

theorem Boundary.start_row {n k t x y z w pad : ℕ} [NeZero n] (J : Boundary)
    (r : ClosedTile) (padding : J.pad=pad+1) (cert : r.MarkedRow w pad J.left J.right k J.S J.o)
    (hs : Short n J.S) (fit : r.cells+pad+1 ≤ n) (kt : k ≤ t) (tn : t ≤ n)
    (hx : r.x ≤ x) (hy : r.y ≤ y) (hz : r.z ≤ z) (wt : 3*x+4*y+5*z+k=w*t)
    (pos : 0<w)
    (rest : ∀ b, 3*(x-r.x)+4*(y-r.y)+5*(z-r.z)=w*b →
      Pack n J.S J.o b (parts (x-r.x) (y-r.y) (z-r.z))) :
    Nonempty (J.State n t k (parts x y z)) := by
  have left := J.ordered
  have right := J.inside
  obtain ⟨p,ml,len,vs,weight⟩ := ClosedTile.read_mark left (by omega) cert
  have bt : r.cells ≤ t := by
    by_contra! lt
    have := Nat.mul_lt_mul_of_pos_left lt pos
    omega
  have eq : 3*(x-r.x)+4*(y-r.y)+5*(z-r.z)=w*(t-r.cells) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]; omega
  have initial := rest (t-r.cells) eq 0 (by omega)
  have h := J.start (t:=t) (k:=k) (b:=r.cells) p (by omega)
    (by change (r.cells+J.left)%(r.cells+pad+1)=_; exact Nat.mod_eq_of_lt (by omega))
    (by change (r.cells+J.right)%(r.cells+pad+1)=_; exact Nat.mod_eq_of_lt (by omega))
    ml len (by simpa only [padding,Nat.add_assoc] using vs) hs fit kt bt tn initial
  simpa only [←parts_add,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] using h

end TwoHams.JGraph
end

/- JGraphInduction -/
section
namespace TwoHams.JGraph

structure Boundary.Step (J : Boundary) (x y z : ℕ) where
  d : ℕ
  i : ℕ
  j : ℕ
  l : ℕ
  tile : J.Tile d (parts i j l)
  hx : i ≤ x
  hy : j ≤ y
  hz : l ≤ z

theorem Boundary.induct_length {n w first last margin : ℕ} [NeZero n] (J : Boundary)
    (hs : Short n J.S) (pad : J.pad ≤ first)
    (base : ∀ t k x y z, first ≤ k → k ≤ last → k<t → t+margin ≤ n →
      3*x+4*y+5*z+k=w*t → Nonempty (J.State n t k (parts x y z)))
    (choose : ∀ t k x y z, last<k → k<t → 3*x+4*y+5*z+k=w*t →
      ∃ s : J.Step x y z, 0<s.d ∧ margin ≤ s.d ∧ first+s.d ≤ k ∧
        3*s.i+4*s.j+5*s.l+s.d=w*s.d)
    (t k x y z : ℕ) (lo : first ≤ k) (kt : k<t) (tn : t ≤ n)
    (space : k ≤ last → t+margin ≤ n) (wt : 3*x+4*y+5*z+k=w*t) :
    Nonempty (J.State n t k (parts x y z)) := by
  induction k using Nat.strong_induction_on generalizing t x y z with
  | h k ih =>
    by_cases small : k ≤ last
    · exact base t k x y z lo small kt (space small) wt
    obtain ⟨s,pos,low,high,budget⟩ := choose t k x y z (by omega) kt wt
    have hx := s.hx
    have hy := s.hy
    have hz := s.hz
    obtain ⟨q⟩ := ih (k-s.d) (by omega) (t-s.d) (x-s.i) (y-s.j) (z-s.l) (by omega)
      (by omega) (by omega) (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]; omega)
    have H := q.grow s.tile hs (by omega) (by omega)
    simpa only [←parts_add,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz,
      Nat.sub_add_cancel (by omega : s.d ≤ t),Nat.sub_add_cancel (by omega : s.d ≤ k)] using H

end TwoHams.JGraph
end

/- JGraphWidth7 -/
section
namespace TwoHams.JGraph.Width7

private theorem short {n : ℕ} (hn : 15 ≤ n) : Short n S := by
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

private theorem base {n : ℕ} [NeZero n] (hn : 19 ≤ n) (t k x y z : ℕ) (lo : 10 ≤ k)
    (hi : k ≤ 17) (kt : k<t) (space : t+5 ≤ n) (wt : 3*x+4*y+5*z+k=7*t) :
    Nonempty (boundary.State n t k (parts x y z)) := by
  obtain ⟨r,hr,⟨hx,hy,hz,good⟩,fit⟩ :
      ∃ r∈baseRows k, r.Usable Good x y z ∧ r.cells+7 ≤ n := by
    by_cases big : 21 ≤ n
    · obtain ⟨r,hr,ok⟩ := choose_base (by omega) hi kt.le (by omega) wt
      exact ⟨r,hr,ok,(marks_fit k lo hi r hr).trans big⟩
    exact choose_small_mark hn (by omega) lo hi kt space wt
  exact boundary.start_row r rfl (checked_marks k lo hi r hr) (short (by omega)) fit kt.le (by omega)
    hx hy hz wt (by decide) (fun _ eq => pack345 (by omega) _ _ _ _ eq good)

private theorem select_step (t k x y z : ℕ) (lo : 17<k) (kt : k<t) (wt : 3*x+4*y+5*z+k=7*t) :
    ∃ s : boundary.Step x y z, 0<s.d ∧ 5 ≤ s.d ∧ 10+s.d ≤ k ∧
      3*s.i+4*s.j+5*s.l+s.d=7*s.d := by
  by_cases triangles : 14 ≤ x
  · exact ⟨⟨7,14,0,0,grow3,triangles,by omega,by omega⟩,by change 0 < 7; decide,by change 5 ≤ 7; decide,by dsimp; omega,rfl⟩
  by_cases squares : 12 ≤ y
  · exact ⟨⟨8,0,12,0,grow4,by omega,squares,by omega⟩,by change 0 < 8; decide,by change 5 ≤ 8; decide,by dsimp; omega,rfl⟩
  exact ⟨⟨5,0,0,6,grow5,by omega,by omega,by omega⟩,by change 0 < 5; decide,by change 5 ≤ 5; decide,by dsimp; omega,rfl⟩

theorem all_middle {n : ℕ} [NeZero n] (hn : 15 ≤ n) (odd : Odd n) (k x y z : ℕ) (lo : 6 ≤ k)
    (hi : k<n) (wt : 3*x+4*y+5*z+k=7*n) :
    Realizes (Circulant n (jumps 7)) (parts x y z+{k}) := by
  by_cases small : k ≤ 17
  · exact middle345 hn odd k x y z lo small hi.le wt
  obtain ⟨q⟩ := boundary.induct_length (short hn) (by decide) (base (by omega)) select_step n k x y z
    (by omega) hi le_rfl (by omega) wt
  rw [show jumps 7=S by decide,←full (o:=o) (short hn)]
  exact q.finish (by omega)

end TwoHams.JGraph.Width7
end

/- EvenWidth7 -/
section
namespace TwoHams.JGraph.Width7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem wrap20 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 17) (kn : k ≤ 20) :
    ∀ r∈baseRows k, 20 < r.cells+7 → r.cells ≤ 20 → r.CheckedMod {k} 20 S o := by
  interval_cases k <;> first | omega | decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem base_pack_even {n k : ℕ} [NeZero n] (hn : 20 ≤ n) (lo : 6 ≤ k) (hi : k ≤ 17) (_kn : k ≤ n)
    (r : ClosedTile) (hr : r∈baseRows k) (lower : r.cells ≤ n) :
    Pack n S o r.cells (parts r.x r.y r.z+{k}) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  by_cases room : r.cells+7 ≤ n
  · by_cases small : k ≤ 9
    · exact ClosedTile.packWith hs (by decide) room (checked_short k lo small r hr)
    obtain ⟨p,sizes,len,_,_⟩ := ClosedTile.read_mark (by decide) (by decide)
      (checked_marks k (by omega) hi r hr)
    intro a _
    apply place hs o room (fun d hd => by
      have maxJump : ∀ e∈S, o e+e ≤ 7 := by decide
      have := maxJump d hd; omega) a
    simpa only [sizes,len] using p.finish_block (by omega)
  have all : ∀ p∈baseRows k, p.cells+7 ≤ 21 := by interval_cases k <;> decide
  have lim := all r hr
  have upper : n < 21 := by omega
  apply ClosedTile.packMod hs
  obtain rfl : n=20 := by omega
  exact wrap20 k lo hi (by omega) r hr (by omega) lower

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem middle345_even {n : ℕ} [NeZero n] (hn : 20 ≤ n) (k x y z : ℕ)
    (lo : 6 ≤ k) (hi : k ≤ 17) (kn : k ≤ n) (wt : 3*x+4*y+5*z+k=7*n) :
    Realizes (Circulant n (jumps 7)) (parts x y z+{k}) := by
  rw [show jumps 7=S by decide]
  obtain ⟨r,hr,hx,hy,hz,rest⟩ := choose_base lo hi kn (by omega) wt
  have eq : 3*r.x+4*r.y+5*r.z+k=7*r.cells := base_weight k lo hi r hr
  have lower : r.cells ≤ n := by omega
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  apply fill_remainder hs lower (base_pack_even hn lo hi kn r hr lower) hx hy hz
  apply pack345 (by omega) _ _ _ _ _ rest
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem all_middle_even {n : ℕ} [NeZero n] (hn : 20 ≤ n) (k x y z : ℕ) (lo : 6 ≤ k)
    (hi : k<n) (wt : 3*x+4*y+5*z+k=7*n) :
    Realizes (Circulant n (jumps 7)) (parts x y z+{k}) := by
  by_cases small : k ≤ 17
  · exact middle345_even hn k x y z lo small hi.le wt
  obtain ⟨q⟩ := boundary.induct_length (short (by omega)) (by decide) (base (by omega)) select_step n k x y z
    (by omega) hi le_rfl (by omega) wt
  rw [show jumps 7=S by decide,←full (o:=o) (short (by omega))]
  exact q.finish (by omega)

end TwoHams.JGraph.Width7
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_case3Proof : AlspachReuseR1.H3 := by
  dsimp only [AlspachReuseR1.H3]
  intro n ev hn inst w x y z l E width room room7 hl card bounds ok total
  obtain rfl : w=7 := by omega
  change (TwoHams.smallList n x y z l E).sum=7*n at total
  change Realizes (Circulant n (jumps 7)) (TwoHams.smallList n x y z l E)
  rcases hl with rfl | ⟨hw,rfl⟩
  · exact by
      by_cases empty : E=0
      · subst E
        have eq : 3*x+4*y+5*z=7*n := by simpa [TwoHams.smallList,rep,Nat.mul_comm] using total
        simpa [TwoHams.smallList,rep] using JGraph.Width7.closed345 (by omega) x y z eq (by omega)
      · obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card=1 by have nz : E.card≠0 := fun h => empty (Multiset.card_eq_zero.mp h); omega)
        obtain ⟨kl,ku⟩ := bounds k (by simp)
        have eq : 3*x+4*y+5*z+k=7*n := by simpa [TwoHams.smallList,rep] using total
        simpa [TwoHams.smallList,rep] using JGraph.Width7.all_middle_even (room7 rfl) k x y z kl ku eq
  · omega

end OMACombCase3


theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1.H3 :=
  AlspachReuseR1.main OMACombCase1.AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_case1Proof OMACombCase2.AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_case2Proof OMACombCase3.AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_case3Proof
