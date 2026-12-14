import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H1_R1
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

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem closed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = stepEdge (o i) (d i)) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := Circulant n S
  have sh : Short n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (circulant_edge_iff sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : stepEdge (o i) (d i) = stepEdge (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (step_unique (short i) (short (i+1)) he).2
    exact (by decide : ∀ j : Fin 5, j ≠ j+1) i bad
  let p : G.Walk (x 0) (x 0) :=
    .cons (adj 0) (.cons (adj 1) (.cons (adj 2) (.cons (adj 3) (.cons (adj 4) .nil))))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have h01 := one 0
    have h12 := one 1
    have h23 := one 2
    have h34 := one 3
    have h40 := one 4
    have h02 := two 0
    have h13 := two 1
    have h24 := two 2
    have h30 := two 3
    have h41 := two 4
    change x 4 ≠ x 0 at h40
    change x 3 ≠ x 0 at h30
    change x 4 ≠ x 1 at h41
    constructor
    · change [x 1,x 2,x 3,x 4,x 0].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil]
      grind
    · exact (by decide : 3 ≤ 5)
  let c : Cycle G := ⟨_,p,hc⟩
  let start := fun k => o (Function.invFun d k)
  apply develop sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = stepEdge (start k) k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨d i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by
        simpa only [start, Function.leftInverse_invFun di i] using hi.trans (step i)⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i,by simpa only [start,Function.leftInverse_invFun di i, step] using he⟩
  rw [← src]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

theorem signed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply closed_quintuple d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]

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

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

theorem hamTail_of_pairs (odd : Odd n) (pairs : ConsecutivePairs n) {w h : ℕ}
    (total : w+h = n/2) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← complement_interval w (by omega)]
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    obtain ⟨k,hk⟩ := odd
    have half : n/2 = k := by omega
    by_cases hz : h = 0
    · have empty : Finset.Icc (w+1) (n/2) = ∅ := by
        apply Finset.Icc_eq_empty_of_lt; omega
      rw [empty,hz]
      simpa using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
    by_cases one : h = 1
    · have single : Finset.Icc (w+1) (n/2) = {k} := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [single,one,Multiset.replicate_one]
      have unit : k.Coprime n := by
        rw [hk, Nat.coprime_mul_right_add_right]
        exact Nat.coprime_one_right _
      exact single_ham (by omega) unit
    let A : Finset ℕ := {w+1,w+2}
    let B := Finset.Icc (w+3) (n/2)
    have union : A ∪ B = Finset.Icc (w+1) (n/2) := by
      ext d; simp only [A,B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro d da db
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at da
      have := (Finset.mem_Icc.mp db).1
      change w+3 ≤ d at this
      omega
    have short : Short n (A ∪ B) := by
      rw [union]
      intro d hd
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
      omega
    have pair := pairs (w+1) (by omega) (by omega)
    have rest := ih (h-2) (by omega) (w := w+2) (by omega)
    have both := join_jumps short disj pair rest
    rw [union, ← Multiset.replicate_add, show 2+(h-2) = h by omega] at both
    exact both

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

/- Starters -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

end TwoHams
end

/- OrbitFamilies -/
section
open SimpleGraph

namespace TwoHams

end TwoHams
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

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem available_graph {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) :
    Circulant n (Finset.Icc 1 (n/2) \ S) = (Circulant n S)ᶜ := by
  let U := Finset.Icc 1 (n/2)
  have full : Circulant n U = completeGraph (Fin n) := by
    have eq := complement_interval (n := n) 0 (Nat.zero_le _)
    have empty : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : Short n U := by
    intro d hd
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have sh := fun d (hd : d ∈ U \ S) => short d (Finset.mem_sdiff.mp hd).1
  have ss := fun d (hd : d ∈ S) => short d (sub hd)
  ext u v
  change s(u,v) ∈ (Circulant n (U \ S)).edgeSet ↔ u ≠ v ∧ s(u,v) ∉ (Circulant n S).edgeSet
  rw [circulant_edge_iff sh,circulant_edge_iff ss]
  constructor
  · intro h
    have ha := (circulant_edge_iff sh _).mpr h
    obtain ⟨d,hd,p,eq⟩ := h
    refine ⟨(show (Circulant n (U \ S)).Adj u v from ha).ne,?_⟩
    rintro ⟨f,hf,q,eq'⟩
    have := (step_unique (sh d hd) (ss f hf) (eq.symm.trans eq')).2
    exact (Finset.mem_sdiff.mp hd).2 (this ▸ hf)
  · rintro ⟨hne,hn⟩
    have ha : (Circulant n U).Adj u v := full ▸ hne
    obtain ⟨d,hd,p,eq⟩ := (circulant_edge_iff short s(u,v)).mp ha
    exact ⟨d,Finset.mem_sdiff.mpr ⟨hd,fun ds => hn ⟨d,ds,p,eq⟩⟩,p,eq⟩

end TwoHams
end

/- PairComplements -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private theorem pair_adj {n a b : ℕ} [NeZero n] (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (x y : Fin n) : (Circulant n {a,b}).Adj x y ↔
    (x-y = ↑a ∨ x-y = ↑b) ∨ (y-x = ↑a ∨ y-x = ↑b) := by
  change (x ≠ y ∧ _) ↔ _
  have av : ((a : Fin n)).val = a := Nat.mod_eq_of_lt ha.2
  have bv : ((b : Fin n)).val = b := Nat.mod_eq_of_lt hb.2
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,av,bv]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp only [sub_self,Fin.val_zero] at h
  omega

theorem distance_two_pair {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (a : ℕ) (pos : 0 < a) (room : 2*(a+2) < n) :
    Realizes (Circulant n {a,a+2}) (rep 2 n) := by
  have unit : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  let f (x : Fin n) := 2*x
  have fi : Function.Injective f := by
    intro x y h
    have modEq : 2*x.val ≡ 2*y.val [MOD n] := by
      have h' := congrArg Fin.val h
      simpa [f,Nat.ModEq,Fin.val_mul,show (2 : Fin n).val = 2 from Nat.mod_eq_of_lt (show 2 < n by omega)] using h'
    exact Fin.ext ((modEq.cancel_left_of_coprime unit.symm).eq_of_lt_of_lt x.isLt y.isLt)
  have mul (d u v : ℕ) (hd : 0 < d) (bd : 2*(d+1) < n)
      (uv : {u,v} = ({a,a+2} : Finset ℕ))
      (hu : 0 < u ∧ u < n) (hv : 0 < v ∧ v < n)
      (sign : (f (d : Fin n) = ↑u ∧ f ((d+1 : ℕ) : Fin n) = ↑v) ∨
        (f (d : Fin n) = -↑u ∧ f ((d+1 : ℕ) : Fin n) = -↑v)) :
      Realizes (Circulant n {a,a+2}) (rep 2 n) := by
    rw [← uv]
    have diff (x y : Fin n) : f x - f y = f (x-y) := (mul_sub ..).symm
    apply relabel (G := Circulant n {d,d+1}) _ (pairs d hd bd)
    refine { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), map_rel_iff' := ?_ }
    intro x y
    change (Circulant n {u,v}).Adj (f x) (f y) ↔ _
    rw [pair_adj hu hv,pair_adj (by omega) (by omega),diff,diff]
    rcases sign with ⟨ua,va⟩|⟨ua,va⟩
    · simp only [← ua,← va,fi.eq_iff]
    · have fd (x y : Fin n) (k b : ℕ) (eq : f (k : Fin n) = -↑b) :
          f (x-y) = ↑b ↔ y-x = ↑k := by
        rw [← fi.eq_iff (a := y-x) (b := (k : Fin n)),eq,← diff,← diff]
        rw [← neg_sub (f x) (f y), neg_inj]
      rw [fd _ _ _ _ ua,fd _ _ _ _ va,fd _ _ _ _ ua,fd _ _ _ _ va,or_comm]
  have cast (t : ℕ) : f (t : Fin n) = ((2*t : ℕ) : Fin n) := by
    apply Fin.ext
    simp [f,Fin.val_mul,Fin.val_natCast]
  obtain ⟨k,hk⟩ := odd
  by_cases even : a%2=0
  · apply mul (a/2) a (a+2) (by omega) (by omega) rfl (by omega) (by omega)
    left
    constructor <;> rw [cast] <;> congr 1 <;> omega
  · let d := (n-(a+2))/2
    have u : 2*d+(a+2) = n := by dsimp [d]; omega
    have v : 2*(d+1)+a = n := by omega
    apply mul d (a+2) a (by dsimp [d]; omega) (by omega) (Finset.pair_comm ..) (by omega) (by omega)
    right
    constructor
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,u,Fin.natCast_self]
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,v,Fin.natCast_self]

variable {n : ℕ} [NeZero n]

end TwoHams
end

/- PentagonPlans -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure PentagonRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace PentagonRow

def labels (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def balanced (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.balanced := inferInstanceAs (Decidable (_ = _))

theorem realizes {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.balanced)
    (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.labels := by fin_cases i <;> simp [d,labels]
  have distinct : Function.Injective d := by
    simp [labels] at nd
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let positive : Fin 5 → Bool := ![true,true,true,false,false]
  let v (i : Fin 5) : Fin n := if positive i then ↑(d i) else -↑(d i)
  have bal := congrArg (fun t : ℕ => (t : Fin n)) ok
  change ((P.a+P.b+P.c : ℕ) : Fin n) = ((P.d+P.e : ℕ) : Fin n) at bal
  push_cast at bal
  have sum : v 0+v 1+v 2+v 3+v 4 = 0 := by
    change (P.a : Fin n)+P.b+P.c+-P.d+-P.e = 0
    rw [bal]; abel
  have S : Finset.univ.image d = P.labels.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ signed_quintuple d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem pentagon_rows {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.balanced) (nd : (L.flatMap PentagonRow.labels).Nodup)
    (sh : Short n (L.flatMap PentagonRow.labels).toFinset) :
    Realizes (Circulant n (L.flatMap PentagonRow.labels).toFinset) (rep (L.length*n) 5) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.realizes (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.labels.toFinset (L.flatMap PentagonRow.labels).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,rep,Multiset.replicate_add]
    exact join_jumps sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ jumps w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

theorem PentagonPlan.realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (P : PentagonPlan) (w r h : ℕ) (ok : P.Valid w r) (hw : 4 ≤ w) (hh : 2 ≤ h)
    (total : w+5*r+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  let H := Finset.Icc (B+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have frontUnion : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have bounded (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ B := by
    unfold jumps at hd
    dsimp [B]
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := fun {d} hd => by
    have := bounded d hd
    dsimp [B] at this
    apply Finset.mem_Icc.mpr; omega
  have union : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have b := bounded d hd
      simp [hd]; omega
    · dsimp [B]
      simp [hd]; omega
  have short : Short n (U \ jumps w) := by
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  have shA : Short n A := fun d hd => short d (union ▸ Finset.mem_union_left H hd)
  have shQD : Short n (Q ∪ D) := frontUnion.symm ▸ shA
  have dq : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro d hd dd
    have h := (List.nodup_append.mp nd).2.2
    apply h _ (List.mem_toFinset.mp hd) d _ rfl
    simpa [D] using dd
  have front := pentagon_rows P.rows balanced (List.nodup_append.mp nd).1
    (fun d hd => shQD d (Finset.mem_union_left D hd))
  have su := shQD P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := shQD P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have pair : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa only [D,eq] using pairs P.u su.1 (by omega : 2*(P.u+1)<n)
    · simpa only [D,eq] using distance_two_pair ⟨k,hk⟩ pairs P.u su.1 (by omega : 2*(P.u+2)<n)
  have packed := join_jumps shQD dq front pair
  rw [frontUnion,len] at packed
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs (w:=B) (h:=h-2) (by dsimp [B]; omega)
  rw [← complement_interval _ (by dsimp [B]; omega)] at tail
  have disj : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro d da dh
    have a := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp da).1).2
    have b := (Finset.mem_Icc.mp dh).1
    omega
  have full := join_jumps (union.symm ▸ short) disj packed tail
  rw [union,available_graph ⟨k,hk⟩ _ sub] at full
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_assoc,
    ← Multiset.replicate_add,show 2+(h-2)=h by omega] using full

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

namespace PentagonTable

def limit : ℕ → ℕ
  | 4 => 6 | 5 => 30 | 6 => 32 | 7 => 12 | 8 => 14 | _ => 0

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else s

def grows (w r : ℕ) : Prop :=
  let s := seed w r
  s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s

instance (w r : ℕ) : Decidable (grows w r) := by unfold grows; infer_instance

end PentagonTable
end TwoHams
end

/- PentagonTables -/
section
namespace TwoHams
namespace PentagonTable

def plan : ℕ → ℕ → PentagonPlan
  | 4, 0 => ⟨[],5,6⟩
  | 4, 1 => ⟨[⟨5,6,7,8,10⟩],9,11⟩
  | 4, 2 => ⟨[⟨5,7,8,9,11⟩, ⟨6,10,12,13,15⟩],14,16⟩
  | 4, 3 => ⟨[⟨5,8,16,11,18⟩, ⟨6,9,12,13,14⟩, ⟨7,10,17,15,19⟩],20,21⟩
  | 4, 4 => ⟨[⟨5,11,21,13,24⟩, ⟨6,8,22,17,19⟩, ⟨7,14,20,18,23⟩, ⟨9,10,12,15,16⟩],25,26⟩
  | 4, 5 => ⟨[⟨5,13,27,22,23⟩, ⟨6,14,16,15,21⟩, ⟨7,8,24,19,20⟩, ⟨9,11,25,17,28⟩,
      ⟨10,12,26,18,30⟩],29,31⟩
  | 4, 6 => ⟨[⟨5,6,32,21,22⟩, ⟨7,8,28,20,23⟩, ⟨9,12,31,19,33⟩, ⟨10,14,29,26,27⟩,
      ⟨11,15,16,18,24⟩, ⟨13,17,30,25,35⟩],34,36⟩
  | 4, 7 => ⟨[⟨5,17,26,21,27⟩, ⟨6,15,28,20,29⟩, ⟨7,13,30,19,31⟩, ⟨8,18,32,25,33⟩,
      ⟨9,16,34,24,35⟩, ⟨10,14,36,23,37⟩, ⟨11,12,38,22,39⟩],40,41⟩
  | 4, 8 => ⟨[⟨5,22,29,26,30⟩, ⟨6,19,31,24,32⟩, ⟨7,15,33,21,34⟩, ⟨8,13,35,20,36⟩,
      ⟨9,17,37,25,38⟩, ⟨10,14,39,23,40⟩, ⟨11,18,41,28,42⟩, ⟨12,16,43,27,44⟩],45,46⟩
  | 4, 9 => ⟨[⟨5,15,32,19,33⟩, ⟨6,20,34,25,35⟩, ⟨7,17,36,23,37⟩, ⟨8,22,38,29,39⟩,
      ⟨10,21,40,30,41⟩, ⟨11,18,42,28,43⟩, ⟨12,16,44,27,45⟩, ⟨13,14,46,26,47⟩,
      ⟨9,24,48,31,50⟩],49,51⟩
  | 4, 10 => ⟨[⟨5,16,35,20,36⟩, ⟨6,21,37,26,38⟩, ⟨7,18,39,24,40⟩, ⟨8,25,41,32,42⟩,
      ⟨10,22,43,31,44⟩, ⟨11,23,45,33,46⟩, ⟨12,19,47,30,48⟩, ⟨13,17,49,29,50⟩,
      ⟨14,15,51,28,52⟩, ⟨9,27,53,34,55⟩],54,56⟩
  | 4, 12 => ⟨[⟨5,35,41,39,42⟩, ⟨6,18,43,23,44⟩, ⟨7,20,45,26,46⟩, ⟨8,24,47,31,48⟩,
      ⟨9,22,49,30,50⟩, ⟨10,29,51,38,52⟩, ⟨11,27,53,37,54⟩, ⟨12,25,55,36,56⟩,
      ⟨13,28,57,40,58⟩, ⟨14,21,59,34,60⟩, ⟨15,19,61,33,62⟩, ⟨16,17,63,32,64⟩],65,66⟩
  | 4, 13 => ⟨[⟨5,22,44,26,45⟩, ⟨6,37,46,42,47⟩, ⟨7,24,48,30,49⟩, ⟨8,21,50,28,51⟩,
      ⟨10,23,52,32,53⟩, ⟨11,31,54,41,55⟩, ⟨12,29,56,40,57⟩, ⟨13,27,58,39,59⟩,
      ⟨14,25,60,38,61⟩, ⟨15,19,62,33,63⟩, ⟨16,20,64,35,65⟩, ⟨17,18,66,34,67⟩,
      ⟨9,36,68,43,70⟩],69,71⟩
  | 4, 14 => ⟨[⟨5,25,47,29,48⟩, ⟨6,23,49,28,50⟩, ⟨7,39,51,45,52⟩, ⟨9,22,53,30,54⟩,
      ⟨10,33,55,42,56⟩, ⟨11,24,57,34,58⟩, ⟨12,32,59,43,60⟩, ⟨13,26,61,38,62⟩,
      ⟨14,31,63,44,64⟩, ⟨15,27,65,41,66⟩, ⟨16,20,67,35,68⟩, ⟨17,21,69,37,70⟩,
      ⟨18,19,71,36,72⟩, ⟨8,40,73,46,75⟩],74,76⟩
  | 4, 16 => ⟨[⟨5,26,53,30,54⟩, ⟨6,44,55,49,56⟩, ⟨7,40,57,46,58⟩, ⟨8,43,59,50,60⟩,
      ⟨9,24,61,32,62⟩, ⟨10,27,63,36,64⟩, ⟨11,25,65,35,66⟩, ⟨12,31,67,42,68⟩,
      ⟨13,21,69,33,70⟩, ⟨14,38,71,51,72⟩, ⟨15,34,73,48,74⟩, ⟨16,37,75,52,76⟩,
      ⟨17,29,77,45,78⟩, ⟨18,22,79,39,80⟩, ⟨19,23,81,41,82⟩, ⟨20,28,83,47,84⟩],85,86⟩
  | 4, 17 => ⟨[⟨5,26,56,30,57⟩, ⟨7,27,58,33,59⟩, ⟨8,29,60,36,61⟩, ⟨9,45,62,53,63⟩,
      ⟨10,28,64,37,65⟩, ⟨11,44,66,54,67⟩, ⟨12,38,68,49,69⟩, ⟨13,35,70,47,71⟩,
      ⟨14,39,72,52,73⟩, ⟨15,32,74,46,75⟩, ⟨16,25,76,40,77⟩, ⟨17,34,78,50,79⟩,
      ⟨18,31,80,48,81⟩, ⟨19,23,82,41,83⟩, ⟨20,24,84,43,85⟩, ⟨21,22,86,42,87⟩,
      ⟨6,51,88,55,90⟩],89,91⟩
  | 4, 18 => ⟨[⟨5,34,59,38,60⟩, ⟨6,47,61,52,62⟩, ⟨7,24,63,30,64⟩, ⟨8,49,65,56,66⟩,
      ⟨9,27,67,35,68⟩, ⟨10,48,69,57,70⟩, ⟨11,31,71,41,72⟩, ⟨12,25,73,36,74⟩,
      ⟨13,43,75,55,76⟩, ⟨14,37,77,50,78⟩, ⟨15,26,79,40,80⟩, ⟨16,39,81,54,82⟩,
      ⟨17,29,83,45,84⟩, ⟨19,28,85,46,86⟩, ⟨20,32,87,51,88⟩, ⟨21,33,89,53,90⟩,
      ⟨22,23,91,44,92⟩, ⟨18,42,93,58,95⟩],94,96⟩
  | 4, 20 => ⟨[⟨5,31,65,35,66⟩, ⟨6,58,67,63,68⟩, ⟨7,49,69,55,70⟩, ⟨8,53,71,60,72⟩,
      ⟨9,48,73,56,74⟩, ⟨10,25,75,34,76⟩, ⟨11,26,77,36,78⟩, ⟨12,27,79,38,80⟩,
      ⟨13,40,81,52,82⟩, ⟨14,44,83,57,84⟩, ⟨15,37,85,51,86⟩, ⟨16,32,87,47,88⟩,
      ⟨17,29,89,45,90⟩, ⟨18,42,91,59,92⟩, ⟨19,28,93,46,94⟩, ⟨20,43,95,62,96⟩,
      ⟨21,30,97,50,98⟩, ⟨22,33,99,54,100⟩, ⟨23,39,101,61,102⟩, ⟨24,41,103,64,104⟩],105,106⟩
  | 4, 21 => ⟨[⟨5,37,68,41,69⟩, ⟨6,59,70,64,71⟩, ⟨7,32,72,38,73⟩, ⟨8,28,74,35,75⟩,
      ⟨9,58,76,66,77⟩, ⟨10,36,78,45,79⟩, ⟨11,55,80,65,81⟩, ⟨12,31,82,42,83⟩,
      ⟨13,51,84,63,85⟩, ⟨14,43,86,56,87⟩, ⟨15,46,88,60,89⟩, ⟨16,39,90,54,91⟩,
      ⟨18,30,92,47,93⟩, ⟨19,44,94,62,95⟩, ⟨20,29,96,48,97⟩, ⟨21,33,98,53,99⟩,
      ⟨22,40,100,61,101⟩, ⟨23,27,102,49,103⟩, ⟨24,34,104,57,105⟩, ⟨25,26,106,50,107⟩,
      ⟨17,52,108,67,110⟩],109,111⟩
  | 4, 24 => ⟨[⟨5,72,77,76,78⟩, ⟨6,69,79,74,80⟩, ⟨7,56,81,62,82⟩, ⟨8,45,83,52,84⟩,
      ⟨9,30,85,38,86⟩, ⟨10,66,87,75,88⟩, ⟨11,40,89,50,90⟩, ⟨12,35,91,46,92⟩,
      ⟨13,31,93,43,94⟩, ⟨14,57,95,70,96⟩, ⟨15,49,97,63,98⟩, ⟨16,29,99,44,100⟩,
      ⟨17,55,101,71,102⟩, ⟨18,51,103,68,104⟩, ⟨19,47,105,65,106⟩, ⟨20,42,107,61,108⟩,
      ⟨21,33,109,53,110⟩, ⟨22,39,111,60,112⟩, ⟨23,32,113,54,114⟩, ⟨24,36,115,59,116⟩,
      ⟨25,34,117,58,118⟩, ⟨26,48,119,73,120⟩, ⟨27,41,121,67,122⟩, ⟨28,37,123,64,124⟩],125,126⟩
  | 4, 25 => ⟨[⟨5,37,80,41,81⟩, ⟨6,72,82,77,83⟩, ⟨7,38,84,44,85⟩, ⟨8,39,86,46,87⟩,
      ⟨9,67,88,75,89⟩, ⟨10,40,90,49,91⟩, ⟨11,68,92,78,93⟩, ⟨12,42,94,53,95⟩,
      ⟨13,62,96,74,97⟩, ⟨14,63,98,76,99⟩, ⟨16,54,100,69,101⟩, ⟨17,36,102,52,103⟩,
      ⟨18,48,104,65,105⟩, ⟨19,43,106,61,107⟩, ⟨20,45,108,64,109⟩, ⟨21,50,110,70,111⟩,
      ⟨22,34,112,55,113⟩, ⟨23,51,114,73,115⟩, ⟨24,33,116,56,117⟩, ⟨25,47,118,71,119⟩,
      ⟨26,35,120,60,121⟩, ⟨27,31,122,57,123⟩, ⟨28,32,124,59,125⟩, ⟨29,30,126,58,127⟩,
      ⟨15,66,128,79,130⟩],129,131⟩
  | 4, 28 => ⟨[⟨5,33,89,37,90⟩, ⟨6,80,91,85,92⟩, ⟨7,77,93,83,94⟩, ⟨8,79,95,86,96⟩,
      ⟨9,76,97,84,98⟩, ⟨10,72,99,81,100⟩, ⟨11,49,101,59,102⟩, ⟨12,50,103,61,104⟩,
      ⟨13,44,105,56,106⟩, ⟨14,41,107,54,108⟩, ⟨15,73,109,87,110⟩, ⟨16,42,111,57,112⟩,
      ⟨17,35,113,51,114⟩, ⟨18,58,115,75,116⟩, ⟨19,53,117,71,118⟩, ⟨20,55,119,74,120⟩,
      ⟨21,45,121,65,122⟩, ⟨22,39,123,60,124⟩, ⟨23,48,125,70,126⟩, ⟨24,46,127,69,128⟩,
      ⟨25,64,129,88,130⟩, ⟨26,43,131,68,132⟩, ⟨27,36,133,62,134⟩, ⟨28,40,135,67,136⟩,
      ⟨29,38,137,66,138⟩, ⟨30,34,139,63,140⟩, ⟨31,52,141,82,142⟩, ⟨32,47,143,78,144⟩],145,146⟩
  | 4, 29 => ⟨[⟨5,43,92,47,93⟩, ⟨6,34,94,39,95⟩, ⟨7,51,96,57,97⟩, ⟨8,82,98,89,99⟩,
      ⟨9,78,100,86,101⟩, ⟨11,46,102,56,103⟩, ⟨12,63,104,74,105⟩, ⟨13,48,106,60,107⟩,
      ⟨14,75,108,88,109⟩, ⟨15,70,110,84,111⟩, ⟨16,35,112,50,113⟩, ⟨17,42,114,58,115⟩,
      ⟨18,59,116,76,117⟩, ⟨19,72,118,90,119⟩, ⟨20,52,120,71,121⟩, ⟨21,61,122,81,123⟩,
      ⟨22,66,124,87,125⟩, ⟨23,40,126,62,127⟩, ⟨24,44,128,67,129⟩, ⟨25,49,130,73,131⟩,
      ⟨26,55,132,80,133⟩, ⟨27,53,134,79,135⟩, ⟨28,37,136,64,137⟩, ⟨29,41,138,69,139⟩,
      ⟨30,36,140,65,141⟩, ⟨31,38,142,68,143⟩, ⟨32,54,144,85,145⟩, ⟨33,45,146,77,147⟩,
      ⟨10,83,148,91,150⟩],149,151⟩
  | 4, 32 => ⟨[⟨5,92,101,96,102⟩, ⟨6,61,103,66,104⟩, ⟨7,88,105,94,106⟩, ⟨8,45,107,52,108⟩,
      ⟨9,89,109,97,110⟩, ⟨10,56,111,65,112⟩, ⟨11,85,113,95,114⟩, ⟨12,38,115,49,116⟩,
      ⟨13,55,117,67,118⟩, ⟨14,50,119,63,120⟩, ⟨15,79,121,93,122⟩, ⟨16,83,123,98,124⟩,
      ⟨17,84,125,100,126⟩, ⟨18,60,127,77,128⟩, ⟨19,64,129,82,130⟩, ⟨20,71,131,90,132⟩,
      ⟨21,37,133,57,134⟩, ⟨22,78,135,99,136⟩, ⟨23,59,137,81,138⟩, ⟨24,39,139,62,140⟩,
      ⟨25,48,141,72,142⟩, ⟨26,43,143,68,144⟩, ⟨27,54,145,80,146⟩, ⟨28,46,147,73,148⟩,
      ⟨29,41,149,69,150⟩, ⟨30,47,151,76,152⟩, ⟨31,40,153,70,154⟩, ⟨32,44,155,75,156⟩,
      ⟨33,42,157,74,158⟩, ⟨34,58,159,91,160⟩, ⟨35,53,161,87,162⟩, ⟨36,51,163,86,164⟩],165,166⟩
  | 4, 36 => ⟨[⟨5,47,113,51,114⟩, ⟨6,53,115,58,116⟩, ⟨7,100,117,106,118⟩, ⟨8,64,119,71,120⟩,
      ⟨9,99,121,107,122⟩, ⟨10,56,123,65,124⟩, ⟨11,62,125,72,126⟩, ⟨12,52,127,63,128⟩,
      ⟨13,98,129,110,130⟩, ⟨14,55,131,68,132⟩, ⟨15,87,133,101,134⟩, ⟨16,93,135,108,136⟩,
      ⟨17,96,137,112,138⟩, ⟨18,42,139,59,140⟩, ⟨19,76,141,94,142⟩, ⟨20,92,143,111,144⟩,
      ⟨21,85,145,105,146⟩, ⟨22,88,147,109,148⟩, ⟨23,73,149,95,150⟩, ⟨24,67,151,90,152⟩,
      ⟨25,50,153,74,154⟩, ⟨26,79,155,104,156⟩, ⟨27,49,157,75,158⟩, ⟨28,70,159,97,160⟩,
      ⟨29,61,161,89,162⟩, ⟨30,57,163,86,164⟩, ⟨31,54,165,84,166⟩, ⟨32,60,167,91,168⟩,
      ⟨33,45,169,77,170⟩, ⟨34,69,171,102,172⟩, ⟨35,44,173,78,174⟩, ⟨36,48,175,83,176⟩,
      ⟨37,46,177,82,178⟩, ⟨38,66,179,103,180⟩, ⟨39,43,181,81,182⟩, ⟨40,41,183,80,184⟩],185,186⟩
  | 4, 40 => ⟨[⟨5,116,125,120,126⟩, ⟨6,109,127,114,128⟩, ⟨7,106,129,112,130⟩, ⟨8,103,131,110,132⟩,
      ⟨9,59,133,67,134⟩, ⟨10,53,135,62,136⟩, ⟨11,65,137,75,138⟩, ⟨12,57,139,68,140⟩,
      ⟨13,105,141,117,142⟩, ⟨14,64,143,77,144⟩, ⟨15,99,145,113,146⟩, ⟨16,104,147,119,148⟩,
      ⟨17,60,149,76,150⟩, ⟨18,107,151,124,152⟩, ⟨19,61,153,79,154⟩, ⟨20,50,155,69,156⟩,
      ⟨21,78,157,98,158⟩, ⟨22,101,159,122,160⟩, ⟨23,96,161,118,162⟩, ⟨24,74,163,97,164⟩,
      ⟨25,66,165,90,166⟩, ⟨26,83,167,108,168⟩, ⟨27,95,169,121,170⟩, ⟨28,45,171,72,172⟩,
      ⟨29,54,173,82,174⟩, ⟨30,73,175,102,176⟩, ⟨31,70,177,100,178⟩, ⟨32,63,179,94,180⟩,
      ⟨33,56,181,88,182⟩, ⟨34,51,183,84,184⟩, ⟨35,81,185,115,186⟩, ⟨36,58,187,93,188⟩,
      ⟨37,49,189,85,190⟩, ⟨38,55,191,92,192⟩, ⟨39,48,193,86,194⟩, ⟨40,52,195,91,196⟩,
      ⟨41,71,197,111,198⟩, ⟨42,46,199,87,200⟩, ⟨43,47,201,89,202⟩, ⟨44,80,203,123,204⟩],205,206⟩
  | 5, 0 => ⟨[],5,7⟩
  | 5, 1 => ⟨[⟨5,7,8,9,11⟩],10,12⟩
  | 5, 2 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩],16,17⟩
  | 5, 3 => ⟨[⟨5,7,20,14,18⟩, ⟨8,10,15,16,17⟩, ⟨9,11,12,13,19⟩],21,22⟩
  | 5, 4 => ⟨[⟨5,7,26,15,23⟩, ⟨8,9,24,20,21⟩, ⟨10,13,16,17,22⟩, ⟨11,12,14,18,19⟩],25,27⟩
  | 5, 5 => ⟨[⟨5,11,29,19,26⟩, ⟨7,9,31,23,24⟩, ⟨8,16,28,25,27⟩, ⟨10,13,15,18,20⟩,
      ⟨12,14,17,21,22⟩],30,32⟩
  | 5, 6 => ⟨[⟨5,13,33,21,30⟩, ⟨7,12,35,25,29⟩, ⟨8,9,31,22,26⟩, ⟨10,11,34,27,28⟩,
      ⟨14,15,18,23,24⟩, ⟨16,17,19,20,32⟩],36,37⟩
  | 5, 7 => ⟨[⟨5,10,40,25,30⟩, ⟨7,12,38,23,34⟩, ⟨8,14,37,27,32⟩, ⟨9,19,39,31,36⟩,
      ⟨11,20,33,29,35⟩, ⟨13,15,18,22,24⟩, ⟨16,17,21,26,28⟩],41,42⟩
  | 5, 8 => ⟨[⟨5,17,44,31,35⟩, ⟨7,12,40,29,30⟩, ⟨8,24,41,36,37⟩, ⟨9,11,43,25,38⟩,
      ⟨10,15,42,33,34⟩, ⟨13,19,22,26,28⟩, ⟨14,16,20,23,27⟩, ⟨18,21,39,32,46⟩],45,47⟩
  | 5, 9 => ⟨[⟨5,13,45,26,37⟩, ⟨7,14,47,27,41⟩, ⟨8,10,46,30,34⟩, ⟨9,16,49,36,38⟩,
      ⟨11,17,44,29,43⟩, ⟨12,23,25,28,32⟩, ⟨15,18,42,35,40⟩, ⟨19,21,24,31,33⟩,
      ⟨20,22,48,39,51⟩],50,52⟩
  | 5, 10 => ⟨[⟨5,16,54,28,47⟩, ⟨7,15,53,29,46⟩, ⟨8,17,50,30,45⟩, ⟨9,14,52,31,44⟩,
      ⟨10,13,51,32,42⟩, ⟨11,18,48,36,41⟩, ⟨12,19,43,34,40⟩, ⟨20,25,27,33,39⟩,
      ⟨21,23,49,38,55⟩, ⟨22,24,26,35,37⟩],56,57⟩
  | 5, 11 => ⟨[⟨5,17,59,30,51⟩, ⟨7,16,58,31,50⟩, ⟨8,18,55,32,49⟩, ⟨9,15,57,33,48⟩,
      ⟨10,19,52,34,47⟩, ⟨11,14,56,35,46⟩, ⟨12,20,53,40,45⟩, ⟨13,22,44,36,43⟩,
      ⟨21,27,54,42,60⟩, ⟨23,26,29,37,41⟩, ⟨24,25,28,38,39⟩],61,62⟩
  | 5, 12 => ⟨[⟨5,18,64,32,55⟩, ⟨7,17,63,33,54⟩, ⟨8,19,60,34,53⟩, ⟨9,16,62,35,52⟩,
      ⟨10,20,57,36,51⟩, ⟨11,15,61,37,50⟩, ⟨12,21,56,40,49⟩, ⟨13,14,59,38,48⟩,
      ⟨22,23,45,43,47⟩, ⟨24,30,31,39,46⟩, ⟨25,27,58,44,66⟩, ⟨26,28,29,41,42⟩],65,67⟩
  | 5, 13 => ⟨[⟨5,19,69,34,59⟩, ⟨7,18,68,35,58⟩, ⟨8,20,65,36,57⟩, ⟨9,17,67,37,56⟩,
      ⟨10,21,62,38,55⟩, ⟨11,16,66,39,54⟩, ⟨12,22,60,41,53⟩, ⟨13,15,64,40,52⟩,
      ⟨14,23,61,47,51⟩, ⟨24,25,45,44,50⟩, ⟨26,31,63,49,71⟩, ⟨27,30,33,42,48⟩,
      ⟨28,29,32,43,46⟩],70,72⟩
  | 5, 14 => ⟨[⟨5,20,74,36,63⟩, ⟨7,19,73,37,62⟩, ⟨8,21,70,38,61⟩, ⟨9,18,72,39,60⟩,
      ⟨10,22,67,40,59⟩, ⟨11,17,71,41,58⟩, ⟨12,23,64,42,57⟩, ⟨13,24,65,46,56⟩,
      ⟨14,15,69,43,55⟩, ⟨16,25,66,53,54⟩, ⟨26,27,44,45,52⟩, ⟨28,30,68,51,75⟩,
      ⟨29,33,35,47,50⟩, ⟨31,32,34,48,49⟩],76,77⟩
  | 5, 15 => ⟨[⟨5,21,78,38,66⟩, ⟨7,20,77,39,65⟩, ⟨8,22,74,40,64⟩, ⟨9,19,76,41,63⟩,
      ⟨10,23,71,42,62⟩, ⟨11,18,75,43,61⟩, ⟨12,24,68,44,60⟩, ⟨13,25,67,46,59⟩,
      ⟨14,16,73,45,58⟩, ⟨15,17,72,47,57⟩, ⟨26,27,55,52,56⟩, ⟨28,35,70,54,79⟩,
      ⟨29,36,37,49,53⟩, ⟨30,32,69,51,80⟩, ⟨31,33,34,48,50⟩],81,82⟩
  | 5, 16 => ⟨[⟨5,22,83,40,70⟩, ⟨7,21,82,41,69⟩, ⟨8,23,79,42,68⟩, ⟨9,20,81,43,67⟩,
      ⟨10,24,76,44,66⟩, ⟨11,19,80,45,65⟩, ⟨12,25,73,46,64⟩, ⟨13,26,71,47,63⟩,
      ⟨14,18,78,48,62⟩, ⟨15,27,72,53,61⟩, ⟨16,17,77,50,60⟩, ⟨28,30,55,54,59⟩,
      ⟨29,38,75,58,84⟩, ⟨31,36,39,49,57⟩, ⟨32,34,37,51,52⟩, ⟨33,35,74,56,86⟩],85,87⟩
  | 5, 17 => ⟨[⟨5,23,88,42,74⟩, ⟨7,22,87,43,73⟩, ⟨8,24,84,44,72⟩, ⟨9,21,86,45,71⟩,
      ⟨10,25,81,46,70⟩, ⟨11,20,85,47,69⟩, ⟨12,26,78,48,68⟩, ⟨13,27,76,49,67⟩,
      ⟨14,19,83,50,66⟩, ⟨15,28,75,53,65⟩, ⟨16,17,82,51,64⟩, ⟨18,29,77,61,63⟩,
      ⟨30,33,54,55,62⟩, ⟨31,38,80,60,89⟩, ⟨32,39,40,52,59⟩, ⟨34,36,79,58,91⟩,
      ⟨35,37,41,56,57⟩],90,92⟩
  | 5, 18 => ⟨[⟨5,22,91,43,75⟩, ⟨7,21,90,44,74⟩, ⟨8,23,87,45,73⟩, ⟨9,20,89,46,72⟩,
      ⟨10,24,84,47,71⟩, ⟨11,19,88,48,70⟩, ⟨12,25,82,50,69⟩, ⟨13,26,80,51,68⟩,
      ⟨14,27,78,52,67⟩, ⟨15,18,86,53,66⟩, ⟨16,28,76,55,65⟩, ⟨17,29,77,59,64⟩,
      ⟨30,38,49,54,63⟩, ⟨31,39,85,62,93⟩, ⟨32,40,81,61,92⟩, ⟨33,41,42,56,60⟩,
      ⟨34,35,83,58,94⟩, ⟨36,37,79,57,95⟩],96,97⟩
  | 5, 19 => ⟨[⟨5,23,96,45,79⟩, ⟨7,22,95,46,78⟩, ⟨8,24,93,48,77⟩, ⟨9,25,91,49,76⟩,
      ⟨10,21,94,50,75⟩, ⟨11,26,88,51,74⟩, ⟨12,27,86,52,73⟩, ⟨13,20,92,53,72⟩,
      ⟨14,28,83,54,71⟩, ⟨15,29,81,55,70⟩, ⟨16,19,90,56,69⟩, ⟨17,30,80,59,68⟩,
      ⟨18,31,82,64,67⟩, ⟨32,42,89,66,97⟩, ⟨33,43,87,65,98⟩, ⟨34,39,47,57,63⟩,
      ⟨35,41,44,58,62⟩, ⟨36,40,84,61,99⟩, ⟨37,38,85,60,100⟩],101,102⟩
  | 5, 20 => ⟨[⟨5,24,100,47,82⟩, ⟨7,23,99,48,81⟩, ⟨8,25,96,49,80⟩, ⟨9,22,98,50,79⟩,
      ⟨10,26,93,51,78⟩, ⟨11,21,97,52,77⟩, ⟨12,27,90,53,76⟩, ⟨13,28,88,54,75⟩,
      ⟨14,20,95,55,74⟩, ⟨15,29,85,56,73⟩, ⟨16,19,94,57,72⟩, ⟨17,30,83,59,71⟩,
      ⟨18,31,86,65,70⟩, ⟨32,34,63,60,69⟩, ⟨33,44,92,68,101⟩, ⟨35,43,91,67,102⟩,
      ⟨36,42,46,58,66⟩, ⟨37,41,89,64,103⟩, ⟨38,40,45,61,62⟩, ⟨39,84,87,104,106⟩],105,107⟩
  | 5, 21 => ⟨[⟨5,25,105,49,86⟩, ⟨7,24,104,50,85⟩, ⟨8,26,101,51,84⟩, ⟨9,23,103,52,83⟩,
      ⟨10,27,98,53,82⟩, ⟨11,22,102,54,81⟩, ⟨12,28,95,55,80⟩, ⟨13,29,93,56,79⟩,
      ⟨14,21,100,57,78⟩, ⟨15,30,90,58,77⟩, ⟨16,20,99,59,76⟩, ⟨17,31,87,60,75⟩,
      ⟨18,32,88,64,74⟩, ⟨19,33,89,68,73⟩, ⟨34,39,61,62,72⟩, ⟨35,45,97,71,106⟩,
      ⟨36,46,96,70,108⟩, ⟨37,47,48,63,69⟩, ⟨38,42,94,67,107⟩, ⟨40,43,92,66,109⟩,
      ⟨41,44,91,65,111⟩],110,112⟩
  | 5, 22 => ⟨[⟨5,26,110,51,90⟩, ⟨7,25,109,52,89⟩, ⟨8,27,106,53,88⟩, ⟨9,24,108,54,87⟩,
      ⟨10,28,103,55,86⟩, ⟨11,23,107,56,85⟩, ⟨12,29,100,57,84⟩, ⟨13,30,99,59,83⟩,
      ⟨14,31,97,60,82⟩, ⟨15,22,105,61,81⟩, ⟨16,32,94,62,80⟩, ⟨17,21,104,63,79⟩,
      ⟨18,33,91,64,78⟩, ⟨19,34,92,68,77⟩, ⟨20,35,93,72,76⟩, ⟨36,46,58,65,75⟩,
      ⟨37,47,101,74,111⟩, ⟨38,45,102,73,112⟩, ⟨39,48,50,66,71⟩, ⟨40,49,95,70,114⟩,
      ⟨41,43,98,69,113⟩, ⟨42,44,96,67,115⟩],116,117⟩
  | 5, 23 => ⟨[⟨5,27,114,53,93⟩, ⟨7,26,113,54,92⟩, ⟨8,28,110,55,91⟩, ⟨9,25,112,56,90⟩,
      ⟨10,29,107,57,89⟩, ⟨11,24,111,58,88⟩, ⟨12,30,104,59,87⟩, ⟨13,31,102,60,86⟩,
      ⟨14,23,109,61,85⟩, ⟨15,32,99,62,84⟩, ⟨16,22,108,63,83⟩, ⟨17,33,96,64,82⟩,
      ⟨18,34,94,65,81⟩, ⟨19,21,106,66,80⟩, ⟨20,35,95,71,79⟩, ⟨36,38,76,72,78⟩,
      ⟨37,50,105,77,115⟩, ⟨39,49,103,75,116⟩, ⟨40,51,52,69,74⟩, ⟨41,48,101,73,117⟩,
      ⟨42,46,100,70,118⟩, ⟨43,45,47,67,68⟩, ⟨44,97,98,119,120⟩],121,122⟩
  | 5, 24 => ⟨[⟨5,28,119,55,97⟩, ⟨7,27,118,56,96⟩, ⟨8,29,115,57,95⟩, ⟨9,26,117,58,94⟩,
      ⟨10,30,112,59,93⟩, ⟨11,25,116,60,92⟩, ⟨12,31,109,61,91⟩, ⟨13,32,107,62,90⟩,
      ⟨14,24,114,63,89⟩, ⟨15,33,104,64,88⟩, ⟨16,23,113,65,87⟩, ⟨17,34,101,66,86⟩,
      ⟨18,35,99,67,85⟩, ⟨19,22,111,68,84⟩, ⟨20,36,98,71,83⟩, ⟨21,37,100,76,82⟩,
      ⟨38,39,74,70,81⟩, ⟨40,50,110,80,120⟩, ⟨41,51,108,79,121⟩, ⟨42,52,53,69,78⟩,
      ⟨43,54,102,77,122⟩, ⟨44,48,106,75,123⟩, ⟨45,47,105,73,124⟩, ⟨46,49,103,72,126⟩],125,127⟩
  | 5, 25 => ⟨[⟨5,29,124,57,101⟩, ⟨7,28,123,58,100⟩, ⟨8,30,120,59,99⟩, ⟨9,27,122,60,98⟩,
      ⟨10,31,117,61,97⟩, ⟨11,26,121,62,96⟩, ⟨12,32,114,63,95⟩, ⟨13,33,112,64,94⟩,
      ⟨14,25,119,65,93⟩, ⟨15,34,109,66,92⟩, ⟨16,24,118,67,91⟩, ⟨17,35,106,68,90⟩,
      ⟨18,36,104,69,89⟩, ⟨19,23,116,70,88⟩, ⟨20,37,102,72,87⟩, ⟨21,38,103,76,86⟩,
      ⟨22,39,105,81,85⟩, ⟨40,46,71,73,84⟩, ⟨41,52,115,83,125⟩, ⟨42,53,113,82,126⟩,
      ⟨43,54,110,80,127⟩, ⟨44,55,108,79,128⟩, ⟨45,51,56,74,78⟩, ⟨47,48,111,77,129⟩,
      ⟨49,50,107,75,131⟩],130,132⟩
  | 5, 26 => ⟨[⟨5,30,129,59,105⟩, ⟨7,29,128,60,104⟩, ⟨8,31,125,61,103⟩, ⟨9,28,127,62,102⟩,
      ⟨10,32,122,63,101⟩, ⟨11,27,126,64,100⟩, ⟨12,33,119,65,99⟩, ⟨13,34,117,66,98⟩,
      ⟨14,35,116,68,97⟩, ⟨15,26,124,69,96⟩, ⟨16,36,113,70,95⟩, ⟨17,25,123,71,94⟩,
      ⟨18,37,110,72,93⟩, ⟨19,38,108,73,92⟩, ⟨20,24,121,74,91⟩, ⟨21,39,106,76,90⟩,
      ⟨22,40,107,80,89⟩, ⟨23,41,109,85,88⟩, ⟨42,53,67,75,87⟩, ⟨43,54,120,86,131⟩,
      ⟨44,52,118,84,130⟩, ⟨45,55,115,83,132⟩, ⟨46,56,57,77,82⟩, ⟨47,58,111,81,135⟩,
      ⟨48,50,114,79,133⟩, ⟨49,51,112,78,134⟩],136,137⟩
  | 5, 27 => ⟨[⟨5,31,133,61,108⟩, ⟨7,30,132,62,107⟩, ⟨8,32,129,63,106⟩, ⟨9,29,131,64,105⟩,
      ⟨10,33,126,65,104⟩, ⟨11,28,130,66,103⟩, ⟨12,34,123,67,102⟩, ⟨13,35,121,68,101⟩,
      ⟨14,27,128,69,100⟩, ⟨15,36,118,70,99⟩, ⟨16,26,127,71,98⟩, ⟨17,37,115,72,97⟩,
      ⟨18,38,113,73,96⟩, ⟨19,25,125,74,95⟩, ⟨20,39,110,75,94⟩, ⟨21,24,124,76,93⟩,
      ⟨22,40,109,79,92⟩, ⟨23,41,111,84,91⟩, ⟨42,43,88,83,90⟩, ⟨44,57,122,89,134⟩,
      ⟨45,58,119,87,135⟩, ⟨46,56,120,86,136⟩, ⟨47,55,60,77,85⟩, ⟨48,53,59,78,82⟩,
      ⟨49,52,117,81,137⟩, ⟨50,54,114,80,138⟩, ⟨51,112,116,139,140⟩],141,142⟩
  | 5, 28 => ⟨[⟨5,34,140,64,115⟩, ⟨7,33,139,65,114⟩, ⟨8,35,136,66,113⟩, ⟨9,32,138,67,112⟩,
      ⟨10,36,133,68,111⟩, ⟨11,31,137,69,110⟩, ⟨12,37,130,70,109⟩, ⟨13,38,128,71,108⟩,
      ⟨14,30,135,72,107⟩, ⟨15,39,125,73,106⟩, ⟨16,29,134,74,105⟩, ⟨17,40,122,75,104⟩,
      ⟨18,41,120,76,103⟩, ⟨19,28,132,77,102⟩, ⟨20,42,117,78,101⟩, ⟨21,27,131,79,100⟩,
      ⟨22,43,116,82,99⟩, ⟨23,26,129,80,98⟩, ⟨24,44,118,89,97⟩, ⟨25,45,119,93,96⟩,
      ⟨46,47,85,83,95⟩, ⟨48,60,127,94,141⟩, ⟨49,59,126,92,142⟩, ⟨50,61,123,91,143⟩,
      ⟨51,57,63,81,90⟩, ⟨52,56,124,88,144⟩, ⟨53,58,62,86,87⟩, ⟨54,55,121,84,146⟩],145,147⟩
  | 5, 29 => ⟨[⟨5,35,145,66,119⟩, ⟨7,34,144,67,118⟩, ⟨8,36,141,68,117⟩, ⟨9,33,143,69,116⟩,
      ⟨10,37,138,70,115⟩, ⟨11,32,142,71,114⟩, ⟨12,38,135,72,113⟩, ⟨13,39,133,73,112⟩,
      ⟨14,31,140,74,111⟩, ⟨15,40,130,75,110⟩, ⟨16,30,139,76,109⟩, ⟨17,41,127,77,108⟩,
      ⟨18,42,125,78,107⟩, ⟨19,29,137,79,106⟩, ⟨20,43,122,80,105⟩, ⟨21,44,121,82,104⟩,
      ⟨22,28,136,83,103⟩, ⟨23,45,120,86,102⟩, ⟨24,27,134,84,101⟩, ⟨25,46,123,94,100⟩,
      ⟨26,47,124,98,99⟩, ⟨48,53,81,85,97⟩, ⟨49,61,132,96,146⟩, ⟨50,62,131,95,148⟩,
      ⟨51,60,129,93,147⟩, ⟨52,63,64,87,92⟩, ⟨54,58,128,91,149⟩, ⟨55,59,65,89,90⟩,
      ⟨56,57,126,88,151⟩],150,152⟩
  | 5, 30 => ⟨[⟨5,53,142,97,103⟩, ⟨7,59,135,83,118⟩, ⟨8,22,147,72,105⟩, ⟨9,21,141,71,100⟩,
      ⟨10,14,146,69,101⟩, ⟨11,36,145,86,106⟩, ⟨12,34,148,73,121⟩, ⟨13,33,144,92,98⟩,
      ⟨15,66,132,104,109⟩, ⟨16,17,134,68,99⟩, ⟨18,52,140,94,116⟩, ⟨19,51,127,87,110⟩,
      ⟨20,65,138,111,112⟩, ⟨23,27,125,82,93⟩, ⟨24,30,129,75,108⟩, ⟨25,61,139,74,151⟩,
      ⟨26,43,137,89,117⟩, ⟨28,54,126,85,123⟩, ⟨29,49,130,88,120⟩, ⟨31,35,150,102,114⟩,
      ⟨32,45,143,107,113⟩, ⟨37,63,131,77,154⟩, ⟨38,46,133,95,122⟩, ⟨39,57,149,90,155⟩,
      ⟨40,50,76,70,96⟩, ⟨41,67,128,84,152⟩, ⟨42,56,136,81,153⟩, ⟨44,55,58,78,79⟩,
      ⟨47,60,64,80,91⟩, ⟨48,62,124,115,119⟩],156,157⟩
  | 5, 31 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩, ⟨16,69,103,84,104⟩, ⟨17,63,105,79,106⟩,
      ⟨18,66,107,83,108⟩, ⟨19,67,109,85,110⟩, ⟨20,72,111,91,112⟩, ⟨21,60,113,80,114⟩,
      ⟨22,55,115,76,116⟩, ⟨23,73,117,95,118⟩, ⟨24,52,119,75,120⟩, ⟨25,53,121,77,122⟩,
      ⟨26,65,123,90,124⟩, ⟨27,48,125,74,126⟩, ⟨28,54,127,81,128⟩, ⟨29,70,129,98,130⟩,
      ⟨30,49,131,78,132⟩, ⟨31,64,133,94,134⟩, ⟨32,71,135,102,136⟩, ⟨33,61,137,93,138⟩,
      ⟨34,68,139,101,140⟩, ⟨35,62,141,96,142⟩, ⟨36,51,143,86,144⟩, ⟨37,56,145,92,146⟩,
      ⟨38,45,147,82,148⟩, ⟨39,50,149,88,150⟩, ⟨40,58,151,97,152⟩, ⟨41,59,153,99,154⟩,
      ⟨42,46,155,87,156⟩, ⟨43,47,157,89,158⟩, ⟨44,57,159,100,160⟩],161,162⟩
  | 5, 34 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩, ⟨16,58,112,73,113⟩, ⟨17,66,114,82,115⟩,
      ⟨18,90,116,107,117⟩, ⟨19,86,118,104,119⟩, ⟨20,65,120,84,121⟩, ⟨21,69,122,89,123⟩,
      ⟨22,62,124,83,125⟩, ⟨23,70,126,92,127⟩, ⟨24,64,128,87,129⟩, ⟨25,56,130,80,131⟩,
      ⟨26,54,132,79,133⟩, ⟨27,74,134,100,135⟩, ⟨28,75,136,102,137⟩, ⟨29,67,138,95,139⟩,
      ⟨30,68,140,97,141⟩, ⟨31,78,142,108,143⟩, ⟨32,50,144,81,145⟩, ⟨33,71,146,103,147⟩,
      ⟨34,76,148,109,149⟩, ⟨35,77,150,111,151⟩, ⟨36,53,152,88,153⟩, ⟨37,49,154,85,155⟩,
      ⟨38,61,156,98,157⟩, ⟨39,72,158,110,159⟩, ⟨40,57,160,96,161⟩, ⟨41,51,162,91,163⟩,
      ⟨42,52,164,93,165⟩, ⟨43,59,166,101,167⟩, ⟨44,63,168,106,169⟩, ⟨45,55,170,99,171⟩,
      ⟨46,60,172,105,173⟩, ⟨47,48,174,94,175⟩],176,177⟩
  | 5, 38 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩, ⟨16,79,124,94,125⟩, ⟨17,98,126,114,127⟩,
      ⟨18,75,128,92,129⟩, ⟨19,54,130,72,131⟩, ⟨20,103,132,122,133⟩, ⟨21,73,134,93,135⟩,
      ⟨22,70,136,91,137⟩, ⟨23,88,138,110,139⟩, ⟨24,78,140,101,141⟩, ⟨25,52,142,76,143⟩,
      ⟨26,60,144,85,145⟩, ⟨27,80,146,106,147⟩, ⟨28,63,148,90,149⟩, ⟨29,74,150,102,151⟩,
      ⟨30,53,152,82,153⟩, ⟨31,89,154,119,155⟩, ⟨32,64,156,95,157⟩, ⟨33,77,158,109,159⟩,
      ⟨34,84,160,117,161⟩, ⟨35,86,162,120,163⟩, ⟨36,61,164,96,165⟩, ⟨37,87,166,123,167⟩,
      ⟨38,81,168,118,169⟩, ⟨39,83,170,121,171⟩, ⟨40,58,172,97,173⟩, ⟨41,71,174,111,175⟩,
      ⟨42,67,176,108,177⟩, ⟨43,65,178,107,179⟩, ⟨44,56,180,99,181⟩, ⟨45,69,182,113,183⟩,
      ⟨46,55,184,100,185⟩, ⟨47,59,186,105,187⟩, ⟨48,57,188,104,189⟩, ⟨49,68,190,116,191⟩,
      ⟨50,66,192,115,193⟩, ⟨51,62,194,112,195⟩],196,197⟩
  | 5, 42 => ⟨[⟨5,8,13,11,15⟩, ⟨7,9,10,12,14⟩, ⟨16,116,136,131,137⟩, ⟨17,117,138,133,139⟩,
      ⟨18,102,140,119,141⟩, ⟨19,59,142,77,143⟩, ⟨20,64,144,83,145⟩, ⟨21,66,146,86,147⟩,
      ⟨22,67,148,88,149⟩, ⟨23,85,150,107,151⟩, ⟨24,78,152,101,153⟩, ⟨25,71,154,95,155⟩,
      ⟨26,100,156,125,157⟩, ⟨27,96,158,122,159⟩, ⟨28,76,160,103,161⟩, ⟨29,92,162,120,163⟩,
      ⟨30,70,164,99,165⟩, ⟨31,82,166,112,167⟩, ⟨32,87,168,118,169⟩, ⟨33,61,170,93,171⟩,
      ⟨34,72,172,105,173⟩, ⟨35,60,174,94,175⟩, ⟨36,89,176,124,177⟩, ⟨37,98,178,134,179⟩,
      ⟨38,91,180,128,181⟩, ⟨39,97,182,135,183⟩, ⟨40,65,184,104,185⟩, ⟨41,68,186,108,187⟩,
      ⟨42,73,188,114,189⟩, ⟨43,90,190,132,191⟩, ⟨44,80,192,123,193⟩, ⟨45,62,194,106,195⟩,
      ⟨46,84,196,129,197⟩, ⟨47,69,198,115,199⟩, ⟨48,74,200,121,201⟩, ⟨49,79,202,127,203⟩,
      ⟨50,81,204,130,205⟩, ⟨51,63,206,113,207⟩, ⟨52,75,208,126,209⟩, ⟨53,57,210,109,211⟩,
      ⟨54,58,212,111,213⟩, ⟨55,56,214,110,215⟩],216,217⟩
  | 6, 0 => ⟨[],6,8⟩
  | 6, 1 => ⟨[⟨6,8,9,10,13⟩],11,12⟩
  | 6, 2 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩],17,18⟩
  | 6, 3 => ⟨[⟨6,8,18,13,19⟩, ⟨9,12,17,16,22⟩, ⟨10,11,14,15,20⟩],21,23⟩
  | 6, 4 => ⟨[⟨6,12,16,15,19⟩, ⟨8,14,22,17,27⟩, ⟨9,11,23,18,25⟩, ⟨10,13,21,20,24⟩],26,28⟩
  | 6, 5 => ⟨[⟨6,8,27,19,22⟩, ⟨9,17,25,21,30⟩, ⟨10,11,26,18,29⟩, ⟨12,14,28,23,31⟩,
      ⟨13,15,16,20,24⟩],32,33⟩
  | 6, 6 => ⟨[⟨6,9,30,21,24⟩, ⟨8,19,33,25,35⟩, ⟨10,11,28,22,27⟩, ⟨12,17,31,26,34⟩,
      ⟨13,14,16,20,23⟩, ⟨15,18,32,29,36⟩],37,38⟩
  | 6, 7 => ⟨[⟨6,13,34,26,27⟩, ⟨8,19,36,23,40⟩, ⟨9,18,38,32,33⟩, ⟨10,12,31,24,29⟩,
      ⟨11,16,20,22,25⟩, ⟨14,21,37,30,42⟩, ⟨15,17,35,28,39⟩],41,43⟩
  | 6, 8 => ⟨[⟨6,11,38,24,31⟩, ⟨8,9,40,27,30⟩, ⟨10,14,33,28,29⟩, ⟨12,23,42,32,45⟩,
      ⟨13,17,43,36,37⟩, ⟨15,19,39,26,47⟩, ⟨16,21,41,34,44⟩, ⟨18,20,22,25,35⟩],46,48⟩
  | 6, 9 => ⟨[⟨6,11,45,26,36⟩, ⟨8,19,43,33,37⟩, ⟨9,12,46,27,40⟩, ⟨10,13,44,29,38⟩,
      ⟨14,18,47,28,51⟩, ⟨15,21,25,30,31⟩, ⟨16,22,42,39,41⟩, ⟨17,34,48,49,50⟩,
      ⟨20,23,24,32,35⟩],52,53⟩
  | 6, 10 => ⟨[⟨6,12,52,28,42⟩, ⟨8,20,49,33,44⟩, ⟨9,13,50,34,38⟩, ⟨10,11,48,29,40⟩,
      ⟨14,26,53,39,54⟩, ⟨15,24,47,30,56⟩, ⟨16,19,51,31,55⟩, ⟨17,21,46,41,43⟩,
      ⟨18,23,27,32,36⟩, ⟨22,25,35,37,45⟩],57,58⟩
  | 6, 11 => ⟨[⟨6,23,52,39,42⟩, ⟨8,14,58,33,47⟩, ⟨9,13,51,30,43⟩, ⟨10,17,54,40,41⟩,
      ⟨11,12,55,34,44⟩, ⟨15,21,36,35,37⟩, ⟨16,25,56,38,59⟩, ⟨18,26,50,46,48⟩,
      ⟨19,20,53,32,60⟩, ⟨22,28,57,45,62⟩, ⟨24,27,29,31,49⟩],61,63⟩
  | 6, 12 => ⟨[⟨6,22,62,40,50⟩, ⟨8,18,54,39,41⟩, ⟨9,16,60,42,43⟩, ⟨10,17,58,38,47⟩,
      ⟨11,19,56,35,51⟩, ⟨12,30,36,32,46⟩, ⟨13,28,63,37,67⟩, ⟨14,25,59,45,53⟩,
      ⟨15,31,55,49,52⟩, ⟨20,21,26,33,34⟩, ⟨23,24,61,44,64⟩, ⟨27,29,57,48,65⟩],66,68⟩
  | 6, 13 => ⟨[⟨6,30,68,48,56⟩, ⟨8,21,67,39,57⟩, ⟨9,17,60,42,44⟩, ⟨10,15,58,40,43⟩,
      ⟨11,31,65,53,54⟩, ⟨12,29,63,49,55⟩, ⟨13,35,62,41,69⟩, ⟨14,26,33,36,37⟩,
      ⟨16,19,66,50,51⟩, ⟨18,22,59,47,52⟩, ⟨20,24,64,38,70⟩, ⟨23,32,61,45,71⟩,
      ⟨25,27,28,34,46⟩],72,73⟩
  | 6, 14 => ⟨[⟨6,23,71,42,58⟩, ⟨8,20,70,48,50⟩, ⟨9,36,73,56,62⟩, ⟨10,28,68,51,55⟩,
      ⟨11,34,64,52,57⟩, ⟨12,31,33,37,39⟩, ⟨13,16,60,40,49⟩, ⟨14,25,67,47,59⟩,
      ⟨15,21,63,45,54⟩, ⟨17,19,66,41,61⟩, ⟨18,29,72,44,75⟩, ⟨22,30,65,43,74⟩,
      ⟨24,32,35,38,53⟩, ⟨26,27,69,46,76⟩],77,78⟩
  | 6, 15 => ⟨[⟨6,21,77,50,54⟩, ⟨8,23,76,51,56⟩, ⟨9,24,71,44,60⟩, ⟨10,36,67,48,65⟩,
      ⟨11,30,68,46,63⟩, ⟨12,20,75,45,62⟩, ⟨13,37,72,42,80⟩, ⟨14,34,73,55,66⟩,
      ⟨15,17,74,47,59⟩, ⟨16,18,61,43,52⟩, ⟨19,27,69,57,58⟩, ⟨22,26,33,40,41⟩,
      ⟨25,32,78,53,82⟩, ⟨28,29,31,39,49⟩, ⟨35,38,70,64,79⟩],81,83⟩
  | 6, 16 => ⟨[⟨6,20,78,48,56⟩, ⟨8,32,70,42,68⟩, ⟨9,34,77,54,66⟩, ⟨10,16,74,47,53⟩,
      ⟨11,12,79,43,59⟩, ⟨13,30,69,55,57⟩, ⟨14,19,73,46,60⟩, ⟨15,23,76,51,63⟩,
      ⟨17,24,82,40,83⟩, ⟨18,38,81,50,87⟩, ⟨21,29,72,58,64⟩, ⟨22,27,80,44,85⟩,
      ⟨25,45,75,61,84⟩, ⟨26,31,36,41,52⟩, ⟨28,33,71,65,67⟩, ⟨35,37,39,49,62⟩],86,88⟩
  | 6, 17 => ⟨[⟨6,18,84,46,62⟩, ⟨8,29,85,54,68⟩, ⟨9,20,88,47,70⟩, ⟨10,12,81,44,59⟩,
      ⟨11,21,77,53,56⟩, ⟨13,14,80,52,55⟩, ⟨15,60,79,64,90⟩, ⟨16,37,76,58,71⟩,
      ⟨17,24,82,51,72⟩, ⟨19,28,87,61,73⟩, ⟨22,32,41,45,50⟩, ⟨23,30,78,65,66⟩,
      ⟨25,40,83,57,91⟩, ⟨26,31,35,43,49⟩, ⟨27,34,75,67,69⟩, ⟨33,36,42,48,63⟩,
      ⟨38,39,86,74,89⟩],92,93⟩
  | 6, 18 => ⟨[⟨6,34,83,48,75⟩, ⟨8,17,86,50,61⟩, ⟨9,41,77,56,71⟩, ⟨10,30,80,52,68⟩,
      ⟨11,39,78,58,70⟩, ⟨12,33,90,66,69⟩, ⟨13,38,81,65,67⟩, ⟨14,35,87,44,92⟩,
      ⟨15,26,82,60,63⟩, ⟨16,28,85,55,74⟩, ⟨18,42,84,49,95⟩, ⟨19,20,88,54,73⟩,
      ⟨21,29,76,62,64⟩, ⟨22,32,91,51,94⟩, ⟨23,31,37,45,46⟩, ⟨24,27,89,47,93⟩,
      ⟨25,43,57,53,72⟩, ⟨36,40,79,59,96⟩],97,98⟩
  | 6, 19 => ⟨[⟨6,25,80,52,59⟩, ⟨8,36,85,50,79⟩, ⟨9,17,89,57,58⟩, ⟨10,37,96,68,75⟩,
      ⟨11,20,94,61,64⟩, ⟨12,22,84,48,70⟩, ⟨13,27,92,54,78⟩, ⟨14,31,81,49,77⟩,
      ⟨15,16,86,51,66⟩, ⟨18,30,82,63,67⟩, ⟨19,35,91,69,76⟩, ⟨21,39,87,73,74⟩,
      ⟨23,45,90,60,98⟩, ⟨24,38,56,46,72⟩, ⟨26,83,93,100,102⟩, ⟨28,40,44,47,65⟩,
      ⟨29,33,88,53,97⟩, ⟨32,42,43,55,62⟩, ⟨34,41,95,71,99⟩],101,103⟩
  | 6, 20 => ⟨[⟨6,25,100,61,70⟩, ⟨8,24,96,60,68⟩, ⟨9,13,93,57,58⟩, ⟨10,31,94,62,73⟩,
      ⟨11,21,98,59,71⟩, ⟨12,28,89,55,74⟩, ⟨14,44,86,64,80⟩, ⟨15,29,101,66,79⟩,
      ⟨16,36,99,48,103⟩, ⟨17,18,91,51,75⟩, ⟨19,54,92,63,102⟩, ⟨20,35,88,65,78⟩,
      ⟨22,27,87,67,69⟩, ⟨23,37,97,52,105⟩, ⟨26,47,85,77,81⟩, ⟨30,34,90,50,104⟩,
      ⟨32,38,95,82,83⟩, ⟨33,46,84,56,107⟩, ⟨39,40,42,49,72⟩, ⟨41,43,45,53,76⟩],106,108⟩
  | 6, 21 => ⟨[⟨6,27,99,51,81⟩, ⟨8,93,97,87,111⟩, ⟨9,33,98,55,85⟩, ⟨10,39,102,69,82⟩,
      ⟨11,15,95,59,62⟩, ⟨12,29,101,66,76⟩, ⟨13,35,100,73,75⟩, ⟨14,42,104,74,86⟩,
      ⟨16,19,106,52,89⟩, ⟨17,25,91,63,70⟩, ⟨18,38,107,54,109⟩, ⟨20,44,71,58,77⟩,
      ⟨21,37,94,72,80⟩, ⟨22,34,90,67,79⟩, ⟨23,31,92,68,78⟩, ⟨24,43,105,84,88⟩,
      ⟨26,47,96,61,108⟩, ⟨28,36,103,57,110⟩, ⟨30,40,50,56,64⟩, ⟨32,41,45,53,65⟩,
      ⟨46,48,49,60,83⟩],112,113⟩
  | 6, 22 => ⟨[⟨6,50,100,72,84⟩, ⟨8,28,106,68,74⟩, ⟨9,42,110,80,81⟩, ⟨10,107,111,113,115⟩,
      ⟨11,21,109,70,71⟩, ⟨12,46,94,59,93⟩, ⟨13,33,105,66,85⟩, ⟨14,29,103,67,79⟩,
      ⟨15,30,98,57,86⟩, ⟨16,25,104,54,91⟩, ⟨17,18,108,65,78⟩, ⟨19,41,96,64,92⟩,
      ⟨20,37,95,75,77⟩, ⟨22,26,97,62,83⟩, ⟨23,51,69,56,87⟩, ⟨24,44,47,55,60⟩,
      ⟨27,48,49,61,63⟩, ⟨31,32,99,73,89⟩, ⟨34,38,39,53,58⟩, ⟨35,36,101,82,90⟩,
      ⟨40,52,112,88,116⟩, ⟨43,45,102,76,114⟩],117,118⟩
  | 6, 23 => ⟨[⟨6,13,105,61,63⟩, ⟨8,46,114,79,89⟩, ⟨9,42,99,68,82⟩, ⟨10,40,104,74,80⟩,
      ⟨11,24,113,70,78⟩, ⟨12,36,116,71,93⟩, ⟨14,49,100,72,91⟩, ⟨15,29,110,73,81⟩,
      ⟨16,25,112,65,88⟩, ⟨17,31,103,57,94⟩, ⟨18,45,115,56,122⟩, ⟨19,51,107,59,118⟩,
      ⟨20,43,98,77,84⟩, ⟨21,34,106,66,95⟩, ⟨22,50,101,83,90⟩, ⟨23,26,87,67,69⟩,
      ⟨27,38,48,55,58⟩, ⟨28,52,102,86,96⟩, ⟨30,54,111,75,120⟩, ⟨32,53,108,76,117⟩,
      ⟨33,44,47,60,64⟩, ⟨35,37,109,62,119⟩, ⟨39,41,97,85,92⟩],121,123⟩
  | 6, 24 => ⟨[⟨6,105,117,101,127⟩, ⟨8,17,121,69,77⟩, ⟨9,29,120,76,82⟩, ⟨10,40,113,71,92⟩,
      ⟨11,14,112,65,72⟩, ⟨12,42,107,75,86⟩, ⟨13,35,118,67,99⟩, ⟨15,41,119,78,97⟩,
      ⟨16,51,114,85,96⟩, ⟨18,36,108,68,94⟩, ⟨19,27,115,66,95⟩, ⟨20,28,104,73,79⟩,
      ⟨21,23,116,62,98⟩, ⟨22,39,103,81,83⟩, ⟨24,49,56,59,70⟩, ⟨25,46,109,89,91⟩,
      ⟨26,45,47,58,60⟩, ⟨30,31,106,80,87⟩, ⟨32,34,122,63,125⟩, ⟨33,44,64,57,84⟩,
      ⟨37,43,55,61,74⟩, ⟨38,50,102,90,100⟩, ⟨48,54,110,88,124⟩, ⟨52,53,111,93,123⟩],126,128⟩
  | 6, 25 => ⟨[⟨6,23,120,58,91⟩, ⟨8,19,106,57,76⟩, ⟨9,35,105,66,83⟩, ⟨10,11,99,59,61⟩,
      ⟨12,29,116,65,92⟩, ⟨13,33,101,73,74⟩, ⟨14,21,118,63,90⟩, ⟨15,36,115,71,95⟩,
      ⟨16,39,97,75,77⟩, ⟨17,25,102,64,80⟩, ⟨18,26,110,70,84⟩, ⟨20,38,98,67,89⟩,
      ⟨22,37,100,72,87⟩, ⟨24,46,114,88,96⟩, ⟨27,28,104,78,81⟩, ⟨30,108,117,125,130⟩,
      ⟨31,109,111,124,127⟩, ⟨32,45,107,56,128⟩, ⟨34,54,119,85,122⟩, ⟨40,44,55,60,79⟩,
      ⟨41,47,103,62,129⟩, ⟨42,43,69,68,86⟩, ⟨48,50,121,93,126⟩, ⟨49,52,112,82,131⟩,
      ⟨51,53,113,94,123⟩],132,133⟩
  | 6, 26 => ⟨[⟨6,42,128,69,107⟩, ⟨8,9,118,67,68⟩, ⟨10,21,122,76,77⟩, ⟨11,47,117,86,89⟩,
      ⟨12,35,126,73,100⟩, ⟨13,16,120,66,83⟩, ⟨14,37,119,64,106⟩, ⟨15,19,116,70,80⟩,
      ⟨17,50,112,71,108⟩, ⟨18,48,130,61,135⟩, ⟨20,40,115,74,101⟩, ⟨22,31,127,84,96⟩,
      ⟨23,54,113,87,103⟩, ⟨24,53,121,62,136⟩, ⟨25,33,125,88,95⟩, ⟨26,60,111,93,104⟩,
      ⟨27,51,109,85,102⟩, ⟨28,30,131,91,98⟩, ⟨29,41,129,65,134⟩, ⟨32,44,110,92,94⟩,
      ⟨34,52,124,78,132⟩, ⟨36,79,123,105,133⟩, ⟨38,57,59,72,82⟩, ⟨39,43,114,97,99⟩,
      ⟨45,55,56,75,81⟩, ⟨46,49,58,63,90⟩],137,138⟩
  | 6, 27 => ⟨[⟨6,46,119,81,90⟩, ⟨8,42,129,73,106⟩, ⟨9,62,134,63,142⟩, ⟨10,39,130,84,95⟩,
      ⟨11,22,114,64,83⟩, ⟨12,37,113,71,91⟩, ⟨13,56,132,99,102⟩, ⟨14,16,116,68,78⟩,
      ⟨15,20,117,65,87⟩, ⟨17,26,122,72,93⟩, ⟨18,48,127,92,101⟩, ⟨19,44,128,88,103⟩,
      ⟨21,60,115,85,111⟩, ⟨23,29,124,66,110⟩, ⟨24,25,136,80,105⟩, ⟨27,47,123,89,108⟩,
      ⟨28,45,133,97,109⟩, ⟨30,33,131,82,112⟩, ⟨31,51,125,69,138⟩, ⟨32,58,126,77,139⟩,
      ⟨34,50,61,70,75⟩, ⟨35,38,121,96,98⟩, ⟨36,53,118,100,107⟩, ⟨40,59,120,79,140⟩,
      ⟨41,55,57,67,86⟩, ⟨43,49,76,74,94⟩, ⟨52,54,135,104,137⟩],141,143⟩
  | 6, 28 => ⟨[⟨6,46,135,92,95⟩, ⟨8,39,124,80,91⟩, ⟨9,16,121,71,75⟩, ⟨10,29,132,82,89⟩,
      ⟨11,53,120,69,115⟩, ⟨12,13,136,65,96⟩, ⟨14,51,137,99,103⟩, ⟨15,19,125,73,86⟩,
      ⟨17,28,127,84,88⟩, ⟨18,43,117,85,93⟩, ⟨20,24,133,83,94⟩, ⟨21,130,140,144,147⟩,
      ⟨22,64,128,102,112⟩, ⟨23,40,118,67,114⟩, ⟨25,47,139,104,107⟩, ⟨26,60,119,97,108⟩,
      ⟨27,55,129,98,113⟩, ⟨30,54,63,68,79⟩, ⟨31,33,72,66,70⟩, ⟨32,61,126,77,142⟩,
      ⟨34,42,141,101,116⟩, ⟨35,58,59,74,78⟩, ⟨36,49,134,109,110⟩, ⟨37,62,131,87,143⟩,
      ⟨38,50,123,100,111⟩, ⟨41,48,122,105,106⟩, ⟨44,56,57,76,81⟩, ⟨45,52,138,90,145⟩],146,148⟩
  | 6, 29 => ⟨[⟨6,49,135,85,105⟩, ⟨8,11,114,66,67⟩, ⟨9,61,119,78,111⟩, ⟨10,63,130,93,110⟩,
      ⟨12,26,115,71,82⟩, ⟨13,32,124,70,99⟩, ⟨14,30,131,74,101⟩, ⟨15,56,129,96,104⟩,
      ⟨16,43,138,97,100⟩, ⟨17,58,128,95,108⟩, ⟨18,22,121,80,81⟩, ⟨19,20,140,89,90⟩,
      ⟨21,44,113,87,91⟩, ⟨23,38,139,98,102⟩, ⟨24,62,134,75,145⟩, ⟨25,35,118,72,106⟩,
      ⟨27,28,125,86,94⟩, ⟨29,41,116,83,103⟩, ⟨31,33,112,69,107⟩, ⟨34,45,133,68,144⟩,
      ⟨36,126,136,148,150⟩, ⟨37,48,123,65,143⟩, ⟨39,60,132,84,147⟩, ⟨40,42,137,77,142⟩,
      ⟨46,51,55,64,88⟩, ⟨47,50,52,73,76⟩, ⟨53,117,127,146,151⟩, ⟨54,57,122,92,141⟩,
      ⟨59,79,120,109,149⟩],152,153⟩
  | 6, 30 => ⟨[⟨6,24,143,83,90⟩, ⟨8,56,127,88,103⟩, ⟨9,35,152,76,120⟩, ⟨10,129,136,119,156⟩,
      ⟨11,58,140,97,112⟩, ⟨12,54,147,100,113⟩, ⟨13,28,146,71,116⟩, ⟨14,22,131,72,95⟩,
      ⟨15,30,133,85,93⟩, ⟨16,33,150,73,126⟩, ⟨17,49,134,86,114⟩, ⟨18,66,149,80,153⟩,
      ⟨19,25,151,91,104⟩, ⟨20,27,138,84,101⟩, ⟨21,34,132,77,110⟩, ⟨23,53,137,96,117⟩,
      ⟨26,61,128,106,109⟩, ⟨29,47,144,105,115⟩, ⟨31,50,64,70,75⟩, ⟨32,40,139,89,122⟩,
      ⟨36,55,141,111,121⟩, ⟨37,46,148,107,124⟩, ⟨38,39,130,99,108⟩, ⟨41,65,135,118,123⟩,
      ⟨42,60,67,82,87⟩, ⟨43,92,145,125,155⟩, ⟨44,62,142,94,154⟩, ⟨45,51,57,74,79⟩,
      ⟨48,52,59,78,81⟩, ⟨63,68,69,98,102⟩],157,158⟩
  | 6, 31 => ⟨[⟨6,45,142,73,120⟩, ⟨8,55,140,85,118⟩, ⟨9,31,152,83,109⟩, ⟨10,43,153,79,127⟩,
      ⟨11,64,134,90,119⟩, ⟨12,27,146,84,101⟩, ⟨13,21,149,91,92⟩, ⟨14,25,157,96,100⟩,
      ⟨15,30,138,81,102⟩, ⟨16,18,137,82,89⟩, ⟨17,53,139,104,105⟩, ⟨19,20,154,76,117⟩,
      ⟨22,58,145,99,126⟩, ⟨23,52,136,98,113⟩, ⟨24,40,131,80,115⟩, ⟨26,44,156,103,123⟩,
      ⟨28,39,155,108,114⟩, ⟨29,54,132,86,129⟩, ⟨32,57,151,78,162⟩, ⟨33,67,69,75,94⟩,
      ⟨34,51,66,74,77⟩, ⟨35,36,148,97,122⟩, ⟨37,56,135,112,116⟩, ⟨38,60,133,107,124⟩,
      ⟨41,62,143,87,159⟩, ⟨42,61,150,95,158⟩, ⟨46,65,144,125,130⟩, ⟨47,59,147,93,160⟩,
      ⟨48,49,141,110,128⟩, ⟨50,63,70,72,111⟩, ⟨68,71,88,106,121⟩],161,163⟩
  | 6, 32 => ⟨[⟨6,23,150,77,102⟩, ⟨8,36,159,94,109⟩, ⟨9,60,154,92,131⟩, ⟨10,16,149,84,91⟩,
      ⟨11,72,137,103,117⟩, ⟨12,34,160,76,130⟩, ⟨13,71,147,108,123⟩, ⟨14,64,136,81,133⟩,
      ⟨15,45,143,99,104⟩, ⟨17,44,148,98,111⟩, ⟨18,31,157,86,120⟩, ⟨19,37,156,85,127⟩,
      ⟨20,42,135,97,100⟩, ⟨21,29,155,79,126⟩, ⟨22,49,141,93,119⟩, ⟨24,38,151,101,112⟩,
      ⟨25,66,138,114,115⟩, ⟨26,46,153,96,129⟩, ⟨27,68,145,106,134⟩, ⟨28,63,65,74,82⟩,
      ⟨30,51,83,75,89⟩, ⟨32,50,162,116,128⟩, ⟨33,41,140,90,124⟩, ⟨35,47,161,78,165⟩,
      ⟨39,62,158,95,164⟩, ⟨40,53,146,118,121⟩, ⟨43,58,142,80,163⟩, ⟨48,55,144,122,125⟩,
      ⟨52,54,139,113,132⟩, ⟨56,69,70,88,107⟩, ⟨57,67,73,87,110⟩, ⟨59,61,152,105,167⟩],166,168⟩
  | 6, 33 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩, ⟨17,73,110,89,111⟩, ⟨18,67,112,84,113⟩,
      ⟨19,62,114,80,115⟩, ⟨20,60,116,79,117⟩, ⟨21,76,118,96,119⟩, ⟨22,78,120,99,121⟩,
      ⟨23,63,122,85,123⟩, ⟨24,59,124,82,125⟩, ⟨25,77,126,101,127⟩, ⟨26,69,128,94,129⟩,
      ⟨27,71,130,97,131⟩, ⟨28,75,132,102,133⟩, ⟨29,55,134,83,135⟩, ⟨30,61,136,90,137⟩,
      ⟨31,65,138,95,139⟩, ⟨32,74,140,105,141⟩, ⟨33,49,142,81,143⟩, ⟨34,70,144,103,145⟩,
      ⟨35,52,146,86,147⟩, ⟨36,56,148,91,149⟩, ⟨37,51,150,87,151⟩, ⟨38,72,152,109,153⟩,
      ⟨39,50,154,88,155⟩, ⟨40,53,156,92,157⟩, ⟨41,68,158,108,159⟩, ⟨42,66,160,107,161⟩,
      ⟨43,64,162,106,163⟩, ⟨44,57,164,100,165⟩, ⟨45,54,166,98,167⟩, ⟨46,48,168,93,169⟩,
      ⟨47,58,170,104,171⟩],172,173⟩
  | 6, 36 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩, ⟨17,60,119,76,120⟩, ⟨18,68,121,85,122⟩,
      ⟨19,62,123,80,124⟩, ⟨20,74,125,93,126⟩, ⟨21,63,127,83,128⟩, ⟨22,69,129,90,130⟩,
      ⟨23,70,131,92,132⟩, ⟨24,66,133,89,134⟩, ⟨25,91,135,115,136⟩, ⟨26,81,137,106,138⟩,
      ⟨27,82,139,108,140⟩, ⟨28,71,141,98,142⟩, ⟨29,86,143,114,144⟩, ⟨30,88,145,117,146⟩,
      ⟨31,67,147,97,148⟩, ⟨32,78,149,109,150⟩, ⟨33,55,151,87,152⟩, ⟨34,77,153,110,154⟩,
      ⟨35,79,155,113,156⟩, ⟨37,59,157,95,158⟩, ⟨38,75,159,112,160⟩, ⟨39,73,161,111,162⟩,
      ⟨40,57,163,96,164⟩, ⟨41,54,165,94,166⟩, ⟨42,64,167,105,168⟩, ⟨43,65,169,107,170⟩,
      ⟨44,61,171,104,172⟩, ⟨45,72,173,116,174⟩, ⟨46,58,175,103,176⟩, ⟨47,56,177,102,178⟩,
      ⟨48,52,179,99,180⟩, ⟨49,53,181,101,182⟩, ⟨50,51,183,100,184⟩, ⟨36,84,185,118,187⟩],186,188⟩
  | 6, 40 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩, ⟨17,66,131,82,132⟩, ⟨18,72,133,89,134⟩,
      ⟨19,81,135,99,136⟩, ⟨20,71,137,90,138⟩, ⟨21,83,139,103,140⟩, ⟨22,55,141,76,142⟩,
      ⟨23,74,143,96,144⟩, ⟨25,77,145,101,146⟩, ⟨26,63,147,88,148⟩, ⟨27,91,149,117,150⟩,
      ⟨28,100,151,127,152⟩, ⟨29,67,153,95,154⟩, ⟨30,69,155,98,156⟩, ⟨31,93,157,123,158⟩,
      ⟨32,94,159,125,160⟩, ⟨33,97,161,129,162⟩, ⟨34,87,163,120,164⟩, ⟨35,92,165,126,166⟩,
      ⟨36,86,167,121,168⟩, ⟨37,80,169,116,170⟩, ⟨38,85,171,122,172⟩, ⟨39,64,173,102,174⟩,
      ⟨40,79,175,118,176⟩, ⟨41,84,177,124,178⟩, ⟨42,78,179,119,180⟩, ⟨43,73,181,115,182⟩,
      ⟨44,61,183,104,184⟩, ⟨45,70,185,114,186⟩, ⟨46,68,187,113,188⟩, ⟨47,59,189,105,190⟩,
      ⟨48,65,191,112,192⟩, ⟨49,58,193,106,194⟩, ⟨50,62,195,111,196⟩, ⟨51,60,197,110,198⟩,
      ⟨52,56,199,107,200⟩, ⟨53,57,201,109,202⟩, ⟨54,75,203,128,204⟩, ⟨24,108,205,130,207⟩],206,208⟩
  | 6, 44 => ⟨[⟨6,9,13,12,16⟩, ⟨8,10,11,14,15⟩, ⟨17,78,143,94,144⟩, ⟨18,68,145,85,146⟩,
      ⟨19,63,147,81,148⟩, ⟨20,76,149,95,150⟩, ⟨21,62,151,82,152⟩, ⟨22,84,153,105,154⟩,
      ⟨23,77,155,99,156⟩, ⟨24,113,157,136,158⟩, ⟨25,103,159,127,160⟩, ⟨26,79,161,104,162⟩,
      ⟨27,98,163,124,164⟩, ⟨28,83,165,110,166⟩, ⟨29,86,167,114,168⟩, ⟨30,59,169,88,170⟩,
      ⟨31,102,171,132,172⟩, ⟨32,92,173,123,174⟩, ⟨33,106,175,138,176⟩, ⟨34,107,177,140,178⟩,
      ⟨35,96,179,130,180⟩, ⟨37,101,181,137,182⟩, ⟨38,97,183,134,184⟩, ⟨39,87,185,125,186⟩,
      ⟨40,70,187,109,188⟩, ⟨41,93,189,133,190⟩, ⟨42,100,191,141,192⟩, ⟨43,89,193,131,194⟩,
      ⟨44,73,195,116,196⟩, ⟨45,67,197,111,198⟩, ⟨46,90,199,135,200⟩, ⟨47,80,201,126,202⟩,
      ⟨48,75,203,122,204⟩, ⟨49,91,205,139,206⟩, ⟨50,72,207,121,208⟩, ⟨51,65,209,115,210⟩,
      ⟨52,69,211,120,212⟩, ⟨53,60,213,112,214⟩, ⟨54,66,215,119,216⟩, ⟨55,64,217,118,218⟩,
      ⟨56,74,219,129,220⟩, ⟨57,61,221,117,222⟩, ⟨58,71,223,128,224⟩, ⟨36,108,225,142,227⟩],226,228⟩
  | 7, 0 => ⟨[],8,9⟩
  | 7, 1 => ⟨[⟨8,9,10,13,14⟩],11,12⟩
  | 7, 2 => ⟨[⟨8,11,13,14,18⟩, ⟨9,10,12,15,16⟩],17,19⟩
  | 7, 3 => ⟨[⟨8,11,18,14,23⟩, ⟨9,10,17,16,20⟩, ⟨12,13,15,19,21⟩],22,24⟩
  | 7, 4 => ⟨[⟨8,13,23,20,24⟩, ⟨9,11,21,16,25⟩, ⟨10,12,15,18,19⟩, ⟨14,17,22,26,27⟩],28,29⟩
  | 7, 5 => ⟨[⟨8,16,28,21,31⟩, ⟨9,11,27,23,24⟩, ⟨10,14,26,20,30⟩, ⟨12,13,15,18,22⟩,
      ⟨17,19,25,29,32⟩],33,34⟩
  | 7, 6 => ⟨[⟨8,11,30,22,27⟩, ⟨9,12,32,25,28⟩, ⟨10,18,29,23,34⟩, ⟨13,15,33,26,35⟩,
      ⟨14,17,31,24,38⟩, ⟨16,19,21,20,36⟩],37,39⟩
  | 7, 7 => ⟨[⟨8,10,38,27,29⟩, ⟨9,12,33,26,28⟩, ⟨11,19,37,24,43⟩, ⟨13,16,35,23,41⟩,
      ⟨14,22,36,32,40⟩, ⟨15,20,21,25,31⟩, ⟨17,18,34,30,39⟩],42,44⟩
  | 7, 8 => ⟨[⟨8,20,38,32,34⟩, ⟨9,22,41,25,47⟩, ⟨10,11,35,26,30⟩, ⟨12,18,43,27,46⟩,
      ⟨13,23,42,33,45⟩, ⟨14,19,40,36,37⟩, ⟨15,21,24,29,31⟩, ⟨16,17,39,28,44⟩],48,49⟩
  | 7, 9 => ⟨[⟨8,18,45,32,39⟩, ⟨9,12,44,30,35⟩, ⟨10,19,42,33,38⟩, ⟨11,26,46,34,49⟩,
      ⟨13,20,48,40,41⟩, ⟨14,22,24,29,31⟩, ⟨15,16,47,28,50⟩, ⟨17,21,25,27,36⟩,
      ⟨23,37,43,51,52⟩],53,54⟩
  | 7, 10 => ⟨[⟨8,46,47,45,56⟩, ⟨9,13,52,30,44⟩, ⟨10,14,49,35,38⟩, ⟨11,26,39,33,43⟩,
      ⟨12,16,48,36,40⟩, ⟨15,20,28,29,34⟩, ⟨17,22,50,31,58⟩, ⟨18,24,27,32,37⟩,
      ⟨19,25,53,42,55⟩, ⟨21,23,51,41,54⟩],57,59⟩
  | 7, 11 => ⟨[⟨8,15,57,38,42⟩, ⟨9,22,51,37,45⟩, ⟨10,23,54,43,44⟩, ⟨11,28,56,32,63⟩,
      ⟨12,19,50,33,48⟩, ⟨13,24,53,41,49⟩, ⟨14,20,58,31,61⟩, ⟨16,30,40,39,47⟩,
      ⟨17,26,52,35,60⟩, ⟨18,25,27,34,36⟩, ⟨21,29,55,46,59⟩],62,64⟩
  | 7, 12 => ⟨[⟨8,11,56,37,38⟩, ⟨9,13,55,36,41⟩, ⟨10,18,60,39,49⟩, ⟨12,31,40,35,48⟩,
      ⟨14,16,63,42,51⟩, ⟨15,25,27,33,34⟩, ⟨17,57,58,65,67⟩, ⟨19,20,54,46,47⟩,
      ⟨21,23,59,50,53⟩, ⟨22,24,62,44,64⟩, ⟨26,30,32,43,45⟩, ⟨28,29,61,52,66⟩],68,69⟩
  | 7, 13 => ⟨[⟨8,29,47,36,48⟩, ⟨9,30,49,38,50⟩, ⟨10,25,51,34,52⟩, ⟨11,27,53,37,54⟩,
      ⟨12,24,55,35,56⟩, ⟨13,32,57,44,58⟩, ⟨14,33,59,46,60⟩, ⟨15,31,61,45,62⟩,
      ⟨16,28,63,43,64⟩, ⟨17,26,65,42,66⟩, ⟨18,22,67,39,68⟩, ⟨19,23,69,41,70⟩,
      ⟨20,21,71,40,72⟩],73,74⟩
  | 7, 14 => ⟨[⟨8,32,50,39,51⟩, ⟨9,28,52,36,53⟩, ⟨10,25,54,34,55⟩, ⟨11,30,56,40,57⟩,
      ⟨12,26,58,37,59⟩, ⟨14,35,60,48,61⟩, ⟨15,33,62,47,63⟩, ⟨16,31,64,46,65⟩,
      ⟨17,29,66,45,67⟩, ⟨18,27,68,44,69⟩, ⟨19,23,70,41,71⟩, ⟨20,24,72,43,73⟩,
      ⟨21,22,74,42,75⟩, ⟨13,38,76,49,78⟩],77,79⟩
  | 7, 15 => ⟨[⟨8,27,53,34,54⟩, ⟨9,33,55,41,56⟩, ⟨10,31,57,40,58⟩, ⟨11,29,59,39,60⟩,
      ⟨13,26,61,38,62⟩, ⟨14,37,63,50,64⟩, ⟨15,35,65,49,66⟩, ⟨16,36,67,51,68⟩,
      ⟨17,32,69,48,70⟩, ⟨18,30,71,47,72⟩, ⟨19,28,73,46,74⟩, ⟨20,24,75,43,76⟩,
      ⟨21,25,77,45,78⟩, ⟨22,23,79,44,80⟩, ⟨12,42,81,52,83⟩],82,84⟩
  | 7, 16 => ⟨[⟨8,28,56,35,57⟩, ⟨9,34,58,42,59⟩, ⟨10,27,60,36,61⟩, ⟨11,43,62,53,63⟩,
      ⟨12,30,64,41,65⟩, ⟨13,32,66,44,67⟩, ⟨14,38,68,51,69⟩, ⟨15,40,70,54,71⟩,
      ⟨16,37,72,52,73⟩, ⟨17,39,74,55,75⟩, ⟨18,33,76,50,77⟩, ⟨19,31,78,49,79⟩,
      ⟨20,29,80,48,81⟩, ⟨21,25,82,45,83⟩, ⟨22,26,84,47,85⟩, ⟨23,24,86,46,87⟩],88,89⟩
  | 7, 18 => ⟨[⟨9,30,62,38,63⟩, ⟨10,32,64,41,65⟩, ⟨11,34,66,44,67⟩, ⟨12,35,68,46,69⟩,
      ⟨13,33,70,45,71⟩, ⟨14,47,72,60,73⟩, ⟨15,43,74,57,75⟩, ⟨16,39,76,54,77⟩,
      ⟨17,37,78,53,79⟩, ⟨18,42,80,59,81⟩, ⟨19,40,82,58,83⟩, ⟨20,29,84,48,85⟩,
      ⟨21,36,86,56,87⟩, ⟨22,31,88,52,89⟩, ⟨23,27,90,49,91⟩, ⟨24,28,92,51,93⟩,
      ⟨25,26,94,50,95⟩, ⟨8,55,96,61,98⟩],97,99⟩
  | 7, 19 => ⟨[⟨8,27,65,34,66⟩, ⟨9,37,67,45,68⟩, ⟨10,38,69,47,70⟩, ⟨12,31,71,42,72⟩,
      ⟨13,36,73,48,74⟩, ⟨14,49,75,62,76⟩, ⟨15,43,77,57,78⟩, ⟨16,46,79,61,80⟩,
      ⟨17,40,81,56,82⟩, ⟨18,35,83,52,84⟩, ⟨19,41,85,59,86⟩, ⟨20,44,87,63,88⟩,
      ⟨21,30,89,50,90⟩, ⟨22,39,91,60,92⟩, ⟨23,32,93,54,94⟩, ⟨24,28,95,51,96⟩,
      ⟨25,29,97,53,98⟩, ⟨26,33,99,58,100⟩, ⟨11,55,101,64,103⟩],102,104⟩
  | 7, 20 => ⟨[⟨8,40,68,47,69⟩, ⟨9,31,70,39,71⟩, ⟨10,34,72,43,73⟩, ⟨11,52,74,62,75⟩,
      ⟨12,55,76,66,77⟩, ⟨13,49,78,61,79⟩, ⟨14,51,80,64,81⟩, ⟨15,32,82,46,83⟩,
      ⟨16,30,84,45,85⟩, ⟨17,37,86,53,87⟩, ⟨18,48,88,65,89⟩, ⟨19,41,90,59,91⟩,
      ⟨20,44,92,63,93⟩, ⟨21,38,94,58,95⟩, ⟨22,29,96,50,97⟩, ⟨23,35,98,57,99⟩,
      ⟨24,33,100,56,101⟩, ⟨25,36,102,60,103⟩, ⟨26,42,104,67,105⟩, ⟨27,28,106,54,107⟩],108,109⟩
  | 7, 22 => ⟨[⟨8,41,74,48,75⟩, ⟨9,35,76,43,77⟩, ⟨10,57,78,66,79⟩, ⟨11,36,80,46,81⟩,
      ⟨12,34,82,45,83⟩, ⟨14,55,84,68,85⟩, ⟨15,53,86,67,87⟩, ⟨16,50,88,65,89⟩,
      ⟨17,31,90,47,91⟩, ⟨18,37,92,54,93⟩, ⟨19,42,94,60,95⟩, ⟨20,51,96,70,97⟩,
      ⟨21,52,98,72,99⟩, ⟨22,40,100,61,101⟩, ⟨23,49,102,71,103⟩, ⟨24,33,104,56,105⟩,
      ⟨25,39,106,63,107⟩, ⟨26,44,108,69,109⟩, ⟨27,38,110,64,111⟩, ⟨28,32,112,59,113⟩,
      ⟨29,30,114,58,115⟩, ⟨13,62,116,73,118⟩],117,119⟩
  | 7, 23 => ⟨[⟨8,51,77,58,78⟩, ⟨9,40,79,48,80⟩, ⟨10,37,81,46,82⟩, ⟨11,34,83,44,84⟩,
      ⟨12,57,85,68,86⟩, ⟨14,36,87,49,88⟩, ⟨15,31,89,45,90⟩, ⟨16,47,91,62,92⟩,
      ⟨17,59,93,75,94⟩, ⟨18,53,95,70,96⟩, ⟨19,55,97,73,98⟩, ⟨20,52,99,71,100⟩,
      ⟨21,54,101,74,102⟩, ⟨22,39,103,60,104⟩, ⟨23,50,105,72,106⟩, ⟨24,43,107,66,108⟩,
      ⟨25,32,109,56,110⟩, ⟨26,38,111,63,112⟩, ⟨27,41,113,67,114⟩, ⟨28,42,115,69,116⟩,
      ⟨29,33,117,61,118⟩, ⟨30,35,119,64,120⟩, ⟨13,65,121,76,123⟩],122,124⟩
  | 7, 24 => ⟨[⟨8,66,80,73,81⟩, ⟨9,56,82,64,83⟩, ⟨10,70,84,79,85⟩, ⟨11,41,86,51,87⟩,
      ⟨12,63,88,74,89⟩, ⟨13,65,90,77,91⟩, ⟨14,32,92,45,93⟩, ⟨15,43,94,57,95⟩,
      ⟨16,38,96,53,97⟩, ⟨17,34,98,50,99⟩, ⟨18,42,100,59,101⟩, ⟨19,40,102,58,103⟩,
      ⟨20,49,104,68,105⟩, ⟨21,35,106,55,107⟩, ⟨22,46,108,67,109⟩, ⟨23,54,110,76,111⟩,
      ⟨24,37,112,60,113⟩, ⟨25,47,114,71,115⟩, ⟨26,36,116,61,117⟩, ⟨27,52,118,78,119⟩,
      ⟨28,48,120,75,121⟩, ⟨29,44,122,72,123⟩, ⟨30,33,124,62,125⟩, ⟨31,39,126,69,127⟩],128,129⟩
  | 7, 26 => ⟨[⟨8,48,86,55,87⟩, ⟨9,43,88,51,89⟩, ⟨11,71,90,81,91⟩, ⟨12,73,92,84,93⟩,
      ⟨13,70,94,82,95⟩, ⟨14,45,96,58,97⟩, ⟨15,36,98,50,99⟩, ⟨16,44,100,59,101⟩,
      ⟨17,40,102,56,103⟩, ⟨18,62,104,79,105⟩, ⟨19,42,106,60,107⟩, ⟨20,53,108,72,109⟩,
      ⟨21,54,110,74,111⟩, ⟨22,46,112,67,113⟩, ⟨23,61,114,83,115⟩, ⟨24,57,116,80,117⟩,
      ⟨25,52,118,76,119⟩, ⟨26,38,120,63,121⟩, ⟨27,49,122,75,123⟩, ⟨28,37,124,64,125⟩,
      ⟨29,41,126,69,127⟩, ⟨30,39,128,68,129⟩, ⟨31,35,130,65,131⟩, ⟨32,47,132,78,133⟩,
      ⟨33,34,134,66,135⟩, ⟨10,77,136,85,138⟩],137,139⟩
  | 7, 27 => ⟨[⟨8,46,89,53,90⟩, ⟨9,48,91,56,92⟩, ⟨10,75,93,84,94⟩, ⟨11,73,95,83,96⟩,
      ⟨13,37,97,49,98⟩, ⟨14,51,99,64,100⟩, ⟨15,36,101,50,102⟩, ⟨16,65,103,80,104⟩,
      ⟨17,69,105,85,106⟩, ⟨18,54,107,71,108⟩, ⟨19,63,109,81,110⟩, ⟨20,42,111,61,112⟩,
      ⟨21,39,113,59,114⟩, ⟨22,41,115,62,116⟩, ⟨23,55,117,77,118⟩, ⟨24,44,119,67,120⟩,
      ⟨25,52,121,76,122⟩, ⟨26,57,123,82,124⟩, ⟨27,60,125,86,126⟩, ⟨28,45,127,72,128⟩,
      ⟨29,38,129,66,130⟩, ⟨30,58,131,87,132⟩, ⟨31,40,133,70,134⟩, ⟨32,43,135,74,136⟩,
      ⟨33,47,137,79,138⟩, ⟨34,35,139,68,140⟩, ⟨12,78,141,88,143⟩],142,144⟩
  | 7, 30 => ⟨[⟨8,85,98,92,99⟩, ⟨9,47,100,55,101⟩, ⟨11,40,102,50,103⟩, ⟨12,82,104,93,105⟩,
      ⟨13,49,106,61,107⟩, ⟨14,51,108,64,109⟩, ⟨15,48,110,62,111⟩, ⟨16,79,112,94,113⟩,
      ⟨17,42,114,58,115⟩, ⟨18,63,116,80,117⟩, ⟨19,65,118,83,119⟩, ⟨20,57,120,76,121⟩,
      ⟨21,66,122,86,123⟩, ⟨22,74,124,95,125⟩, ⟨23,69,126,91,127⟩, ⟨24,67,128,90,129⟩,
      ⟨25,54,130,78,131⟩, ⟨26,56,132,81,133⟩, ⟨27,44,134,70,135⟩, ⟨28,41,136,68,137⟩,
      ⟨29,59,138,87,139⟩, ⟨30,43,140,72,141⟩, ⟨31,45,142,75,143⟩, ⟨32,46,144,77,145⟩,
      ⟨33,52,146,84,147⟩, ⟨34,38,148,71,149⟩, ⟨35,39,150,73,151⟩, ⟨36,53,152,88,153⟩,
      ⟨37,60,154,96,155⟩, ⟨10,89,156,97,158⟩],157,159⟩
  | 7, 31 => ⟨[⟨8,90,101,97,102⟩, ⟨10,87,103,96,104⟩, ⟨11,85,105,95,106⟩, ⟨12,49,107,60,108⟩,
      ⟨13,61,109,73,110⟩, ⟨14,86,111,99,112⟩, ⟨15,42,113,56,114⟩, ⟨16,48,115,63,116⟩,
      ⟨17,53,117,69,118⟩, ⟨18,59,119,76,120⟩, ⟨19,47,121,65,122⟩, ⟨20,43,123,62,124⟩,
      ⟨21,54,125,74,126⟩, ⟨22,70,127,91,128⟩, ⟨23,58,129,80,130⟩, ⟨24,71,131,94,132⟩,
      ⟨25,68,133,92,134⟩, ⟨26,64,135,89,136⟩, ⟨27,57,137,83,138⟩, ⟨28,45,139,72,140⟩,
      ⟨29,39,141,67,142⟩, ⟨30,55,143,84,144⟩, ⟨31,52,145,82,146⟩, ⟨32,50,147,81,148⟩,
      ⟨33,66,149,98,150⟩, ⟨34,46,151,79,152⟩, ⟨35,44,153,78,154⟩, ⟨36,40,155,75,156⟩,
      ⟨37,41,157,77,158⟩, ⟨38,51,159,88,160⟩, ⟨9,93,161,100,163⟩],162,164⟩
  | 7, 34 => ⟨[⟨8,45,110,52,111⟩, ⟨9,98,112,106,113⟩, ⟨10,66,114,75,115⟩, ⟨11,64,116,74,117⟩,
      ⟨12,97,118,108,119⟩, ⟨13,84,120,96,121⟩, ⟨14,46,122,59,123⟩, ⟨15,49,124,63,125⟩,
      ⟨16,85,126,100,127⟩, ⟨17,83,128,99,129⟩, ⟨18,51,130,68,131⟩, ⟨20,42,132,61,133⟩,
      ⟨21,53,134,73,135⟩, ⟨22,65,136,86,137⟩, ⟨23,72,138,94,139⟩, ⟨24,47,140,70,141⟩,
      ⟨25,67,142,91,143⟩, ⟨26,82,144,107,145⟩, ⟨27,77,146,103,147⟩, ⟨28,60,148,87,149⟩,
      ⟨29,76,150,104,151⟩, ⟨30,50,152,79,153⟩, ⟨31,71,154,101,155⟩, ⟨32,58,156,89,157⟩,
      ⟨33,48,158,80,159⟩, ⟨34,55,160,88,161⟩, ⟨35,56,162,90,163⟩, ⟨36,43,164,78,165⟩,
      ⟨37,69,166,105,167⟩, ⟨38,44,168,81,169⟩, ⟨39,57,170,95,171⟩, ⟨40,54,172,93,173⟩,
      ⟨41,62,174,102,175⟩, ⟨19,92,176,109,178⟩],177,179⟩
  | 7, 35 => ⟨[⟨8,49,113,56,114⟩, ⟨9,44,115,52,116⟩, ⟨10,46,117,55,118⟩, ⟨11,88,119,98,120⟩,
      ⟨12,58,121,69,122⟩, ⟨13,92,123,104,124⟩, ⟨14,61,125,74,126⟩, ⟨15,91,127,105,128⟩,
      ⟨16,51,129,66,130⟩, ⟨17,59,131,75,132⟩, ⟨18,67,133,84,134⟩, ⟨19,89,135,107,136⟩,
      ⟨20,43,137,62,138⟩, ⟨21,57,139,77,140⟩, ⟨22,73,141,94,142⟩, ⟨23,80,143,102,144⟩,
      ⟨24,85,145,108,146⟩, ⟨25,87,147,111,148⟩, ⟨26,76,149,101,150⟩, ⟨27,45,151,71,152⟩,
      ⟨28,72,153,99,154⟩, ⟨29,81,155,109,156⟩, ⟨30,68,157,97,158⟩, ⟨31,60,159,90,160⟩,
      ⟨32,65,161,96,162⟩, ⟨33,78,163,110,164⟩, ⟨34,50,165,83,166⟩, ⟨36,47,167,82,168⟩,
      ⟨37,70,169,106,170⟩, ⟨38,63,171,100,172⟩, ⟨39,48,173,86,174⟩, ⟨40,64,175,103,176⟩,
      ⟨41,53,177,93,178⟩, ⟨42,54,179,95,180⟩, ⟨35,79,181,112,183⟩],182,184⟩
  | 7, 38 => ⟨[⟨8,113,122,120,123⟩, ⟨9,107,124,115,125⟩, ⟨10,60,126,69,127⟩, ⟨11,62,128,72,129⟩,
      ⟨12,67,130,78,131⟩, ⟨13,96,132,108,133⟩, ⟨14,58,134,71,135⟩, ⟨15,102,136,116,137⟩,
      ⟨16,48,138,63,139⟩, ⟨18,64,140,81,141⟩, ⟨19,99,142,117,143⟩, ⟨20,100,144,119,145⟩,
      ⟨21,46,146,66,147⟩, ⟨22,90,148,111,149⟩, ⟨23,83,150,105,151⟩, ⟨24,57,152,80,153⟩,
      ⟨25,73,154,97,155⟩, ⟨26,76,156,101,157⟩, ⟨27,65,158,91,159⟩, ⟨28,87,160,114,161⟩,
      ⟨29,70,162,98,163⟩, ⟨30,55,164,84,165⟩, ⟨31,79,166,109,167⟩, ⟨32,54,168,85,169⟩,
      ⟨33,50,170,82,171⟩, ⟨34,77,172,110,173⟩, ⟨35,52,174,86,175⟩, ⟨36,68,176,103,177⟩,
      ⟨37,59,178,95,179⟩, ⟨38,75,180,112,181⟩, ⟨39,56,182,94,183⟩, ⟨40,49,184,88,185⟩,
      ⟨41,53,186,93,187⟩, ⟨42,51,188,92,189⟩, ⟨43,47,190,89,191⟩, ⟨44,61,192,104,193⟩,
      ⟨45,74,194,118,195⟩, ⟨17,106,196,121,198⟩],197,199⟩
  | 7, 42 => ⟨[⟨8,74,134,81,135⟩, ⟨9,50,136,58,137⟩, ⟨10,61,138,70,139⟩, ⟨11,121,140,131,141⟩,
      ⟨12,57,142,68,143⟩, ⟨13,116,144,128,145⟩, ⟨14,62,146,75,147⟩, ⟨15,83,148,97,149⟩,
      ⟨16,117,150,132,151⟩, ⟨17,114,152,130,153⟩, ⟨18,52,154,69,155⟩, ⟨19,111,156,129,157⟩,
      ⟨21,67,158,87,159⟩, ⟨22,98,160,119,161⟩, ⟨23,82,162,104,163⟩, ⟨24,73,164,96,165⟩,
      ⟨25,65,166,89,167⟩, ⟨26,51,168,76,169⟩, ⟨27,92,170,118,171⟩, ⟨28,79,172,106,173⟩,
      ⟨29,85,174,113,175⟩, ⟨30,94,176,123,177⟩, ⟨31,71,178,101,179⟩, ⟨32,77,180,108,181⟩,
      ⟨33,80,182,112,183⟩, ⟨34,91,184,124,185⟩, ⟨35,88,186,122,187⟩, ⟨36,72,188,107,189⟩,
      ⟨37,84,190,120,191⟩, ⟨38,90,192,127,193⟩, ⟨39,55,194,93,195⟩, ⟨40,86,196,125,197⟩,
      ⟨41,63,198,103,199⟩, ⟨42,54,200,95,201⟩, ⟨43,60,202,102,203⟩, ⟨44,56,204,99,205⟩,
      ⟨45,66,206,110,207⟩, ⟨46,64,208,109,209⟩, ⟨47,59,210,105,211⟩, ⟨48,53,212,100,213⟩,
      ⟨49,78,214,126,215⟩, ⟨20,115,216,133,218⟩],217,219⟩
  | 7, 46 => ⟨[⟨8,66,146,73,147⟩, ⟨9,69,148,77,149⟩, ⟨10,87,150,96,151⟩, ⟨11,134,152,144,153⟩,
      ⟨12,129,154,140,155⟩, ⟨13,106,156,118,157⟩, ⟨15,56,158,70,159⟩, ⟨16,64,160,79,161⟩,
      ⟨17,126,162,142,163⟩, ⟨18,124,164,141,165⟩, ⟨19,71,166,89,167⟩, ⟨20,104,168,123,169⟩,
      ⟨21,110,170,130,171⟩, ⟨22,107,172,128,173⟩, ⟨23,54,174,76,175⟩, ⟨24,98,176,121,177⟩,
      ⟨25,103,178,127,179⟩, ⟨26,97,180,122,181⟩, ⟨27,68,182,94,183⟩, ⟨28,57,184,84,185⟩,
      ⟨29,58,186,86,187⟩, ⟨30,91,188,120,189⟩, ⟨31,83,190,113,191⟩, ⟨32,112,192,143,193⟩,
      ⟨33,105,194,137,195⟩, ⟨34,82,196,115,197⟩, ⟨35,65,198,99,199⟩, ⟨36,55,200,90,201⟩,
      ⟨37,81,202,117,203⟩, ⟨38,63,204,100,205⟩, ⟨39,78,206,116,207⟩, ⟨40,62,208,101,209⟩,
      ⟨41,74,210,114,211⟩, ⟨42,95,212,136,213⟩, ⟨43,60,214,102,215⟩, ⟨44,92,216,135,217⟩,
      ⟨45,67,218,111,219⟩, ⟨46,93,220,138,221⟩, ⟨47,85,222,131,223⟩, ⟨48,72,224,119,225⟩,
      ⟨49,61,226,109,227⟩, ⟨50,59,228,108,229⟩, ⟨51,75,230,125,231⟩, ⟨52,88,232,139,233⟩,
      ⟨53,80,234,132,235⟩, ⟨14,133,236,145,238⟩],237,239⟩
  | 8, 0 => ⟨[],9,10⟩
  | 8, 2 => ⟨[⟨9,11,14,16,18⟩, ⟨10,12,13,15,20⟩],17,19⟩
  | 8, 3 => ⟨[⟨9,13,15,16,21⟩, ⟨10,14,17,18,23⟩, ⟨11,12,19,20,22⟩],24,25⟩
  | 8, 4 => ⟨[⟨9,12,17,18,20⟩, ⟨10,15,16,19,22⟩, ⟨11,21,23,27,28⟩, ⟨13,14,24,25,26⟩],29,30⟩
  | 8, 5 => ⟨[⟨9,16,25,20,30⟩, ⟨10,14,29,21,32⟩, ⟨11,18,19,22,26⟩, ⟨12,17,28,23,34⟩,
      ⟨13,15,27,24,31⟩],33,35⟩
  | 8, 6 => ⟨[⟨9,16,34,29,30⟩, ⟨10,11,28,23,26⟩, ⟨12,17,20,22,27⟩, ⟨13,19,32,25,39⟩,
      ⟨14,15,31,24,36⟩, ⟨18,21,33,35,37⟩],38,40⟩
  | 8, 7 => ⟨[⟨9,10,36,24,31⟩, ⟨11,18,23,25,27⟩, ⟨12,21,37,29,41⟩, ⟨13,20,38,28,43⟩,
      ⟨14,15,30,26,33⟩, ⟨16,17,39,32,40⟩, ⟨19,22,35,34,42⟩],44,45⟩
  | 8, 8 => ⟨[⟨9,13,43,27,38⟩, ⟨10,23,39,35,37⟩, ⟨11,21,32,31,33⟩, ⟨12,15,44,26,45⟩,
      ⟨14,20,41,29,46⟩, ⟨16,17,25,28,30⟩, ⟨18,24,42,36,48⟩, ⟨19,22,40,34,47⟩],49,50⟩
  | 8, 9 => ⟨[⟨9,46,49,50,54⟩, ⟨10,23,26,29,30⟩, ⟨11,13,47,33,38⟩, ⟨12,25,45,31,51⟩,
      ⟨14,15,48,35,42⟩, ⟨16,17,34,28,39⟩, ⟨18,19,44,40,41⟩, ⟨20,21,27,32,36⟩,
      ⟨22,24,43,37,52⟩],53,55⟩
  | 8, 10 => ⟨[⟨9,27,35,30,41⟩, ⟨10,25,54,43,46⟩, ⟨11,13,49,36,37⟩, ⟨12,14,50,32,44⟩,
      ⟨15,20,48,38,45⟩, ⟨16,28,29,33,40⟩, ⟨17,19,53,34,55⟩, ⟨18,21,51,31,59⟩,
      ⟨22,26,47,39,56⟩, ⟨23,24,52,42,57⟩],58,60⟩
  | 8, 11 => ⟨[⟨9,19,52,37,43⟩, ⟨10,31,53,34,60⟩, ⟨11,24,54,44,45⟩, ⟨12,13,56,33,48⟩,
      ⟨14,30,51,46,49⟩, ⟨15,22,58,32,63⟩, ⟨16,25,57,36,62⟩, ⟨17,21,59,47,50⟩,
      ⟨18,27,35,38,42⟩, ⟨20,26,55,40,61⟩, ⟨23,28,29,39,41⟩],64,65⟩
  | 8, 12 => ⟨[⟨9,12,64,42,43⟩, ⟨10,25,57,40,52⟩, ⟨11,24,63,44,54⟩, ⟨13,21,59,46,47⟩,
      ⟨14,22,58,45,49⟩, ⟨15,28,56,48,51⟩, ⟨16,29,61,39,67⟩, ⟨17,35,55,41,66⟩,
      ⟨18,27,30,37,38⟩, ⟨19,20,31,34,36⟩, ⟨23,33,62,53,65⟩, ⟨26,32,60,50,68⟩],69,70⟩
  | 8, 13 => ⟨[⟨9,15,63,41,46⟩, ⟨10,22,58,42,48⟩, ⟨11,30,67,38,70⟩, ⟨12,25,61,47,51⟩,
      ⟨13,17,64,45,49⟩, ⟨14,20,62,44,52⟩, ⟨16,27,33,37,39⟩, ⟨18,28,65,40,71⟩,
      ⟨19,29,68,57,59⟩, ⟨21,23,66,54,56⟩, ⟨24,32,69,53,72⟩, ⟨26,31,36,43,50⟩,
      ⟨34,35,60,55,74⟩],73,75⟩
  | 8, 14 => ⟨[⟨9,22,72,42,61⟩, ⟨10,12,69,44,47⟩, ⟨11,27,74,50,62⟩, ⟨13,15,64,43,49⟩,
      ⟨14,25,67,46,60⟩, ⟨16,19,70,48,57⟩, ⟨17,34,65,41,75⟩, ⟨18,21,71,54,56⟩,
      ⟨20,35,37,40,52⟩, ⟨23,36,38,39,58⟩, ⟨24,29,68,45,76⟩, ⟨26,33,59,55,63⟩,
      ⟨28,31,73,53,79⟩, ⟨30,32,66,51,77⟩],78,80⟩
  | 8, 15 => ⟨[⟨9,34,54,42,55⟩, ⟨10,35,56,44,57⟩, ⟨11,30,58,40,59⟩, ⟨12,32,60,43,61⟩,
      ⟨13,27,62,39,63⟩, ⟨14,28,64,41,65⟩, ⟨15,37,66,51,67⟩, ⟨16,38,68,53,69⟩,
      ⟨17,36,70,52,71⟩, ⟨18,33,72,50,73⟩, ⟨19,31,74,49,75⟩, ⟨20,29,76,48,77⟩,
      ⟨21,25,78,45,79⟩, ⟨22,26,80,47,81⟩, ⟨23,24,82,46,83⟩],84,85⟩
  | 8, 16 => ⟨[⟨9,35,57,43,58⟩, ⟨10,36,59,45,60⟩, ⟨11,28,61,38,62⟩, ⟨12,33,63,44,64⟩,
      ⟨13,29,65,41,66⟩, ⟨14,42,67,55,68⟩, ⟨15,39,69,53,70⟩, ⟨16,31,71,46,72⟩,
      ⟨17,40,73,56,74⟩, ⟨18,37,75,54,76⟩, ⟨19,34,77,52,78⟩, ⟨20,32,79,51,80⟩,
      ⟨21,30,81,50,82⟩, ⟨22,26,83,47,84⟩, ⟨23,27,85,49,86⟩, ⟨24,25,87,48,88⟩],89,90⟩
  | 8, 17 => ⟨[⟨9,32,60,40,61⟩, ⟨10,37,62,46,63⟩, ⟨11,35,64,45,65⟩, ⟨12,30,66,41,67⟩,
      ⟨13,43,68,55,69⟩, ⟨15,42,70,56,71⟩, ⟨16,29,72,44,73⟩, ⟨17,36,74,52,75⟩,
      ⟨18,31,76,48,77⟩, ⟨19,39,78,57,79⟩, ⟨20,34,80,53,81⟩, ⟨21,38,82,58,83⟩,
      ⟨22,33,84,54,85⟩, ⟨23,27,86,49,87⟩, ⟨24,28,88,51,89⟩, ⟨25,26,90,50,91⟩,
      ⟨14,47,92,59,94⟩],93,95⟩
  | 8, 18 => ⟨[⟨9,31,63,39,64⟩, ⟨10,33,65,42,66⟩, ⟨11,38,67,48,68⟩, ⟨12,34,69,45,70⟩,
      ⟨13,35,71,47,72⟩, ⟨14,46,73,59,74⟩, ⟨16,41,75,56,76⟩, ⟨17,44,77,60,78⟩,
      ⟨18,40,79,57,80⟩, ⟨19,43,81,61,82⟩, ⟨20,36,83,55,84⟩, ⟨21,30,85,50,86⟩,
      ⟨22,37,87,58,88⟩, ⟨23,32,89,54,90⟩, ⟨24,28,91,51,92⟩, ⟨25,29,93,53,94⟩,
      ⟨26,27,95,52,96⟩, ⟨15,49,97,62,99⟩],98,100⟩
  | 8, 20 => ⟨[⟨9,60,69,68,70⟩, ⟨10,37,71,46,72⟩, ⟨11,33,73,43,74⟩, ⟨12,39,75,50,76⟩,
      ⟨13,35,77,47,78⟩, ⟨14,40,79,53,80⟩, ⟨15,52,81,66,82⟩, ⟨16,48,83,63,84⟩,
      ⟨17,38,85,54,86⟩, ⟨18,45,87,62,88⟩, ⟨19,49,89,67,90⟩, ⟨20,32,91,51,92⟩,
      ⟨21,41,93,61,94⟩, ⟨22,44,95,65,96⟩, ⟨23,42,97,64,98⟩, ⟨24,36,99,59,100⟩,
      ⟨25,34,101,58,102⟩, ⟨26,30,103,55,104⟩, ⟨27,31,105,57,106⟩, ⟨28,29,107,56,108⟩],109,110⟩
  | 8, 21 => ⟨[⟨9,35,72,43,73⟩, ⟨10,44,74,53,75⟩, ⟨12,30,76,41,77⟩, ⟨13,42,78,54,79⟩,
      ⟨14,36,80,49,81⟩, ⟨15,46,82,60,83⟩, ⟨16,52,84,67,85⟩, ⟨17,47,86,63,87⟩,
      ⟨18,51,88,68,89⟩, ⟨19,40,90,58,91⟩, ⟨20,50,92,69,93⟩, ⟨21,45,94,65,95⟩,
      ⟨22,34,96,55,97⟩, ⟨23,48,98,70,99⟩, ⟨24,33,100,56,101⟩, ⟨25,37,102,61,103⟩,
      ⟨26,39,104,64,105⟩, ⟨27,31,106,57,107⟩, ⟨28,32,108,59,109⟩, ⟨29,38,110,66,111⟩,
      ⟨11,62,112,71,114⟩],113,115⟩
  | 8, 22 => ⟨[⟨9,31,75,39,76⟩, ⟨10,32,77,41,78⟩, ⟨11,40,79,50,80⟩, ⟨12,43,81,54,82⟩,
      ⟨13,61,83,73,84⟩, ⟨14,44,85,57,86⟩, ⟨15,42,87,56,88⟩, ⟨16,55,89,70,90⟩,
      ⟨17,48,91,64,92⟩, ⟨18,52,93,69,94⟩, ⟨19,53,95,71,96⟩, ⟨20,49,97,68,98⟩,
      ⟨21,46,99,66,100⟩, ⟨22,51,101,72,102⟩, ⟨23,45,103,67,104⟩, ⟨24,37,105,60,106⟩,
      ⟨25,35,107,59,108⟩, ⟨26,33,109,58,110⟩, ⟨27,36,111,62,112⟩, ⟨28,38,113,65,114⟩,
      ⟨30,34,115,63,116⟩, ⟨29,47,117,74,119⟩],118,120⟩
  | 8, 24 => ⟨[⟨9,61,81,69,82⟩, ⟨10,37,83,46,84⟩, ⟨11,68,85,78,86⟩, ⟨12,41,87,52,88⟩,
      ⟨13,39,89,51,90⟩, ⟨14,43,91,56,92⟩, ⟨15,66,93,80,94⟩, ⟨16,60,95,75,96⟩,
      ⟨17,42,97,58,98⟩, ⟨18,38,99,55,100⟩, ⟨19,59,101,77,102⟩, ⟨20,45,103,64,104⟩,
      ⟨21,53,105,73,106⟩, ⟨22,50,107,71,108⟩, ⟨23,54,109,76,110⟩, ⟨24,47,111,70,112⟩,
      ⟨25,33,113,57,114⟩, ⟨26,49,115,74,116⟩, ⟨27,36,117,62,118⟩, ⟨28,40,119,67,120⟩,
      ⟨29,44,121,72,122⟩, ⟨30,34,123,63,124⟩, ⟨31,35,125,65,126⟩, ⟨32,48,127,79,128⟩],129,130⟩
  | 8, 25 => ⟨[⟨9,47,84,55,85⟩, ⟨10,42,86,51,87⟩, ⟨11,46,88,56,89⟩, ⟨13,62,90,74,91⟩,
      ⟨14,37,92,50,93⟩, ⟨15,38,94,52,95⟩, ⟨16,66,96,81,97⟩, ⟨17,63,98,79,99⟩,
      ⟨18,43,100,60,101⟩, ⟨19,59,102,77,103⟩, ⟨20,53,104,72,105⟩, ⟨21,58,106,78,107⟩,
      ⟨22,61,108,82,109⟩, ⟨23,54,110,76,111⟩, ⟨24,34,112,57,113⟩, ⟨25,40,114,64,115⟩,
      ⟨26,45,116,70,117⟩, ⟨27,49,118,75,119⟩, ⟨28,44,120,71,121⟩, ⟨29,41,122,69,123⟩,
      ⟨30,39,124,68,125⟩, ⟨31,35,126,65,127⟩, ⟨32,36,128,67,129⟩, ⟨33,48,130,80,131⟩,
      ⟨12,73,132,83,134⟩],133,135⟩
  | 8, 26 => ⟨[⟨9,48,87,56,88⟩, ⟨11,44,89,54,90⟩, ⟨12,74,91,85,92⟩, ⟨13,43,93,55,94⟩,
      ⟨14,45,95,58,96⟩, ⟨15,39,97,53,98⟩, ⟨16,47,99,62,100⟩, ⟨17,41,101,57,102⟩,
      ⟨18,63,103,80,104⟩, ⟨19,64,105,82,106⟩, ⟨20,65,107,84,108⟩, ⟨21,59,109,79,110⟩,
      ⟨22,60,111,81,112⟩, ⟨23,61,113,83,114⟩, ⟨24,49,115,72,116⟩, ⟨25,51,117,75,118⟩,
      ⟨26,52,119,77,120⟩, ⟨27,50,121,76,122⟩, ⟨28,46,123,73,124⟩, ⟨29,38,125,66,126⟩,
      ⟨30,42,127,71,128⟩, ⟨31,40,129,70,130⟩, ⟨32,36,131,67,132⟩, ⟨33,37,133,69,134⟩,
      ⟨34,35,135,68,136⟩, ⟨10,78,137,86,139⟩],138,140⟩
  | 8, 28 => ⟨[⟨9,84,93,92,94⟩, ⟨10,79,95,88,96⟩, ⟨11,52,97,62,98⟩, ⟨12,80,99,91,100⟩,
      ⟨13,77,101,89,102⟩, ⟨14,48,103,61,104⟩, ⟨15,45,105,59,106⟩, ⟨16,63,107,78,108⟩,
      ⟨17,49,109,65,110⟩, ⟨18,41,111,58,112⟩, ⟨19,38,113,56,114⟩, ⟨20,51,115,70,116⟩,
      ⟨21,46,117,66,118⟩, ⟨22,60,119,81,120⟩, ⟨23,64,121,86,122⟩, ⟨24,67,123,90,124⟩,
      ⟨25,47,125,71,126⟩, ⟨26,43,127,68,128⟩, ⟨27,50,129,76,130⟩, ⟨28,55,131,82,132⟩,
      ⟨29,57,133,85,134⟩, ⟨30,40,135,69,136⟩, ⟨31,53,137,83,138⟩, ⟨32,44,139,75,140⟩,
      ⟨33,42,141,74,142⟩, ⟨34,54,143,87,144⟩, ⟨35,39,145,73,146⟩, ⟨36,37,147,72,148⟩],149,150⟩
  | 8, 29 => ⟨[⟨9,84,96,92,97⟩, ⟨10,80,98,89,99⟩, ⟨11,49,100,59,101⟩, ⟨12,46,102,57,103⟩,
      ⟨13,38,104,50,105⟩, ⟨14,40,106,53,107⟩, ⟨15,42,108,56,109⟩, ⟨16,52,110,67,111⟩,
      ⟨17,63,112,79,113⟩, ⟨18,74,114,91,115⟩, ⟨19,51,116,69,117⟩, ⟨20,62,118,81,119⟩,
      ⟨21,66,120,86,121⟩, ⟨22,54,122,75,123⟩, ⟨23,68,124,90,125⟩, ⟨24,65,126,88,127⟩,
      ⟨25,61,128,85,129⟩, ⟨27,44,130,70,131⟩, ⟨28,60,132,87,133⟩, ⟨29,55,134,83,135⟩,
      ⟨30,64,136,93,137⟩, ⟨31,48,138,78,139⟩, ⟨32,41,140,72,141⟩, ⟨33,45,142,77,143⟩,
      ⟨34,43,144,76,145⟩, ⟨35,39,146,73,147⟩, ⟨36,47,148,82,149⟩, ⟨37,58,150,94,151⟩,
      ⟨26,71,152,95,154⟩],153,155⟩
  | 8, 30 => ⟨[⟨10,88,99,97,100⟩, ⟨11,83,101,93,102⟩, ⟨12,53,103,64,104⟩, ⟨13,84,105,96,106⟩,
      ⟨14,52,107,65,108⟩, ⟨15,47,109,61,110⟩, ⟨16,42,111,57,112⟩, ⟨17,50,113,66,114⟩,
      ⟨18,51,115,68,116⟩, ⟨19,44,117,62,118⟩, ⟨20,67,119,86,120⟩, ⟨21,60,121,80,122⟩,
      ⟨22,69,123,90,124⟩, ⟨23,70,125,92,126⟩, ⟨24,71,127,94,128⟩, ⟨25,54,129,78,130⟩,
      ⟨26,56,131,81,132⟩, ⟨27,48,133,74,134⟩, ⟨28,46,135,73,136⟩, ⟨29,59,137,87,138⟩,
      ⟨30,43,139,72,140⟩, ⟨31,55,141,85,142⟩, ⟨32,58,143,89,144⟩, ⟨33,63,145,95,146⟩,
      ⟨34,49,147,82,148⟩, ⟨35,45,149,79,150⟩, ⟨36,40,151,75,152⟩, ⟨37,41,153,77,154⟩,
      ⟨38,39,155,76,156⟩, ⟨9,91,157,98,159⟩],158,160⟩
  | 8, 32 => ⟨[⟨9,95,105,103,106⟩, ⟨10,51,107,60,108⟩, ⟨11,89,109,99,110⟩, ⟨12,91,111,102,112⟩,
      ⟨13,53,113,65,114⟩, ⟨14,54,115,67,116⟩, ⟨15,52,117,66,118⟩, ⟨16,49,119,64,120⟩,
      ⟨17,85,121,101,122⟩, ⟨18,46,123,63,124⟩, ⟨19,69,125,87,126⟩, ⟨20,75,127,94,128⟩,
      ⟨21,84,129,104,130⟩, ⟨22,62,131,83,132⟩, ⟨23,74,133,96,134⟩, ⟨24,50,135,73,136⟩,
      ⟨25,48,137,72,138⟩, ⟨26,68,139,93,140⟩, ⟨27,56,141,82,142⟩, ⟨28,71,143,98,144⟩,
      ⟨29,58,145,86,146⟩, ⟨30,47,147,76,148⟩, ⟨31,70,149,100,150⟩, ⟨32,57,151,88,152⟩,
      ⟨33,45,153,77,154⟩, ⟨34,59,155,92,156⟩, ⟨35,44,157,78,158⟩, ⟨36,55,159,90,160⟩,
      ⟨37,61,161,97,162⟩, ⟨38,42,163,79,164⟩, ⟨39,43,165,81,166⟩, ⟨40,41,167,80,168⟩],169,170⟩
  | 8, 33 => ⟨[⟨9,96,108,104,109⟩, ⟨11,53,110,63,111⟩, ⟨12,58,112,69,113⟩, ⟨13,54,114,66,115⟩,
      ⟨14,93,116,106,117⟩, ⟨15,89,118,103,119⟩, ⟨16,61,120,76,121⟩, ⟨17,46,122,62,123⟩,
      ⟨18,51,124,68,125⟩, ⟨19,87,126,105,127⟩, ⟨20,56,128,75,129⟩, ⟨21,80,130,100,131⟩,
      ⟨22,73,132,94,133⟩, ⟨23,45,134,67,135⟩, ⟨24,74,136,97,137⟩, ⟨25,55,138,79,139⟩,
      ⟨26,70,140,95,141⟩, ⟨27,72,142,98,143⟩, ⟨28,65,144,92,145⟩, ⟨29,60,146,88,147⟩,
      ⟨30,48,148,77,149⟩, ⟨31,71,150,101,151⟩, ⟨32,50,152,81,153⟩, ⟨33,59,154,91,155⟩,
      ⟨34,57,156,90,157⟩, ⟨35,52,158,86,159⟩, ⟨36,43,160,78,161⟩, ⟨37,49,162,85,163⟩,
      ⟨38,47,164,84,165⟩, ⟨39,64,166,102,167⟩, ⟨40,44,168,83,169⟩, ⟨41,42,170,82,171⟩,
      ⟨10,99,172,107,174⟩],173,175⟩
  | 8, 34 => ⟨[⟨9,96,111,104,112⟩, ⟨10,100,113,109,114⟩, ⟨11,64,115,74,116⟩, ⟨12,56,117,67,118⟩,
      ⟨13,95,119,107,120⟩, ⟨14,90,121,103,122⟩, ⟨15,55,123,69,124⟩, ⟨16,62,125,77,126⟩,
      ⟨17,60,127,76,128⟩, ⟨18,54,129,71,130⟩, ⟨19,88,131,106,132⟩, ⟨20,89,133,108,134⟩,
      ⟨21,46,135,66,136⟩, ⟨22,78,137,99,138⟩, ⟨23,72,139,94,140⟩, ⟨24,47,141,70,142⟩,
      ⟨26,80,143,105,144⟩, ⟨27,59,145,85,146⟩, ⟨28,65,147,92,148⟩, ⟨29,51,149,79,150⟩,
      ⟨30,57,151,86,152⟩, ⟨31,43,153,73,154⟩, ⟨32,44,155,75,156⟩, ⟨33,52,157,84,158⟩,
      ⟨34,49,159,82,160⟩, ⟨35,68,161,102,162⟩, ⟨36,48,163,83,164⟩, ⟨37,45,165,81,166⟩,
      ⟨38,61,167,98,168⟩, ⟨39,63,169,101,170⟩, ⟨40,58,171,97,172⟩, ⟨41,53,173,93,174⟩,
      ⟨42,50,175,91,176⟩, ⟨25,87,177,110,179⟩],178,180⟩
  | 8, 36 => ⟨[⟨9,52,117,60,118⟩, ⟨10,106,119,115,120⟩, ⟨11,82,121,92,122⟩, ⟨12,51,123,62,124⟩,
      ⟨13,98,125,110,126⟩, ⟨14,99,127,112,128⟩, ⟨15,53,129,67,130⟩, ⟨16,48,131,63,132⟩,
      ⟨17,55,133,71,134⟩, ⟨18,88,135,105,136⟩, ⟨19,56,137,74,138⟩, ⟨20,84,139,103,140⟩,
      ⟨21,80,141,100,142⟩, ⟨22,49,143,70,144⟩, ⟨23,79,145,101,146⟩, ⟨24,64,147,87,148⟩,
      ⟨25,89,149,113,150⟩, ⟨26,77,151,102,152⟩, ⟨27,59,153,85,154⟩, ⟨28,68,155,95,156⟩,
      ⟨29,83,157,111,158⟩, ⟨30,65,159,94,160⟩, ⟨31,46,161,76,162⟩, ⟨32,47,163,78,164⟩,
      ⟨33,75,165,107,166⟩, ⟨34,81,167,114,168⟩, ⟨35,57,169,91,170⟩, ⟨36,58,171,93,172⟩,
      ⟨37,61,173,97,174⟩, ⟨38,72,175,109,176⟩, ⟨39,66,177,104,178⟩, ⟨40,69,179,108,180⟩,
      ⟨41,50,181,90,182⟩, ⟨42,45,183,86,184⟩, ⟨43,54,185,96,186⟩, ⟨44,73,187,116,188⟩],189,190⟩
  | 8, 37 => ⟨[⟨9,66,120,74,121⟩, ⟨10,102,122,111,123⟩, ⟨11,106,124,116,125⟩, ⟨12,101,126,112,127⟩,
      ⟨13,55,128,67,129⟩, ⟨14,65,130,78,131⟩, ⟨15,100,132,114,133⟩, ⟨16,61,134,76,135⟩,
      ⟨17,99,136,115,137⟩, ⟨18,58,138,75,139⟩, ⟨19,54,140,72,141⟩, ⟨20,51,142,70,143⟩,
      ⟨21,69,144,89,145⟩, ⟨22,52,146,73,147⟩, ⟨24,57,148,80,149⟩, ⟨25,85,150,109,151⟩,
      ⟨26,92,152,117,153⟩, ⟨27,82,154,108,155⟩, ⟨28,83,156,110,157⟩, ⟨29,79,158,107,159⟩,
      ⟨30,84,160,113,161⟩, ⟨31,60,162,90,163⟩, ⟨32,64,164,95,165⟩, ⟨33,49,166,81,167⟩,
      ⟨34,63,168,96,169⟩, ⟨35,71,170,105,171⟩, ⟨36,62,172,97,173⟩, ⟨37,68,174,104,175⟩,
      ⟨38,50,176,87,177⟩, ⟨39,56,178,94,179⟩, ⟨40,47,180,86,181⟩, ⟨41,53,182,93,183⟩,
      ⟨42,77,184,118,185⟩, ⟨43,46,186,88,187⟩, ⟨44,48,188,91,189⟩, ⟨45,59,190,103,191⟩,
      ⟨23,98,192,119,194⟩],193,195⟩
  | 8, 38 => ⟨[⟨9,111,123,119,124⟩, ⟨10,105,125,114,126⟩, ⟨11,100,127,110,128⟩, ⟨13,72,129,84,130⟩,
      ⟨14,61,131,74,132⟩, ⟨15,103,133,117,134⟩, ⟨16,50,135,65,136⟩, ⟨17,62,137,78,138⟩,
      ⟨18,85,139,102,140⟩, ⟨19,49,141,67,142⟩, ⟨20,73,143,92,144⟩, ⟨21,56,145,76,146⟩,
      ⟨22,80,147,101,148⟩, ⟨23,48,149,70,150⟩, ⟨24,86,151,109,152⟩, ⟨25,94,153,118,154⟩,
      ⟨26,90,155,115,156⟩, ⟨27,87,157,113,158⟩, ⟨28,55,159,82,160⟩, ⟨29,47,161,75,162⟩,
      ⟨30,79,163,108,164⟩, ⟨31,59,165,89,166⟩, ⟨32,52,167,83,168⟩, ⟨33,64,169,96,170⟩,
      ⟨34,60,171,93,172⟩, ⟨35,57,173,91,174⟩, ⟨36,69,175,104,176⟩, ⟨37,63,177,99,178⟩,
      ⟨38,51,179,88,180⟩, ⟨39,68,181,106,182⟩, ⟨40,58,183,97,184⟩, ⟨41,81,185,121,186⟩,
      ⟨42,66,187,107,188⟩, ⟨43,53,189,95,190⟩, ⟨44,77,191,120,192⟩, ⟨45,54,193,98,194⟩,
      ⟨46,71,195,116,196⟩, ⟨12,112,197,122,199⟩],198,200⟩
  | 8, 40 => ⟨[⟨9,109,129,117,130⟩, ⟨10,116,131,125,132⟩, ⟨11,110,133,120,134⟩, ⟨12,111,135,122,136⟩,
      ⟨13,65,137,77,138⟩, ⟨14,114,139,127,140⟩, ⟨15,50,141,64,142⟩, ⟨16,61,143,76,144⟩,
      ⟨17,88,145,104,146⟩, ⟨18,54,147,71,148⟩, ⟨19,52,149,70,150⟩, ⟨20,86,151,105,152⟩,
      ⟨21,74,153,94,154⟩, ⟨22,107,155,128,156⟩, ⟨23,62,157,84,158⟩, ⟨24,100,159,123,160⟩,
      ⟨25,79,161,103,162⟩, ⟨26,66,163,91,164⟩, ⟨27,49,165,75,166⟩, ⟨28,85,167,112,168⟩,
      ⟨29,80,169,108,170⟩, ⟨30,60,171,89,172⟩, ⟨31,69,173,99,174⟩, ⟨32,67,175,98,176⟩,
      ⟨33,58,177,90,178⟩, ⟨34,73,179,106,180⟩, ⟨35,87,181,121,182⟩, ⟨36,83,183,118,184⟩,
      ⟨37,56,185,92,186⟩, ⟨38,78,187,115,188⟩, ⟨39,57,189,95,190⟩, ⟨40,63,191,102,192⟩,
      ⟨41,53,193,93,194⟩, ⟨42,55,195,96,196⟩, ⟨43,59,197,101,198⟩, ⟨44,81,199,124,200⟩,
      ⟨45,82,201,126,202⟩, ⟨46,68,203,113,204⟩, ⟨47,51,205,97,206⟩, ⟨48,72,207,119,208⟩],209,210⟩
  | 8, 42 => ⟨[⟨9,115,135,123,136⟩, ⟨10,117,137,126,138⟩, ⟨11,66,139,76,140⟩, ⟨12,121,141,132,142⟩,
      ⟨13,112,143,124,144⟩, ⟨14,70,145,83,146⟩, ⟨15,111,147,125,148⟩, ⟨16,65,149,80,150⟩,
      ⟨17,82,151,98,152⟩, ⟨18,110,153,127,154⟩, ⟨19,67,155,85,156⟩, ⟨20,53,157,72,158⟩,
      ⟨21,54,159,74,160⟩, ⟨22,93,161,114,162⟩, ⟨23,109,163,131,164⟩, ⟨24,99,165,122,166⟩,
      ⟨25,63,167,87,168⟩, ⟨26,103,169,128,170⟩, ⟨27,52,171,78,172⟩, ⟨28,62,173,89,174⟩,
      ⟨29,88,175,116,176⟩, ⟨30,84,177,113,178⟩, ⟨31,77,179,107,180⟩, ⟨32,61,181,92,182⟩,
      ⟨33,101,183,133,184⟩, ⟨34,58,185,91,186⟩, ⟨35,60,187,94,188⟩, ⟨36,69,189,104,190⟩,
      ⟨37,59,191,95,192⟩, ⟨38,71,193,108,194⟩, ⟨39,68,195,106,196⟩, ⟨40,57,197,96,198⟩,
      ⟨41,79,199,119,200⟩, ⟨42,64,201,105,202⟩, ⟨43,55,203,97,204⟩, ⟨44,75,205,118,206⟩,
      ⟨45,86,207,130,208⟩, ⟨47,56,209,102,210⟩, ⟨48,73,211,120,212⟩, ⟨49,81,213,129,214⟩,
      ⟨50,51,215,100,216⟩, ⟨46,90,217,134,219⟩],218,220⟩
  | 8, 44 => ⟨[⟨9,66,141,74,142⟩, ⟨10,129,143,138,144⟩, ⟨11,126,145,136,146⟩, ⟨12,120,147,131,148⟩,
      ⟨13,69,149,81,150⟩, ⟨14,70,151,83,152⟩, ⟨15,80,153,94,154⟩, ⟨16,87,155,102,156⟩,
      ⟨17,55,157,71,158⟩, ⟨18,92,159,109,160⟩, ⟨19,57,161,75,162⟩, ⟨20,103,163,122,164⟩,
      ⟨21,53,165,73,166⟩, ⟨22,61,167,82,168⟩, ⟨23,62,169,84,170⟩, ⟨24,54,171,77,172⟩,
      ⟨25,110,173,134,174⟩, ⟨26,107,175,132,176⟩, ⟨27,104,177,130,178⟩, ⟨28,89,179,116,180⟩,
      ⟨29,105,181,133,182⟩, ⟨30,86,183,115,184⟩, ⟨31,65,185,95,186⟩, ⟨32,106,187,137,188⟩,
      ⟨33,85,189,117,190⟩, ⟨34,78,191,111,192⟩, ⟨35,90,193,124,194⟩, ⟨36,93,195,128,196⟩,
      ⟨37,91,197,127,198⟩, ⟨38,88,199,125,200⟩, ⟨39,97,201,135,202⟩, ⟨40,101,203,140,204⟩,
      ⟨41,60,205,100,206⟩, ⟨42,58,207,99,208⟩, ⟨43,56,209,98,210⟩, ⟨44,96,211,139,212⟩,
      ⟨45,79,213,123,214⟩, ⟨46,76,215,121,216⟩, ⟨47,72,217,118,218⟩, ⟨48,67,219,114,220⟩,
      ⟨49,64,221,112,222⟩, ⟨50,59,223,108,224⟩, ⟨51,63,225,113,226⟩, ⟨52,68,227,119,228⟩],229,230⟩
  | 8, 46 => ⟨[⟨9,63,147,71,148⟩, ⟨10,133,149,142,150⟩, ⟨11,129,151,139,152⟩, ⟨12,115,153,126,154⟩,
      ⟨13,113,155,125,156⟩, ⟨14,123,157,136,158⟩, ⟨15,127,159,141,160⟩, ⟨16,122,161,137,162⟩,
      ⟨17,84,163,100,164⟩, ⟨18,79,165,96,166⟩, ⟨19,67,167,85,168⟩, ⟨20,56,169,75,170⟩,
      ⟨21,61,171,81,172⟩, ⟨22,57,173,78,174⟩, ⟨23,60,175,82,176⟩, ⟨24,94,177,117,178⟩,
      ⟨25,77,179,101,180⟩, ⟨26,68,181,93,182⟩, ⟨27,102,183,128,184⟩, ⟨29,86,185,114,186⟩,
      ⟨30,58,187,87,188⟩, ⟨31,108,189,138,190⟩, ⟨32,74,191,105,192⟩, ⟨33,112,193,144,194⟩,
      ⟨34,66,195,99,196⟩, ⟨35,69,197,103,198⟩, ⟨36,76,199,111,200⟩, ⟨37,70,201,106,202⟩,
      ⟨38,98,203,135,204⟩, ⟨39,83,205,121,206⟩, ⟨40,80,207,119,208⟩, ⟨41,92,209,132,210⟩,
      ⟨42,90,211,131,212⟩, ⟨43,88,213,130,214⟩, ⟨44,97,215,140,216⟩, ⟨45,72,217,116,218⟩,
      ⟨46,89,219,134,220⟩, ⟨47,64,221,110,222⟩, ⟨48,62,223,109,224⟩, ⟨49,59,225,107,226⟩,
      ⟨50,55,227,104,228⟩, ⟨51,95,229,145,230⟩, ⟨52,73,231,124,232⟩, ⟨53,91,233,143,234⟩,
      ⟨54,65,235,118,236⟩, ⟨28,120,237,146,239⟩],238,240⟩
  | 8, 48 => ⟨[⟨9,80,153,88,154⟩, ⟨10,60,155,69,156⟩, ⟨11,124,157,134,158⟩, ⟨12,132,159,143,160⟩,
      ⟨13,79,161,91,162⟩, ⟨14,82,163,95,164⟩, ⟨15,84,165,98,166⟩, ⟨16,61,167,76,168⟩,
      ⟨17,73,169,89,170⟩, ⟨18,130,171,147,172⟩, ⟨19,133,173,151,174⟩, ⟨20,121,175,140,176⟩,
      ⟨21,125,177,145,178⟩, ⟨22,83,179,104,180⟩, ⟨23,64,181,86,182⟩, ⟨24,115,183,138,184⟩,
      ⟨25,57,185,81,186⟩, ⟨26,78,187,103,188⟩, ⟨27,96,189,122,190⟩, ⟨28,101,191,128,192⟩,
      ⟨29,59,193,87,194⟩, ⟨30,123,195,152,196⟩, ⟨31,62,197,92,198⟩, ⟨32,108,199,139,200⟩,
      ⟨33,97,201,129,202⟩, ⟨34,111,203,144,204⟩, ⟨35,102,205,136,206⟩, ⟨36,114,207,149,208⟩,
      ⟨37,110,209,146,210⟩, ⟨38,68,211,105,212⟩, ⟨39,93,213,131,214⟩, ⟨40,109,215,148,216⟩,
      ⟨41,66,217,106,218⟩, ⟨42,100,219,141,220⟩, ⟨43,65,221,107,222⟩, ⟨44,77,223,120,224⟩,
      ⟨45,75,225,119,226⟩, ⟨46,90,227,135,228⟩, ⟨47,72,229,118,230⟩, ⟨48,70,231,117,232⟩,
      ⟨49,94,233,142,234⟩, ⟨50,67,235,116,236⟩, ⟨51,63,237,113,238⟩, ⟨52,99,239,150,240⟩,
      ⟨53,85,241,137,242⟩, ⟨54,74,243,127,244⟩, ⟨55,58,245,112,246⟩, ⟨56,71,247,126,248⟩],249,250⟩
  | 8, 50 => ⟨[⟨9,62,159,70,160⟩, ⟨10,79,161,88,162⟩, ⟨11,66,163,76,164⟩, ⟨12,63,165,74,166⟩,
      ⟨13,145,167,157,168⟩, ⟨14,130,169,143,170⟩, ⟨15,138,171,152,172⟩, ⟨16,136,173,151,174⟩,
      ⟨17,128,175,144,176⟩, ⟨18,68,177,85,178⟩, ⟨19,84,179,102,180⟩, ⟨20,73,181,92,182⟩,
      ⟨21,87,183,107,184⟩, ⟨22,114,185,135,186⟩, ⟨23,60,187,82,188⟩, ⟨24,110,189,133,190⟩,
      ⟨25,129,191,153,192⟩, ⟨26,106,193,131,194⟩, ⟨27,77,195,103,196⟩, ⟨28,105,197,132,198⟩,
      ⟨29,72,199,100,200⟩, ⟨30,96,201,125,202⟩, ⟨31,69,203,99,204⟩, ⟨32,111,205,142,206⟩,
      ⟨33,122,207,154,208⟩, ⟨34,83,209,116,210⟩, ⟨35,90,211,124,212⟩, ⟨36,115,213,150,214⟩,
      ⟨37,65,215,101,216⟩, ⟨38,80,217,117,218⟩, ⟨39,118,219,156,220⟩, ⟨41,109,221,149,222⟩,
      ⟨42,98,223,139,224⟩, ⟨43,95,225,137,226⟩, ⟨44,91,227,134,228⟩, ⟨45,64,229,108,230⟩,
      ⟨46,81,231,126,232⟩, ⟨47,75,233,121,234⟩, ⟨48,93,235,140,236⟩, ⟨49,71,237,119,238⟩,
      ⟨50,78,239,127,240⟩, ⟨51,97,241,147,242⟩, ⟨52,104,243,155,244⟩, ⟨53,61,245,113,246⟩,
      ⟨54,59,247,112,248⟩, ⟨55,94,249,148,250⟩, ⟨56,86,251,141,252⟩, ⟨57,67,253,123,254⟩,
      ⟨58,89,255,146,256⟩, ⟨40,120,257,158,259⟩],258,260⟩
  | 8, 54 => ⟨[⟨10,152,171,161,172⟩, ⟨11,149,173,159,174⟩, ⟨12,144,175,155,176⟩, ⟨13,74,177,86,178⟩,
      ⟨14,137,179,150,180⟩, ⟨15,148,181,162,182⟩, ⟨16,102,183,117,184⟩, ⟨17,79,185,95,186⟩,
      ⟨18,82,187,99,188⟩, ⟨19,76,189,94,190⟩, ⟨20,145,191,164,192⟩, ⟨21,85,193,105,194⟩,
      ⟨22,66,195,87,196⟩, ⟨23,132,197,154,198⟩, ⟨24,135,199,158,200⟩, ⟨25,84,201,108,202⟩,
      ⟨26,78,203,103,204⟩, ⟨27,88,205,114,206⟩, ⟨28,113,207,140,208⟩, ⟨29,81,209,109,210⟩,
      ⟨30,110,211,139,212⟩, ⟨31,136,213,166,214⟩, ⟨32,112,215,143,216⟩, ⟨33,92,217,124,218⟩,
      ⟨34,64,219,97,220⟩, ⟨35,123,221,157,222⟩, ⟨36,80,223,115,224⟩, ⟨37,129,225,165,226⟩,
      ⟨38,67,227,104,228⟩, ⟨39,96,229,134,230⟩, ⟨40,68,231,107,232⟩, ⟨41,91,233,131,234⟩,
      ⟨42,75,235,116,236⟩, ⟨43,127,237,169,238⟩, ⟨44,125,239,168,240⟩, ⟨45,98,241,142,242⟩,
      ⟨46,111,243,156,244⟩, ⟨47,121,245,167,246⟩, ⟨48,100,247,147,248⟩, ⟨49,71,249,119,250⟩,
      ⟨50,69,251,118,252⟩, ⟨51,70,253,120,254⟩, ⟨52,90,255,141,256⟩, ⟨53,101,257,153,258⟩,
      ⟨54,77,259,130,260⟩, ⟨55,106,261,160,262⟩, ⟨56,83,263,138,264⟩, ⟨57,72,265,128,266⟩,
      ⟨58,89,267,146,268⟩, ⟨59,93,269,151,270⟩, ⟨60,63,271,122,272⟩, ⟨61,73,273,133,274⟩,
      ⟨62,65,275,126,276⟩, ⟨9,163,277,170,279⟩],278,280⟩
  | 8, 58 => ⟨[⟨9,171,183,179,184⟩, ⟨10,149,185,158,186⟩, ⟨11,167,187,177,188⟩, ⟨12,170,189,181,190⟩,
      ⟨13,138,191,150,192⟩, ⟨14,135,193,148,194⟩, ⟨15,107,195,121,196⟩, ⟨16,165,197,180,198⟩,
      ⟨17,77,199,93,200⟩, ⟨18,142,201,159,202⟩, ⟨19,88,203,106,204⟩, ⟨20,71,205,90,206⟩,
      ⟨21,91,207,111,208⟩, ⟨22,68,209,89,210⟩, ⟨23,152,211,174,212⟩, ⟨24,118,213,141,214⟩,
      ⟨25,81,215,105,216⟩, ⟨26,92,217,117,218⟩, ⟨27,82,219,108,220⟩, ⟨28,139,221,166,222⟩,
      ⟨29,132,223,160,224⟩, ⟨30,80,225,109,226⟩, ⟨31,145,227,175,228⟩, ⟨32,103,229,134,230⟩,
      ⟨33,69,231,101,232⟩, ⟨34,143,233,176,234⟩, ⟨35,86,235,120,236⟩, ⟨36,119,237,154,238⟩,
      ⟨38,67,239,104,240⟩, ⟨39,95,241,133,242⟩, ⟨40,129,243,168,244⟩, ⟨41,115,245,155,246⟩,
      ⟨42,72,247,113,248⟩, ⟨43,130,249,172,250⟩, ⟨44,85,251,128,252⟩, ⟨45,79,253,123,254⟩,
      ⟨46,116,255,161,256⟩, ⟨47,78,257,124,258⟩, ⟨48,126,259,173,260⟩, ⟨49,83,261,131,262⟩,
      ⟨50,73,263,122,264⟩, ⟨51,112,265,162,266⟩, ⟨52,102,267,153,268⟩, ⟨53,94,269,146,270⟩,
      ⟨54,74,271,127,272⟩, ⟨55,97,273,151,274⟩, ⟨56,70,275,125,276⟩, ⟨57,84,277,140,278⟩,
      ⟨58,87,279,144,280⟩, ⟨59,98,281,156,282⟩, ⟨60,110,283,169,284⟩, ⟨61,76,285,136,286⟩,
      ⟨62,96,287,157,288⟩, ⟨63,75,289,137,290⟩, ⟨64,100,291,163,292⟩, ⟨65,114,293,178,294⟩,
      ⟨66,99,295,164,296⟩, ⟨37,147,297,182,299⟩],298,300⟩
  | 8, 62 => ⟨[⟨9,77,195,85,196⟩, ⟨10,176,197,185,198⟩, ⟨11,174,199,184,200⟩, ⟨12,180,201,191,202⟩,
      ⟨13,86,203,98,204⟩, ⟨14,82,205,95,206⟩, ⟨15,172,207,186,208⟩, ⟨16,97,209,112,210⟩,
      ⟨17,128,211,144,212⟩, ⟨18,170,213,187,214⟩, ⟨19,75,215,93,216⟩, ⟨20,90,217,109,218⟩,
      ⟨21,105,219,125,220⟩, ⟨22,167,221,188,222⟩, ⟨23,151,223,173,224⟩, ⟨24,79,225,102,226⟩,
      ⟨25,76,227,100,228⟩, ⟨26,139,229,164,230⟩, ⟨27,78,231,104,232⟩, ⟨28,94,233,121,234⟩,
      ⟨29,126,235,154,236⟩, ⟨30,163,237,192,238⟩, ⟨31,108,239,138,240⟩, ⟨32,148,241,179,242⟩,
      ⟨33,143,243,175,244⟩, ⟨34,157,245,190,246⟩, ⟨35,101,247,135,248⟩, ⟨36,127,249,162,250⟩,
      ⟨37,117,251,153,252⟩, ⟨38,152,253,189,254⟩, ⟨39,123,255,161,256⟩, ⟨40,120,257,159,258⟩,
      ⟨41,116,259,156,260⟩, ⟨42,99,261,140,262⟩, ⟨43,113,263,155,264⟩, ⟨44,87,265,130,266⟩,
      ⟨45,122,267,166,268⟩, ⟨46,133,269,178,270⟩, ⟨47,131,271,177,272⟩, ⟨48,71,273,118,274⟩,
      ⟨49,145,275,193,276⟩, ⟨50,83,277,132,278⟩, ⟨51,96,279,146,280⟩, ⟨52,73,281,124,282⟩,
      ⟨53,106,283,158,284⟩, ⟨54,84,285,137,286⟩, ⟨55,80,287,134,288⟩, ⟨56,110,289,165,290⟩,
      ⟨57,91,291,147,292⟩, ⟨58,72,293,129,294⟩, ⟨59,111,295,169,296⟩, ⟨61,89,297,149,298⟩,
      ⟨62,81,299,142,300⟩, ⟨63,88,301,150,302⟩, ⟨64,119,303,182,304⟩, ⟨65,107,305,171,306⟩,
      ⟨66,103,307,168,308⟩, ⟨67,115,309,181,310⟩, ⟨68,74,311,141,312⟩, ⟨69,92,313,160,314⟩,
      ⟨70,114,315,183,316⟩, ⟨60,136,317,194,319⟩],318,320⟩
  | 8, 66 => ⟨[⟨9,82,207,90,208⟩, ⟨10,93,209,102,210⟩, ⟨12,120,211,131,212⟩, ⟨13,189,213,201,214⟩,
      ⟨14,113,215,126,216⟩, ⟨15,184,217,198,218⟩, ⟨16,179,219,194,220⟩, ⟨17,161,221,177,222⟩,
      ⟨18,112,223,129,224⟩, ⟨19,100,225,118,226⟩, ⟨20,180,227,199,228⟩, ⟨21,172,229,192,230⟩,
      ⟨22,181,231,202,232⟩, ⟨23,174,233,196,234⟩, ⟨24,94,235,117,236⟩, ⟨25,159,237,183,238⟩,
      ⟨26,107,239,132,240⟩, ⟨27,77,241,103,242⟩, ⟨28,84,243,111,244⟩, ⟨29,80,245,108,246⟩,
      ⟨30,176,247,205,248⟩, ⟨31,76,249,106,250⟩, ⟨32,160,251,191,252⟩, ⟨33,153,253,185,254⟩,
      ⟨34,109,255,142,256⟩, ⟨35,154,257,188,258⟩, ⟨36,121,259,156,260⟩, ⟨37,168,261,204,262⟩,
      ⟨38,134,263,171,264⟩, ⟨39,135,265,173,266⟩, ⟨40,88,267,127,268⟩, ⟨41,130,269,170,270⟩,
      ⟨42,87,271,128,272⟩, ⟨43,105,273,147,274⟩, ⟨44,124,275,167,276⟩, ⟨45,119,277,163,278⟩,
      ⟨46,155,279,200,280⟩, ⟨47,104,281,150,282⟩, ⟨48,91,283,138,284⟩, ⟨49,116,285,164,286⟩,
      ⟨50,95,287,144,288⟩, ⟨51,140,289,190,290⟩, ⟨52,115,291,166,292⟩, ⟨53,97,293,149,294⟩,
      ⟨54,122,295,175,296⟩, ⟨55,133,297,187,298⟩, ⟨56,81,299,136,300⟩, ⟨57,92,301,148,302⟩,
      ⟨58,101,303,158,304⟩, ⟨59,137,305,195,306⟩, ⟨60,98,307,157,308⟩, ⟨61,83,309,143,310⟩,
      ⟨62,78,311,139,312⟩, ⟨63,141,313,203,314⟩, ⟨64,123,315,186,316⟩, ⟨65,114,317,178,318⟩,
      ⟨66,86,319,151,320⟩, ⟨67,79,321,145,322⟩, ⟨68,85,323,152,324⟩, ⟨69,125,325,193,326⟩,
      ⟨70,96,327,165,328⟩, ⟨71,99,329,169,330⟩, ⟨72,75,331,146,332⟩, ⟨73,110,333,182,334⟩,
      ⟨74,89,335,162,336⟩, ⟨11,197,337,206,339⟩],338,340⟩
  | 8, 70 => ⟨[⟨9,102,219,110,220⟩, ⟨10,199,221,208,222⟩, ⟨11,200,223,210,224⟩, ⟨12,203,225,214,226⟩,
      ⟨13,194,227,206,228⟩, ⟨14,188,229,201,230⟩, ⟨16,125,231,140,232⟩, ⟨17,174,233,190,234⟩,
      ⟨18,185,235,202,236⟩, ⟨19,106,237,124,238⟩, ⟨20,103,239,122,240⟩, ⟨21,193,241,213,242⟩,
      ⟨22,121,243,142,244⟩, ⟨23,85,245,107,246⟩, ⟨24,86,247,109,248⟩, ⟨25,192,249,216,250⟩,
      ⟨26,101,251,126,252⟩, ⟨27,93,253,119,254⟩, ⟨28,89,255,116,256⟩, ⟨29,104,257,132,258⟩,
      ⟨30,168,259,197,260⟩, ⟨31,166,261,196,262⟩, ⟨32,82,263,113,264⟩, ⟨33,154,265,186,266⟩,
      ⟨34,176,267,209,268⟩, ⟨35,84,269,118,270⟩, ⟨36,134,271,169,272⟩, ⟨37,111,273,147,274⟩,
      ⟨38,135,275,172,276⟩, ⟨39,179,277,217,278⟩, ⟨40,173,279,212,280⟩, ⟨41,117,281,157,282⟩,
      ⟨42,139,283,180,284⟩, ⟨43,136,285,178,286⟩, ⟨44,100,287,143,288⟩, ⟨45,133,289,177,290⟩,
      ⟨46,120,291,165,292⟩, ⟨47,98,293,144,294⟩, ⟨48,123,295,170,296⟩, ⟨49,127,297,175,298⟩,
      ⟨50,96,299,145,300⟩, ⟨51,148,301,198,302⟩, ⟨52,95,303,146,304⟩, ⟨53,155,305,207,306⟩,
      ⟨54,130,307,183,308⟩, ⟨55,137,309,191,310⟩, ⟨56,129,311,184,312⟩, ⟨57,131,313,187,314⟩,
      ⟨58,114,315,171,316⟩, ⟨59,153,317,211,318⟩, ⟨60,90,319,149,320⟩, ⟨61,99,321,159,322⟩,
      ⟨62,80,323,141,324⟩, ⟨63,105,325,167,326⟩, ⟨64,97,327,160,328⟩, ⟨65,87,329,151,330⟩,
      ⟨66,150,331,215,332⟩, ⟨67,138,333,204,334⟩, ⟨68,128,335,195,336⟩, ⟨69,94,337,162,338⟩,
      ⟨70,92,339,161,340⟩, ⟨71,112,341,182,342⟩, ⟨72,81,343,152,344⟩, ⟨73,91,345,163,346⟩,
      ⟨74,108,347,181,348⟩, ⟨75,115,349,189,350⟩, ⟨76,83,351,158,352⟩, ⟨77,88,353,164,354⟩,
      ⟨78,79,355,156,356⟩, ⟨15,205,357,218,359⟩],358,360⟩
  | _, _ => ⟨[],0,0⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid4 (r : ℕ) (small : r ≤ limit 4 ∨ ¬ grows 4 r)
    (_special : 4 = 8 → r ≠ 1) : (plan 4 r).Valid 4 r := by
  have concrete : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=20 ∨ r=21 ∨ r=24 ∨ r=25 ∨ r=28 ∨ r=29 ∨ r=32 ∨ r=36 ∨ r=40 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid5 (r : ℕ) (small : r ≤ limit 5 ∨ ¬ grows 5 r)
    (_special : 5 = 8 → r ≠ 1) : (plan 5 r).Valid 5 r := by
  have concrete : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=34 ∨ r=38 ∨ r=42 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid6 (r : ℕ) (small : r ≤ limit 6 ∨ ¬ grows 6 r)
    (_special : 6 = 8 → r ≠ 1) : (plan 6 r).Valid 6 r := by
  have concrete : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=32 ∨ r=33 ∨ r=36 ∨ r=40 ∨ r=44 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid7 (r : ℕ) (small : r ≤ limit 7 ∨ ¬ grows 7 r)
    (_special : 7 = 8 → r ≠ 1) : (plan 7 r).Valid 7 r := by
  have concrete : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=26 ∨ r=27 ∨ r=30 ∨ r=31 ∨ r=34 ∨ r=35 ∨ r=38 ∨ r=42 ∨ r=46 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid8 (r : ℕ) (small : r ≤ limit 8 ∨ ¬ grows 8 r)
    (special : 8 = 8 → r ≠ 1) : (plan 8 r).Valid 8 r := by
  have concrete : r=0 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=32 ∨ r=33 ∨ r=34 ∨ r=36 ∨ r=37 ∨ r=38 ∨ r=40 ∨ r=42 ∨ r=44 ∨ r=46 ∨ r=48 ∨ r=50 ∨ r=54 ∨ r=58 ∨ r=62 ∨ r=66 ∨ r=70 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

theorem valid (w r : ℕ) (hw : 4 ≤ w) (up : w ≤ 8) (small : r ≤ limit w ∨ ¬ grows w r)
    (special : w=8 → r ≠ 1) : (plan w r).Valid w r := by
  interval_cases w
  · exact valid4 r small special
  · exact valid5 r small special
  · exact valid6 r small special
  · exact valid7 r small special
  · exact valid8 r small special

end PentagonTable
end TwoHams
end

/- PentagonSpecial -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private theorem small31 : Realizes (Circulant 31 (jumps 8))ᶜ (bulk 31 0 0 1 2) := by
  let d : Fin 5 → ℕ := ![9,11,13,14,15]
  let positive : Fin 5 → Bool := ![true,true,true,true,true]
  let v (i : Fin 5) : Fin 31 := if positive i then ↑(d i) else -↑(d i)
  have pent := signed_quintuple d (by decide) (by decide) positive v (fun _ => rfl) (by decide)
  let H : Finset ℕ := {10,12}
  have hams := coprime_hams (n:=31) H (by unfold Short; decide) (by decide)
  have un : Finset.univ.image d ∪ H = Finset.Icc 9 (31/2) := by decide
  have sh : Short 31 (Finset.Icc 9 (31/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have both := join_jumps (un.symm ▸ sh) (by decide) pent hams
  rw [un,show Finset.Icc 9 (31/2) = Finset.Icc (8+1) (31/2) by rfl,complement_interval 8 (by decide)] at both
  exact both

private theorem small33 : Realizes (Circulant 33 (jumps 8))ᶜ (bulk 33 0 0 1 3) := by
  let d : Fin 5 → ℕ := ![9,11,12,15,16]
  let positive : Fin 5 → Bool := ![true,true,true,false,true]
  let v (i : Fin 5) : Fin 33 := if positive i then ↑(d i) else -↑(d i)
  have pent := signed_quintuple d (by decide) (by decide) positive v (fun _ => rfl) (by decide)
  let H : Finset ℕ := {10,13,14}
  have hams := coprime_hams (n:=33) H (by unfold Short; decide) (by decide)
  have un : Finset.univ.image d ∪ H = Finset.Icc 9 (33/2) := by decide
  have sh : Short 33 (Finset.Icc 9 (33/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have both := join_jumps (un.symm ▸ sh) (by decide) pent hams
  rw [un,show Finset.Icc 9 (33/2) = Finset.Icc (8+1) (33/2) by rfl,complement_interval 8 (by decide)] at both
  exact both

theorem width_eight_one {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (h : ℕ) (hh : 2 ≤ h) (total : 8+5+h = n/2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 0 0 1 h) := by
  obtain ⟨k,hk⟩ := odd
  by_cases low : h < 4
  · rcases (show n=31 ∧ h=2 ∨ n=33 ∧ h=3 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact small31
    · exact small33
  let P : PentagonRow := ⟨9,10,11,14,16⟩
  let A : Finset ℕ := {12,13}
  let B : Finset ℕ := {15,17}
  let J := Finset.Icc 9 17
  have union : P.labels.toFinset ∪ (A ∪ B) = J := by decide
  have short : Short n J := by intro d hd; have := Finset.mem_Icc.mp hd; omega
  have s := union.symm ▸ short
  have pent := P.realizes (by decide) (by decide) (fun d hd => s d (Finset.mem_union_left _ hd))
  have ab := join_jumps (fun d hd => s d (Finset.mem_union_right _ hd))
    (show Disjoint A B by decide) (pairs 12 (by decide) (by omega))
    (distance_two_pair ⟨k,hk⟩ pairs 15 (by decide) (by omega))
  have base := join_jumps s (by decide) pent ab
  rw [union] at base
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs (w:=17) (h:=h-4) (by omega)
  rw [← complement_interval _ (by omega)] at tail
  let T := Finset.Icc 18 (n/2)
  have all : J ∪ T = Finset.Icc 9 (n/2) := by ext; simp [J,T]; omega
  have ds : Disjoint J T := by
    rw [Finset.disjoint_left]
    intro d hj ht
    have := (Finset.mem_Icc.mp hj).2
    have := (Finset.mem_Icc.mp ht).1
    omega
  have sh : Short n (Finset.Icc 9 (n/2)) := by intro d hd; have := Finset.mem_Icc.mp hd; omega
  have full := join_jumps (all.symm ▸ sh) ds base tail
  rw [all,show Finset.Icc 9 (n/2) = Finset.Icc (8+1) (n/2) by rfl,complement_interval 8 (by omega)] at full
  simpa only [jumps,show ¬ (8=5 ∨ 8=6) by decide,if_false,bulk,parts,rep,Nat.zero_mul,
    Nat.one_mul,Multiset.replicate_zero,zero_add,add_assoc,← Multiset.replicate_add,
    show 2+(2+(h-4)) = h by omega] using full

end TwoHams
end

/- PentagonExtend -/
section
open SimpleGraph

namespace TwoHams

theorem extend_pentagon_plan {w s m : ℕ} {P : PentagonPlan} (old : P.Valid w s)
    (block : PentagonBlock (w+5*s+2) m) : ∃ Q : PentagonPlan, Q.Valid w (s+m) := by
  obtain ⟨len,ok,nd,uv,cov⟩ := old
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  refine ⟨⟨P.rows++L,P.u,P.v⟩,?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (ok x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

private theorem fives_with_tables
    (lookup : ∀ w r, 4 ≤ w → w ≤ 8 → (r ≤ PentagonTable.limit w ∨ ¬ PentagonTable.grows w r) →
      (w=8 → r ≠ 1) → ∃ P : PentagonPlan, P.Valid w r) {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w r h : ℕ) (hw : 4 ≤ w) (up : w ≤ 8) (hh : 2 ≤ h) (total : w+5*r+h=n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) := by
  by_cases special : w=8 ∧ r=1
  · obtain ⟨rfl,rfl⟩ := special
    exact width_eight_one odd pairs h hh total
  have ns : w=8 → r ≠ 1 := fun a b => special ⟨a,b⟩
  by_cases small : r ≤ PentagonTable.limit w ∨ ¬ PentagonTable.grows w r
  · obtain ⟨P,ok⟩ := lookup w r hw up small ns
    exact P.realizes odd pairs w r h ok hw hh total
  let s := PentagonTable.seed w r
  have hs : s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s := Classical.byContradiction (fun h => small (Or.inr h))
  have seedBound : s ≤ PentagonTable.limit w := by
    interval_cases w <;> simp [s,PentagonTable.seed,PentagonTable.limit] <;> split_ifs <;> omega
  have seedSpecial : w=8 → s ≠ 1 := by
    intro eq
    dsimp [s,PentagonTable.seed]
    split_ifs <;> omega
  obtain ⟨_,p⟩ := lookup w s hw up (Or.inl seedBound) seedSpecial
  have congruence : (r-s)%4 = (2*(w+5*s+2)-1)%4 := by
    dsimp [s,PentagonTable.seed] at hs ⊢
    split_ifs at hs ⊢ <;> omega
  have block := odd_langford_pentagons (by omega : 4 ≤ w+5*s+2) hs.2 congruence
  obtain ⟨P,ok⟩ := extend_pentagon_plan p block
  rw [Nat.add_sub_of_le hs.1] at ok
  exact P.realizes odd pairs w r h ok hw hh total

theorem fives_of_pairs {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w r h : ℕ) (hw : 4 ≤ w) (up : w ≤ 8) (hh : 2 ≤ h) (total : w+5*r+h=n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) :=
  fives_with_tables (fun w r hw up b s => ⟨_,PentagonTable.valid w r hw up b s⟩)
    odd pairs w r h hw up hh total

end TwoHams
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H1_R1.H2 := fun _ odd _ _ => fives_of_pairs odd
