import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant
-- adapted from proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H1.R1.H2.R1.H4.lean by @aliuyar1234

/-! The odd-order two-Hamilton construction. -/

/- q0 -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def q0 (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def q1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def q2 (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (q2 h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (q2 h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem q3 [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (q2 h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem q4 [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem q5 [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : q1 G m) (b : q1 H r) : q1 K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (q2 hg) + B.map (q2 hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, q3, q3,
      q4 A hA, q4 B hB]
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

def q6 (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def q7 (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem q8 {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : q7 p d = q7 q f) : p = q ∧ d = f := by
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

theorem q9 (short : q6 n S) (e : Sym2 (Fin n)) :
    e ∈ (q0 n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = q7 p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [q7]⟩
      · exact ⟨_,hba,a,by simp [q7]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def q10 (t : Fin n) : q0 n S →g q0 n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def q11 (t : Fin n) (c : Cycle (q0 n S)) : Cycle (q0 n S) :=
  ⟨c.base+t, c.walk.map (q10 t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (q0 n S)) :
    (q11 t c).length = c.length := c.walk.length_map _

private theorem q12 (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (q7 p d) = q7 (p+t) d := by
  simp [q7, add_right_comm]

theorem q13 (short : q6 n S) (c : Cycle (q0 n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = q7 (origin d) d) :
    q1 (q0 n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (q11 t c).edges ↔ ∃ d ∈ S, e = q7 (origin d+t) d := by
    change e ∈ (c.walk.map (q10 t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,q12 ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,q12 ..⟩
  refine ⟨Finset.univ.val.map (fun t => q11 t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (q9 short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := q8 (short d hd) (short f hf) ht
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

def q14 (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (q14 f c).length = c.length := c.walk.length_map _

theorem q15 (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (q14 f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem q16 [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : q1 G m) : q1 H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (q14 f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, q15] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem q17 {n : ℕ} (hn : 3 ≤ n) : q1 (cycleGraph n) {n} := by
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

private theorem q18 {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem q19 {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    q1 (q0 n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := q18 hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g q0 n {d} := {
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
  exact q16 iso (q17 (by omega))

theorem q20 {S T : Finset ℕ} (hs : q6 n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : q1 (q0 n S) a) (hb : q1 (q0 n T) b) :
    q1 (q0 n (S ∪ T)) (a+b) := by
  have hS : q6 n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : q6 n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply q5 (G := q0 n S) (H := q0 n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [q9 hS, q9 hT]
    obtain ⟨d,hd',p,rfl⟩ := (q9 hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (q8 (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem q21 (S : Finset ℕ) (hs : q6 n S) (units : ∀ d ∈ S, d.Coprime n) :
    q1 (q0 n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (q9 hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := q19 (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      q20 (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem q22 {n a : ℕ} [NeZero n] (pos : 1 ≤ a) (bound : 2*(a+3) < n) :
    q1 (q0 n (Finset.Icc a (a+3))) (Multiset.replicate n 4) := by
  let S := Finset.Icc a (a+3)
  let G := q0 n S
  let u : Fin n := a
  let v : Fin n := (2*a+3 : ℕ)
  let w : Fin n := (a+2 : ℕ)
  have short : q6 n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    omega
  have eq1 : s((0 : Fin n),u) = q7 0 a := by simp [u,q7]
  have eq2 : s(u,v) = q7 u (a+3) := by simp [q7,u,v,two_mul,add_assoc]
  have eq3 : s(v,w) = q7 w (a+1) := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    unfold q7
    congr 1
    change ((_ : ℕ) : Fin n) = ((a+2 : ℕ) : Fin n) + ((a+1 : ℕ) : Fin n)
    rw [← Nat.cast_add, show 2*a+3 = (a+2)+(a+1) by omega]
  have eq4 : s(w,(0 : Fin n)) = q7 0 (a+2) := by simp [w,q7]
  have adj (x y p : Fin n) (d : ℕ) (hd : d ∈ S) (eq : s(x,y) = q7 p d) : G.Adj x y :=
    (q9 short _).mpr ⟨d,hd,p,eq⟩
  let p : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq1)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq2)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq3)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq4) .nil)))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have uv : u.val = a := Nat.mod_eq_of_lt (by omega)
    have vv : v.val = 2*a+3 := Nat.mod_eq_of_lt (by omega)
    have wv : w.val = a+2 := Nat.mod_eq_of_lt (by omega)
    simp [p, Fin.ext_iff,uv,vv,wv]
    omega
  let c : Cycle G := ⟨0,p,hc⟩
  let o := fun d : ℕ => if d = a+3 then u else if d = a+1 then w else 0
  apply q13 short c o
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq1,eq2,eq3,eq4]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+3,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+1,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+2,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    rcases (show d=a ∨ d=a+3 ∨ d=a+1 ∨ d=a+2 by omega) with rfl|rfl|rfl|rfl <;> simp [o]

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private def q23 {V : Type*} {G : SimpleGraph V} {u v w : V}
    (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj w u) : Cycle G where
  base := u
  walk := .cons a (.cons b (.cons c .nil))
  isCycle := by
    have uv := a.ne
    have vw := b.ne
    have wu := c.ne
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp [Walk.edges_cons, Walk.support_cons, *]
    tauto

theorem q24 {n a b c : ℕ} [NeZero n] (short : q6 n {a,b,c})
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (u v w A B C : Fin n)
    (ea : s(u,v) = q7 A a) (eb : s(v,w) = q7 B b)
    (ec : s(w,u) = q7 C c) :
    q1 (q0 n {a,b,c}) (Multiset.replicate n 3) := by
  let G := q0 n {a,b,c}
  have uv : G.Adj u v := (q9 short _).mpr ⟨a,by simp,A,ea⟩
  have vw : G.Adj v w := (q9 short _).mpr ⟨b,by simp,B,eb⟩
  have wu : G.Adj w u := (q9 short _).mpr ⟨c,by simp,C,ec⟩
  let orig := fun d : ℕ => if d = a then A else if d = b then B else C
  apply q13 short (q23 uv vw wu) orig
  intro e
  change e ∈ [s(u,v),s(v,w),s(w,u)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [ea, eb, ec, orig]
  grind

theorem q25 {n a b : ℕ} [NeZero n] (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hs : 2*(a+b) < n) :
    q1 (q0 n {a,b,a+b}) (Multiset.replicate n 3) := by
  have short : q6 n {a,b,a+b} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact q24 short ab (by omega) (by omega)
    0 a (a+b : ℕ) 0 a 0 (by simp [q7]) (by simp [q7])
    (by simp [q7])

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem q26 (w : ℕ) (_hw : w ≤ n/2) :
    q0 n (Finset.Icc (w+1) (n/2)) = (q0 n (Finset.Icc 1 w))ᶜ := by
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

def q27 (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  q1 (q0 n {d,d+1}) (Multiset.replicate 2 n)

theorem q28 (odd : Odd n) (pairs : q27 n) {w h : ℕ}
    (total : w+h = n/2) :
    q1 (q0 n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← q26 w (by omega)]
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    obtain ⟨k,hk⟩ := odd
    have half : n/2 = k := by omega
    by_cases hz : h = 0
    · have empty : Finset.Icc (w+1) (n/2) = ∅ := by
        apply Finset.Icc_eq_empty_of_lt; omega
      rw [empty,hz]
      simpa using q21 (n := n) ∅ (by simp [q6]) (by simp)
    by_cases one : h = 1
    · have single : Finset.Icc (w+1) (n/2) = {k} := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [single,one,Multiset.replicate_one]
      have unit : k.Coprime n := by
        rw [hk, Nat.coprime_mul_right_add_right]
        exact Nat.coprime_one_right _
      exact q19 (by omega) unit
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
    have short : q6 n (A ∪ B) := by
      rw [union]
      intro d hd
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
      omega
    have pair := pairs (w+1) (by omega) (by omega)
    have rest := ih (h-2) (by omega) (w := w+2) (by omega)
    have both := q20 short disj pair rest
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

def q29 (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (q29 v b vs).map (.cons h) else none

def q30? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← q29 G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def q31 (rows : List (List V)) := rows.filterMap (q30? G)

theorem q32 [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((q31 G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((q31 G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : q1 G m := by
  have hc : IsCycleDecomposition G (q31 G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold q1
  refine ⟨(q31 G rows : Multiset (Cycle G)), ?_, ?_⟩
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

/- q36 -/
section
namespace TwoHams

abbrev q33 (k d : ℕ) := Multiset.replicate k d

def q34 (x y z : ℕ) := q33 x 3 + q33 y 4 + q33 z 5

def q35 (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def q36 (n : ℕ) (a : Multiset ℕ) : Prop :=
  (q35 n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

@[simp] theorem sum_parts (x y z : ℕ) : (q34 x y z).sum = 3*x + 4*y + 5*z := by
  simp [q34, q33, Nat.mul_comm]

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

def q37 (n x y z l : ℕ) (E : Multiset ℕ) := q34 x y z + E + q33 l n

def q38 (n t q r h : ℕ) := q34 (t*n) (q*n) (r*n) + q33 h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = q37 n x y z l (q35 n a) + q38 n t q r h
  sum_small : (q37 n x y z l (q35 n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (q35 n a).sum

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def q39 (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem q40 {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q) < n) :
    q1 (q0 n (Finset.Icc (b+1) (b+4*q))) (q33 (q*n) 4) := by
  induction q with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,q33] using q21 (n := n) ∅ (by simp [q6]) (by simp)
  | succ q ih =>
    have rest := ih (by omega)
    let lo := b+4*q+1
    have sq := q22 (n := n) (a := lo) (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc lo (lo+3) =
        Finset.Icc (b+1) (b+4*(q+1)) := by ext d; simp [lo]; omega
    have short : q6 n (Finset.Icc (b+1) (b+4*(q+1))) := by
      intro d hd; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd; omega
    have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc lo (lo+3)) := by
      rw [Finset.disjoint_left]
      intro d h h'
      have := (Finset.mem_Icc.mp h).2
      have := (Finset.mem_Icc.mp h').1
      dsimp [lo] at this
      omega
    have both := q20 (union.symm ▸ short) disj rest sq
    rw [union] at both
    rw [show (q+1)*n = q*n+n by ring, q33, Multiset.replicate_add]
    exact both

theorem q41 {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) :
    q0 n (Finset.Icc 1 (n/2) \ S) = (q0 n S)ᶜ := by
  let U := Finset.Icc 1 (n/2)
  have full : q0 n U = completeGraph (Fin n) := by
    have eq := q26 (n := n) 0 (Nat.zero_le _)
    have empty : q0 n (Finset.Icc 1 0) = ⊥ := by ext; simp [q0]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : q6 n U := by
    intro d hd
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have sh := fun d (hd : d ∈ U \ S) => short d (Finset.mem_sdiff.mp hd).1
  have ss := fun d (hd : d ∈ S) => short d (sub hd)
  ext u v
  change s(u,v) ∈ (q0 n (U \ S)).edgeSet ↔ u ≠ v ∧ s(u,v) ∉ (q0 n S).edgeSet
  rw [q9 sh,q9 ss]
  constructor
  · intro h
    have ha := (q9 sh _).mpr h
    obtain ⟨d,hd,p,eq⟩ := h
    refine ⟨(show (q0 n (U \ S)).Adj u v from ha).ne,?_⟩
    rintro ⟨f,hf,q,eq'⟩
    have := (q8 (sh d hd) (ss f hf) (eq.symm.trans eq')).2
    exact (Finset.mem_sdiff.mp hd).2 (this ▸ hf)
  · rintro ⟨hne,hn⟩
    have ha : (q0 n U).Adj u v := full ▸ hne
    obtain ⟨d,hd,p,eq⟩ := (q9 short s(u,v)).mp ha
    exact ⟨d,Finset.mem_sdiff.mpr ⟨hd,fun ds => hn ⟨d,ds,p,eq⟩⟩,p,eq⟩

end TwoHams
end

/- PairComplements -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private theorem q42 {n a b : ℕ} [NeZero n] (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (x y : Fin n) : (q0 n {a,b}).Adj x y ↔
    (x-y = ↑a ∨ x-y = ↑b) ∨ (y-x = ↑a ∨ y-x = ↑b) := by
  change (x ≠ y ∧ _) ↔ _
  have av : ((a : Fin n)).val = a := Nat.mod_eq_of_lt ha.2
  have bv : ((b : Fin n)).val = b := Nat.mod_eq_of_lt hb.2
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,av,bv]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp only [sub_self,Fin.val_zero] at h
  omega

theorem q43 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (a : ℕ) (pos : 0 < a) (room : 2*(a+2) < n) :
    q1 (q0 n {a,a+2}) (q33 2 n) := by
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
      q1 (q0 n {a,a+2}) (q33 2 n) := by
    rw [← uv]
    have diff (x y : Fin n) : f x - f y = f (x-y) := (mul_sub ..).symm
    apply q16 (G := q0 n {d,d+1}) _ (pairs d hd bd)
    refine { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), map_rel_iff' := ?_ }
    intro x y
    change (q0 n {u,v}).Adj (f x) (f y) ↔ _
    rw [q42 hu hv,q42 (by omega) (by omega),diff,diff]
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

theorem q44 (odd : Odd n) (pairs : q27 n)
    (b q h : ℕ) (total : b+4*q+h = n/2) :
    q1 (q0 n (Finset.Icc (b+1) (n/2))) (q33 (q*n) 4 + q33 h n) := by
  obtain ⟨k,hk⟩ := odd
  have sq := q40 (n := n) b q (by omega)
  have tail := q28 ⟨k,hk⟩ pairs total
  rw [← q26 _ (by omega)] at tail
  have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc (b+4*q+1) (n/2) =
      Finset.Icc (b+1) (n/2) := by ext; simp; omega
  have short : q6 n (Finset.Icc (b+1) (n/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc (b+4*q+1) (n/2)) := by
    rw [Finset.disjoint_left]; intro j hj hj'
    have := Finset.mem_Icc.mp hj
    have := Finset.mem_Icc.mp hj'
    omega
  exact union ▸ q20 (union.symm ▸ short) disj sq tail

end TwoHams
end

/- MixedRows -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleRow where
  a : ℕ
  b : ℕ
  c : ℕ

structure SquareRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure HamiltonRow where
  a : ℕ
  b : ℕ

def TriangleRow.q47 (R : TriangleRow) := [R.a,R.b,R.c]
def SquareRow.q47 (R : SquareRow) := [R.a,R.b,R.c,R.d]
def HamiltonRow.q47 (R : HamiltonRow) := if R.b = 0 then [R.a] else [R.a,R.b]

def TriangleRow.valid (R : TriangleRow) (N : ℕ) := R.a+R.b=R.c ∨ R.a+R.b+R.c=N
def SquareRow.valid (R : SquareRow) := R.a+R.b=R.c+R.d
def HamiltonRow.valid (R : HamiltonRow) (N : ℕ) :=
  if R.b=0 then R.a.Coprime N else R.b=R.a+1 ∨ R.b=R.a+2 ∨ R.a.Coprime N ∧ R.b.Coprime N

instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by unfold TriangleRow.valid; infer_instance
instance SquareRow.decidableValid (R : SquareRow) : Decidable R.valid := by unfold SquareRow.valid; infer_instance
instance HamiltonRow.decidableValid (R : HamiltonRow) (N : ℕ) : Decidable (R.valid N) := by unfold HamiltonRow.valid; split <;> infer_instance

variable {n : ℕ} [NeZero n]

theorem TriangleRow.q32 {N : ℕ} (order : N=0 ∨ N=n) (R : TriangleRow) (ok : R.valid N)
    (nd : R.q47.Nodup) (sh : q6 n R.q47.toFinset) :
    q1 (q0 n R.q47.toFinset) (q33 n 3) := by
  rcases R with ⟨a,b,c⟩
  simp [q47] at nd sh ⊢
  have sa := sh a (by simp)
  have sb := sh b (by simp)
  have sc := sh c (by simp)
  rcases ok with eq|eq
  · change a+b=c at eq
    subst c
    exact q25 sa.1 sb.1 nd.1.1 sc.2
  · change a+b+c=N at eq
    have sum : a+b+c=n := by omega
    have q30 := q24 sh nd.1.1 nd.2 nd.1.2 (0 : Fin n) a (a+b : ℕ) 0 a (a+b : ℕ)
      (by simp [q7]) (by simp [q7]) (by
        have h : ((a+b : ℕ) : Fin n)+(c : Fin n)=0 := by rw [← Nat.cast_add,sum,Fin.natCast_self]
        simp only [q7,h])
    exact q30

theorem SquareRow.q32 (R : SquareRow) (ok : R.valid) (nd : R.q47.Nodup)
    (sh : q6 n R.q47.toFinset) : q1 (q0 n R.q47.toFinset) (q33 n 4) := by
  rcases R with ⟨a,b,c,d⟩
  change a+b=c+d at ok
  simp [q47] at nd sh ⊢
  let S : Finset ℕ := {a,b,c,d}
  let G := q0 n S
  let u : Fin n := ↑a
  let v : Fin n := ↑(a+b)
  let w : Fin n := ↑c
  have ea : s((0 : Fin n),u) = q7 0 a := by simp [u,q7]
  have eb : s(u,v) = q7 u b := by simp [u,v,q7]
  have ec : s(w,(0 : Fin n)) = q7 0 c := by simp [w,q7]
  have ed : s(v,w) = q7 w d := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    change s(w,((a+b : ℕ) : Fin n)) = s(w,((c : Fin n)+(d : Fin n)))
    rw [← Nat.cast_add,ok]
  have adj (x y p : Fin n) (k : ℕ) (hk : k ∈ S) (e : s(x,y) = q7 p k) : G.Adj x y :=
    (q9 sh s(x,y)).mpr ⟨k,hk,p,e⟩
  let path : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (by simp [S]) ea) (.cons (adj _ _ _ _ (by simp [S]) eb)
      (.cons (adj _ _ _ _ (by simp [S]) ed) (.cons (adj _ _ _ _ (by simp [S]) ec) .nil)))
  have cyc : path.IsCycle := by
    have ha := sh a (by simp)
    have hb := sh b (by simp)
    have hc := sh c (by simp)
    have hd := sh d (by simp)
    have va : u.val=a := Nat.mod_eq_of_lt (show a<n by omega)
    have vb : v.val=a+b := Nat.mod_eq_of_lt (show a+b<n by omega)
    have vc : w.val=c := Nat.mod_eq_of_lt (show c<n by omega)
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    simp [path,Fin.ext_iff,va,vb,vc]
    omega
  let q30 : Cycle G := ⟨_,path,cyc⟩
  let origin (k : ℕ) : Fin n := if k=b then u else if k=d then w else 0
  apply q13 sh q30 origin
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,ea,eb,ec,ed,Finset.mem_insert,Finset.mem_singleton]
  simp only [origin]
  grind

theorem HamiltonRow.q32 {N : ℕ} (order : N=0 ∨ N=n) (odd : Odd n) (pairs : q27 n)
    (R : HamiltonRow) (ok : R.valid N) (nd : R.q47.Nodup) (sh : q6 n R.q47.toFinset) :
    q1 (q0 n R.q47.toFinset) (q33 R.q47.length n) := by
  rcases R with ⟨a,b⟩
  have unit (x : ℕ) (h : x.Coprime N) : x.Coprime n := by
    rcases order with rfl|rfl
    · simpa using (show x=1 by simpa using h) ▸ Nat.coprime_one_left n
    · exact h
  by_cases z : b=0
  · simp [valid,z] at ok
    simp [q47,z,q33] at sh ⊢
    exact q19 (sh a (by simp)) (unit a ok)
  · simp [valid,q47,z] at ok sh nd ⊢
    rcases ok with eq|eq|⟨ha,hb⟩
    · subst b
      exact pairs a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact q43 odd pairs a (sh a (by simp)).1 (sh (a+2) (by simp)).2
    · have both := q21 {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

end TwoHams
end

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem q45 {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = q7 (o i) (d i)) :
    q1 (q0 n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := q0 n S
  have sh : q6 n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (q9 sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : q7 (o i) (d i) = q7 (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (q8 (short i) (short (i+1)) he).2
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
  apply q13 sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = q7 (start k) k := by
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

theorem q46 {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    q1 (q0 n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply q45 d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [q7,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [q7,o,hp,next i,hv]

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

def q47 (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def q48 (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.q48 := inferInstanceAs (Decidable (_ = _))

theorem q32 {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.q48)
    (nd : P.q47.Nodup) (sh : q6 n P.q47.toFinset) :
    q1 (q0 n P.q47.toFinset) (q33 n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.q47 := by fin_cases i <;> simp [d,q47]
  have distinct : Function.Injective d := by
    simp [q47] at nd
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
  have S : Finset.univ.image d = P.q47.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [q47,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ q46 d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem q49 {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.q48) (nd : (L.flatMap PentagonRow.q47).Nodup)
    (sh : q6 n (L.flatMap PentagonRow.q47).toFinset) :
    q1 (q0 n (L.flatMap PentagonRow.q47).toFinset) (q33 (L.length*n) 5) := by
  induction L with
  | nil => simpa [q33] using q21 (n:=n) ∅ (by simp [q6]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.q32 (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.q47.toFinset (L.flatMap PentagonRow.q47).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,q33,Multiset.replicate_add]
    exact q20 sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.q48) ∧
  ((P.rows.flatMap PentagonRow.q47) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.q47) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ q39 w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

theorem PentagonPlan.q32 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (P : PentagonPlan) (w r h : ℕ) (ok : P.Valid w r) (hw : 4 ≤ w) (hh : 2 ≤ h)
    (total : w+5*r+h = n/2) :
    q1 (q0 n (q39 w))ᶜ (q38 n 0 0 r h) := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨len,q48,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.q47).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ q39 w
  let H := Finset.Icc (B+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have frontUnion : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have bounded (d) (hd : d ∈ q39 w) : 1 ≤ d ∧ d ≤ B := by
    unfold q39 at hd
    dsimp [B]
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : q39 w ⊆ U := fun {d} hd => by
    have := bounded d hd
    dsimp [B] at this
    apply Finset.mem_Icc.mpr; omega
  have union : A ∪ H = U \ q39 w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ q39 w
    · have b := bounded d hd
      simp [hd]; omega
    · dsimp [B]
      simp [hd]; omega
  have short : q6 n (U \ q39 w) := by
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  have shA : q6 n A := fun d hd => short d (union ▸ Finset.mem_union_left H hd)
  have shQD : q6 n (Q ∪ D) := frontUnion.symm ▸ shA
  have dq : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro d hd dd
    have h := (List.nodup_append.mp nd).2.2
    apply h _ (List.mem_toFinset.mp hd) d _ rfl
    simpa [D] using dd
  have front := q49 P.rows q48 (List.nodup_append.mp nd).1
    (fun d hd => shQD d (Finset.mem_union_left D hd))
  have su := shQD P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := shQD P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have pair : q1 (q0 n D) (q33 2 n) := by
    rcases uv with eq|eq
    · simpa only [D,eq] using pairs P.u su.1 (by omega : 2*(P.u+1)<n)
    · simpa only [D,eq] using q43 ⟨k,hk⟩ pairs P.u su.1 (by omega : 2*(P.u+2)<n)
  have packed := q20 shQD dq front pair
  rw [frontUnion,len] at packed
  have tail := q28 ⟨k,hk⟩ pairs (w:=B) (h:=h-2) (by dsimp [B]; omega)
  rw [← q26 _ (by dsimp [B]; omega)] at tail
  have disj : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro d da dh
    have a := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp da).1).2
    have b := (Finset.mem_Icc.mp dh).1
    omega
  have full := q20 (union.symm ▸ short) disj packed tail
  rw [union,q41 ⟨k,hk⟩ _ sub] at full
  simpa only [q38,q34,q33,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_assoc,
    ← Multiset.replicate_add,show 2+(h-2)=h by omega] using full

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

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

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def q50 (t u : ℕ) : Fin 10 → PairBand := ![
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

private def q51 (t u : ℕ) : Fin 10 → PairBand := ![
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
private theorem q52 {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (q50 t u) := by
  constructor
  · simp [Fin.sum_univ_succ,q50]; omega
  · intro g i hi
    fin_cases g <;> simp [q50,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [q50,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem q53 {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (q51 t u) := by
  constructor
  · simp [Fin.sum_univ_succ,q51]; omega
  · intro g i hi
    fin_cases g <;> simp [q51,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [q51,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem q54 {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := q52 (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨q50 (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := q53 (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨q51 (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

end TwoHams
end

/- LangfordTriangles -/
section
namespace TwoHams

def q55 (d m : ℕ) : Prop := ∃ L : List TriangleRow,
  L.length = m ∧ (∀ P ∈ L, P.a+P.b=P.c) ∧ (L.flatMap TriangleRow.q47).Nodup ∧
    (L.flatMap TriangleRow.q47).toFinset = Finset.Icc (d+1) (d+3*m)

theorem LangfordBands.triangleBlock {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands (d+1) m b) :
    q55 d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : TriangleRow :=
    let z := (b i.1).diff i.2
    ⟨z,d+m+(b i.1).lo i.2,d+m+(b i.1).hi i.2⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have q48 (P) (hp : P ∈ L) : P.a+P.b=P.c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [row,PairBand.diff] at *
    omega
  have nd : (L.flatMap TriangleRow.q47).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp [TriangleRow.q47,row]; omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [TriangleRow.q47,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,q48,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [TriangleRow.q47,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List TriangleRow) : (A.flatMap TriangleRow.q47).length = 3*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [TriangleRow.q47] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

theorem q56 {d m : ℕ} (hd : 4 ≤ d+1) (room : 2*(d+1)-1 ≤ m)
    (cong : m%4 = (2*(d+1)-1)%4) : q55 d m := by
  obtain ⟨b,cert⟩ := q54 hd room cong
  exact cert.triangleBlock

end TwoHams
end

/- MixedPlans -/
section
open SimpleGraph

namespace TwoHams

private theorem q57 {n : ℕ} [NeZero n] {α : Type} (lab : α → List ℕ)
    (weight : α → ℕ) (k : ℕ) (L : List α)
    (one : ∀ a ∈ L, (lab a).Nodup → q6 n (lab a).toFinset →
      q1 (q0 n (lab a).toFinset) (q33 (weight a) k))
    (nd : (L.flatMap lab).Nodup) (sh : q6 n (L.flatMap lab).toFinset) :
    q1 (q0 n (L.flatMap lab).toFinset) (q33 (L.map weight).sum k) := by
  induction L with
  | nil => simpa [q33] using q21 (n:=n) ∅ (by simp [q6]) (by simp)
  | cons a L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append'] at nd
    have front := one a List.mem_cons_self nd.1 (fun x hx => sh _ (Finset.mem_union_left _ hx))
    have rest := ih (fun b h => one b (List.mem_cons_of_mem _ h)) nd.2.1
      (fun x hx => sh _ (Finset.mem_union_right _ hx))
    have disjoint : Disjoint (lab a).toFinset (L.flatMap lab).toFinset :=
      Finset.disjoint_left.mpr fun _ h h' => nd.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
    simpa only [List.map_cons,List.sum_cons,q33,Multiset.replicate_add] using q20 sh disjoint front rest

structure MixedPlan where
  triangles : List TriangleRow
  squares : List SquareRow
  hams : List HamiltonRow

def MixedPlan.q47 (P : MixedPlan) :=
  P.triangles.flatMap TriangleRow.q47 ++
    (P.squares.flatMap SquareRow.q47 ++ P.hams.flatMap HamiltonRow.q47)

def MixedPlan.Valid (P : MixedPlan) (N w t q h : ℕ) :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.q47.length)).sum = h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    P.q47.Nodup ∧ P.q47.toFinset = Finset.Icc 1 (w+3*t+4*q+h) \ q39 w

instance MixedPlan.decidableValid (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.Valid N w t q h) := by
  unfold MixedPlan.Valid
  infer_instance

private theorem q58 {α : Type} (L : List α) (n : ℕ) :
    (L.map fun _ => n).sum = L.length*n := by induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem MixedPlan.prefix_graph {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    {N w t q h : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q h)
    (room : 2*(w+3*t+4*q+h)<n) :
    q1 (q0 n (Finset.Icc 1 (w+3*t+4*q+h) \ q39 w)) (q38 n t q 0 h) := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := ok
  let A := (P.triangles.flatMap TriangleRow.q47).toFinset
  let B := (P.squares.flatMap SquareRow.q47).toFinset
  let C := (P.hams.flatMap HamiltonRow.q47).toFinset
  have un : A ∪ (B ∪ C) = Finset.Icc 1 (w+3*t+4*q+h) \ q39 w := by
    simpa [q47,A,B,C] using cov
  have sh : q6 n (A ∪ (B ∪ C)) := by
    rw [un]
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  simp only [q47,List.nodup_append'] at nd
  have sa : q6 n A := fun d hd => sh _ (Finset.mem_union_left _ hd)
  have sbc : q6 n (B ∪ C) := fun d hd => sh _ (Finset.mem_union_right _ hd)
  have da : Disjoint A (B ∪ C) := by
    apply Finset.disjoint_left.mpr
    intro d hd h
    apply nd.2.2 (List.mem_toFinset.mp hd)
    simpa only [List.mem_append,Finset.mem_union,B,C,List.mem_toFinset] using h
  have db : Disjoint B C := Finset.disjoint_left.mpr fun _ h h' =>
    nd.2.1.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  have tri := q57 TriangleRow.q47 (fun _ => n) 3 P.triangles
    (fun a ha => a.q32 order (tv a ha)) nd.1 sa
  have sq := q57 SquareRow.q47 (fun _ => n) 4 P.squares
    (fun a ha => a.q32 (qv a ha)) nd.2.1.1 (fun d hd => sbc _ (Finset.mem_union_left _ hd))
  have ham := q57 HamiltonRow.q47 (fun a => a.q47.length) n P.hams
    (fun a ha => a.q32 order odd pairs (hv a ha)) nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := q20 sh da tri (q20 sbc db sq ham)
  rw [un,nh,q58,q58,nt,nq] at all
  simpa [q38,q34,q33,add_assoc] using all

theorem MixedPlan.complete {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    {N w t q h q₀ h₀ : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (dq : q₀ ≤ q) (dh : h₀ ≤ h) (total : w+3*t+4*q+h = n/2) (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    q1 (q0 n (q39 w))ᶜ (q38 n t q 0 h) := by
  let b := w+3*t+4*q₀+h₀
  obtain ⟨z,hz⟩ := odd
  have base := P.prefix_graph ⟨z,hz⟩ pairs order ok (by omega)
  have rest := q44 ⟨z,hz⟩ pairs b (q-q₀) (h-h₀) (by dsimp [b]; omega)
  let A := Finset.Icc 1 b \ q39 w
  let H := Finset.Icc (b+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have bound (d) (hd : d ∈ q39 w) : 1 ≤ d ∧ d ≤ b := by
    unfold q39 at hd; dsimp [b]; split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : q39 w ⊆ U := by intro d hd; have := bound d hd; apply Finset.mem_Icc.mpr; dsimp [b] at this; omega
  have un : A ∪ H = U \ q39 w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ q39 w
    · have := bound d hd
      simp [hd]; omega
    · dsimp [b]; simp [hd]; omega
  have sh : q6 n (U \ q39 w) := by intro d hd; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1; omega
  have dis : Disjoint A H := by
    rw [Finset.disjoint_left]; intro j ja jh
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ja).1).2
    have := (Finset.mem_Icc.mp jh).1
    omega
  have full := q20 (un.symm ▸ sh) dis base rest
  rw [un,q41 ⟨z,hz⟩ _ sub] at full
  simp only [q38,q34,q33,Nat.zero_mul,Multiset.replicate_zero,add_zero] at full ⊢
  rw [show q*n=q₀*n+(q-q₀)*n by rw [← Nat.add_mul]; congr 1; omega,
    show h=h₀+(h-h₀) by omega,Multiset.replicate_add,Multiset.replicate_add]
  convert full using 1; ac_rfl

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def q59 (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ q39 w)

def q60 : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| q60 xs

theorem q61 (xs : List ℕ) (i : ℕ) : (q60 xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [q60]
  | cons a xs ih =>
    simp only [q60,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def q62 (xs ys : List ℕ) := q60 xs = q60 ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (q62 xs ys) := by unfold q62; infer_instance

theorem q63 {xs : List ℕ} {w b : ℕ}
    (test : q62 xs (q59 w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ q39 w := by
  let ys := q59 w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← q61,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,q59,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- MixedExtend -/
section
namespace TwoHams

def MixedPlan.check (P : MixedPlan) (N w t q h : ℕ) : Prop :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.q47.length)).sum=h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    q62 P.q47 (q59 w (w+3*t+4*q+h))

instance MixedPlan.decidableCheck (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.check N w t q h) := by unfold MixedPlan.check; infer_instance

theorem MixedPlan.valid_of_check {P : MixedPlan} {N w t q h : ℕ} (test : P.check N w t q h) :
    P.Valid N w t q h := by
  obtain ⟨nt,nq,nh,tv,qv,hv,sorted⟩ := test
  obtain ⟨nd,eq⟩ := q63 sorted
  exact ⟨nt,nq,nh,tv,qv,hv,nd,eq⟩

theorem MixedPlan.with_triangle_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2)
    (block : q55 (w+3*s+2) m) : ∃ Q : MixedPlan, Q.Valid 0 w (s+m) 0 2 := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := old
  obtain ⟨L,ll,q48,fresh,cover⟩ := block
  let Q : MixedPlan := { P with triangles := L ++ P.triangles }
  have q47 : Q.q47 = L.flatMap TriangleRow.q47 ++ P.q47 := by
    simp [Q,MixedPlan.q47,List.append_assoc]
  have oldB (x : ℕ) (hx : x ∈ P.q47) : x ≤ w+3*s+2 := by
    have t := List.mem_toFinset.mpr hx
    rw [cov] at t
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp t).1).2
    omega
  have newB (x : ℕ) (hx : x ∈ L.flatMap TriangleRow.q47) : w+3*s+2 < x := by
    have t := List.mem_toFinset.mpr hx
    rw [cover] at t
    exact (Finset.mem_Icc.mp t).1
  refine ⟨Q,?_,nq,nh,?_,qv,hv,?_,?_⟩
  · simp [Q,nt,ll,Nat.add_comm]
  · intro r hr
    rcases List.mem_append.mp hr with rL|rP
    · exact Or.inl (q48 r rL)
    · exact tv r rP
  · rw [q47,List.nodup_append']
    exact ⟨fresh,nd,fun x hx h' => (Nat.not_lt.mpr (oldB x h')) (newB x hx)⟩
  · rw [q47,List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ q39 w → x ≤ w+1 := by
      intro h
      unfold q39 at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ q39 w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

end TwoHams
end

namespace TwoHams

def q64 (n w t h : ℕ) : Prop :=
  w = 7 ∧ h = 2 ∧ ((n = 25 ∧ t = 1) ∨ (n = 31 ∧ t = 2))

end TwoHams

/- MixedSmallCases -/
section
open SimpleGraph
namespace TwoHams.MixedSmall

private theorem q65 {n N w t q h a b : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (cert : ∃ P : MixedPlan, P.Valid N w t a b) (order : N=0 ∨ N=n)
    (qa : a ≤ q) (hb : b ≤ h) (total : w+3*t+4*q+h=n/2) (room : w+1 ≤ w+3*t+4*a+b) :
    q1 (q0 n (q39 w))ᶜ (q38 n t q 0 h) := by
  obtain ⟨P,ok⟩ := cert
  exact P.complete odd pairs order ok qa hb total room

private theorem q66 : ∃ P : MixedPlan, P.Valid 39 8 3 0 2 := by
  refine ⟨⟨[⟨9,13,17⟩, ⟨10,14,15⟩, ⟨11,12,16⟩],
      [],
      [⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q67 : ∃ P : MixedPlan, P.Valid 45 8 4 0 2 := by
  refine ⟨⟨[⟨9,13,22⟩, ⟨10,14,21⟩, ⟨11,15,19⟩, ⟨12,16,17⟩],
      [],
      [⟨18,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q68 : ∃ P : MixedPlan, P.Valid 51 8 5 0 2 := by
  refine ⟨⟨[⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩, ⟨13,18,20⟩, ⟨15,17,19⟩],
      [],
      [⟨21,22⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q69 : ∃ P : MixedPlan, P.Valid 57 8 6 0 2 := by
  refine ⟨⟨[⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,20,26⟩, ⟨12,13,25⟩, ⟨14,21,22⟩, ⟨15,18,24⟩],
      [],
      [⟨16,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q70 : ∃ P : MixedPlan, P.Valid 63 8 7 0 2 := by
  refine ⟨⟨[⟨9,22,31⟩, ⟨10,20,30⟩, ⟨11,18,29⟩, ⟨12,23,28⟩, ⟨14,24,25⟩, ⟨16,21,26⟩, ⟨17,19,27⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q71 : ∃ P : MixedPlan, P.Valid 69 8 8 0 2 := by
  refine ⟨⟨[⟨9,25,34⟩, ⟨10,23,33⟩, ⟨11,21,32⟩, ⟨12,19,31⟩, ⟨13,26,30⟩, ⟨14,15,29⟩, ⟨17,24,28⟩, ⟨20,22,27⟩],
      [],
      [⟨16,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q72 : ∃ P : MixedPlan, P.Valid 75 8 9 0 2 := by
  refine ⟨⟨[⟨9,28,37⟩, ⟨10,26,36⟩, ⟨11,24,35⟩, ⟨12,22,34⟩, ⟨13,20,33⟩, ⟨14,16,30⟩, ⟨18,25,32⟩, ⟨19,27,29⟩, ⟨21,23,31⟩],
      [],
      [⟨15,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q73 : ∃ P : MixedPlan, P.Valid 81 8 10 0 2 := by
  refine ⟨⟨[⟨9,31,40⟩, ⟨10,29,39⟩, ⟨11,27,38⟩, ⟨12,25,37⟩, ⟨13,23,36⟩, ⟨14,16,30⟩, ⟨15,17,32⟩, ⟨20,28,33⟩, ⟨21,26,34⟩, ⟨22,24,35⟩],
      [],
      [⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q74 : ∃ P : MixedPlan, P.Valid 87 8 11 0 2 := by
  refine ⟨⟨[⟨9,33,42⟩, ⟨10,34,43⟩, ⟨11,30,41⟩, ⟨12,14,26⟩, ⟨13,27,40⟩, ⟨15,16,31⟩, ⟨17,18,35⟩, ⟨19,32,36⟩, ⟨20,28,39⟩, ⟨21,29,37⟩, ⟨24,25,38⟩],
      [],
      [⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q75 : ∃ P : MixedPlan, P.Valid 93 8 12 0 2 := by
  refine ⟨⟨[⟨9,28,37⟩, ⟨10,32,42⟩, ⟨11,33,44⟩, ⟨12,35,46⟩, ⟨14,29,43⟩, ⟨15,23,38⟩, ⟨16,18,34⟩, ⟨17,19,36⟩, ⟨20,25,45⟩, ⟨21,31,41⟩, ⟨24,30,39⟩, ⟨26,27,40⟩],
      [],
      [⟨13,22⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem q76 {n : ℕ} [NeZero n] (_odd : Odd n) (_pairs : q27 n)
    (q h : ℕ) (_hh : 2 ≤ h) (_total : 8+3*1+4*q+h=n/2)
    (_exc : ¬ q64 n 8 1 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 1 q 0 h) := by
  have := extra rfl; omega
private theorem q77 {n : ℕ} [NeZero n] (_odd : Odd n) (_pairs : q27 n)
    (q h : ℕ) (_hh : 2 ≤ h) (_total : 8+3*2+4*q+h=n/2)
    (_exc : ¬ q64 n 8 2 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 2 q 0 h) := by
  have := extra rfl; omega
private theorem q78 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*3+4*q+h=n/2)
    (exc : ¬ q64 n 8 3 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 3 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q66 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q79 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*4+4*q+h=n/2)
    (exc : ¬ q64 n 8 4 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 4 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q67 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q80 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*5+4*q+h=n/2)
    (exc : ¬ q64 n 8 5 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 5 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q68 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q81 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*6+4*q+h=n/2)
    (exc : ¬ q64 n 8 6 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 6 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q69 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q82 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*7+4*q+h=n/2)
    (exc : ¬ q64 n 8 7 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 7≠1 ∧ 7≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 7 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q70 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q83 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*8+4*q+h=n/2)
    (exc : ¬ q64 n 8 8 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 8≠1 ∧ 8≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 8 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q71 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q84 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*9+4*q+h=n/2)
    (exc : ¬ q64 n 8 9 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 9≠1 ∧ 9≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 9 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q72 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q85 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*10+4*q+h=n/2)
    (exc : ¬ q64 n 8 10 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 10≠1 ∧ 10≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 10 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q73 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q86 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*11+4*q+h=n/2)
    (exc : ¬ q64 n 8 11 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 11≠1 ∧ 11≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 11 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q74 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
private theorem q87 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 8+3*12+4*q+h=n/2)
    (exc : ¬ q64 n 8 12 h) (extra : 8=8 → q=0 ∧ h=2 ∧ 12≠1 ∧ 12≠2) :
    q1 (q0 n (q39 8))ᶜ (q38 n 12 q 0 h) := by
  obtain ⟨rfl,rfl,_,_⟩ := extra rfl
  exact q65 odd pairs q75 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
theorem q32 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : q27 n)
    (w t q h : ℕ) (hw : 8 ≤ w) (up : w ≤ 8) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ q64 n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    q1 (q0 n (q39 w))ᶜ (q38 n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact q76 odd pairs q h hh total exc extra
    · exact q77 odd pairs q h hh total exc extra
    · exact q78 odd pairs q h hh total exc extra
    · exact q79 odd pairs q h hh total exc extra
    · exact q80 odd pairs q h hh total exc extra
    · exact q81 odd pairs q h hh total exc extra
    · exact q82 odd pairs q h hh total exc extra
    · exact q83 odd pairs q h hh total exc extra
    · exact q84 odd pairs q h hh total exc extra
    · exact q85 odd pairs q h hh total exc extra
    · exact q86 odd pairs q h hh total exc extra
    · exact q87 odd pairs q h hh total exc extra

end TwoHams.MixedSmall
end

/- MixedSchedule -/
section
namespace TwoHams.MixedTable

def q88 (w t : ℕ) :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then 0 else a+1+(v+3-a%4)%4

def q89 (w t : ℕ) :=
  let s := q88 w t
  s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s

def q90 (w t : ℕ) := ∃ P : MixedPlan, P.Valid 0 w t 0 2

theorem q91 {w : ℕ} (lookup : ∀ t, 4 ≤ w → w ≤ 8 → (t=0 ∨ 2*w-4<t) → ¬ q89 w t → q90 w t)
    {t : ℕ} (hw : 4 ≤ w) (up : w ≤ 8) (ht : t=0 ∨ 2*w-4<t) : q90 w t := by
  by_cases large : q89 w t
  · let s := q88 w t
    have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := large
    have span : s=0 ∨ 2*w-4<s := by dsimp [s,q88]; split_ifs <;> omega
    have le : s ≤ 2*w := by dsimp [s,q88]; split_ifs <;> omega
    have early : ¬ q89 w s := by unfold q89; omega
    obtain ⟨P,ok⟩ := lookup _ hw up span early
    have cong : (t-s)%4 = (2*((w+3*s+2)+1)-1)%4 := by
      dsimp [s,q88] at room ⊢
      split_ifs at room ⊢ <;> omega
    have block := q56 (by omega : 4 ≤ w+3*s+2+1) room.2 cong
    obtain ⟨Q,hQ⟩ := MixedPlan.with_triangle_block ok block
    exact ⟨Q,by simpa only [Nat.add_sub_of_le room.1] using hQ⟩
  · exact lookup t hw up ht large

end TwoHams.MixedTable
end

/- MixedPrefix8A -/
section
namespace TwoHams.MixedTable

private def q92 (code : ℕ) : TriangleRow :=
  ⟨code/512,code%512,code/512+code%512⟩

private def q93 : MixedPlan := ⟨([] : List ℕ).map q92,[],[⟨9,10⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q94 : q90 8 0 :=
  ⟨q93,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q95 : MixedPlan := ⟨([4642, 5149, 5658, 6177, 6684, 7192, 7705, 8223, 8736, 9246, 9755, 10262, 10775] : List ℕ).map q92,[],[⟨35,36⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q96 : q90 8 13 :=
  ⟨q95,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q97 : MixedPlan := ⟨([4641, 5150, 5659, 6173, 6695, 7205, 7715, 8223, 8736, 9244, 9752, 10265, 10775, 11290] : List ℕ).map q92,[],[⟨34,36⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q98 : q90 8 14 :=
  ⟨q97,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q99 : MixedPlan := ⟨([4643, 5156, 5674, 6171, 6680, 7209, 7710, 8225, 8735, 9241, 9760, 10274, 10778, 11292, 11805] : List ℕ).map q92,[],[⟨38,40⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q100 : q90 8 15 :=
  ⟨q99,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q101 : MixedPlan := ⟨([4644, 5147, 5665, 6190, 6682, 7209, 7712, 8230, 8744, 9246, 9762, 10271, 10787, 11292, 11805, 12313] : List ℕ).map q92,[],[⟨42,43⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q102 : q90 8 16 :=
  ⟨q101,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q103 : MixedPlan := ⟨([4660, 5160, 5669, 6185, 6688, 7212, 7719, 8219, 8733, 9258, 9756, 10271, 10790, 11298, 11802, 12321,
    12830] : List ℕ).map q92,[],[⟨35,36⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q104 : q90 8 17 :=
  ⟨q103,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q105 : MixedPlan := ⟨([4643, 5158, 5683, 6193, 6703, 7209, 7707, 8228, 8733, 9261, 9768, 10273, 10795, 11292, 11807, 12322,
    12832, 13342] : List ℕ).map q92,[],[⟨37,39⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q106 : q90 8 18 :=
  ⟨q105,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q107 : MixedPlan := ⟨([4644, 5151, 5671, 6198, 6699, 7212, 7732, 8240, 8750, 9263, 9758, 10282, 10784, 11293, 11813, 12321,
    12834, 13347, 13852] : List ℕ).map q92,[],[⟨38,40⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q108 : q90 8 19 :=
  ⟨q107,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q109 : MixedPlan := ⟨([4663, 5159, 5689, 6184, 6690, 7200, 7731, 8246, 8754, 9259, 9757, 10285, 10787, 11300, 11806, 12326,
    12844, 13349, 13857, 14367] : List ℕ).map q92,[],[⟨41,42⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q110 : q90 8 20 :=
  ⟨q109,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q111 : MixedPlan := ⟨([4658, 5176, 5663, 6208, 6714, 7228, 7716, 8244, 8749, 9253, 9763, 10273, 10798, 11311, 11814, 12337,
    12832, 13351, 13872, 14380, 14882, 15400] : List ℕ).map q92,[],[⟨41,43⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q112 : q90 8 22 :=
  ⟨q111,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q113 : MixedPlan := ⟨([4652, 5180, 5700, 6186, 6699, 7205, 7714, 8254, 8751, 9256, 9766, 10286, 10802, 11319, 11828, 12333,
    12848, 13345, 13860, 14375, 14880, 15395, 15913] : List ℕ).map q92,[],[⟨74,76⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q114 : q90 8 23 :=
  ⟨q113,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q115 : MixedPlan := ⟨([4645, 5161, 5693, 6212, 6718, 7235, 7724, 8234, 8737, 9271, 9766, 10296, 10805, 11324, 11830, 12328,
    12845, 13355, 13876, 14371, 14897, 15396, 15906, 16423] : List ℕ).map q92,[],[⟨47,48⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q116 : q90 8 24 :=
  ⟨q115,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q117 : MixedPlan := ⟨([4656, 5159, 5673, 6217, 6727, 7237, 7747, 8257, 8746, 9262, 9789, 10295, 10808, 11304, 11839, 12338,
    12835, 13365, 13875, 14380, 14906, 15396, 15909, 16422, 16939, 17462] : List ℕ).map q92,[],[⟨45,47⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q118 : q90 8 26 :=
  ⟨q117,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q119 : MixedPlan := ⟨([4686, 5161, 5676, 6189, 6699, 7204, 7754, 8260, 8770, 9274, 9800, 10282, 10811, 11324, 11839, 12335,
    12852, 13350, 13870, 14373, 14909, 15409, 15911, 16437, 16944, 17462, 17960] : List ℕ).map q92,[],[⟨67,69⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q120 : q90 8 27 :=
  ⟨q119,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q121 : MixedPlan := ⟨([4693, 5203, 5713, 6223, 6696, 7227, 7734, 8263, 8764, 9260, 9776, 10285, 10820, 11316, 11825, 12325,
    12863, 13350, 13863, 14394, 14889, 15406, 15923, 16427, 16943, 17458, 17975, 18474] : List ℕ).map q92,[],[⟨56,57⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q122 : q90 8 28 :=
  ⟨q121,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q123 : MixedPlan := ⟨([4671, 5167, 5677, 6217, 6698, 7212, 7763, 8276, 8753, 9275, 9804, 10300, 10795, 11329, 11846, 12342,
    12874, 13383, 13876, 14376, 14915, 15399, 15933, 16446, 16944, 17449, 17971, 18478, 18997, 19506] : List ℕ).map q92,[],[⟨89,91⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q124 : q90 8 30 :=
  ⟨q123,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q125 : MixedPlan := ⟨([4651, 5180, 5695, 6191, 6746, 7212, 7766, 8245, 8787, 9300, 9801, 10315, 10824, 11320, 11847, 12343,
    12841, 13374, 13888, 14390, 14899, 15427, 15940, 16441, 16961, 17450, 17981, 18477, 18984, 19505, 20014] : List ℕ).map q92,[],[⟨48,50⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q126 : q90 8 31 :=
  ⟨q125,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q127 : MixedPlan := ⟨([4705, 5161, 5689, 6223, 6745, 7217, 7758, 8275, 8785, 9269, 9803, 10287, 10804, 11319, 11838, 12338,
    12844, 13382, 13884, 14392, 14891, 15406, 15936, 16442, 16955, 17462, 17965, 18497, 19010, 19504, 20029, 20522] : List ℕ).map q92,[],[⟨104,105⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q128 : q90 8 32 :=
  ⟨q127,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q129 : MixedPlan := ⟨([4669, 5221, 5731, 6241, 6751, 7261, 7771, 8281, 8771, 9263, 9809, 10306, 10814, 11320, 11825, 12351,
    12851, 13365, 13872, 14388, 14917, 15424, 15915, 16429, 16967, 17462, 17988, 18478, 18999, 19514, 20041, 20530,
    21036, 21564] : List ℕ).map q92,[],[⟨57,59⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q130 : q90 8 34 :=
  ⟨q129,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q131 : MixedPlan := ⟨([4714, 5224, 5734, 6244, 6701, 7224, 7745, 8251, 8794, 9299, 9820, 10318, 10840, 11327, 11837, 12341,
    12849, 13391, 13890, 14380, 14895, 15433, 15927, 16448, 16944, 17468, 17982, 18478, 18994, 19507, 20020, 20548,
    21046, 21561, 22083] : List ℕ).map q92,[],[⟨69,71⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q132 : q90 8 35 :=
  ⟨q131,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q133 : MixedPlan := ⟨([4657, 5194, 5707, 6189, 6759, 7214, 7730, 8288, 8791, 9311, 9806, 10292, 10846, 11315, 11838, 12369,
    12876, 13379, 13887, 14418, 14928, 15421, 15943, 16452, 16955, 17462, 18003, 18485, 19021, 19535, 20037, 20546,
    21062, 21560, 22080, 22583] : List ℕ).map q92,[],[⟨47,48⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q134 : q90 8 36 :=
  ⟨q133,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q135 : MixedPlan := ⟨([4660, 5177, 5738, 6253, 6721, 7266, 7783, 8251, 8767, 9312, 9779, 10330, 10839, 11361, 11830, 12337,
    12858, 13365, 13908, 14424, 14914, 15452, 15922, 16456, 16964, 17463, 17967, 18501, 19030, 19520, 20053, 20540,
    21066, 21575, 22072, 22604, 23102, 23600] : List ℕ).map q92,[],[⟨91,93⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q136 : q90 8 38 :=
  ⟨q135,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q137 : MixedPlan := ⟨([4679, 5171, 5742, 6198, 6735, 7223, 7791, 8250, 8804, 9318, 9784, 10308, 10855, 11358, 11849, 12350,
    12881, 13376, 13919, 14395, 14933, 15457, 15950, 16467, 16968, 17478, 17969, 18509, 19026, 19516, 20020, 20547,
    21040, 21580, 22066, 22585, 23103, 23605, 24129] : List ℕ).map q92,[],[⟨123,125⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q138 : q90 8 39 :=
  ⟨q137,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q139 : MixedPlan := ⟨([4661, 5174, 5737, 6259, 6769, 7279, 7789, 8283, 8772, 9318, 9798, 10299, 10818, 11354, 11828, 12374,
    12863, 13379, 13875, 14437, 14917, 15433, 15933, 16434, 16977, 17480, 17980, 18515, 19015, 19512, 20033, 20557,
    21050, 21559, 22073, 22602, 23116, 23636, 24113, 24656] : List ℕ).map q92,[],[⟨122,123⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q140 : q90 8 40 :=
  ⟨q139,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q141 : MixedPlan := ⟨([4670, 5245, 5755, 6264, 6739, 7285, 7737, 8305, 8815, 9306, 9827, 10342, 10811, 11329, 11834, 12342,
    12863, 13368, 13921, 14413, 14952, 15433, 15948, 16452, 16947, 17463, 18006, 18506, 19008, 19554, 20059, 20533,
    21067, 21589, 22068, 22598, 23107, 23612, 24143, 24637, 25154, 25669] : List ℕ).map q92,[],[⟨92,94⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q142 : q90 8 42 :=
  ⟨q141,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q143 : MixedPlan := ⟨([4673, 5222, 5684, 6235, 6778, 7288, 7748, 8308, 8818, 9327, 9836, 10298, 10824, 11361, 11860, 12352,
    12869, 13425, 13886, 14389, 14914, 15440, 15942, 16438, 16955, 17507, 18002, 18492, 19044, 19546, 20044, 20565,
    21049, 21571, 22103, 22589, 23119, 23629, 24135, 24649, 25143, 25656, 26187] : List ℕ).map q92,[],[⟨136,138⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q144 : q90 8 43 :=
  ⟨q143,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q145 : MixedPlan := ⟨([4736, 5231, 5694, 6204, 6770, 7292, 7761, 8315, 8820, 9269, 9811, 10296, 10871, 11339, 11858, 12405,
    12878, 13376, 13912, 14403, 14913, 15421, 15972, 16458, 16962, 17492, 17974, 18530, 19036, 19526, 20055, 20549,
    21071, 21584, 22074, 22596, 23125, 23638, 24121, 24653, 25181, 25663, 26171, 26679] : List ℕ).map q92,[],[⟨135,136⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q146 : q90 8 44 :=
  ⟨q145,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q147 : MixedPlan := ⟨([4664, 5232, 5720, 6203, 6787, 7241, 7807, 8317, 8827, 9336, 9845, 10354, 10815, 11336, 11850, 12390,
    12875, 13395, 13879, 14421, 14943, 15451, 15978, 16442, 16964, 17470, 17977, 18525, 19054, 19522, 20075, 20556,
    21059, 21581, 22076, 22589, 23110, 23641, 24128, 24656, 25157, 25698, 26193, 26702, 27222, 27727] : List ℕ).map q92,[],[⟨143,145⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q148 : q90 8 46 :=
  ⟨q147,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q149 : MixedPlan := ⟨([4738, 5189, 5691, 6268, 6717, 7236, 7796, 8248, 8790, 9299, 9819, 10304, 10869, 11354, 11887, 12409,
    12915, 13435, 13882, 14441, 14946, 15480, 15929, 16459, 16956, 17502, 18017, 18540, 19058, 19518, 20072, 20553,
    21073, 21603, 22079, 22593, 23142, 23641, 24159, 24653, 25168, 25687, 26179, 26720, 27202, 27740, 28231] : List ℕ).map q92,[],[⟨76,78⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q150 : q90 8 47 :=
  ⟨q149,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q151 : MixedPlan := ⟨([4704, 5263, 5773, 6283, 6735, 7303, 7813, 8323, 8773, 9342, 9851, 10360, 10869, 11396, 11848, 12358,
    12858, 13374, 13899, 14399, 14930, 15436, 15971, 16465, 17000, 17467, 18000, 18521, 19008, 19564, 20039, 20547,
    21065, 21591, 22100, 22606, 23140, 23642, 24167, 24637, 25173, 25674, 26189, 26690, 27204, 27713, 28217, 28732] : List ℕ).map q92,[],[⟨97,98⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q152 : q90 8 48 :=
  ⟨q151,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q153 : MixedPlan := ⟨([4684, 5180, 5700, 6215, 6715, 7271, 7749, 8270, 8843, 9356, 9850, 10370, 10867, 11396, 11902, 12389,
    12864, 13432, 13906, 14413, 14954, 15427, 15937, 16500, 16982, 17516, 18032, 18507, 19036, 19570, 20063, 20568,
    21055, 21595, 22096, 22615, 23140, 23650, 24138, 24666, 25198, 25693, 26174, 26723, 27243, 27721, 28262, 28753,
    29245, 29762] : List ℕ).map q92,[],[⟨153,155⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q154 : q90 8 50 :=
  ⟨q153,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q155 : MixedPlan := ⟨([4762, 5272, 5782, 6205, 6802, 7233, 7822, 8262, 8772, 9320, 9839, 10369, 10840, 11400, 11896, 12420,
    12926, 13378, 13891, 14408, 14922, 15465, 15954, 16499, 16956, 17499, 18003, 18527, 19024, 19555, 20039, 20567,
    21099, 21568, 22117, 22603, 23136, 23630, 24172, 24673, 25178, 25684, 26201, 26700, 27199, 27717, 28258, 28749,
    29265, 29798, 30270] : List ℕ).map q92,[],[⟨112,114⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q156 : q90 8 51 :=
  ⟨q155,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q157 : MixedPlan := ⟨([4692, 5275, 5698, 6205, 6759, 7239, 7744, 8262, 8776, 9361, 9796, 10345, 10890, 11362, 11903, 12425,
    12897, 13418, 13936, 14419, 14911, 15474, 16001, 16514, 17003, 17525, 18051, 18531, 19054, 19582, 20087, 20589,
    21059, 21605, 22129, 22632, 23128, 23642, 24138, 24651, 25157, 25691, 26207, 26700, 27198, 27748, 28262, 28750,
    29280, 29790, 30273, 30802] : List ℕ).map q92,[],[⟨80,81⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q158 : q90 8 52 :=
  ⟨q157,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q159 : MixedPlan := ⟨([4692, 5264, 5764, 6242, 6809, 7256, 7746, 8270, 8776, 9327, 9867, 10392, 10844, 11332, 11840, 12424,
    12946, 13454, 13964, 14407, 14966, 15480, 15948, 16501, 16987, 17505, 17994, 18566, 19029, 19559, 20037, 20596,
    21120, 21599, 22099, 22629, 23154, 23667, 24129, 24651, 25158, 25680, 26216, 26697, 27218, 27727, 28256, 28778,
    29284, 29759, 30313, 30787, 31309, 31830] : List ℕ).map q92,[],[⟨163,165⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q160 : q90 8 54 :=
  ⟨q159,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q161 : MixedPlan := ⟨([4749, 5255, 5704, 6219, 6727, 7326, 7814, 8262, 8826, 9362, 9797, 10387, 10820, 11342, 11908, 12417,
    12926, 13430, 13890, 14476, 14930, 15425, 15979, 16517, 17038, 17531, 17999, 18506, 19035, 19554, 20098, 20557,
    21072, 21589, 22097, 22627, 23165, 23625, 24154, 24689, 25155, 25704, 26213, 26720, 27245, 27750, 28236, 28736,
    29287, 29801, 30323, 30826, 31344, 31841, 32364] : List ℕ).map q92,[],[⟨92,94⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q162 : q90 8 55 :=
  ⟨q161,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q163 : MixedPlan := ⟨([4694, 5250, 5793, 6309, 6733, 7311, 7839, 8347, 8843, 9366, 9800, 10384, 10868, 11402, 11911, 12362,
    12929, 13400, 13890, 14477, 14967, 15438, 15954, 16453, 16969, 17476, 18012, 18511, 19033, 19543, 20039, 20616,
    21075, 21632, 22136, 22633, 23137, 23628, 24134, 24680, 25184, 25703, 26193, 26747, 27216, 27760, 28267, 28737,
    29278, 29805, 30283, 30838, 31317, 31855, 32340, 32835] : List ℕ).map q92,[],[⟨99,100⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q164 : q90 8 56 :=
  ⟨q163,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q165 : MixedPlan := ⟨([4781, 5275, 5733, 6295, 6803, 7318, 7826, 8348, 8794, 9309, 9887, 10378, 10844, 11339, 11867, 12358,
    12881, 13389, 13895, 14416, 15000, 15500, 15995, 16456, 17025, 17484, 18016, 18505, 19026, 19534, 20070, 20608,
    21117, 21604, 22121, 22658, 23174, 23651, 24200, 24697, 25223, 25689, 26232, 26739, 27210, 27770, 28248, 28796,
    29302, 29775, 30275, 30837, 31315, 31839, 32325, 32853, 33348, 33879] : List ℕ).map q92,[],[⟨84,86⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q166 : q90 8 58 :=
  ⟨q165,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q167 : MixedPlan := ⟨([4716, 5199, 5708, 6315, 6825, 7246, 7760, 8336, 8785, 9382, 9816, 10395, 10836, 11333, 11914, 12363,
    12885, 13431, 13970, 14494, 14987, 15487, 16026, 16516, 17044, 17504, 18041, 18547, 19079, 19565, 20094, 20580,
    21075, 21605, 22110, 22618, 23137, 23665, 24167, 24650, 25192, 25712, 26189, 26697, 27206, 27781, 28246, 28786,
    29290, 29767, 30301, 30840, 31350, 31860, 32324, 32840, 33382, 33903, 34386] : List ℕ).map q92,[],[⟨174,176⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q168 : q90 8 59 :=
  ⟨q167,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q169 : MixedPlan := ⟨([4768, 5194, 5788, 6316, 6778, 7319, 7850, 8315, 8777, 9331, 9804, 10339, 10918, 11339, 11867, 12432,
    12964, 13465, 13960, 14429, 14927, 15456, 15966, 16455, 16965, 17490, 18068, 18569, 19089, 19561, 20046, 20614,
    21062, 21642, 22114, 22641, 23127, 23694, 24141, 24683, 25200, 25728, 26242, 26724, 27254, 27752, 28280, 28778,
    29313, 29797, 30280, 30800, 31318, 31836, 32383, 32853, 33361, 33902, 34387, 34925] : List ℕ).map q92,[],[⟨88,89⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q170 : q90 8 60 :=
  ⟨q169,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q171 : MixedPlan := ⟨([4776, 5223, 5731, 6326, 6827, 7340, 7845, 8350, 8805, 9304, 9887, 10318, 10912, 11418, 11928, 12399,
    12877, 13393, 13906, 14493, 14988, 15523, 15957, 16522, 16980, 17479, 18064, 18569, 19068, 19568, 20072, 20631,
    21085, 21577, 22137, 22650, 23148, 23648, 24158, 24724, 25171, 25686, 26191, 26721, 27250, 27720, 28260, 28761,
    29258, 29771, 30288, 30807, 31361, 31869, 32376, 32896, 33371, 33915, 34399, 34943, 35447, 35916] : List ℕ).map q92,[],[⟨90,92⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q172 : q90 8 62 :=
  ⟨q171,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q173 : MixedPlan := ⟨([4689, 5215, 5803, 6329, 6730, 7335, 7858, 8314, 8776, 9302, 9896, 10396, 10914, 11342, 11855, 12405,
    12950, 13460, 13969, 14411, 14988, 15507, 16007, 16460, 16995, 17500, 18021, 18516, 19035, 19609, 20056, 20639,
    21143, 21619, 22153, 22680, 23150, 23666, 24147, 24670, 25170, 25739, 26205, 26770, 27216, 27755, 28269, 28770,
    29261, 29808, 30314, 30833, 31329, 31868, 32377, 32853, 33405, 33921, 34400, 34927, 35447, 35913, 36475] : List ℕ).map q92,[],[⟨116,118⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q174 : q90 8 63 :=
  ⟨q173,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q175 : MixedPlan := ⟨([4781, 5306, 5793, 6236, 6734, 7339, 7830, 8276, 8882, 9386, 9822, 10326, 10921, 11401, 11884, 12417,
    12927, 13401, 13914, 14411, 14929, 15494, 16040, 16532, 16970, 17488, 18061, 18594, 19091, 19595, 20084, 20562,
    21125, 21587, 22117, 22607, 23158, 23625, 24166, 24664, 25193, 25696, 26221, 26769, 27266, 27745, 28284, 28810,
    29269, 29839, 30336, 30818, 31364, 31884, 32368, 32861, 33415, 33918, 34403, 34937, 35415, 35951, 36472, 36959] : List ℕ).map q92,[],[⟨76,77⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q176 : q90 8 64 :=
  ⟨q175,MixedPlan.valid_of_check (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem q177 (t : ℕ) (enough : t=0 ∨ 12<t) (small : ¬ q89 8 t) (piece : t<65) : q90 8 t := by
  have bound : t < 141 := by
    simp only [q89,q88] at small
    split_ifs at small <;> omega
  have enumerate : ∀ k : Fin 141, (k.val=0 ∨ 12<k.val) → ¬ q89 8 k.val → (k.val<65) → k.val ∈ [0, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64] := by
    simp only [q89,q88]
    decide +kernel
  have vals : t ∈ [0, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64] := enumerate ⟨t,bound⟩ enough small piece
  simp only [List.mem_cons, List.not_mem_nil, or_false] at vals
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact q94
  · exact q96
  · exact q98
  · exact q100
  · exact q102
  · exact q104
  · exact q106
  · exact q108
  · exact q110
  · exact q112
  · exact q114
  · exact q116
  · exact q118
  · exact q120
  · exact q122
  · exact q124
  · exact q126
  · exact q128
  · exact q130
  · exact q132
  · exact q134
  · exact q136
  · exact q138
  · exact q140
  · exact q142
  · exact q144
  · exact q146
  · exact q148
  · exact q150
  · exact q152
  · exact q154
  · exact q156
  · exact q158
  · exact q160
  · exact q162
  · exact q164
  · exact q166
  · exact q168
  · exact q170
  · exact q172
  · exact q174
  · exact q176

end TwoHams.MixedTable
end

/- MixedPrefix8B -/
section
namespace TwoHams.MixedTable

private def q178 : MixedPlan := ⟨([4692, 5225, 5825, 6272, 6741, 7353, 7790, 8287, 8893, 9396, 9815, 10427, 10925, 11432, 11941, 12450,
    12959, 13468, 13978, 14487, 14997, 15496, 16016, 16476, 17059, 17488, 18028, 18531, 19045, 19539, 20071, 20571,
    21069, 21617, 22176, 22689, 23129, 23659, 24154, 24673, 25236, 25758, 26235, 26741, 27230, 27726, 28235, 28792,
    29284, 29815, 30320, 30824, 31371, 31823, 32365, 32895, 33361, 33918, 34420, 34918, 35461, 35922, 36448, 36993,
    37498, 37964] : List ℕ).map q92,[],[⟨86,88⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q179 : q90 8 66 :=
  ⟨q178,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q180 : MixedPlan := ⟨([4767, 5207, 5715, 6311, 6846, 7263, 7862, 8338, 8790, 9306, 9824, 10403, 10906, 11364, 11948, 12453,
    12918, 13425, 13909, 14488, 15029, 15536, 15951, 16554, 17067, 17565, 18094, 18510, 19026, 19587, 20070, 20641,
    21085, 21602, 22097, 22677, 23191, 23644, 24175, 24701, 25189, 25716, 26260, 26700, 27269, 27754, 28237, 28760,
    29283, 29785, 30343, 30837, 31358, 31867, 32398, 32888, 33407, 33937, 34425, 34946, 35412, 35977, 36481, 37000,
    37467, 37992, 38480] : List ℕ).map q92,[],[⟨105,107⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q181 : q90 8 67 :=
  ⟨q180,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q182 : MixedPlan := ⟨([4785, 5203, 5833, 6236, 6774, 7363, 7873, 8312, 8799, 9376, 9909, 10319, 10834, 11438, 11947, 12471,
    12965, 13474, 13904, 14422, 15003, 15535, 15960, 16543, 17006, 17572, 18064, 18519, 19111, 19610, 20068, 20596,
    21086, 21594, 22113, 22636, 23141, 23679, 24227, 24700, 25241, 25711, 26246, 26729, 27249, 27732, 28275, 28774,
    29275, 29785, 30286, 30805, 31360, 31895, 32373, 32918, 33357, 33913, 34413, 34897, 35458, 35981, 36450, 36960,
    37509, 38017, 38522, 39018] : List ℕ).map q92,[],[⟨125,126⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q183 : q90 8 68 :=
  ⟨q182,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q184 : MixedPlan := ⟨([4815, 5278, 5726, 6235, 6756, 7373, 7878, 8385, 8793, 9371, 9824, 10403, 10922, 11352, 11938, 12387,
    12907, 13481, 14012, 14429, 14935, 15461, 15958, 16474, 17071, 17526, 18097, 18592, 19074, 19564, 20048, 20660,
    21125, 21665, 22152, 22648, 23184, 23634, 24217, 24725, 25215, 25692, 26271, 26750, 27284, 27745, 28297, 28781,
    29341, 29794, 30287, 30832, 31316, 31825, 32397, 32870, 33409, 33916, 34387, 34950, 35413, 35987, 36487, 37003,
    37490, 38013, 38511, 39007, 39528, 40076] : List ℕ).map q92,[],[⟨182,184⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q185 : q90 8 70 :=
  ⟨q184,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q186 : MixedPlan := ⟨([4780, 5235, 5715, 6241, 6846, 7275, 7771, 8288, 8804, 9392, 9813, 10418, 10948, 11461, 11975, 12468,
    12977, 13396, 14011, 14438, 14943, 15446, 16061, 16557, 17071, 17560, 18091, 18525, 19102, 19603, 20048, 20633,
    21118, 21632, 22134, 22620, 23163, 23640, 24196, 24687, 25257, 25714, 26243, 26746, 27271, 27785, 28259, 28823,
    29271, 29801, 30306, 30860, 31333, 31847, 32338, 32917, 33430, 33938, 34393, 34971, 35470, 35979, 36465, 36984,
    37524, 38015, 38508, 39002, 39557, 40074, 40529] : List ℕ).map q92,[],[⟨141,143⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q187 : q90 8 71 :=
  ⟨q186,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q188 : MixedPlan := ⟨([4709, 5332, 5818, 6337, 6759, 7344, 7882, 8284, 8835, 9360, 9929, 10329, 10843, 11366, 11928, 12392,
    12963, 13419, 13910, 14519, 14930, 15511, 16054, 16548, 17055, 17495, 18014, 18522, 19116, 19598, 20066, 20576,
    21145, 21609, 22122, 22653, 23213, 23640, 24242, 24699, 25265, 25739, 26280, 26780, 27282, 27818, 28259, 28790,
    29342, 29861, 30353, 30847, 31332, 31837, 32399, 32883, 33418, 33911, 34444, 34948, 35425, 35954, 36502, 36959,
    37498, 38005, 38541, 38993, 39507, 40056, 40583, 41090] : List ℕ).map q92,[],[⟨84,85⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q189 : q90 8 72 :=
  ⟨q188,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q190 : MixedPlan := ⟨([4696, 5254, 5748, 6352, 6758, 7329, 7895, 8389, 8903, 9355, 9833, 10333, 10902, 11432, 11962, 12493,
    12887, 13403, 14015, 14510, 15033, 15456, 15983, 16544, 17074, 17502, 18023, 18527, 19050, 19565, 20105, 20580,
    21144, 21686, 22204, 22657, 23220, 23733, 24153, 24660, 25174, 25753, 26284, 26773, 27234, 27804, 28337, 28838,
    29339, 29866, 30366, 30824, 31378, 31903, 32397, 32867, 33398, 33893, 34424, 34946, 35438, 35932, 36435, 36986,
    37509, 38033, 38525, 39031, 39531, 40084, 40538, 41045, 41580, 42098] : List ℕ).map q92,[],[⟨121,123⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q191 : q90 8 74 :=
  ⟨q190,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q192 : MixedPlan := ⟨([4699, 5335, 5825, 6360, 6841, 7388, 7790, 8298, 8890, 9309, 9817, 10324, 10868, 11415, 11964, 12387,
    12888, 13410, 13909, 14422, 14938, 15475, 15967, 16562, 17085, 17550, 18094, 18619, 19053, 19590, 20109, 20608,
    21122, 21683, 22178, 22703, 23197, 23718, 24165, 24728, 25182, 25756, 26294, 26716, 27275, 27825, 28300, 28830,
    29317, 29799, 30313, 30841, 31368, 31851, 32376, 32928, 33382, 33910, 34436, 34966, 35424, 35999, 36507, 36993,
    37473, 38005, 38538, 38999, 39555, 40085, 40601, 41087, 41626, 42119, 42643] : List ℕ).map q92,[],[⟨194,196⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q193 : q90 8 75 :=
  ⟨q192,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q194 : MixedPlan := ⟨([4698, 5228, 5733, 6362, 6748, 7263, 7840, 8292, 8840, 9319, 9931, 10454, 10846, 11397, 11882, 12497,
    12976, 13416, 13949, 14520, 14967, 15553, 16031, 16579, 16983, 17574, 18116, 18615, 19124, 19553, 20061, 20568,
    21177, 21661, 22143, 22691, 23219, 23698, 24205, 24743, 25277, 25731, 26226, 26709, 27281, 27810, 28334, 28758,
    29338, 29874, 30310, 30846, 31403, 31851, 32428, 32932, 33420, 33930, 34393, 34950, 35472, 35938, 36491, 36974,
    37523, 38001, 38522, 39061, 39541, 40079, 40606, 41071, 41568, 42075, 42619, 43132] : List ℕ).map q92,[],[⟨150,151⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q195 : q90 8 76 :=
  ⟨q194,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q196 : MixedPlan := ⟨([4822, 5236, 5743, 6338, 6881, 7370, 7788, 8388, 8930, 9326, 9843, 10352, 10871, 11378, 11975, 12493,
    12963, 13432, 14034, 14521, 15030, 15481, 16002, 16587, 17105, 17589, 18009, 18523, 19104, 19543, 20058, 20635,
    21084, 21597, 22112, 22682, 23187, 23683, 24250, 24759, 25229, 25757, 26282, 26776, 27284, 27813, 28332, 28816,
    29272, 29846, 30379, 30896, 31399, 31838, 32357, 32863, 33377, 33894, 34403, 34989, 35503, 36009, 36465, 36970,
    37494, 37988, 38543, 39029, 39527, 40078, 40601, 41097, 41570, 42142, 42600, 43113, 43669, 44170] : List ℕ).map q92,[],[⟨107,109⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q197 : q90 8 78 :=
  ⟨q196,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q198 : MixedPlan := ⟨([4842, 5258, 5867, 6241, 6748, 7288, 7910, 8288, 8802, 9341, 9928, 10361, 10859, 11471, 11980, 12508,
    12998, 13495, 13998, 14550, 14948, 15545, 15995, 16564, 17000, 17579, 18093, 18602, 19060, 19570, 20104, 20591,
    21098, 21683, 22211, 22616, 23198, 23646, 24206, 24715, 25207, 25763, 26300, 26737, 27238, 27805, 28249, 28848,
    29353, 29797, 30390, 30810, 31363, 31906, 32359, 32935, 33406, 33973, 34465, 34988, 35461, 35964, 36445, 36991,
    37493, 37998, 38522, 39072, 39569, 40054, 40594, 41090, 41628, 42119, 42591, 43157, 43628, 44123, 44643] : List ℕ).map q92,[],[⟨216,218⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q199 : q90 8 79 :=
  ⟨q198,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q200 : MixedPlan := ⟨([4747, 5330, 5773, 6359, 6889, 7399, 7909, 8318, 8929, 9377, 9947, 10332, 10965, 11364, 11983, 12492,
    13023, 13443, 13951, 14474, 14955, 15465, 16058, 16602, 17045, 17586, 18096, 18526, 19150, 19626, 20076, 20645,
    21094, 21701, 22117, 22618, 23135, 23720, 24233, 24673, 25198, 25721, 26287, 26796, 27234, 27752, 28341, 28771,
    29317, 29805, 30396, 30897, 31392, 31869, 32402, 32953, 33399, 33929, 34432, 34948, 35452, 35969, 36475, 37014,
    37538, 38006, 38489, 39032, 39587, 40049, 40601, 41063, 41565, 42075, 42602, 43104, 43676, 44147, 44655, 45170] : List ℕ).map q92,[],[⟨116,117⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q201 : q90 8 80 :=
  ⟨q200,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q202 : MixedPlan := ⟨([4774, 5225, 5875, 6377, 6825, 7338, 7819, 8431, 8806, 9326, 9962, 10353, 10979, 11384, 11990, 12382,
    12897, 13433, 14039, 14548, 15048, 15554, 16069, 16573, 16989, 17522, 18023, 18628, 19048, 19554, 20140, 20660,
    21202, 21703, 22208, 22693, 23132, 23755, 24219, 24729, 25188, 25773, 26247, 26770, 27245, 27799, 28255, 28799,
    29308, 29855, 30342, 30864, 31396, 31856, 32388, 32864, 33403, 33932, 34483, 34979, 35444, 35946, 36459, 37022,
    37519, 38040, 38561, 39003, 39569, 40035, 40616, 41071, 41629, 42092, 42621, 43137, 43691, 44133, 44675, 45212,
    45698, 46197] : List ℕ).map q92,[],[⟨250,252⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q203 : q90 8 82 :=
  ⟨q202,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q204 : MixedPlan := ⟨([4737, 5324, 5832, 6250, 6878, 7268, 7820, 8422, 8803, 9313, 9862, 10351, 10861, 11384, 12002, 12509,
    12898, 13522, 13916, 14503, 15063, 15503, 16084, 16565, 17056, 17510, 18079, 18633, 19079, 19603, 20080, 20669,
    21096, 21720, 22137, 22737, 23243, 23647, 24255, 24759, 25290, 25805, 26215, 26799, 27302, 27817, 28284, 28848,
    29323, 29790, 30356, 30828, 31345, 31845, 32373, 32861, 33412, 33914, 34429, 34981, 35499, 36022, 36479, 37048,
    37520, 38038, 38533, 39061, 39601, 40092, 40555, 41086, 41650, 42130, 42633, 43166, 43625, 44193, 44714, 45218,
    45678, 46208, 46688] : List ℕ).map q92,[],[⟨239,241⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q205 : q90 8 83 :=
  ⟨q204,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q206 : MixedPlan := ⟨([4707, 5352, 5753, 6306, 6896, 7413, 7906, 8301, 8797, 9312, 9832, 10463, 10859, 11379, 11977, 12468,
    12948, 13442, 14032, 14569, 15017, 15523, 15996, 16596, 17063, 17539, 18145, 18653, 19158, 19652, 20079, 20585,
    21130, 21616, 22134, 22687, 23231, 23761, 24183, 24670, 25186, 25757, 26300, 26767, 27320, 27823, 28277, 28767,
    29389, 29832, 30395, 30898, 31418, 31902, 32395, 32894, 33433, 33932, 34464, 34916, 35513, 35986, 36529, 36984,
    37520, 38064, 38581, 39025, 39557, 40088, 40597, 41095, 41573, 42154, 42612, 43137, 43684, 44129, 44715, 45190,
    45690, 46221, 46698, 47231] : List ℕ).map q92,[],[⟨102,103⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q207 : q90 8 84 :=
  ⟨q206,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q208 : MixedPlan := ⟨([4753, 5363, 5740, 6388, 6905, 7274, 7827, 8439, 8894, 9368, 9843, 10474, 10983, 11492, 12001, 12404,
    12897, 13528, 14038, 14575, 15057, 15596, 16047, 16613, 17095, 17604, 18130, 18623, 19133, 19642, 20187, 20605,
    21172, 21599, 22151, 22635, 23153, 23701, 24167, 24702, 25220, 25755, 26217, 26765, 27305, 27777, 28262, 28784,
    29280, 29898, 30372, 30820, 31371, 31880, 32457, 32886, 33407, 33938, 34434, 34915, 35476, 35941, 36518, 37051,
    37480, 37986, 38510, 39056, 39562, 40115, 40557, 41074, 41631, 42157, 42659, 43192, 43648, 44149, 44665, 45179,
    45744, 46241, 46734, 47247, 47727, 48252] : List ℕ).map q92,[],[⟨131,133⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q209 : q90 8 86 :=
  ⟨q208,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q210 : MixedPlan := ⟨([4745, 5250, 5889, 6285, 6777, 7420, 7934, 8440, 8837, 9326, 9845, 10375, 11002, 11495, 11958, 12513,
    13022, 13531, 14064, 14550, 15060, 15472, 16079, 16588, 17119, 17607, 18117, 18591, 19136, 19645, 20077, 20596,
    21202, 21601, 22118, 22745, 23163, 23696, 24230, 24739, 25274, 25758, 26321, 26778, 27311, 27756, 28274, 28796,
    29385, 29811, 30340, 30884, 31410, 31843, 32374, 32869, 33402, 33905, 34455, 34968, 35433, 35966, 36540, 37035,
    37479, 37984, 38519, 39039, 39617, 40042, 40595, 41143, 41576, 42104, 42668, 43168, 43669, 44161, 44655, 45233,
    45725, 46211, 46717, 47242, 47723, 48271, 48807] : List ℕ).map q92,[],[⟨98,100⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q211 : q90 8 87 :=
  ⟨q210,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q212 : MixedPlan := ⟨([4825, 5309, 5812, 6379, 6792, 7409, 7793, 8346, 8814, 9443, 9857, 10355, 10855, 11500, 12022, 12538,
    13032, 13554, 14062, 14575, 15082, 15493, 16097, 16516, 17022, 17524, 18051, 18573, 19074, 19593, 20152, 20702,
    21106, 21735, 22125, 22686, 23201, 23772, 24245, 24710, 25276, 25810, 26218, 26836, 27334, 27756, 28320, 28877,
    29367, 29803, 30325, 30913, 31385, 31882, 32402, 32872, 33431, 33970, 34496, 35002, 35470, 35939, 36524, 36965,
    37499, 37993, 38597, 39057, 39595, 40110, 40588, 41081, 41615, 42096, 42621, 43128, 43664, 44179, 44642, 45158,
    45686, 46177, 46731, 47215, 47772, 48247, 48740, 49274] : List ℕ).map q92,[],[⟨270,271⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q213 : q90 8 88 :=
  ⟨q212,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q214 : MixedPlan := ⟨([4770, 5371, 5894, 6409, 6923, 7432, 7918, 8332, 8848, 9368, 9844, 10379, 11007, 11513, 12019, 12462,
    13031, 13540, 14003, 14472, 15077, 15477, 16088, 16537, 17029, 17644, 18142, 18664, 19109, 19697, 20117, 20582,
    21096, 21731, 22128, 22710, 23207, 23743, 24269, 24773, 25313, 25722, 26218, 26832, 27304, 27844, 28314, 28891,
    29360, 29811, 30421, 30823, 31351, 31871, 32456, 32952, 33449, 33901, 34496, 34947, 35446, 36000, 36462, 36978,
    37481, 38031, 38528, 39019, 39554, 40035, 40580, 41094, 41592, 42095, 42633, 43166, 43658, 44156, 44652, 45207,
    45694, 46180, 46705, 47252, 47717, 48269, 48769, 49302, 49785, 50322] : List ℕ).map q92,[],[⟨123,125⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q215 : q90 8 90 :=
  ⟨q214,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q216 : MixedPlan := ⟨([4747, 5226, 5735, 6387, 6767, 7437, 7924, 8395, 8910, 9455, 9961, 10501, 10981, 11368, 11876, 12410,
    13028, 13517, 14060, 14582, 14969, 15473, 16029, 16489, 16998, 17528, 18072, 18557, 19063, 19638, 20113, 20689,
    21233, 21640, 22167, 22738, 23257, 23701, 24181, 24808, 25218, 25792, 26277, 26836, 27350, 27818, 28331, 28812,
    29395, 29829, 30309, 30828, 31436, 31856, 32365, 32941, 33395, 33933, 34503, 34950, 35536, 36017, 36470, 36992,
    37543, 38015, 38598, 39071, 39577, 40080, 40603, 41070, 41604, 42181, 42634, 43139, 43683, 44139, 44729, 45239,
    45697, 46266, 46761, 47270, 47774, 48290, 48815, 49294, 49845, 50323, 50864] : List ℕ).map q92,[],[⟨225,227⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q217 : q90 8 91 :=
  ⟨q216,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q218 : MixedPlan := ⟨([4746, 5330, 5861, 6415, 6913, 7435, 7945, 8455, 8965, 9480, 9845, 10492, 10883, 11510, 12019, 12399,
    13037, 13457, 14056, 14458, 15096, 15605, 16094, 16513, 17119, 17516, 18132, 18645, 19048, 19625, 20170, 20679,
    21140, 21746, 22247, 22651, 23249, 23742, 24245, 24702, 25315, 25734, 26282, 26726, 27275, 27810, 28324, 28784,
    29312, 29803, 30332, 30839, 31388, 31862, 32386, 32919, 33412, 33964, 34462, 34959, 35441, 35965, 36507, 37027,
    37536, 38015, 38501, 39032, 39561, 40076, 40557, 41166, 41578, 42105, 42611, 43118, 43695, 44176, 44730, 45202,
    45734, 46194, 46725, 47220, 47773, 48319, 48789, 49325, 49767, 50329, 50847, 51305] : List ℕ).map q92,[],[⟨177,178⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q219 : q90 8 92 :=
  ⟨q218,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q220 : MixedPlan := ⟨([4767, 5372, 5903, 6413, 6804, 7422, 7842, 8443, 8862, 9441, 9834, 10481, 11001, 11520, 11886, 12471,
    12913, 13550, 14084, 14493, 15077, 15514, 16042, 16496, 17061, 17530, 18162, 18536, 19160, 19573, 20208, 20725,
    21097, 21628, 22125, 22750, 23190, 23694, 24297, 24695, 25270, 25703, 26336, 26744, 27315, 27840, 28331, 28890,
    29418, 29812, 30422, 30838, 31401, 31855, 32399, 32895, 33480, 33941, 34464, 35005, 35548, 35979, 36480, 37068,
    37540, 38064, 38580, 39120, 39610, 40117, 40580, 41101, 41635, 42194, 42603, 43137, 43707, 44163, 44740, 45170,
    45691, 46195, 46789, 47298, 47746, 48273, 48748, 49303, 49857, 50297, 50825, 51335, 51859, 52350] : List ℕ).map q92,[],[⟨134,136⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q221 : q90 8 94 :=
  ⟨q220,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q222 : MixedPlan := ⟨([4886, 5399, 5909, 6285, 6895, 7449, 7918, 8449, 8970, 9491, 9991, 10481, 10880, 11513, 12045, 12536,
    13051, 13532, 13981, 14552, 15049, 15620, 16099, 16508, 17028, 17543, 18051, 18547, 19163, 19568, 20081, 20588,
    21134, 21727, 22159, 22778, 23187, 23737, 24223, 24802, 25232, 25754, 26251, 26794, 27262, 27823, 28318, 28812,
    29309, 29870, 30429, 30836, 31365, 31915, 32370, 32946, 33477, 33980, 34410, 34962, 35483, 35957, 36470, 37062,
    37506, 38049, 38562, 39079, 39592, 40065, 40628, 41165, 41582, 42193, 42641, 43171, 43647, 44141, 44725, 45179,
    45704, 46200, 46703, 47276, 47738, 48233, 48800, 49256, 49785, 50295, 50825, 51334, 51819, 52362, 52900] : List ℕ).map q92,[],[⟨284,286⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q223 : q90 8 95 :=
  ⟨q222,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q224 : MixedPlan := ⟨([4717, 5225, 5899, 6317, 6940, 7294, 7857, 8320, 8821, 9322, 9981, 10496, 11018, 11394, 12026, 12562,
    13071, 13544, 14049, 14496, 14955, 15539, 16004, 16594, 17034, 17656, 18047, 18643, 19077, 19576, 20194, 20729,
    21117, 21615, 22124, 22729, 23177, 23697, 24211, 24809, 25327, 25829, 26329, 26793, 27352, 27855, 28360, 28896,
    29305, 29846, 30439, 30879, 31389, 31857, 32478, 32974, 33456, 33960, 34491, 34945, 35523, 35954, 36464, 37020,
    37589, 38077, 38561, 39035, 39622, 40150, 40589, 41095, 41674, 42148, 42618, 43154, 43675, 44206, 44716, 45172,
    45722, 46247, 46778, 47307, 47758, 48271, 48789, 49283, 49829, 50372, 50827, 51393, 51902, 52334, 52884, 53367] : List ℕ).map q92,[],[⟨180,181⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q225 : q90 8 96 :=
  ⟨q224,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q226 : MixedPlan := ⟨([4730, 5287, 5792, 6388, 6763, 7315, 7955, 8341, 8990, 9418, 9873, 10349, 10888, 11522, 11892, 12398,
    12938, 13503, 14093, 14584, 14975, 15567, 16112, 16622, 17131, 17641, 18055, 18660, 19170, 19699, 20161, 20695,
    21120, 21636, 22268, 22665, 23248, 23678, 24204, 24718, 25339, 25816, 26334, 26748, 27251, 27789, 28271, 28795,
    29429, 29910, 30431, 30872, 31456, 31874, 32455, 32997, 33442, 33976, 34502, 35046, 35441, 36074, 36485, 36981,
    37597, 38074, 38543, 39097, 39634, 40132, 40628, 41111, 41675, 42143, 42705, 43221, 43632, 44146, 44745, 45174,
    45762, 46226, 46750, 47223, 47770, 48276, 48784, 49302, 49772, 50297, 50866, 51325, 51865, 52379, 52924, 53423,
    53933, 54455] : List ℕ).map q92,[],[⟨299,301⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q227 : q90 8 98 :=
  ⟨q226,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q228 : MixedPlan := ⟨([4745, 5416, 5926, 6436, 6946, 7456, 7966, 8476, 8986, 9372, 9858, 10355, 11022, 11531, 12040, 12408,
    13046, 13538, 14077, 14586, 14989, 15605, 16110, 16624, 17024, 17651, 18153, 18656, 19172, 19681, 20133, 20671,
    21208, 21685, 22132, 22671, 23212, 23801, 24185, 24743, 25242, 25835, 26263, 26784, 27291, 27757, 28289, 28825,
    29323, 29807, 30430, 30838, 31359, 31867, 32469, 32904, 33457, 33982, 34466, 34940, 35453, 35971, 36478, 37039,
    37562, 38021, 38580, 39025, 39546, 40109, 40666, 41094, 41584, 42195, 42679, 43172, 43630, 44180, 44684, 45188,
    45718, 46188, 46711, 47286, 47821, 48275, 48782, 49318, 49821, 50314, 50833, 51379, 51918, 52395, 52894, 53365,
    53874, 54424, 54960] : List ℕ).map q92,[],[⟨230,232⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q229 : q90 8 99 :=
  ⟨q228,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q230 : MixedPlan := ⟨([4865, 5238, 5917, 6261, 6775, 7328, 7851, 8434, 8975, 9392, 10017, 10397, 11013, 11387, 12057, 12429,
    12926, 13532, 14087, 14451, 14985, 15469, 16081, 16606, 17032, 17570, 18169, 18706, 19055, 19572, 20163, 20679,
    21141, 21635, 22266, 22719, 23257, 23687, 24315, 24829, 25228, 25829, 26224, 26751, 27270, 27874, 28310, 28816,
    29392, 29911, 30321, 30936, 31346, 31927, 32488, 32987, 33518, 34035, 34429, 34958, 35492, 36061, 36485, 37067,
    37600, 38055, 38555, 39123, 39649, 40089, 40636, 41166, 41619, 42196, 42681, 43188, 43679, 44153, 44757, 45166,
    45786, 46282, 46748, 47282, 47800, 48248, 48801, 49334, 49822, 50314, 50858, 51352, 51834, 52370, 52860, 53416,
    53961, 54465, 54914, 55493] : List ℕ).map q92,[],[⟨259,260⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q231 : q90 8 100 :=
  ⟨q230,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q232 : MixedPlan := ⟨([4750, 5305, 5768, 6363, 6800, 7462, 7817, 8451, 8911, 9375, 10021, 10359, 11014, 11414, 12039, 12553,
    12921, 13588, 14108, 14604, 15126, 15475, 16141, 16640, 17137, 17634, 18175, 18557, 19060, 19573, 20221, 20658,
    21126, 21706, 22206, 22660, 23158, 23779, 24281, 24764, 25259, 25830, 26240, 26839, 27269, 27797, 28326, 28798,
    29431, 29944, 30440, 30861, 31472, 31856, 32502, 32888, 33407, 33915, 34433, 34959, 35488, 36065, 36595, 37069,
    37500, 38042, 38531, 39135, 39582, 40116, 40648, 41074, 41706, 42106, 42663, 43178, 43701, 44244, 44727, 45265,
    45766, 46242, 46783, 47234, 47780, 48276, 48796, 49317, 49877, 50363, 50799, 51416, 51825, 52393, 52871, 53416,
    53968, 54471, 54922, 55469, 55948, 56513] : List ℕ).map q92,[],[⟨237,239⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q233 : q90 8 102 :=
  ⟨q232,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q234 : MixedPlan := ⟨([4918, 5428, 5938, 6448, 6958, 7468, 7978, 8341, 8980, 9493, 9873, 10444, 10927, 11525, 12042, 12506,
    13045, 13576, 13957, 14458, 14962, 15614, 16106, 16637, 17174, 17683, 18167, 18664, 19193, 19608, 20107, 20679,
    21263, 21695, 22260, 22651, 23221, 23807, 24183, 24712, 25275, 25726, 26232, 26755, 27276, 27766, 28330, 28883,
    29322, 29811, 30387, 30861, 31353, 31901, 32381, 32912, 33466, 33969, 34496, 35051, 35517, 35972, 36479, 37091,
    37523, 38094, 38546, 39109, 39639, 40099, 40582, 41128, 41672, 42114, 42644, 43161, 43723, 44169, 44679, 45273,
    45719, 46242, 46797, 47262, 47733, 48241, 48814, 49313, 49823, 50385, 50817, 51316, 51840, 52336, 52930, 53390,
    53915, 54396, 54940, 55450, 55993, 56489, 57012] : List ℕ).map q92,[],[⟨272,274⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q235 : q90 8 103 :=
  ⟨q234,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q236 : MixedPlan := ⟨([4921, 5252, 5759, 6290, 6948, 7471, 7846, 8461, 8980, 9333, 9896, 10531, 10952, 11403, 11999, 12429,
    13081, 13582, 13972, 14451, 15113, 15483, 16130, 16583, 17033, 17526, 18117, 18682, 19187, 19696, 20206, 20660,
    21123, 21749, 22288, 22785, 23217, 23826, 24317, 24721, 25252, 25864, 26272, 26797, 27266, 27904, 28414, 28805,
    29402, 29843, 30333, 30928, 31381, 31926, 32492, 33020, 33517, 33968, 34444, 34960, 35577, 36054, 36515, 37043,
    37497, 38135, 38528, 39028, 39626, 40165, 40610, 41184, 41646, 42106, 42646, 43243, 43633, 44241, 44739, 45185,
    45694, 46251, 46749, 47238, 47794, 48297, 48828, 49368, 49865, 50366, 50879, 51359, 51908, 52430, 52872, 53372,
    53874, 54439, 54904, 55450, 55959, 56476, 56951, 57499] : List ℕ).map q92,[],[⟨185,186⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q237 : q90 8 104 :=
  ⟨q236,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q238 : MixedPlan := ⟨([4739, 5284, 5928, 6421, 6823, 7474, 7812, 8329, 8826, 9331, 9911, 10448, 11050, 11528, 12058, 12446,
    12978, 13457, 14003, 14528, 15033, 15634, 16006, 16503, 17057, 17653, 18193, 18699, 19082, 19619, 20152, 20696,
    21113, 21639, 22139, 22781, 23165, 23830, 24319, 24809, 25334, 25849, 26371, 26740, 27370, 27920, 28365, 28937,
    29438, 29826, 30465, 30988, 31380, 31982, 32456, 32980, 33530, 33996, 34499, 34989, 35568, 36092, 36496, 37010,
    37574, 38127, 38518, 39068, 39583, 40183, 40661, 41203, 41682, 42126, 42727, 43199, 43670, 44173, 44751, 45253,
    45737, 46256, 46752, 47329, 47765, 48314, 48764, 49339, 49860, 50304, 50877, 51317, 51841, 52344, 52862, 53405,
    53903, 54493, 54995, 55432, 55989, 56447, 57022, 57516, 58055, 58523] : List ℕ).map q92,[],[⟨152,154⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q239 : q90 8 106 :=
  ⟨q238,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q240 : MixedPlan := ⟨([4734, 5414, 5795, 6312, 6802, 7437, 7956, 8352, 8977, 9497, 9894, 10402, 10883, 11530, 11948, 12453,
    12939, 13483, 14098, 14604, 15003, 15630, 16139, 16554, 17020, 17585, 18052, 18554, 19061, 19606, 20102, 20633,
    21257, 21765, 22278, 22665, 23187, 23681, 24207, 24836, 25249, 25857, 26371, 26751, 27252, 27792, 28377, 28887,
    29439, 29852, 30460, 30940, 31435, 31940, 32507, 32997, 33401, 34005, 34424, 34956, 35574, 36093, 36570, 37070,
    37623, 38116, 38600, 39155, 39569, 40180, 40678, 41205, 41677, 42226, 42690, 43209, 43727, 44263, 44669, 45295,
    45704, 46306, 46796, 47342, 47764, 48365, 48874, 49343, 49888, 50375, 50871, 51323, 51939, 52440, 52854, 53457,
    53911, 54450, 55003, 55424, 55949, 56450, 56970, 57486, 57975, 58517, 59013] : List ℕ).map q92,[],[⟨233,235⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q241 : q90 8 107 :=
  ⟨q240,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q242 : MixedPlan := ⟨([4763, 5401, 5769, 6426, 6823, 7443, 7963, 8349, 8980, 9368, 9951, 10504, 10908, 11572, 11934, 12554,
    12944, 13598, 14097, 14501, 15118, 15607, 16015, 16655, 17045, 17695, 18070, 18657, 19199, 19594, 20113, 20737,
    21113, 21657, 22162, 22714, 23291, 23678, 24192, 24730, 25218, 25863, 26379, 26896, 27368, 27777, 28416, 28814,
    29415, 29859, 30477, 30985, 31391, 31883, 32383, 32892, 33519, 34042, 34444, 35010, 35586, 36089, 36485, 36983,
    37499, 38019, 38659, 39072, 39559, 40180, 40647, 41094, 41698, 42145, 42723, 43261, 43761, 44251, 44695, 45178,
    45781, 46326, 46807, 47291, 47861, 48294, 48868, 49330, 49835, 50373, 50922, 51435, 51912, 52461, 52953, 53373,
    53907, 54480, 54925, 55428, 56014, 56542, 57050, 57512, 57976, 58571, 59096, 59616, 60096, 60552] : List ℕ).map q92,[],[⟨209,211⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q243 : q90 8 110 :=
  ⟨q242,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q244 : MixedPlan := ⟨([4788, 5441, 5773, 6425, 6968, 7456, 7856, 8431, 9015, 9348, 10008, 10379, 11027, 11452, 11902, 12439,
    12931, 13628, 14130, 14643, 15033, 15490, 16025, 16509, 17078, 17532, 18094, 18569, 19231, 19604, 20147, 20618,
    21287, 21704, 22281, 22810, 23292, 23749, 24347, 24777, 25284, 25727, 26390, 26770, 27377, 27937, 28432, 28806,
    29441, 29866, 30373, 30997, 31480, 31997, 32428, 32967, 33520, 34024, 34440, 35087, 35515, 35962, 36487, 37095,
    37569, 38035, 38545, 39120, 39670, 40119, 40661, 41214, 41691, 42222, 42617, 43203, 43767, 44265, 44761, 45258,
    45819, 46291, 46814, 47237, 47787, 48294, 48867, 49272, 49858, 50388, 50856, 51329, 51873, 52366, 52859, 53429,
    53923, 54416, 54951, 55458, 55936, 56527, 57062, 57508, 58061, 58523, 59103, 59535, 60073, 60556, 61082] : List ℕ).map q92,[],[⟨234,236⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q245 : q90 8 111 :=
  ⟨q244,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q246 : MixedPlan := ⟨([4781, 5429, 5755, 6270, 6788, 7333, 7834, 8322, 8854, 9480, 9867, 10376, 10938, 11434, 12098, 12462,
    12960, 13452, 14111, 14652, 15068, 15611, 16040, 16702, 17039, 17561, 18170, 18651, 19169, 19733, 20222, 20611,
    21286, 21757, 22279, 22787, 23201, 23819, 24340, 24731, 25390, 25861, 26300, 26768, 27388, 27785, 28438, 28853,
    29463, 29986, 30332, 30992, 31380, 31965, 32503, 32930, 33427, 33970, 34561, 35032, 35597, 36111, 36582, 37072,
    37634, 38016, 38549, 39127, 39690, 40093, 40721, 41150, 41666, 42194, 42631, 43273, 43721, 44280, 44777, 45298,
    45710, 46231, 46830, 47268, 47768, 48342, 48781, 49352, 49827, 50399, 50863, 51404, 51845, 52419, 52865, 53432,
    53953, 54494, 55024, 55525, 55967, 56537, 57060, 57549, 58069, 58579, 59077, 59519, 60076, 60605, 61155, 61620,
    62077, 62641] : List ℕ).map q92,[],[⟨340,342⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q247 : q90 8 114 :=
  ⟨q246,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q248 : MixedPlan := ⟨([4764, 5260, 5765, 6299, 6998, 7363, 7838, 8522, 8857, 9550, 9905, 10454, 11070, 11579, 11955, 12597,
    12963, 13473, 14125, 14634, 15141, 15528, 16044, 16666, 17182, 17574, 18111, 18693, 19220, 19604, 20241, 20767,
    21167, 21767, 22273, 22786, 23216, 23677, 24248, 24718, 25387, 25842, 26244, 26771, 27374, 27938, 28426, 28831,
    29320, 29900, 30489, 30980, 31467, 32029, 32496, 32957, 33560, 34021, 34554, 35052, 35602, 36111, 36487, 37143,
    37587, 38057, 38580, 39090, 39569, 40146, 40594, 41230, 41744, 42233, 42633, 43235, 43659, 44213, 44789, 45257,
    45697, 46265, 46784, 47242, 47833, 48302, 48899, 49312, 49916, 50325, 50812, 51351, 51917, 52457, 52949, 53467,
    53924, 54504, 54918, 55524, 55938, 56517, 56958, 57526, 57987, 58562, 59042, 59600, 60116, 60623, 61055, 61568,
    62109, 62607, 63117] : List ℕ).map q92,[],[⟨152,154⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q249 : q90 8 115 :=
  ⟨q248,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q250 : MixedPlan := ⟨([4941, 5292, 5874, 6341, 6963, 7513, 7890, 8355, 9045, 9552, 10056, 10563, 11079, 11572, 12105, 12465,
    12944, 13478, 14134, 14670, 14995, 15646, 16172, 16698, 17061, 17700, 18210, 18563, 19229, 19774, 20230, 20655,
    21262, 21668, 22312, 22712, 23304, 23867, 24213, 24775, 25241, 25874, 26360, 26929, 27271, 27810, 28294, 28896,
    29378, 29828, 30487, 30937, 31432, 31896, 32537, 32987, 33491, 34090, 34524, 35019, 35485, 35982, 36547, 37051,
    37598, 38163, 38660, 39082, 39580, 40149, 40653, 41103, 41599, 42215, 42753, 43212, 43741, 44180, 44698, 45241,
    45798, 46258, 46738, 47333, 47766, 48301, 48905, 49311, 49803, 50313, 50843, 51345, 51863, 52360, 52865, 53416,
    54018, 54455, 54917, 55457, 55948, 56527, 57025, 57583, 58037, 58586, 59021, 59520, 60090, 60576, 61102, 61570,
    62143, 62644, 63203, 63646, 64138, 64683] : List ℕ).map q92,[],[⟨353,355⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q251 : q90 8 118 :=
  ⟨q250,MixedPlan.valid_of_check (by decide +kernel)⟩

private def q252 : MixedPlan := ⟨([4740, 5376, 5806, 6488, 6979, 7506, 7833, 8451, 9015, 9367, 9887, 10456, 10923, 11431, 11993, 12422,
    12957, 13633, 14046, 14508, 15133, 15679, 16022, 16578, 17036, 17604, 18122, 18629, 19231, 19740, 20124, 20793,
    21323, 21687, 22181, 22825, 23355, 23694, 24240, 24831, 25398, 25900, 26437, 26810, 27311, 27934, 28358, 28984,
    29492, 29964, 30339, 30989, 31534, 32033, 32526, 32907, 33586, 34042, 34464, 35115, 35465, 35994, 36635, 37074,
    37677, 38092, 38691, 39166, 39623, 40069, 40712, 41172, 41752, 42272, 42759, 43163, 43739, 44273, 44731, 45303,
    45775, 46285, 46821, 47385, 47768, 48371, 48817, 49287, 49865, 50320, 50850, 51462, 51905, 52497, 52879, 53395,
    53973, 54456, 55016, 55505, 55957, 56568, 56998, 57601, 58100, 58514, 59044, 59528, 60119, 60607, 61076, 61654,
    62186, 62684, 63146, 63709, 64180, 64657, 65162, 65715, 66283, 66778] : List ℕ).map q92,[],[⟨161,163⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem q253 : q90 8 122 :=
  ⟨q252,MixedPlan.valid_of_check (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem q254 (t : ℕ) (enough : t=0 ∨ 12<t) (small : ¬ q89 8 t) (piece : 65 ≤ t ∧ t≠108) : q90 8 t := by
  have bound : t < 141 := by
    simp only [q89,q88] at small
    split_ifs at small <;> omega
  have enumerate : ∀ k : Fin 141, (k.val=0 ∨ 12<k.val) → ¬ q89 8 k.val → (65 ≤ k.val ∧ k.val≠108) → k.val ∈ [66, 67, 68, 70, 71, 72, 74, 75, 76, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 95, 96, 98, 99, 100, 102, 103, 104, 106, 107, 110, 111, 114, 115, 118, 122] := by
    simp only [q89,q88]
    decide +kernel
  have vals : t ∈ [66, 67, 68, 70, 71, 72, 74, 75, 76, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 95, 96, 98, 99, 100, 102, 103, 104, 106, 107, 110, 111, 114, 115, 118, 122] := enumerate ⟨t,bound⟩ enough small piece
  simp only [List.mem_cons, List.not_mem_nil, or_false] at vals
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact q179
  · exact q181
  · exact q183
  · exact q185
  · exact q187
  · exact q189
  · exact q191
  · exact q193
  · exact q195
  · exact q197
  · exact q199
  · exact q201
  · exact q203
  · exact q205
  · exact q207
  · exact q209
  · exact q211
  · exact q213
  · exact q215
  · exact q217
  · exact q219
  · exact q221
  · exact q223
  · exact q225
  · exact q227
  · exact q229
  · exact q231
  · exact q233
  · exact q235
  · exact q237
  · exact q239
  · exact q241
  · exact q243
  · exact q245
  · exact q247
  · exact q249
  · exact q251
  · exact q253

end TwoHams.MixedTable
end

/- MixedPrefix8C -/
section
namespace TwoHams.MixedTable

private def q255 : ℕ → MixedPlan
  | 108 => ⟨[⟨9,276,285⟩, ⟨10,313,323⟩, ⟨11,300,311⟩, ⟨12,161,173⟩, ⟨13,252,265⟩, ⟨14,291,305⟩,
      ⟨15,312,327⟩, ⟨16,247,263⟩, ⟨17,302,319⟩, ⟨18,150,168⟩, ⟨19,307,326⟩, ⟨20,120,140⟩,
      ⟨21,130,151⟩, ⟨22,136,158⟩, ⟨23,137,160⟩, ⟨24,118,142⟩, ⟨25,157,182⟩, ⟨26,178,204⟩,
      ⟨27,298,325⟩, ⟨28,146,174⟩, ⟨29,243,272⟩, ⟨30,280,310⟩, ⟨31,134,165⟩, ⟨32,260,292⟩,
      ⟨33,170,203⟩, ⟨34,290,324⟩, ⟨35,149,184⟩, ⟨36,144,180⟩, ⟨37,159,196⟩, ⟨38,139,177⟩,
      ⟨39,255,294⟩, ⟨40,169,209⟩, ⟨41,138,179⟩, ⟨42,222,264⟩, ⟨43,279,322⟩, ⟨44,195,239⟩,
      ⟨45,236,281⟩, ⟨46,283,329⟩, ⟨47,215,262⟩, ⟨48,153,201⟩, ⟨49,237,286⟩, ⟨50,253,303⟩,
      ⟨51,257,308⟩, ⟨52,145,197⟩, ⟨53,275,328⟩, ⟨54,122,176⟩, ⟨55,147,202⟩, ⟨56,233,289⟩,
      ⟨57,244,301⟩, ⟨58,125,183⟩, ⟨59,223,282⟩, ⟨60,213,273⟩, ⟨61,133,194⟩, ⟨62,186,248⟩,
      ⟨63,234,297⟩, ⟨64,267,331⟩, ⟨65,241,306⟩, ⟨66,254,320⟩, ⟨67,152,219⟩, ⟨68,210,278⟩,
      ⟨69,143,212⟩, ⟨70,181,251⟩, ⟨71,198,269⟩, ⟨72,121,193⟩, ⟨73,167,240⟩, ⟨74,126,200⟩,
      ⟨75,191,266⟩, ⟨76,185,261⟩, ⟨77,207,284⟩, ⟨78,192,270⟩, ⟨79,217,296⟩, ⟨80,208,288⟩,
      ⟨81,154,235⟩, ⟨82,227,309⟩, ⟨83,238,321⟩, ⟨84,141,225⟩, ⟨85,171,256⟩, ⟨86,230,316⟩,
      ⟨87,155,242⟩, ⟨88,128,216⟩, ⟨89,229,318⟩, ⟨90,187,277⟩, ⟨91,123,214⟩, ⟨92,166,258⟩,
      ⟨93,131,224⟩, ⟨94,156,250⟩, ⟨95,164,259⟩, ⟨96,175,271⟩, ⟨97,124,221⟩, ⟨98,232,330⟩,
      ⟨99,127,226⟩, ⟨100,199,299⟩, ⟨101,148,249⟩, ⟨102,129,231⟩, ⟨103,117,220⟩, ⟨104,189,293⟩,
      ⟨105,163,268⟩, ⟨106,211,317⟩, ⟨107,188,295⟩, ⟨108,206,314⟩, ⟨109,119,228⟩, ⟨110,205,315⟩,
      ⟨111,135,246⟩, ⟨112,162,274⟩, ⟨113,132,245⟩, ⟨114,190,304⟩, ⟨115,172,287⟩, ⟨116,218,334⟩],[],[⟨332,333⟩]⟩
  | _ => ⟨[],[],[]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem q256 : q90 8 108 := by
  exact ⟨q255 108,MixedPlan.valid_of_check (by decide +kernel)⟩

end TwoHams.MixedTable
end

/- MixedPrefix8 -/
section
namespace TwoHams.MixedTable

theorem q257 (t : ℕ) (enough : t=0 ∨ 12<t) (small : ¬ q89 8 t) : q90 8 t := by
  by_cases low : t<65
  · exact q177 t enough small low
  by_cases eq : t=108
  · exact eq ▸ q256
  exact q254 t enough small (by omega)

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H2_R1.H4]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.q90 w t := by
      apply MixedTable.q91 _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.q257 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.q32 odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
